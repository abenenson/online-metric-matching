module

public import OnlineMetricMatching.RunningTime.PathCommands.ScanPrefix
public import OnlineMetricMatching.RunningTime.ReplayCommands.Reset
public import OnlineMetricMatching.RunningTime.Commands.Execution

/-!
# Project the current request by one scan

Register 65 advances once per request distance. Register 67 stores
the first minimizing label and real register 65 its distance. A strict
improvement replaces the current choice. The first copy initializes
the minimum without reading any previous request data.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.Doubling
open Finset Function

open Cmd RAM Paths
variable {k T : ℕ}

def saveNearest := seq (op (.copyN 67 65)) (op (.copyR 65 66))

def projectStep := seq (op (.request 66 65))
  (seq (branch (.natLE 65 4) saveNearest
    (branch (.realLE 65 66) (op (.copyN 67 67)) saveNearest))
    (op (.succ 65 65)))

def projectCmd := seq (op (.zero 65)) (loop 2 projectStep)

def Winner (s : State) (i : ℕ) : Option (Entry (Fin k)) → Prop
  | none => i = 0
  | some e => 0 < i ∧ s.nat 67 = e.data.val ∧ s.real 65 = e.key

structure ProjectFrame (s t : State) : Prop where
  nat : ∀ j, j ≠ 65 → j ≠ 67 → t.nat j = s.nat j
  real : ∀ j, j ≠ 65 → j ≠ 66 → t.real j = s.real j
  draws : t.draws = s.draws

theorem project_step (p : Ports k T) (q : Fin k → ℝ) (hp : p.current = some q)
    (s : State) (i : Fin k) (hz : s.nat 4 = 0) (hi : s.nat 65 = i.val)
    (hr : s.remaining = k-i.val) (b : Option (Entry (Fin k))) (hb : Winner s i b) :
    Exec p projectStep s 10 (fun t ↦ ProjectFrame s t ∧ t.nat 65 = i.val + 1 ∧
      t.remaining = k-(i.val+1) ∧ Winner t (i.val+1) (prefer b (some ⟨q i,i⟩))) := by
  have hk := i.isLt
  have hrem : 0 < k-i.val := by omega
  have hsub : k - i.val - 1 = k - (i.val + 1) := by omega
  cases b with
  | none =>
    change i.val = 0 at hb
    have hzero : i.val ≤ 0 := hb.le
    simp [Exec,projectStep,saveNearest,Cmd.run,Op.apply,Test.holds,State.tick,State.putN,
      State.putR,hp,hi,hk,hr,hrem,hsub,hz,hzero,prefer,Winner]
    constructor <;> intros <;> simp_all
  | some e =>
    obtain ⟨hpos,hlabel,hkey⟩ := hb
    by_cases he : e.key ≤ q i
    · simp [Exec,projectStep,saveNearest,Cmd.run,Op.apply,Test.holds,State.tick,State.putN,
        State.putR,hp,hi,hk,hr,hrem,hsub,hz,hpos.ne',hlabel,hkey,he,he.not_gt,prefer,Winner]
      constructor <;> intros <;> simp_all
    simp [Exec,projectStep,saveNearest,Cmd.run,Op.apply,Test.holds,State.tick,State.putN,
      State.putR,hp,hi,hk,hr,hrem,hsub,hz,hpos.ne',hkey,he,lt_of_not_ge he,prefer,Winner]
    constructor <;> intros <;> simp_all

theorem project_exec {X : Type} [MetricSpace X] (v : Fin k → X) (y : X)
    (p : Ports k T) (hp : p.current = some (fun i ↦ dist y (v i)))
    (s : State) (hk : s.nat 2 = k) (hz : s.nat 4 = 0) (hr : s.remaining = k) :
    Exec p projectCmd s (3+k+k*10) (fun t ↦ ProjectFrame s t ∧ t.remaining = 0 ∧
      Winner t k (scan (candidates v y))) := by
  let I := fun (i : ℕ) (t : State) ↦ ProjectFrame s t ∧ t.nat 65 = i ∧
    t.remaining = k-i ∧ Winner t i (partialScan (candidates v y) i)
  let a := s.tick.tick.putN 65 0
  have h0 : I 0 a.tick := by
    refine ⟨⟨fun j hj _ ↦ ?_,fun _ _ _ ↦ rfl,rfl⟩,by simp [a,State.tick,State.putN],hr,rfl⟩
    exact update_of_ne hj _ _
  have hl := Exec.loop_const (p := p) (s := a) (reg := 2) (c := projectStep)
    I 10 (show a.nat 2 = k by simp [a,State.putN,State.tick,hk]) h0 (by
      intro i hi r h
      obtain ⟨hf,hi',hr',hw⟩ := h
      apply (project_step p _ hp r.tick ⟨i,hi⟩ ((hf.nat 4 (by decide) (by decide)).trans hz)
        hi' hr' _ hw).post
      rintro t ⟨ht,hn,hm,he⟩
      refine ⟨⟨fun j hj hj' ↦ (ht.nat j hj hj').trans (hf.nat j hj hj'),
        fun j hj hj' ↦ (ht.real j hj hj').trans (hf.real j hj hj'),ht.draws.trans hf.draws⟩,
        hn,hm,?_⟩
      rw [partial_succ _ hi]
      exact he)
  obtain ⟨t,ht,htick,hf,_,hm,he⟩ := hl
  refine ⟨t,?_,?_,hf,by simpa using hm,by rwa [partial_full] at he⟩
  · rw [projectCmd,Cmd.run]
    exact ht
  simp only [a,State.tick,State.putN] at htick
  omega

theorem project_site {X : Type} [MetricSpace X] (v : Fin k → X) (y : X)
    (p : Ports k T) (hp : p.current = some (fun i ↦ dist y (v i)))
    (s : State) (hk : s.nat 2 = k) (hz : s.nat 4 = 0) (hr : s.remaining = k)
    (hk' : 1 ≤ k) :
    Exec p projectCmd s (3+k+k*10) (fun t ↦ ProjectFrame s t ∧ t.remaining = 0 ∧
      ∃ j : Fin k, t.nat 67 = j.val ∧ v j = (nearest v hk' y).val) := by
  apply (project_exec v y p hp s hk hz hr).post
  rintro t ⟨hf,hr,hw⟩
  rw [← Option.some_get (found v hk' y)] at hw
  exact ⟨hf,hr,_,hw.2.1,rfl⟩

end OnlineMetricMatching.RunningTime.Doubling
