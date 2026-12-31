module

public import OnlineMetricMatching.RunningTime.Redirection.Highest

/-!
# Execution of the outer redirection scan

Test the last disagreement against each candidate level. At a match
the destination replaces the incumbent. This implements the outer
recursion including its no-match case, without modifying the input
buffers or advancing the tape.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM

open Finset Function Cmd SegmentGuides
open Tree.Plan (clamp)
open Scales (L Space levels)
open scoped Classical

local infixr:60 " ;; " => Cmd.seq

namespace Route

variable {k T b M i j : ℕ} {p : Ports k T} {s t : State}

variable {D : Data b}

structure Progress (D : Data b) (s : State) (j : ℕ) (t : State) : Prop extends Frame s t where
  counter : t.nat 14 = j
  prev : t.nat 20 = (D.pass j).val

lemma update_spec (p : Ports k T) (h₁ : s.nat 14 = j) (h₂ : s.nat 20 = (D.pass j).val)
    (h₃ : s.nat 15 = (D.destination j).val) (h₄ : s.nat 19 = D.last (D.destination j) D.height) :
    Exec p update s 5 (Progress D s (j+1)) := by
  by_cases e : j+1 ≤ D.last (D.destination j) D.height <;>
    by_cases f : D.last (D.destination j) D.height ≤ j+1 <;> try omega
  all_goals
    simp [Exec,update,retain,Cmd.run,Op.apply,Test.holds,State.tick,State.putN,h₁,e,f,h₄]
    refine ⟨⟨?_,rfl,rfl,rfl⟩,?_,?_⟩
    · intro l _ _ _ _
      simp (disch := omega) only [Function.update_of_ne]
    · simp
    · simp [Data.pass,h₂,h₃]
      split <;> first | rfl | omega

lemma try_spec (p : Ports k T) (h : Stored D M s) (hj : j < D.height)
    (a : Progress D s j t) :
    Exec p tryLevel t.tick (tryTime M) (Progress D s (j+1)) := by
  have u := h.keep a.toFrame
  obtain ⟨r,hr,tr,f⟩ := fetch_spec p u hj a.counter
  obtain ⟨v,hv,tv,g⟩ := highest_spec p (u.keep f.toFrame) f.value
  obtain ⟨w,hw,tw,z⟩ := update_spec p (g.counter.trans (f.counter.trans a.counter))
    (g.prev.trans (f.prev.trans a.prev)) g.dest g.value
  have hf := ((a.toFrame.trans f.toFrame).trans g.toFrame).trans z.toFrame
  refine ⟨w.tick.tick.tick,?_,?_,⟨⟨hf.nat,hf.real,hf.draws,hf.remaining⟩,z.counter,z.prev⟩⟩
  · rw [tryLevel,Cmd.run,run_tick (run_tick hr),Option.bind_some,Cmd.run,
      run_tick (run_tick (run_tick hv)),Option.bind_some,run_tick (run_tick (run_tick hw))]
  · simp only [State.tick,tryTime]
    omega

theorem redirect_spec (p : Ports k T) (s : State) (h : Stored D M s) :
    Exec p redirect s (redirectTime M) (fun t ↦ Frame s t ∧ t.nat 20 = D.result.val) := by
  let r := ((s.tick.tick.putN 20 (s.nat 13)).tick.tick.putN 14 0)
  have hu : Progress D s 0 r.tick := by
    refine ⟨⟨?_,rfl,rfl,rfl⟩,?_,?_⟩
    · intro l _ _ _ _
      simp (disch := omega) only [r,State.putN,State.tick,Function.update_of_ne]
    all_goals simp [r,State.putN,State.tick,h.request,Data.pass]
  obtain ⟨v,hv,tv,c⟩ := Exec.loop_const (s := r) (reg := 23) (p := p) (c := tryLevel)
    (Progress D s) (tryTime M) (n := D.height) ((h.keep hu.toFrame).height) hu
    (fun i hi _ h' ↦ try_spec p h hi h')
  refine ⟨v,by rw [redirect,Cmd.run,Cmd.run,Op.apply,Option.bind_some,Cmd.run,Cmd.run,
    Op.apply,Option.bind_some]; exact hv,?_,c.toFrame,c.prev⟩
  have := Nat.mul_le_mul_right (tryTime M) h.height_le
  have := h.height_le
  simp only [r,State.tick,State.putN,redirectTime] at tv ⊢
  omega

end Route

end OnlineMetricMatching.RunningTime.RAM
