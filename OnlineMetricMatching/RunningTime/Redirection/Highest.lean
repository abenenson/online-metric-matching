module

public import OnlineMetricMatching.RunningTime.Redirection.Read

/-!
# The last mismatch of two label columns

Scan upward in the winner table for the request and the guide's
destination. An unequal pair replaces the stored level. The proof
preserves the outer level, candidate destination and previous answer.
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

variable {D : Data b} {y : Fin b}

structure Compared (s : State) (t : State) : Prop extends Frame s t where
  value : t.nat 19 = if s.nat 17 = s.nat 18 then s.nat 19 else s.nat 16+1
  next : t.nat 16 = s.nat 16+1
  counter : t.nat 14 = s.nat 14
  dest : t.nat 15 = s.nat 15
  prev : t.nat 20 = s.nat 20

lemma compare_spec (p : Ports k T) (s : State) :
    Exec p (compareIDs ;; op (.succ 16 16)) s 5 (Compared s) := by
  by_cases e : s.nat 17 ≤ s.nat 18 <;> by_cases f : s.nat 18 ≤ s.nat 17 <;> try omega
  all_goals
    simp [e,f,Exec,compareIDs,Test.holds,skip,mark,Cmd.run,Op.apply,State.tick,State.putN]
    refine ⟨⟨?_,rfl,rfl,rfl⟩,?_,?_,?_,?_,?_⟩
    · intro l _ _ _ _
      simp (disch := omega) only [Function.update_of_ne]
    all_goals simp
    omega

structure Scan (D : Data b) (s : State) (y : Fin b) (i : ℕ) (t : State) : Prop extends Frame s t where
  value : t.nat 19 = D.last y i
  level : t.nat 16 = i
  counter : t.nat 14 = s.nat 14
  dest : t.nat 15 = y.val
  prev : t.nat 20 = s.nat 20

lemma inspect_spec (p : Ports k T) (h : Stored D M s) (hi : i < D.height)
    (u : Scan D s y i t) :
    Exec p inspect t.tick (inspectTime M) (Scan D s y (i+1)) := by
  have l := hi.le.trans h.height_le
  have z := h.keep u.toFrame
  obtain ⟨r,hr,tr,f⟩ := read p t 17 24 81 16 13 (D.id i D.request) (by decide)
    (by decide) (by decide) (by decide) (by decide) (z.bases _ (by decide))
    (z.width.le.trans z.width_le) (u.level.le.trans l)
    (z.request.le.trans (D.request.isLt.le.trans h.width_le))
    (by rw [u.level,z.request,z.width,z.ids i hi])
  have w := z.keep f.toFrame
  have e : r.nat 16 = i := (f.same 16 (by decide) (by decide)).trans u.level
  have ey : r.nat 15 = y.val := (f.same 15 (by decide) (by decide)).trans u.dest
  obtain ⟨v,hv,tv,g⟩ := read p r 18 24 81 16 15 (D.id i y) (by decide)
    (by decide) (by decide) (by decide) (by decide) (w.bases _ (by decide))
    (w.width.le.trans w.width_le) (e.le.trans l) (ey.le.trans (y.isLt.le.trans h.width_le))
    (by rw [e,ey,w.width,w.ids i hi])
  obtain ⟨a,ha,ta,c⟩ := compare_spec p v
  have hf := ((u.toFrame.trans f.toFrame).trans g.toFrame).trans c.toFrame
  refine ⟨a.tick.tick.tick,?_,?_,⟨⟨hf.nat,hf.real,hf.draws,hf.remaining⟩,?_,?_,?_,?_,?_⟩⟩
  · rw [inspect,Cmd.run,run_tick (run_tick hr),Option.bind_some,Cmd.run,
      run_tick (run_tick (run_tick hv)),Option.bind_some,run_tick (run_tick (run_tick ha))]
  · simp only [State.tick,inspectTime]
    omega
  all_goals
    simp (disch := decide) only [State.tick,c.value,c.next,c.counter,c.dest,c.prev,g.same,g.value,
      f.same,f.value,u.value,u.level,u.counter,u.dest,u.prev,Data.last]

lemma highest_spec (p : Ports k T) (h : Stored D M s) (hy : s.nat 15 = y.val) :
    Exec p highest s (highestTime M) (Scan D s y D.height) := by
  let r := ((s.tick.tick.putN 16 0).tick.tick.putN 19 0)
  have hu : Scan D s y 0 r.tick := by
    refine ⟨⟨?_,rfl,rfl,rfl⟩,?_,?_,?_,?_,?_⟩
    · intro l _ _ _ _
      simp (disch := omega) only [r,State.putN,State.tick,Function.update_of_ne]
    all_goals simp [r,State.putN,State.tick,Data.last,hy]
  obtain ⟨v,hv,tv,c⟩ := Exec.loop_const (s := r) (reg := 23) (p := p) (c := inspect)
    (Scan D s y) (inspectTime M) (n := D.height) ((h.keep hu.toFrame).height) hu
    (fun i hi _ h' ↦ inspect_spec p h hi h')
  refine ⟨v,by rw [highest,Cmd.run,Cmd.run,Op.apply,Option.bind_some,Cmd.run,Cmd.run,
    Op.apply,Option.bind_some,hv],?_,c⟩
  have := Nat.mul_le_mul_right (inspectTime M) h.height_le
  have := h.height_le
  simp only [r,State.tick,State.putN,highestTime] at tv ⊢
  omega

end Route

end OnlineMetricMatching.RunningTime.RAM
