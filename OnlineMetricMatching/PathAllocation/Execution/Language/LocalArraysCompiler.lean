module

public import OnlineMetricMatching.PathAllocation.Execution.Language.LocalArraysScalars

/-!
# Compiler for bounded array programs

`Stmt.simulate` relates every safe execution to the fixed command, including
arbitrarily nested loops. `Stmt.clock_poly` supplies a polynomial bound from
a single polynomial envelope on the logical indices and iteration counts.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.LocalArrays

open RunningTime RunningTime.RAM RunningTime.Doubling

namespace Stmt

/-- Compilation depends only on the source text. Register 96 is reusable
inside a loop because the machine captures the count on entry. -/
def compile : Stmt → Cmd
  | .setN d e => .seq e.code (storeN d)
  | .setR d e => .seq e.code (storeR d)
  | .seq c d => .seq c.compile d.compile
  | .branch g c d => .seq g.code (.branch g.test c.compile d.compile)
  | .loop i c => .seq (fetchN 96 31 (.direct i)) (.loop 96 c.compile)

/-- Time at scratch base `L` and logical bound `b`, including dispatch. -/
def time (L b : ℕ) : Stmt → ℕ
  | .setN .. | .setR .. => 1 + scalarTime L b + access L b
  | .seq c d => 1 + c.time L b + d.time L b
  | .branch _ c d => 1 + pairTime L b + (1 + (c.time L b + d.time L b))
  | .loop _ c => 1 + access L b + (1 + b + b * c.time L b)

/-- One execution step preserves the input and the whole logical suffix.
In particular the invariant composes, with no reset of scratch or temporaries. -/
theorem simulate {k T b : ℕ} (p : Ports k T) {s t : State} {a : Mem} {c : Stmt}
    (h : Rep s a t) (hc : c.Safe (input s) b a) :
    Exec p c.compile t (c.time (s.nat 31) b) (Rep s (c.run (input s) a)) := by
  induction c generalizing t a with
  | setN d e =>
    rw [Safe] at hc
    rw [run, compile, time]
    refine Exec.seq (N.spec p h.tick hc.2) ?_
    rintro r ⟨hr, val⟩
    rw [← val]
    exact storeN_spec p hr hc.1
  | setR d e =>
    rw [Safe] at hc
    rw [run, compile, time]
    refine Exec.seq (R.spec p h.tick hc.2) ?_
    rintro r ⟨hr, val⟩
    rw [← val]
    exact storeR_spec p hr hc.1
  | seq c d ih jh =>
    rw [Safe] at hc
    rw [run, compile, time]
    exact Exec.seq (ih h.tick hc.1) fun _ hr ↦ jh hr hc.2
  | branch g c d ih jh =>
    rw [Safe] at hc
    rw [run, compile, time]
    refine Exec.seq (g.spec p h.tick hc.1) ?_
    rintro r ⟨hr, test⟩
    apply Exec.branch
    · intro yes
      rw [ite_eq_left (test.mp yes)]
      exact (ih hr.tick (hc.2.1 (test.mp yes))).weaken (Nat.le_add_right ..)
    intro no
    have hn := mt test.mpr no
    rw [ite_eq_right hn]
    exact (jh hr.tick (hc.2.2 hn)).weaken (Nat.le_add_left ..)
  | loop i c ih =>
    rw [Safe] at hc
    rw [run, compile, time]
    refine Exec.seq (fetchN_spec p h.tick (d := 96) (base := 31) (i := .direct i)
      (b := b) (by decide) (by decide) le_rfl hc.1 (fun _ f ↦ f.nat i)) ?_
    rintro r ⟨hr, val, _⟩
    refine Exec.weaken (Exec.loop_const
      (fun j ↦ Rep s ((c.run (input s))^[j] a)) (c.time (s.nat 31) b)
      val hr.tick ?_) (Nat.add_le_add (Nat.add_le_add_left hc.2.1 1)
        (Nat.mul_le_mul_right _ hc.2.1))
    intro j hj w hw
    rw [Function.iterate_succ_apply']
    exact ih hw.tick (hc.2.2 j hj)

/-- Structural time bound, polynomial even when the array base is variable. -/
theorem time_poly (c : Stmt) {L b : ℕ → ℕ} (hL : Poly L) (hb : Poly b) :
    Poly (fun k ↦ c.time (L k) (b k)) := by
  have ha : Poly (fun k ↦ access (L k) (b k)) := by
    unfold access span
    repeat' first | assumption | apply Poly.const | apply Poly.add | apply Poly.mul
  have hp : Poly (fun k ↦ pairTime (L k) (b k)) := ((Poly.const 1).add ha).add ha
  have hs : Poly (fun k ↦ scalarTime (L k) (b k)) := ((Poly.const 1).add hp).add (Poly.const 1)
  induction c with
  | setN _ _ | setR _ _ => exact ((Poly.const 1).add hs).add ha
  | seq _ _ ih jh => exact ((Poly.const 1).add ih).add jh
  | branch _ _ _ ih jh => exact ((Poly.const 1).add hp).add ((Poly.const 1).add (ih.add jh))
  | loop _ _ ih => exact ((Poly.const 1).add ha).add (((Poly.const 1).add hb).add (hb.mul ih))

def clock (c : Stmt) (b : ℕ → ℕ) (k : ℕ) := c.time (slot k 29 40 96) (b k)

theorem clock_poly (c : Stmt) {b : ℕ → ℕ} (hb : Poly b) : Poly (c.clock b) := by
  have h := Poly.input.add (Poly.const 1)
  exact c.time_poly (((Poly.const 256).add (h.pow 29)).add ((Poly.const 96).mul (h.pow 40))) hb

/-- Start from arbitrary scratch. The conclusion identifies all final logical
cells and gives the frame expected by the replay driver. -/
theorem exec {k T : ℕ} (p : Ports k T) {s : State} {b : ℕ → ℕ} {c : Stmt}
    (hl : Layout s) (hs : s.nat 31 = slot k 29 40 96)
    (hc : c.Safe (input s) (b k) (scratch s)) :
    Exec p c.compile s (c.clock b k)
      (fun t ↦ PolicyFrame s t ∧ Rep s (c.run (input s) (scratch s)) t) := by
  unfold clock
  rw [← hs]
  exact (simulate p (Rep.initial hl) hc).post fun _ r ↦ ⟨r.frame, r⟩

end Stmt

end OnlineMetricMatching.PathAllocation.LocalArrays
