module

public import OnlineMetricMatching.PathAllocation.Execution.Labels.ArrayFinalLabels
public import OnlineMetricMatching.PathAllocation.Execution.Memory.ArrayFill
public import OnlineMetricMatching.PathAllocation.Hierarchy.SampleParameters

/-!
# A fixed component command with a literal cutoff

The small branch writes chronological copy numbers. Either branch can start
on arbitrary scratch, so the test may use the first two natural cells.
Both branches feed the same physical repair and contiguous output routine.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayPolicy

open LocalArrays TapePolicy
open scoped Classical

open RunningTime.RAM

/-- A single fixed natural, independent of the component and of the tape. -/
def cutoff : ℕ := SampleParameters.eventually_bounds.choose

theorem cutoff_spec {k : ℕ} (h : cutoff ≤ k) : SampleParameters.Bounds k :=
  SampleParameters.eventually_bounds.choose_spec k h

/-- The pre-repair slice is in odd cells, oldest first. -/
def Transcript {X S : Type} [Fintype S] {n : ℕ} (c : Stmt) (u : Input) (b : ℕ)
    (f : S ≃ Fin (Fintype.card S)) (p : Rule X S) (x : Fin n → X)
    (hn : n ≤ Fintype.card S) : Prop :=
  ∀ a : Mem, c.Safe u b a ∧ ∀ i : Fin n, (c.run u a).nat (2*(8+i.rev.val)+1) =
    (f (p.run x hn i)).val

def ordered : Stmt := Expr.fill (Expr.lit 8) Expr.n (Expr.scalar ℕ 0) 1 0

def switch (c : Stmt) : Stmt :=
  .seq (.setN (.direct 0) (.lit cutoff))
    (.seq (.setN (.direct 1) .size) (.branch (.natLE 0 1) c ordered))

def command (c : Stmt) : Stmt := .seq (switch c) ArrayFinalLabels.cmd

def budget (B : ℕ → ℕ) (k : ℕ) := B k + cutoff + ArrayFinalLabels.budget k

def policy (c : Stmt) : RunningTime.Cmd := (command c).policy 8

def clock (c : Stmt) (B : ℕ → ℕ) := (command c).policyClock 8 (budget B)

theorem budget_poly {B : ℕ → ℕ} (h : Poly B) : Poly (budget B) :=
  (h.add (.const cutoff)).add ArrayFinalLabels.budget_poly

theorem clock_poly (c : Stmt) {B : ℕ → ℕ} (h : Poly B) : Poly (clock c B) :=
  (command c).policyClock_poly 8 (budget_poly h)

variable {X S : Type} [Fintype S] {n k T b : ℕ} {u : Input} {v : S → X}
  {f : S ≃ Fin (Fintype.card S)} {c : Stmt} {B : ℕ → ℕ}

theorem ordered_spec (f : S ≃ Fin (Fintype.card S)) (x : Fin n → X)
    (hn : n ≤ Fintype.card S) (hs : Fintype.card S ≤ k) (rows : u.n = n)
    (hb : ArrayFinalLabels.budget k ≤ b) :
    Transcript ordered u b f (chronological X f) x hn := by
  intro a
  unfold ArrayFinalLabels.budget at hb
  have room : 128 ≤ b := by omega
  obtain ⟨safe, post⟩ := Expr.fill_spec (u := u) (a := a) (b := b) (lo := 8) (F := id)
    (Expr.lit 8) Expr.n (Expr.scalar ℕ 0) (show 0 < 1 by decide) ⟨rows, trivial⟩
    (by omega) (le_trans (by decide) room) (by intros; omega)
    (fun _ _ _ p ↦ ⟨⟨rfl, show 8 ≤ b by omega⟩, p.index, show 0 < 1 by decide⟩)
  refine ⟨safe, fun i ↦ ?_⟩
  simp only [chronological, Equiv.apply_symm_apply]
  exact post.written _ i.rev.isLt

/-- The tested branch receives no initial-memory assumptions. -/
theorem switch_spec {p : Rule X S} {x : Fin n → X} {hn : n ≤ Fintype.card S}
    (size : u.k = k) (hc : cutoff ≤ b) (one : 1 ≤ b)
    (h : Transcript (if cutoff ≤ k then c else ordered) u b f p x hn) :
    Transcript (switch c) u b f p x hn := by
  intro a
  let w := (a.putN 0 cutoff).putN 1 u.k
  have test : (Guard.natLE 0 1).holds w ↔ cutoff ≤ k := by
    simp [Guard.holds, w, Mem.putN, size]
  have steps := h w
  simp only [switch, Stmt.Safe, Stmt.run, Addr.get, N.eval]
  refine ⟨⟨⟨Nat.zero_le _, hc⟩, ⟨one, trivial⟩, ⟨Nat.zero_le _, one⟩, ?_, ?_⟩, ?_⟩
  · intro yes
    rw [ite_eq_left (test.mp yes)] at steps
    exact steps.1
  · intro no
    rw [ite_eq_right (mt test.mpr no)] at steps
    exact steps.1
  intro i
  change (if (Guard.natLE 0 1).holds w then c.run u w else ordered.run u w).nat _ = _
  simp only [test]
  split <;> rename_i hc' <;> simp only [hc', ↓reduceIte] at steps <;> exact steps.2 i

/-- Compiled service on all tapes, given the selected branch's virtual transcript. -/
theorem plays [MetricSpace X] {G : RunningTime.Tape T → Rule X S}
    (hs : Fintype.card S ≤ k)
    (h : ∀ (ω : RunningTime.Tape T) {n : ℕ} (x : Fin n → X) (hn : n ≤ Fintype.card S)
      (u : Input), u.Describes v f k ω x →
        Transcript (if cutoff ≤ k then c else ordered) u (budget B k) f (G ω) x hn) :
    RunningTime.Doubling.Plays v f k (policy c) (clock c B k) (fun ω ↦ repair v f (G ω)) := by
  have room : ArrayFinalLabels.budget k ≤ budget B k := Nat.le_add_left _ _
  have hc : cutoff ≤ budget B k := (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have one : 1 ≤ budget B k := by unfold ArrayFinalLabels.budget at room; omega
  apply Stmt.plays (command c) 8 (budget B) hs
  intro ω n x hn u d a
  obtain ⟨safe, answer⟩ := switch_spec d.size hc one (h ω x hn u d) a
  obtain ⟨ok, packed⟩ := ArrayFinalLabels.spec (G ω) d hn hs room answer
  rw [command, Stmt.Safe, Stmt.run]
  exact ⟨⟨safe, ok⟩, packed⟩

end OnlineMetricMatching.PathAllocation.ArrayPolicy
