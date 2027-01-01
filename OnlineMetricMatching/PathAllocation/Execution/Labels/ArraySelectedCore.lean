module

public import OnlineMetricMatching.PathAllocation.Execution.Ensemble.ArrayEnsembleFrame
public import OnlineMetricMatching.PathAllocation.Execution.Ensemble.ArrayEnsembleTicks
public import OnlineMetricMatching.PathAllocation.Execution.Labels.ArrayLabelProgram
public import OnlineMetricMatching.PathAllocation.Execution.Ensemble.EnsembleAction

/-!
# Tables retained for a selected row

`Holds` records the entire count matrix, the selected tokens, their virtual
labels and the permutation of copies after a chronological prefix. Initialization
clears the counts and installs the identity permutation. Both vectors start
empty, so neither needs an initial fill.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArraySelected

open LocalArrays ArrayLayout ArrayEnsembleFrame ScanOrder
open Transport (newest)

/-- Initialize the two nonempty tables for a fresh run. -/
def init : Stmt := .seq ArrayEnsembleInsert.zero ArrayLabelProgram.init

/-- Consume one physical batch, leaving the selected copy in natural slot 2. -/
def command : Stmt :=
  .seq setup (.seq ArrayEnsembleTicks.command ArrayLabelProgram.command)

/-- The same budget covers initialization and any single arrival. -/
def budget (k : ℕ) := ArrayEnsembleTicks.budget k + ArrayLabelProgram.budget k

/-- The bounds for routing and reconciliation are polynomial in the input size. -/
theorem budget_poly : RunningTime.RAM.Poly budget :=
  .add ArrayEnsembleTicks.budget_poly ArrayLabelProgram.budget_poly

theorem bounds {b k : ℕ} (hb : budget k ≤ b) :
    ArrayEnsembleTicks.budget k ≤ b ∧ ArrayLabelProgram.budget k ≤ b ∧
    ArrayEnsembleInsert.budget k ≤ b ∧ ArrayLayout.budget k ≤ b := by
  have ticks := (Nat.le_add_right _ _).trans hb
  have insert : ArrayEnsembleInsert.budget k ≤ b :=
    (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans ticks)
  exact ⟨ticks, (Nat.le_add_left _ _).trans hb, insert, ArrayEnsembleInsert.layout_le insert⟩

variable {X Y L : Type} [Fintype X] [Fintype L] [MetricSpace X] [DecidableEq L]
  [ScanOrder X] [ScanOrder L] {v : L → X} {loc : Y → X} {n b : ℕ}

/-- Data at a prefix boundary, independent of all scratch and pass registers. -/
def Holds (u : Input) (a : Mem) (P : MarkedPolicy v (D u.k) loc) (H : Levels X)
    (r : Fin (D u.k)) (y : ℕ → Y) (hn : n ≤ Fintype.card L) : Prop :=
  let q := EnsembleAction.pair P H r (newest n y) hn
  Rep u a (EnsembleAction.state P H r (newest n y) hn) ∧
    ArrayLabelProgram.Pair u a q.virtual q.perm

variable {u : Input} {a z : Mem} {P : MarkedPolicy v (D u.k) loc} {H : Levels X}
  {r : Fin (D u.k)} {y : ℕ → Y} {hn : n ≤ Fintype.card L}

/-- The controller can change registers and every table outside slices 7 through 10. -/
theorem Holds.through {c : ℕ} {N R : Finset ℕ} (h : Holds u a P H r y hn)
    (hs : size (α := X) ≤ u.k) (hl : size (α := L) ≤ u.k) (e : Effect u.k c N R a z)
    (h7 : 7 ∉ N) (h8 : 8 ∉ N) (h9 : 9 ∉ N) (h10 : 10 ∉ N) :
    Holds u z P H r y hn := by
  have nk := hn.trans ((size_eq_card L).symm.trans_le hl)
  exact ⟨Rep.through h.1 e h7 h8 nk hs, h.2.through nk hl e h9 h10⟩

/-- Establish the empty prefix from arbitrary memory, keeping slot zero and both passes. -/
theorem init_spec (P : MarkedPolicy v (D u.k) loc) (H : Levels X) (r : Fin (D u.k))
    (y : ℕ → Y) (hb : budget u.k ≤ b) (hk : 1 ≤ u.k) (hs : size (α := X) ≤ u.k)
    (hm : u.m = size (α := L)) (hl : size (α := L) ≤ u.k) :
    Runs u b 1 {7,10} ∅ a init ∧ Holds u (init.run u a) P H r y (Nat.zero_le _) := by
  obtain ⟨_, label, insert, _⟩ := bounds hb
  obtain ⟨w, rep⟩ := ArrayEnsembleInsert.zero_spec (m := a) (X := X) Fin.elim0 hk hs insert
  obtain ⟨t, pair⟩ := ArrayLabelProgram.init_spec (a := ArrayEnsembleInsert.zero.run u a)
    label hm hl hk
  refine ⟨(w.seq t).weaken le_rfl (by decide) (by decide), ?_⟩
  obtain ⟨state, virtual, perm⟩ := EnsembleAction.initial P H r (newest 0 y) (Nat.zero_le _)
  dsimp only [Holds]
  rw [state, virtual, perm]
  exact ⟨Rep.through rep t.effect (by decide) (by decide) (Nat.zero_le _) hs, pair⟩

end OnlineMetricMatching.PathAllocation.ArraySelected
