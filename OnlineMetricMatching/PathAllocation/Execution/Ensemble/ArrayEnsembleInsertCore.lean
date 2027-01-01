module

public import OnlineMetricMatching.PathAllocation.Execution.Memory.ArrayRows
public import OnlineMetricMatching.PathAllocation.Execution.Memory.ArrayEffects
public import OnlineMetricMatching.PathAllocation.Execution.Ensemble.EnsembleScript

/-!
# Space for ensemble insertion and initialization

Two natural counters encode each signed count. Clearing the entire count
slice initializes both counters without inspecting the sites or tokens.
`zero_spec` proves this for arbitrary memory. The same `fill_spec` rule
will stage tokens without disturbing the request slots.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayEnsembleInsert

open LocalArrays ArrayLayout RunningTime.RAM
open ArraySites (Reads)
open ScanOrder (size)
open EnsembleScript (State)
open ArrayRows (Rep NatExpr)

/-- Number of ensemble rows, as the product of the grid and batch sizes. -/
abbrev height (k : ℕ) := k ^ 24 * k ^ 8

/-- Include a fixed allowance for the scratch and literal bounds. -/
def budget (k : ℕ) := ArrayLayout.budget k + 200

/-- One polynomial covers both initialization and insertion. -/
theorem budget_poly : Poly budget := ArrayLayout.budget_poly.add (.const 200)

variable {X : Type} [ScanOrder X] {k b n i : ℕ} {u : Input} {m z : Mem}

/-- The common budget includes every service table address. -/
theorem layout_le (hb : budget k ≤ b) : ArrayLayout.budget k ≤ b :=
  (Nat.le_add_right _ _).trans hb

/-- The fixed part covers all literals and scratch slots used below. -/
theorem scratch_le (hb : budget k ≤ b) : 200 ≤ b := (Nat.le_add_left _ _).trans hb

/-- The row traversal is bounded by a single slice width. -/
theorem height_le (k : ℕ) : height k ≤ W k := by
  unfold height
  rw [← pow_add]
  exact pow_le_W (by decide)

/-- One additional power absorbs the factor two for the two counters. -/
theorem counters_le (hk : 1 ≤ k) (hs : n ≤ k) : 2 * (height k * n) ≤ W k := by
  have h : height k * n ≤ k ^ 33 := by
    unfold height
    rw [← pow_add]
    exact (Nat.mul_le_mul_left _ hs).trans (pow_succ k 32).symm.le
  calc
    _ ≤ (k+1) * (k+1)^33 :=
      Nat.mul_le_mul (by omega) (h.trans (Nat.pow_le_pow_left (Nat.le_succ k) _))
    _ = (k+1)^34 := (pow_succ' _ 33).symm
    _ ≤ W k := Nat.pow_le_pow_right (Nat.succ_pos k) (by decide)

/-- The signed counts end before the token slice and both arrays fit. -/
theorem fits (hk : 1 ≤ k) (hs : size (α := X) ≤ k) (hn : n ≤ k) (hb : budget k ≤ b) :
    ArrayRows.Fits X (height k) n (base k 7) (base k 8) b := by
  have hl := layout_le hb
  have sep := (Nat.add_le_add_left (counters_le hk hs) (base k 7)).trans
    (before (show 7 < 8 by decide))
  have last := (Nat.add_le_add_left (vector_le hn) (base k 8)).trans
    (before (show 8 < 16 by decide))
  have hw := W_le hl
  unfold ArrayLayout.budget at hl
  exact ⟨.inl sep, by omega, by omega, (height_le k).trans hw,
    (vector_le hs).trans hw, by omega⟩

/-- Fill with the loop counter in slot eight. The prefix written so far
gives a frame for reading the other tables and the first eight slots. -/
def fill (i : ℕ) (count val : NatExpr) : Stmt :=
  Expr.fill (baseE i) count val 24 8

private theorem fill_effect {F : ℕ → ℕ} (p : FillPost 24 8 (base k i) n F m z)
    (hn : n ≤ W k) : Effect k 8 {i} ∅ m z := by
  refine ⟨fun j hj ↦ p.namedN j (by omega) hj.ne, fun _ hj ↦ p.namedR _ (by omega),
    p.disjoint ℕ (.inl (pass_before i le_rfl)), fun _ _ ↦ p.other ℝ _,
    ?_, fun _ _ _ _ _ ↦ p.other ℝ _⟩
  intro l _ e
  exact p.disjoint ℕ (ArrayLayout.disjoint (fun eq ↦ e (Finset.mem_singleton.mpr eq)) le_rfl hn)

/-- Read the index and the protected regions after each prefix of a fill. -/
theorem fill_spec {F : ℕ → ℕ} {count val : NatExpr}
    (hk : 1 ≤ u.k) (hb : budget u.k ≤ b) (hi : i < 16)
    (hc : Reads u m () 24 b count n) (hn : n ≤ W u.k)
    (room : 2*(24 + Expr.fillExtra (baseE i) count val 8) ≤ 200)
    (step : ∀ j < n, ∀ z, z.nat (2*8) = j → Effect u.k 8 {i} ∅ m z →
      Reads u z () 24 b val (F j)) :
    Runs u b 8 {i} ∅ m (fill i count val) ∧
      Slice ((fill i count val).run u m) (base u.k i) n F := by
  have hl := layout_le hb
  obtain ⟨safe, post⟩ := Expr.fill_spec (F := F) (i := 8) (baseE i) count val
    (show 8 < 24 by decide) (computes hc) (hn.trans (W_le hl)) (room.trans (scratch_le hb))
    (fun _ hj ↦ address_le hl hi (hj.trans_le hn))
    (fun j hj z p ↦ ⟨computes (baseE_spec hk hl hi),
      computes (step j hj z p.index (fill_effect p (hj.le.trans hn)))⟩)
  exact ⟨⟨safe, fill_effect post hn⟩, post.written⟩

/-- At the beginning of a pass, even the unused portion of slice seven is cleared. -/
def zero : Stmt := fill 7 ArrayControls.P (Expr.lit 0)

/-- Any empty token vector represents the initial state once the counts vanish. -/
theorem zero_spec (y : Fin 0 → X) (hk : 1 ≤ u.k) (hs : size (α := X) ≤ u.k)
    (hb : budget u.k ≤ b) :
    Runs u b 1 {7} ∅ m zero ∧
      Rep (base u.k 7) (base u.k 8) (zero.run u m)
        (⟨fun _ _ ↦ 0, y⟩ : State (height u.k) X 0) := by
  have lit := scratch_le hb
  have input : ArrayControls.Fits Expr.k u m (Γ := Scope.empty) () 24 b :=
    ⟨hk, fun _ ↦ trivial⟩
  have width : ArrayControls.Fits ArrayControls.P u m (Γ := Scope.empty) () 24 b :=
    (input.add (ArrayControls.Fits.lit (by decide))).pow (by decide) (by omega)
  have read : Reads u m (Γ := Scope.empty) () 24 b ArrayControls.P (W u.k) :=
    ⟨width.safe (W_le (layout_le hb)), rfl⟩
  obtain ⟨run, allZero⟩ := fill_spec (F := fun _ ↦ 0) (val := Expr.lit 0) hk hb
    (show 7 < 16 by decide) read le_rfl (by decide) (fun _ _ _ _ _ ↦ ⟨Nat.zero_le _, rfl⟩)
  exact ⟨run.weaken (by decide) le_rfl le_rfl,
    ArrayRows.Rep.empty y (fun j hj ↦ allZero j (hj.trans_le (counters_le hk hs)))⟩

end OnlineMetricMatching.PathAllocation.ArrayEnsembleInsert
