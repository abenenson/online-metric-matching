module

public import OnlineMetricMatching.PathAllocation.Execution.Solver.ArrayControls
public import OnlineMetricMatching.PathAllocation.Execution.Hierarchy.ArraySites
public import OnlineMetricMatching.PathAllocation.Execution.Memory.ArrayFill

/-!
# Logical table intervals for one pass

The first eight indices precede the chronological records. Sixteen slices
follow those records. Both banks use the same logical coordinates. Only
`address_le` and `pass_address_le` convert them to odd physical addresses.
The exclusive endpoint `base k 16` controls every prefix, including the
empty prefix and the last full slice.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayLayout

open LocalArrays RunningTime.RAM

/-- Distance between starts of successive tables, (k + 1)^100. -/
def W (k : ℕ) : ℕ := ArrayControls.base k

/-- First logical entry of slice i. -/
def base (k i : ℕ) : ℕ := 8 + k + i * W k

/-- Mark in the real bank and answer in the natural bank. -/
def passIndex (j : ℕ) : ℕ := 8 + j

/-- Physical address of either pass record before final output packing. -/
def passAddress (j : ℕ) : ℕ := 2 * passIndex j + 1

/-- Natural table numbers. Slice zero also holds the current real weights. -/
abbrev plan : ℕ := 0
/-- Replacement plan, also the next real weights. -/
abbrev replacement : ℕ := 1
/-- Pooled row totals. -/
abbrev pooled : ℕ := 2
/-- Service vector. -/
abbrev service : ℕ := 3
/-- Physical batch accumulator. -/
abbrev batch : ℕ := 4
/-- Counts of actions. -/
abbrev counts : ℕ := 5
/-- First and latest actions at offsets zero and one. -/
abbrev actions : ℕ := 6
/-- Ensemble counts by row and site. -/
abbrev ensemble : ℕ := 7
/-- First of eight slices for tokens, permutations and local work. -/
abbrev tokenStart : ℕ := 8
/-- Current raw weights in the real bank. -/
abbrev weights : ℕ := 0
/-- Updated raw weights in the real bank. -/
abbrev nextWeights : ℕ := 1

/-- The enclosing chronological loop uses natural scalar zero. -/
abbrev rowSlot : ℕ := 0
/-- Substep of the chronological row. -/
abbrev substepSlot : ℕ := 1
/-- Iteration of the solver. -/
abbrev roundSlot : ℕ := 2
/-- A fill can run under all three enclosing loops. -/
abbrev fillSlot : ℕ := 3

/-- The additive overhead covers all literals used to compute a base. -/
def budget (k : ℕ) : ℕ := 2 * base k 16 + 100

theorem W_poly : Poly W := ArrayControls.base_poly

theorem base_poly (i : ℕ) : Poly (fun k ↦ base k i) :=
  .add (.add (.const 8) .input) (.mul (.const i) W_poly)

theorem budget_poly : Poly budget :=
  .add (.mul (.const 2) (base_poly 16)) (.const 100)

/-- A client can include control and site costs and a fixed scratch extent. -/
theorem common_poly (s extra : ℕ) :
    Poly (fun k ↦ budget k + ArraySites.budget k + ArrayControls.budget k + 2 * (s + extra)) :=
  .add (.add (.add budget_poly ArraySites.budget_poly) ArrayControls.budget_poly) (.const _)

/-- Choose a single monomial bound before seeing the size or the memory. -/
theorem command_budget (s extra : ℕ) :
    ∃ A d : ℕ, ∀ k b, A * (k + 1) ^ d ≤ b →
      budget k ≤ b ∧ ArraySites.budget k ≤ b ∧ ArrayControls.budget k ≤ b ∧
        2 * (s + extra) ≤ b := by
  obtain ⟨A, d, h⟩ := common_poly s extra
  refine ⟨A, d, fun k b hb ↦ ?_⟩
  have : budget k + ArraySites.budget k + ArrayControls.budget k + 2 * (s + extra) ≤ b :=
    (h k).trans hb
  omega

variable {k i j l n m b : ℕ}

/-- A whole slice fits before every later slice. -/
theorem before (h : i < l) : base k i + W k ≤ base k l := by
  unfold base
  rw [Nat.add_assoc, ← Nat.succ_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

/-- Separation of prefixes does not require matching lengths. -/
theorem disjoint (ne : i ≠ l) (hn : n ≤ W k) (hm : m ≤ W k) :
    base k i + n ≤ base k l ∨ base k l + m ≤ base k i := by
  rcases lt_or_gt_of_ne ne with h | h
  · exact .inl ((Nat.add_le_add_left hn _).trans (before h))
  exact .inr ((Nat.add_le_add_left hm _).trans (before h))

/-- Chronological records never overlap the local tables. -/
theorem pass_before (i : ℕ) (hn : n ≤ k) : 8 + n ≤ base k i :=
  (Nat.add_le_add_left hn 8).trans (Nat.le_add_right _ _)

/-- Every occupied logical coordinate is below the exclusive endpoint. -/
theorem in_range (hi : i < 16) (hj : j < W k) :
    base k i + j < base k 16 :=
  (Nat.add_lt_add_left hj _).trans_le (before hi)

theorem address_le (hb : budget k ≤ b) (hi : i < 16) (hj : j < W k) :
    2 * (base k i + j) + 1 ≤ b := by
  have := in_range hi hj
  unfold budget at hb
  omega

theorem pass_address_le (hb : budget k ≤ b) (hj : j < k) : passAddress j ≤ b := by
  have := pass_before 16 (le_refl k)
  unfold passAddress passIndex
  unfold budget at hb
  omega

theorem W_le (hb : budget k ≤ b) : W k ≤ b := by
  have := before (k := k) (show 0 < 16 by decide)
  unfold budget at hb
  omega

theorem pow_le_W {d : ℕ} (hd : d ≤ 100) : k ^ d ≤ W k :=
  (Nat.pow_le_pow_left (Nat.le_succ k) d).trans (Nat.pow_le_pow_right (by omega) hd)

theorem pow33_le_W (k : ℕ) : k ^ 33 ≤ W k := pow_le_W (by decide)

theorem ensemble_size_le (k : ℕ) : k ^ 32 * k ≤ W k := by
  rw [← pow_succ]
  exact pow33_le_W k

theorem vector_le (hn : n ≤ k) : n ≤ W k :=
  hn.trans (by simpa only [pow_one] using pow_le_W (k := k) (show 1 ≤ 100 by decide))

theorem plan_le (hn : n ≤ k) (hm : m ≤ k) : n * m ≤ W k :=
  (Nat.mul_le_mul hn hm).trans (by rw [← sq]; exact pow_le_W (by decide))

theorem ensemble_le (hn : n ≤ k ^ 32) (hm : m ≤ k) : n * m ≤ W k :=
  (Nat.mul_le_mul hn hm).trans (ensemble_size_le k)

/-- Directly accept the grid times the batch size. -/
theorem grid_ensemble_le (hm : m ≤ k) : k ^ 24 * k ^ 8 * m ≤ W k := by
  rw [← pow_add]
  exact ensemble_le le_rfl hm

theorem actions_le (hk : 1 ≤ k) : 2 ≤ W k :=
  (show 2 ≤ k + 1 by omega).trans
    ((pow_one (k + 1)).symm.le.trans (Nat.pow_le_pow_right (Nat.succ_pos k) (by decide)))

/-- The row-major index stays in the specified prefix. -/
theorem row_lt (hi : i < n) (hj : j < m) : i * m + j < n * m := by
  refine (Nat.add_lt_add_left hj _).trans_le ?_
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ hi

variable {α β : Type} [Bank α] [Bank β] {a z : Mem} {s t : ℕ}
  {F : ℕ → α} {G : ℕ → β}

/-- Preserve an arbitrary shorter or longer prefix in either bank. -/
theorem through_fill (h : Slice a (base k i) n F) (p : FillPost s t (base k l) m G a z)
    (ne : i ≠ l) (hn : n ≤ W k) (hm : m ≤ W k) : Slice z (base k i) n F :=
  h.through_fill p (disjoint ne hn hm)

/-- A table fill leaves earlier answers and marks intact. -/
theorem pass_through_fill (h : Slice a 8 n F) (p : FillPost s t (base k l) m G a z)
    (hn : n ≤ k) : Slice z 8 n F :=
  h.through_fill p (.inl (pass_before l hn))

/-- The fill changes none of the three enclosing loop counters. -/
theorem keep_loop {lo : ℕ} (p : FillPost s fillSlot lo n F a z) (hs : fillSlot < s)
    (hi : i < fillSlot) : z.nat (2 * i) = a.nat (2 * i) :=
  p.namedN i (hi.trans hs) hi.ne

end OnlineMetricMatching.PathAllocation.ArrayLayout
