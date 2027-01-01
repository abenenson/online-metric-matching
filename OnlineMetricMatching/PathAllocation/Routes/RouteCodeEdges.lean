module

public import OnlineMetricMatching.PathAllocation.Routes.RouteCodeWeights

/-!
# Paid indices and their reference mass

Base edges share an index precisely when the paths share a vertex.
Extensions use a separate index per leaf. The unpadded distribution
needs no estimate of the multiplier on indices outside these levels.
-/

@[expose] public section
noncomputable section
open Finset Real
open scoped Classical

namespace OnlineMetricMatching.PathAllocation

namespace LiftRoutes

variable {V O I : Type*} (R : LiftRoutes V O I)

/-- The edge data of a single offer in the lift objective. -/
def paid (δ : ℝ) (f : V → ℝ) : RowCharge.Edges V V I :=
  ⟨R.path, fun i ↦ liftCoeff δ (R.level i) * R.len i, R.quote f⟩

theorem sum_pay [Fintype O] [Fintype I] (δ : ℝ) (f : V → ℝ) (z : O → V → V → ℝ) :
    ∑ o, RowCharge.pay (R.paid δ f) δ (R.weight o) (z o) = R.reward δ f z :=
  RowCharge.sum_pay δ R.weight (fun _ ↦ R.paid δ f) z

end LiftRoutes

namespace RouteTree

variable {X C O : Type} {N : ℕ} {H : RouteTree X C N} {J : ℕ} {v : H.Vertex}
  [Fintype X] {P : H.Offers O} {S : Finset X} {δ M : ℝ} {f : H.Vertex → ℝ}

local notation "R" => H.routes J P S v
local notation "E" => LiftRoutes.paid (H.routes J P S v) δ f
local notation "m" => min J (H.ht v)

/-- Exact reindexing by depth. Every endpoint of the terminal pays
the same base edges, including the incoming edge at depth zero. -/
theorem sum_base {t : H.Vertex} {z : X} (ht : t ∈ H.terminals J v)
    (hz : H.Above t (H.leaf z)) (d : H.Vertex) (g : H.Vertex → ℝ) :
    ∑ w, (if (t,d) ∈ (R).path (.inl w) then g w else 0) =
      ∑ j ∈ range (m + 1), g (H.node (H.ht v - j) z) := by
  have tags := H.level_tag J P S ht hz d
  rw [← sum_filter]
  refine sum_nbij' (fun w ↦ (R).level (.inl w)) (fun j ↦ H.node (H.ht v - j) z)
    (fun w hw ↦ mem_range.mpr (Nat.lt_succ_of_le
      ((tags w _).mp ⟨(mem_filter.mp hw).2, rfl⟩).1))
    (fun j hj ↦ mem_filter.mpr ⟨mem_univ _, ((tags _ j).mpr
      ⟨Nat.le_of_lt_succ (mem_range.mp hj), rfl⟩).1⟩)
    (fun w hw ↦ ((tags w _).mp ⟨(mem_filter.mp hw).2, rfl⟩).2.symm)
    (fun j hj ↦ ((tags _ j).mpr ⟨Nat.le_of_lt_succ (mem_range.mp hj), rfl⟩).2)
    (fun w hw ↦ congrArg g ((tags w _).mp ⟨(mem_filter.mp hw).2, rfl⟩).2)

/-- At most one direct extension, and none after reaching height zero. -/
theorem sum_jump_le {t d : H.Vertex} (ht : t ∈ H.terminals J v)
    (g : X → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (bound : ∀ x, J < H.ht v → (R).level (.inr x) = J + 1 →
      (R).len (.inr x) = H.scale v J → g x ≤ a) :
    ∑ x, (if (t,d) ∈ (R).path (.inr x) then g x else 0) ≤ a := by
  by_cases hj : ∃ x, (t,d) ∈ (R).path (.inr x)
  · obtain ⟨x, hx⟩ := hj
    obtain ⟨he, rfl, hne⟩ := (H.path_jump _ _ _ _ _ _ _).mp hx
    have hxt : H.Above t (H.leaf x) := by
      rw [he, H.above_leaf]
      unfold terminal
      rw [H.ht_node _ _ ((Nat.sub_le _ _).trans (H.present v).1)]
    obtain ⟨lt, tag, lev, len⟩ := H.extension_tag J P S ht hxt hne
    rw [sum_eq_single_of_mem x (mem_univ _), ite_eq_left hx]
    · exact bound x lt lev len
    · exact fun y _ ne ↦ ite_eq_right fun h ↦ ne ((tag y).mp h)
  · simpa [not_exists.mp hj] using ha

theorem base_coeff (w : H.Vertex) (j : ℕ) (hj : j ≤ m)
    (hw : H.ht w = H.ht v - j) :
    (E).coeff (.inl w) = liftCoeff δ j * H.scale v j := by
  have le := hj.trans (min_le_right _ _)
  change liftCoeff δ (H.ht v - H.ht w) * (4 : ℝ) ^ H.ht w = _
  rw [hw, Nat.sub_sub_self le, pow_sub₀ _ (by norm_num) le]
  simp only [scale, len, div_eq_mul_inv]

namespace PrefixWeights

variable {eligible : H.Vertex → Prop} {B A : ℝ} (a : H.PrefixWeights J v eligible B A)

/-- Only a single summand can be nonzero for any given vertex. -/
def base (w : H.Vertex) := ∑ j ∈ range (m+1), a.p j w

theorem base_eq (j : ℕ) (hj : j ≤ m) (w : H.Vertex) (hw : H.ht w = H.ht v - j) :
    a.base w = a.p j w := by
  refine sum_eq_single_of_mem j (mem_range.mpr (Nat.lt_succ_of_le hj)) ?_
  intro k hk ne
  have hk' := Nat.le_of_lt_succ (mem_range.mp hk)
  exact (a.nn k hk' w).eq_or_lt.elim Eq.symm fun hp ↦ by
    have e := a.support k hk' w hp
    omega

/-- The uniform jump code is present only if the truncation precedes the leaves. -/
def raw : H.Vertex ⊕ X → ℝ := Sum.elim a.base
  (fun _ ↦ if J < H.ht v then (Fintype.card X : ℝ)⁻¹ else 0)

theorem raw_nn (i) : 0 ≤ a.raw i := by
  cases i with
  | inl w => exact sum_nonneg fun j hj ↦ a.nn j (Nat.le_of_lt_succ (mem_range.mp hj)) w
  | inr x => simp only [raw, Sum.elim_inr]; split <;> positivity

theorem kraft (hm : 0 ≤ M) (cap : ∀ j ≤ J+1, liftCoeff δ j ≤ M) :
    ∑ i, (E).coeff i * a.raw i ≤ ((J : ℝ) + 2) * (M * H.len v) := by
  have hr := H.len_pos v
  have layer (j) (hj : j ≤ m) :
      ∑ w, (E).coeff (.inl w) * a.p j w ≤ M * H.len v := by
    refine le_trans (sum_le_sum (g := fun w ↦ M * H.len v * a.p j w) fun w _ ↦ ?_) ?_
    · rcases (a.nn j hj w).eq_or_lt with h|h
      · simp [← h]
      rw [base_coeff w j hj (a.support j hj w h)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (cap j (by omega)) (H.scale_le v j) (H.scale_pos v j).le hm) h.le
    · rw [← mul_sum]
      exact mul_le_of_le_one_right (by positivity) (a.mass j hj)
  rw [Fintype.sum_sum_type]
  have he : ((J : ℝ) + 2) * (M * H.len v) =
      ((J : ℝ) + 1) * (M * H.len v) + M * H.len v := by ring
  rw [he]
  refine add_le_add ?_ ?_
  · simp only [raw, Sum.elim_inl, base, mul_sum]
    rw [sum_comm]
    refine le_trans (sum_le_card_nsmul _ _ _ fun j hj ↦
      layer j (Nat.le_of_lt_succ (mem_range.mp hj))) ?_
    rw [nsmul_eq_mul, card_range, Nat.cast_add, Nat.cast_one]
    exact mul_le_mul_of_nonneg_right (by gcongr; exact min_le_left _ _) (by positivity)
  · by_cases lt : J < H.ht v
    · have hc (x : X) : (E).coeff (.inr x) ≤ M * H.len v := by
        change liftCoeff δ ((R).level (.inr x)) * (R).len (.inr x) ≤ _
        rw [H.jump_level, min_eq_left lt.le, H.jump_len,
          pow_sub₀ _ (by norm_num) lt.le]
        apply mul_le_mul (cap _ le_rfl) _ (by positivity) hm
        simpa only [scale, len, div_eq_mul_inv] using H.scale_le v J
      simp only [raw, Sum.elim_inr, ite_eq_left lt]
      refine le_trans (sum_le_card_nsmul _ _ _ fun x _ ↦
        mul_le_mul_of_nonneg_right (hc x) (by positivity : 0 ≤ (Fintype.card X : ℝ)⁻¹)) ?_
      have : Nonempty X := ⟨H.site v⟩
      rw [nsmul_eq_mul, card_univ, mul_left_comm, mul_inv_cancel₀ (by positivity), mul_one]
    · simp [raw, lt, mul_nonneg hm hr.le]

end PrefixWeights

/-- Assign the zero slots a positive mass costing at most one incoming
length in total, leaving every positive weight untouched. -/
theorem pad {I : Type*} [Fintype I] [Nonempty I] {c p : I → ℝ} {r : ℝ}
    (hc : ∀ i, 0 < c i) (hp : ∀ i, 0 ≤ p i) (hr : 0 < r) :
    ∃ b : I → ℝ, (∀ i, 0 < b i) ∧ (∀ i, 0 < p i → b i = p i) ∧
      ∑ i, c i * b i ≤ (∑ i, c i * p i) + r := by
  let u := r / Fintype.card I
  have hu : 0 < u := by unfold u; positivity
  refine ⟨fun i ↦ if 0 < p i then p i else u / c i, ?_,
    fun i h ↦ ite_eq_left h, ?_⟩
  · intro i
    dsimp only
    split
    · assumption
    · exact div_pos hu (hc i)
  have eq : ∑ _ : I, u = r := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    exact mul_div_cancel₀ _ (by positivity)
  refine le_trans (sum_le_sum (g := fun i ↦ c i * p i + u) fun i _ ↦ ?_) ?_
  · dsimp only
    split
    · exact le_add_of_nonneg_right hu.le
    · rw [mul_div_cancel₀ _ (hc i).ne']
      exact le_add_of_nonneg_left (mul_nonneg (hc i).le (hp i))
  · rw [sum_add_distrib, eq]

end RouteTree
end OnlineMetricMatching.PathAllocation
