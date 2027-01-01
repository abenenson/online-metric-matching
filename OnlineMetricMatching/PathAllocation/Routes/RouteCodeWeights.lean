module

public import OnlineMetricMatching.PathAllocation.Routes.RouteTreeRoutes
public import OnlineMetricMatching.PathAllocation.Routes.Code
public import OnlineMetricMatching.PathAllocation.Charge.RowChargeOffer

/-!
# From raw prefix words to occupied vertices

A word need only determine the vertex, not conversely. Pooling words
with the same destination preserves the mass bound and can only reduce
loss. The incoming edge is the sole name at depth zero.
-/

@[expose] public section
noncomputable section

open Finset Real
open scoped Classical

namespace OnlineMetricMatching.PathAllocation.RouteTree

variable {X C : Type} {N : ℕ} (H : RouteTree X C N) (J : ℕ) (v : H.Vertex)

def scale (j : ℕ) := H.len v / 4 ^ j

def finer := (range (min J (H.ht v))).image fun j ↦ H.scale v (j+1)

theorem scale_pos (j : ℕ) : 0 < H.scale v j :=
  div_pos (H.len_pos v) (by positivity)

theorem scale_le (j : ℕ) : H.scale v j ≤ H.len v :=
  div_le_self (H.len_pos v).le (one_le_pow₀ (by norm_num))

variable [Fintype X]

/-- A code for the base edges of one offer, independent of its allocation.
The support condition rules out unused levels and cells outside v. -/
structure PrefixWeights (eligible : H.Vertex → Prop) (B A : ℝ) where
  p : ℕ → H.Vertex → ℝ
  nn : ∀ j ≤ min J (H.ht v), ∀ w, 0 ≤ p j w
  mass : ∀ j ≤ min J (H.ht v), ∑ w, p j w ≤ 1
  support : ∀ j ≤ min J (H.ht v), ∀ w, 0 < p j w →
    H.ht w = H.ht v - j
  route : ∀ t, eligible t → t ∈ H.terminals J v ∧ H.len v ≤ B ∧
    ∃ z, H.Above t (H.leaf z) ∧
      (∀ j ≤ min J (H.ht v), 0 < p j (H.node (H.ht v - j) z)) ∧
      ∑ j ∈ range (min J (H.ht v) + 1),
        H.scale v j * RowCharge.loss (p j (H.node (H.ht v - j) z)) ≤ A * B

/-- The only naming requirement is local to the current cell. -/
def Determines {U : Type} (D : CellData X U) :=
  ∀ j < min J (H.ht v), ∀ z y, D.v z → D.v y →
    D.word z (H.scale v (j+1)) = D.word y (H.scale v (j+1)) →
    H.node (H.ht v - (j+1)) z = H.node (H.ht v - (j+1)) y

private theorem pool {W V : Type} [Fintype W] [Fintype V] (a : W → ℝ)
    (h : ∀ u, 0 ≤ a u) (ha : ∑ u, a u ≤ 1)
    (R : W → V → Prop) (hr : ∀ u w w', R u w → R u w' → w = w') :
    ∑ w, ∑ u, (if R u w then a u else 0) ≤ 1 := by
  rw [sum_comm]
  refine le_trans (sum_le_sum fun u _ ↦ ?_) ha
  by_cases hu : ∃ w, R u w
  · obtain ⟨w, hw⟩ := hu
    rw [sum_eq_single w, ite_eq_left hw]
    · intro w' _ hn
      exact ite_eq_right fun he ↦ hn (hr u w' w he hw)
    · simp
  · simpa [show ∀ w, ¬ R u w from not_exists.mp hu] using h u

variable {H J v} {U : Type} [Fintype U] [MetricSpace X]

/-- Obtain base weights from the subprobabilities on raw words.
The witness may differ between terminals, but is shared by all levels
on the way to a given terminal. -/
theorem prefix_weights {D : CellData X U} (ds : D.Scales)
    (hr : D.r = H.len v) (hq : D.Q = H.finer J v) (names : H.Determines J v D)
    {eligible : H.Vertex → Prop} {x : X} {B : ℝ}
    (witness : ∀ t, eligible t → t ∈ H.terminals J v ∧
      ∃ z u, D.Witness x z u B ∧ H.Above t (H.leaf z)) :
    Nonempty (H.PrefixWeights J v eligible B (2 + log D.radii.card + 4 * J)) := by
  let m := min J (H.ht v)
  let q := fun j : ℕ ↦ H.scale v (j+1)
  have hQ (j : ℕ) (hj : j < m) : q j ∈ D.Q := by
    rw [hq]
    exact mem_image_of_mem _ (mem_range.mpr hj)
  have hr' : 0 ≤ D.r := hr.symm ▸ (H.len_pos v).le
  obtain ⟨a, ha, hw⟩ := CellData.terminal_code ds hr' x B
    (fun z ↦ ∃ u, D.Witness x z u B) D.Word D.word (fun _ ↦ id)
    (fun _ _ ↦ Function.injective_id) (by
      rintro z ⟨u, hu⟩
      exact ⟨z, u, hu, fun _ _ ↦ rfl⟩)
  let R (j : ℕ) (u : D.Word (q j)) (w : H.Vertex) :=
    ∃ z, D.v z ∧ D.word z (q j) = u ∧ H.node (H.ht v - (j+1)) z = w
  let p : ℕ → H.Vertex → ℝ
    | 0, w => if v = w then 1 else 0
    | j+1, w => ∑ u, if R j u w then a (q j) u else 0
  have hn (j) (hj : j < m) (w : H.Vertex) (u) :
      0 ≤ if R j u w then a (q j) u else 0 := by
    split
    · exact (ha _ (hQ j hj)).1 _
    · exact le_rfl
  refine ⟨⟨p, ?_, ?_, ?_, ?_⟩⟩
  · rintro (_ | j) hj w
    · simp only [p]; split <;> simp
    · exact sum_nonneg fun u _ ↦ hn j hj w u
  · rintro (_ | j) hj
    · simp [p]
    · obtain ⟨hn', hs⟩ := ha _ (hQ j hj)
      have uniq : ∀ u w w', R j u w → R j u w' → w = w' := by
        rintro u _ _ ⟨z,hz,ez,rfl⟩ ⟨y,hy,ey,rfl⟩
        exact names j hj z y hz hy (ez.trans ey.symm)
      convert pool _ hn' hs (R j) uniq using 1
      simp only [p]
      congr! 6
  · rintro (_ | j) hj w hp
    · by_cases e : v = w
      · simp [e]
      · simp [p, e] at hp
    · by_contra he
      have none (u) : ¬ R j u w := by
        rintro ⟨z,_,_,rfl⟩
        exact he (H.ht_node _ _ ((Nat.sub_le _ _).trans (H.present v).1))
      simp [p, none] at hp
  · intro t ht
    obtain ⟨ht', z, u, hu, hz⟩ := witness t ht
    have hb := hu.2.2.2.1
    have e : H.node (H.ht v) z = v :=
      (H.above_leaf _ _).mp (H.above_trans (H.mem_terminals.mp ht').1 hz)
    obtain ⟨pos, len⟩ := hw z ⟨u,hu⟩
    have lower (j) (hj : j < m) :
        a (q j) (D.word z (q j)) ≤ p (j+1) (H.node (H.ht v - (j+1)) z) := by
      have hR : R j (D.word z (q j)) (H.node (H.ht v - (j+1)) z) :=
        ⟨z, hu.1, rfl, rfl⟩
      exact le_trans (ite_eq_left hR).symm.le
        (single_le_sum (fun u _ ↦ hn j hj _ u) (mem_univ _))
    refine ⟨ht', hr ▸ hb, z, hz, ?_, ?_⟩
    · rintro (_ | j) hj
      · simp [p, e]
      · exact (pos _ (hQ j hj)).trans_le (lower j hj)
    have inj : Function.Injective q := by
      intro i j he
      simp only [q, scale, div_eq_mul_inv, mul_right_inj' (H.len_pos v).ne', inv_inj] at he
      exact Nat.succ.inj ((pow_right_strictMono₀ (by norm_num : (1:ℝ) < 4)).injective he)
    change D.r + ∑ q ∈ D.Q, q * (1 + log (1 / a q (D.word z q))) ≤ _ at len
    have eq : D.Q = (range m).image q := hq
    rw [eq, sum_image inj.injOn] at len
    rw [sum_range_succ', add_comm]
    refine le_trans ?_ (len.trans (mul_le_mul_of_nonneg_right ?_ (hr'.trans hb)))
    · refine add_le_add ?_ (sum_le_sum fun j hj ↦ ?_)
      · simpa [p, e, RowCharge.loss] using hr'
      · have hj' := mem_range.mp hj
        apply mul_le_mul_of_nonneg_left _ (H.scale_pos _ _).le
        rw [one_div, log_inv, RowCharge.loss]
        exact (neg_le_neg (log_le_log (pos _ (hQ j hj')) (lower j hj'))).trans
          (le_add_of_nonneg_left zero_le_one)
    · rw [card_image_of_injective _ inj, card_range]
      gcongr
      exact min_le_left _ _

end OnlineMetricMatching.PathAllocation.RouteTree
