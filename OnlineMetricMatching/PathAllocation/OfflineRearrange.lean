module

public import OnlineMetricMatching.PathAllocation.Marks.OfflineRearrangeCharges
import OnlineMetricMatching.RunningTime.Replay.FreeCopies

/-!
# Transferring the registered assignments

`Certificate.rearrange` bounds both the total cost and the mass above the online
threshold for one permutation. The translation acts on row indices, even when
several requests or several auxiliary labels share a site.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.OfflineMarks

open Finset

variable {X : Type} [MetricSpace X] {n k D : ℕ} {K : ℝ}
  {x y : Fin n → X} {a R : Fin n → ℝ} {π : Equiv.Perm (Fin n)}
  {B : Fin (D + 1) → Fin n → Finset (Fin n)}

/-- Complete an injective transfer on a subset. Moving the other rows costs
at most the movement on that subset. -/
theorem extend_transfer (x : Fin n → X) (S : Finset (Fin n)) (f : Fin n → Fin n)
    (hf : Set.InjOn f ↑S) :
    ∃ e : Equiv.Perm (Fin n), (∀ i ∈ S, e i = f i) ∧
      (∑ i ∈ Sᶜ, dist (x i) (x (e i))) ≤ ∑ i ∈ S, dist (x i) (x (f i)) := by
  let u := S.equivFin.symm
  let g := fun i ↦ (u i).val
  have hg : Function.Injective g := Subtype.val_injective.comp u.injective
  have hfg : Function.Injective (f ∘ g) :=
    fun i j hij ↦ hg (hf (u i).property (u j).property hij)
  have hu : used g = S := by
    ext i
    rw [mem_used]
    constructor
    · rintro ⟨j, rfl⟩
      exact (u j).property
    · intro hi
      exact ⟨u.symm ⟨i, hi⟩, congrArg Subtype.val (u.apply_symm_apply ⟨i, hi⟩)⟩
  let e := RunningTime.Doubling.translate g (f ∘ g)
  obtain ⟨he, _, hc⟩ := RunningTime.Doubling.translate_spec x (x ∘ g) g (f ∘ g) hg hfg
  refine ⟨e, ?_, ?_⟩
  · intro i hi
    rw [← hu, mem_used] at hi
    obtain ⟨j, rfl⟩ := hi
    exact he j
  · have hz : cost x (x ∘ g) g = 0 := by simp [cost]
    have hfree : free g = Sᶜ := by rw [free, hu]; rfl
    unfold potential at hc
    rw [hz, zero_add, hfree] at hc
    refine hc.trans_eq ?_
    conv_rhs => rw [← hu, used, sum_image hg.injOn]
    rfl

variable (c : Certificate x y a π K D B)

/-- Active starts whose blocks require registration. -/
def Certificate.starts : Finset (Fin n) := c.U.filter fun i ↦ 0 < c.w i

private theorem travel (h : OnlineMarks x a k K D B R) (hK : 3 ≤ K)
    {i : Fin n} (hi : i ∈ c.starts) :
    dist (x i) (x (c.recipient i)) ≤ K⁻¹ ^ 3 * c.w i ∧
    dist (x (c.recipient i)) (y (c.p i)) ≤ K ^ 18 * R (c.recipient i) := by
  obtain ⟨hu, hp⟩ := mem_filter.mp hi
  have kp : 0 < K := by linarith
  have el := c.eligible i hu hp
  have radius := (h.eligible_geometry kp el).1
  obtain ⟨lo, up⟩ := c.scale i hu hp
  refine ⟨radius.trans (mul_le_mul_of_nonneg_left lo (by positivity)), ?_⟩
  refine (dist_triangle _ (x i) _).trans ?_
  rw [dist_comm (x (c.recipient i))]
  exact (add_le_add radius ((c.endpoint i hu).trans up.le)).trans
    (le_trans (by ring_nf; exact le_rfl) (h.eligible_cover hK el))

private theorem other_edges (ha : ∀ i, a i = dist (x i) (y i)) :
    (∑ i ∈ c.startsᶜ, dist (x i) (y (c.p i))) ≤ ∑ i ∈ c.Uᶜ, a i := by
  have sub : c.Uᶜ ⊆ c.startsᶜ := compl_le_compl (filter_subset _ _)
  calc
    _ = ∑ i ∈ c.Uᶜ, dist (x i) (y (c.p i)) := by
      symm
      apply sum_subset sub
      intro i hi hU
      have hu : i ∈ c.U := by simpa using hU
      have hn : c.w i ≤ 0 := le_of_not_gt fun hp ↦
        (mem_compl.mp hi) (mem_filter.mpr ⟨hu, hp⟩)
      exact le_antisymm ((c.endpoint i hu).trans hn) dist_nonneg
    _ ≤ _ := le_of_eq (sum_congr rfl fun i hi ↦ by rw [c.fixed i (mem_compl.mp hi), ha])

private theorem transfer (h : OnlineMarks x a k K D B R) (hK : 3 ≤ K)
    (ha : ∀ i, a i = dist (x i) (y i)) :
    ∃ e : Equiv.Perm (Fin n),
      (∀ i ∈ c.starts, dist (x (e i)) (y (c.p i)) ≤ K ^ 18 * R (e i)) ∧
      (∑ i ∈ c.starts, dist (x (e i)) (y (c.p i))) ≤
        (K⁻¹ ^ 3 + 1) * budget x y a π c.U ∧
      (∑ i ∈ c.startsᶜ, dist (x (e i)) (y (c.p i))) ≤
        K⁻¹ ^ 3 * budget x y a π c.U + ∑ i ∈ c.Uᶜ, a i := by
  have kp : 0 < K := by linarith
  obtain ⟨e, he, hm⟩ := extend_transfer x c.starts c.recipient
    (fun _ hi _ hj ↦ c.inj (mem_filter.mp hi) (mem_filter.mp hj))
  have lengths : (∑ i ∈ c.starts, c.w i) ≤ budget x y a π c.U :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ ↦ c.nonneg i).trans c.length_sum
  have move : (∑ i ∈ c.starts, dist (x i) (x (c.recipient i))) ≤
      K⁻¹ ^ 3 * budget x y a π c.U := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left lengths (by positivity : 0 ≤ K⁻¹ ^ 3))
    rw [mul_sum]
    exact sum_le_sum fun _ hi ↦ (travel c h hK hi).1
  have edge (i) : dist (x (e i)) (y (c.p i)) ≤
      dist (x i) (x (e i)) + dist (x i) (y (c.p i)) := by
    rw [dist_comm (x i) (x (e i))]
    exact dist_triangle _ _ _
  refine ⟨e, fun i hi ↦ ?_, ?_, ?_⟩
  · rw [he i hi]
    exact (travel c h hK hi).2
  · refine (sum_le_sum fun i _ ↦ edge i).trans ?_
    rw [sum_add_distrib, add_mul, one_mul]
    apply add_le_add
    · exact (sum_congr rfl fun i hi ↦ by rw [he i hi]).trans_le move
    · exact (sum_le_sum fun i hi ↦ c.endpoint i (mem_filter.mp hi).1).trans lengths
  · refine (sum_le_sum fun i _ ↦ edge i).trans ?_
    rw [sum_add_distrib]
    exact add_le_add (hm.trans move) (other_edges c ha)

include c in
/-- One permutation has small total cost and small cost on the rows exceeding
their individual online threshold. The assignment and comparison use the same
label set. All normalization requirements enter through the two certificates. -/
theorem Certificate.rearrange (h : OnlineMarks x a k K D B R)
    (hK : 3 ≤ K) (hD : (D + 2 : ℝ) ≤ 8 * K) (ha : ∀ i, a i = dist (x i) (y i)) :
    ∃ q : Equiv.Perm (Fin n),
      (∑ i, dist (x i) (y (q i))) ≤ 4 * (∑ i, dist (x i) (y (π i))) ∧
      (∑ i with K ^ 18 * R i < dist (x i) (y (q i)), dist (x i) (y (q i))) ≤
        4 * K⁻¹ ^ 3 * (∑ i, dist (x i) (y (π i))) := by
  obtain ⟨e, he, active, rest⟩ := transfer c h hK ha
  let q := e.symm.trans c.p
  let d := fun i ↦ dist (x i) (y (q i))
  have de (i) : d (e i) = dist (x (e i)) (y (c.p i)) := by simp [d, q]
  have kp : 0 < K := by linarith
  obtain ⟨ht, hr⟩ := c.absorb h hK hD (fun i ↦ by rw [ha]; exact dist_nonneg)
  let T := budget x y a π c.U
  have nonneg : 0 ≤ T := (sum_nonneg fun i _ ↦ c.nonneg i).trans c.length_sum
  have small : (∑ i ∈ c.startsᶜ, d (e i)) ≤ 2 * K⁻¹ ^ 3 * T := by
    simp only [de]
    exact (rest.trans (add_le_add le_rfl hr)).trans_eq (by dsimp [T]; ring)
  refine ⟨q, ?_, ?_⟩
  · have coeff : 3 * K⁻¹ ^ 3 ≤ 1 := by
      have h1 : K ≤ K ^ 3 := le_self_pow₀ (by linarith) (by decide)
      rw [inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)]
      exact hK.trans h1
    change (∑ i, d i) ≤ _
    rw [← Equiv.sum_comp e d, ← sum_add_sum_compl c.starts]
    have hactive : (∑ i ∈ c.starts, d (e i)) ≤ (K⁻¹ ^ 3 + 1) * T := by
      simp only [de]
      exact active
    refine (add_le_add hactive small).trans ?_
    change T ≤ _ at ht
    linarith only [ht, mul_le_mul_of_nonneg_right coeff nonneg]
  · change (∑ i with K ^ 18 * R i < d i, d i) ≤ _
    rw [sum_filter, ← Equiv.sum_comp e, ← sum_filter]
    have sub : (univ.filter fun i ↦ K ^ 18 * R (e i) < d (e i)) ⊆ c.startsᶜ := by
      intro i hi
      apply mem_compl.mpr
      intro hs
      have bad := (mem_filter.mp hi).2
      rw [de] at bad
      exact (he i hs).not_gt bad
    refine (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ ↦ dist_nonneg).trans ?_
    refine small.trans ?_
    exact (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2 * K⁻¹ ^ 3)).trans_eq (by ring)

end OnlineMetricMatching.PathAllocation.OfflineMarks
