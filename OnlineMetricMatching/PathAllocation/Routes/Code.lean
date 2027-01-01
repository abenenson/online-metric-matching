module

public import OnlineMetricMatching.PathAllocation.Routes.CodeRaw
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Subprobability codes for all terminal prefixes

The first edge is free of coding loss. At a finer level a prefix records all
the coarser raw names down to and including the given level. Inconsistent
prefixes can be discarded without redistributing any of their mass.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation
open Finset
open scoped Classical

namespace CellData
open Real
variable {X C : Type} (D : CellData X C)

def through (q : ℝ) := D.Q.filter fun p => q ≤ p

abbrev Word (q : ℝ) := ↥(D.through q) → C

def word (z : X) (q : ℝ) : D.Word q := fun p => D.raw p z

@[simp] theorem mem_through {q p : ℝ} : p ∈ D.through q ↔ p ∈ D.Q ∧ q ≤ p :=
  mem_filter

variable [MetricSpace X] [Fintype X]

def conditional (x : X) (H q : ℝ) (u : D.Word q) :=
  ∏ p : D.through q, D.rawProb x H p (u p)

def code (x : X) (q : ℝ) (u : D.Word q) :=
  ∑ H ∈ D.radii, ((D.radii.card : ℝ)⁻¹ * D.conditional x H q u)

theorem conditional_nn (x : X) (H q : ℝ) (u : D.Word q) :
    0 ≤ D.conditional x H q u := prod_nonneg fun _ _ => D.raw_nn ..

theorem code_nn (x : X) (q : ℝ) (u : D.Word q) : 0 ≤ D.code x q u :=
  sum_nonneg fun _ _ => mul_nonneg (by positivity) (D.conditional_nn ..)

theorem code_sum [Fintype C] (x : X) (q : ℝ) : ∑ u, D.code x q u ≤ 1 := by
  have bound (H) : ∑ u, D.conditional x H q u ≤ 1 := by
    unfold conditional
    rw [← Fintype.prod_sum (κ := fun _ : D.through q => C)
      (fun p c => D.rawProb x H p c)]
    exact prod_le_one₀ (fun _ _ => sum_nonneg fun _ _ => D.raw_nn ..)
      (fun _ _ => D.raw_sum ..)
  unfold code
  rw [sum_comm]
  calc
    _ ≤ ∑ _ ∈ D.radii, (D.radii.card : ℝ)⁻¹ := by
      apply sum_le_sum
      intro H _
      rw [← mul_sum]
      exact mul_le_of_le_one_right (by positivity) (bound H)
    _ ≤ 1 := by
      rw [sum_const, nsmul_eq_mul]
      by_cases h : (D.radii.card : ℝ) = 0
      · simp [h]
      rw [mul_inv_cancel₀ h]

variable {D}

omit [Fintype X] in
/-- Geometric summation in the direction from v to its terminals. -/
theorem Scales.sum_le (ds : D.Scales) (hr : 0 ≤ D.r) : 3 * ∑ q ∈ D.Q, q ≤ D.r := by
  have h : D.Q.image (fun q => 4*q) ⊆ insert D.r D.Q := by
    intro y hy
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
    rcases (ds.top q hq).eq_or_lt with he | he
    · exact mem_insert.mpr (.inl (by linarith))
    exact mem_insert_of_mem (ds.next q hq he)
  have hle := sum_le_sum_of_subset_of_nonneg (f := id) h (by
    intro y hy _
    rcases mem_insert.mp hy with rfl | hy
    · exact hr
    exact (D.positive _ hy).le)
  have hn : D.r ∉ D.Q := by
    intro hmem
    linarith [D.positive _ hmem, ds.top _ hmem]
  rw [sum_image (by intro x _ y _ hxy; dsimp at hxy; linarith), sum_insert hn] at hle
  simp only [id_eq] at hle
  rw [← mul_sum D.Q (fun q => q) 4] at hle
  linarith

omit [Fintype X] in
/-- A per-name bound of 3B gives a bound of 4B through any prefix. -/
theorem Scales.geometric (ds : D.Scales) {q B : ℝ} (hq : q ∈ D.Q)
    (hB : 0 ≤ B) (f : ℝ → ℝ) (hf : ∀ p ∈ D.Q, p * f p ≤ 3*B) :
    q * ∑ p ∈ D.through q, f p ≤ 4*B := by
  refine scales_induction (P := fun t => t * ∑ p ∈ D.through t, f p ≤ 4*B) hq ?_
  intro t ht ih
  have hp := D.positive t ht
  have eq : D.through t = insert t (D.through (4*t)) := by
    ext u
    simp only [mem_through, mem_insert]
    constructor
    · rintro ⟨hu,hle⟩
      exact hle.eq_or_lt.elim (fun h => Or.inl h.symm)
        (fun h => Or.inr ⟨hu, ds.gap t ht u hu h⟩)
    rintro (rfl | ⟨hu,h⟩)
    · exact ⟨ht,le_rfl⟩
    exact ⟨hu,by linarith⟩
  rw [eq, sum_insert (by simp only [mem_through]; intro h; linarith [h.2])]
  by_cases he : t < D.r/4
  · linarith [hf t ht, ih _ (ds.next _ ht he) (by linarith)]
  have hempty : D.through (4*t) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro u hu
    obtain ⟨h₁,h₂⟩ := (D.mem_through).mp hu
    linarith [ds.top u h₁]
  rw [hempty, sum_empty, add_zero]
  linarith [hf t ht]

variable {x z : X} {H q B : ℝ}

theorem prefix_loss (ds : D.Scales) (h : D.Witness x z H B) (hq : q ∈ D.Q)
    (hB : 0 ≤ B) : 0 < D.code x q (D.word z q) ∧
    q * log (1 / D.code x q (D.word z q)) ≤ q * log D.radii.card + 4*B := by
  let f p := D.rawProb x H p (D.raw p z)
  have hp (p) (h : p ∈ D.through q) : 0 < f p :=
    (raw_loss ds ‹D.Witness x z H B› ((D.mem_through).mp h).1 hB).1
  have hc : D.conditional x H q (D.word z q) = ∏ p ∈ D.through q, f p :=
    prod_coe_sort (D.through q) f
  have low : (D.radii.card : ℝ)⁻¹ * (∏ p ∈ D.through q, f p) ≤ D.code x q (D.word z q) := by
    rw [← hc]
    exact single_le_sum (f := fun u => (D.radii.card : ℝ)⁻¹ * D.conditional x u q (D.word z q))
      (fun _ _ => mul_nonneg (by positivity) (D.conditional_nn ..)) h.2.1
  have hn : 0 < (D.radii.card : ℝ) := by
    exact_mod_cast card_pos.mpr (show D.radii.Nonempty from ⟨H,h.2.1⟩)
  have hprod := prod_pos hp
  have pos := mul_pos (inv_pos.mpr hn) hprod
  refine ⟨pos.trans_le low, ?_⟩
  have hl := log_le_log pos low
  rw [log_mul (by positivity) hprod.ne', log_inv, log_prod (fun p h => (hp p h).ne')] at hl
  have hg := ds.geometric hq hB (fun p => -log (f p)) (fun p ht => (raw_loss ds h ht hB).2)
  rw [sum_neg_distrib] at hg
  rw [one_div, log_inv]
  linarith [mul_le_mul_of_nonneg_left hl (D.positive _ hq).le]

/-- Explicit length paid along a single route. -/
theorem code_length (ds : D.Scales) (hr : 0 ≤ D.r) (h : D.Witness x z H B) :
    D.r + ∑ q ∈ D.Q, q * (1 + log (1 / D.code x q (D.word z q))) ≤
      (2 + log D.radii.card + 4 * D.Q.card) * B := by
  have hb := hr.trans h.2.2.2.1
  have hn : 1 ≤ (D.radii.card : ℝ) := by
    exact_mod_cast card_pos.mpr (show D.radii.Nonempty from ⟨H,h.2.1⟩)
  have len : ∑ q ∈ D.Q, q ≤ B :=
    (by linarith [ds.sum_le hr, h.2.2.2.1])
  have hl := mul_le_mul_of_nonneg_right len (log_nonneg hn)
  refine add_le_add le_rfl (sum_le_sum (g := fun q => q + q * log D.radii.card + 4*B)
    (fun q hq => ?_)) |>.trans ?_
  · linarith [(prefix_loss ds h hq hb).2]
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, sum_const, nsmul_eq_mul]
  linarith [h.2.2.2.1]

/-- Restrict the code to actual refined prefixes. A name through q must
determine a distinct raw word. Every eligible terminal needs one witness
common to its whole route. The code itself does not depend on the witness. -/
theorem terminal_code [Fintype C] {W : Type} (ds : D.Scales) (hr : 0 ≤ D.r)
    (x : X) (B : ℝ) (eligible : W → Prop)
    (N : ℝ → Type) [∀ q, Fintype (N q)] (route : W → ∀ q, N q)
    (names : ∀ q, N q → D.Word q)
    (inj : ∀ q ∈ D.Q, Function.Injective (names q))
    (witness : ∀ w, eligible w → ∃ z H, D.Witness x z H B ∧
      ∀ q ∈ D.Q, names q (route w q) = D.word z q) :
    ∃ P : ∀ q, N q → ℝ,
      (∀ q ∈ D.Q, (∀ i, 0 ≤ P q i) ∧ ∑ i, P q i ≤ 1) ∧
      ∀ w, eligible w → (∀ q ∈ D.Q, 0 < P q (route w q)) ∧
        D.r + ∑ q ∈ D.Q, q * (1 + log (1 / P q (route w q))) ≤
          (2 + log D.radii.card + 4 * D.Q.card) * B := by
  refine ⟨fun q i => D.code x q (names q i), ?_, ?_⟩
  · intro q hq
    refine ⟨fun _ => D.code_nn .., ?_⟩
    rw [← sum_image (f := D.code x q) (inj q hq).injOn]
    exact (sum_le_univ_sum_of_nonneg fun _ => D.code_nn ..).trans (D.code_sum x q)
  intro w hw
  dsimp only
  obtain ⟨z,H,h,he⟩ := witness w hw
  constructor
  · intro q hq
    rw [he q hq]
    exact (prefix_loss ds h hq (hr.trans h.2.2.2.1)).1
  refine le_trans (le_of_eq ?_) (code_length ds hr h)
  exact congrArg (D.r + ·) (sum_congr rfl fun q hq => by rw [he q hq])

omit [MetricSpace X] [Fintype X] in
/-- For example, the depth and log mesh size each bounded by 8L give
a 42LB length bound. -/
theorem length_linear {L : ℝ} (hl : 1 ≤ L) (hQ : (D.Q.card : ℝ) ≤ 8 * L)
    (hH : log D.radii.card ≤ 8 * L) (hb : 0 ≤ B) :
    (2 + log D.radii.card + 4 * D.Q.card) * B ≤ 42 * L * B :=
  mul_le_mul_of_nonneg_right (by linarith) hb

end CellData

end OnlineMetricMatching.PathAllocation
