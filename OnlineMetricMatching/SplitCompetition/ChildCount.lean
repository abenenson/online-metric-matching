module

public import OnlineMetricMatching.SplitCompetition.FirstSeparation

/-!
# Counting the children of a node

Inside a single node the group and winning color determine the child.
Bounding the range of this pair gives a degree estimate in terms of the
largest growth class in the node.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.SegmentGuides
open Finset Real
open Scales (Space levels L ball near ind Net Mean)
open Tree.Plan (clamp)
open scoped Classical

variable {X : Type} [MetricSpace X] [Fintype X]
variable {k b i j r c l : ℕ} {x y : X} {u : ℝ} {σ : Offset k}

variable {N : Nets X} {z : Colors} {g : Key} {p : X}

private lemma code_count {v : ℝ} (hv : 1 ≤ v) :
    (((⌈v⌉₊ : ℝ) + 1) * 2) * ⌈exp (4*v)⌉₊ ≤ exp (10*v) := by
  have h₁ : (⌈v⌉₊ : ℝ) + 1 ≤ exp (2*v) := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ v by linarith),add_one_le_exp (2*v)]
  have h₂ : (2:ℝ) ≤ exp (2*v) := by linarith [add_one_le_exp (2*v)]
  have h₃ : (⌈exp (4*v)⌉₊ : ℝ) ≤ exp (4*v) * exp (2*v) := by
    have he : 1 ≤ exp (4*v) := one_le_exp (by linarith)
    linarith [Nat.ceil_lt_add_one (exp_pos (4*v)).le,mul_le_mul_of_nonneg_left h₂ (exp_pos (4*v)).le]
  apply (mul_le_mul (mul_le_mul h₁ h₂ (by norm_num) (exp_pos _).le) h₃
    (by positivity) (by positivity)).trans
  rw [← exp_add,← exp_add,← exp_add]
  exact le_of_eq (congrArg exp (by ring))

lemma child_count (hk : Space k X) (hn : Valid k u σ N) (z : Colors) (hi : i ≤ L k)
    (x : X) {v : ℝ} (hv : 1 ≤ v)
    (ha : ∀ y ∈ node k u σ N z i x, a k u i y ≤ v) :
    (((node k u σ N z i x).image (child k u σ N z i)).card : ℝ) ≤ exp (10*v) := by
  let S := node k u σ N z i x
  let C := child k u σ N z i
  let codes := (range (⌈v⌉₊+1) ×ˢ (univ : Finset Bool)) ×ˢ range ⌈exp (4*v)⌉₊
  let key := fun y ↦ (group k u σ i y, paint k u σ N z i y)
  have hmem (y : X) (hy : y ∈ S) : key y ∈ codes := by
    have ht := ha y hy
    refine mem_product.mpr ⟨mem_product.mpr ⟨mem_range.mpr ?_,mem_univ _⟩,mem_range.mpr ?_⟩
    · change index k u i y < _
      have he : (2:ℕ) ^ index k u i y ≤ ⌈v⌉₊ := by
        unfold a at ht
        exact_mod_cast ht.trans (Nat.le_ceil v)
      exact (Nat.lt_two_pow_self).trans_le (he.trans (Nat.le_succ _))
    let g := group k u σ i y
    obtain ⟨hp,hl⟩ := hn.colors i hi g
    have hb : log ((N i g).count : ℝ) ≤ 4*v :=
      hl.trans (mul_le_mul_of_nonneg_left ht (by norm_num))
    have hd : ((N i g).count : ℝ) ≤ exp (4*v) :=
      (log_le_iff_le_exp (by exact_mod_cast (show 0 < (N i g).count by omega))).mp hb
    exact (paint_lt hn z hi y).trans_le (by exact_mod_cast hd.trans (Nat.le_ceil _))
  have he (y t : X) (hy : y ∈ S) (ht : t ∈ S) (h : key y = key t) : C y = C t := by
    have hu : together k u σ N z i y t := fun j hj hij ↦
      ((mem_filter.mp hy).2 j hj hij).symm.trans ((mem_filter.mp ht).2 j hj hij)
    have hh : label k u σ N z i y = label k u σ N z i t := by
      by_contra hd
      exact first_paint_ne hk hn ⟨by simp [levels,hi],hu,hd⟩
        (congrArg Prod.fst h) (congrArg Prod.snd h)
    have hall (j : ℕ) (hj : j ∈ levels k) (hij : i ≤ j) :
        label k u σ N z j y = label k u σ N z j t := by
      rcases hij.eq_or_lt with rfl | hl
      · exact hh
      exact hu j hj hl
    ext w
    simp only [C,child,mem_filter,mem_univ,true_and]
    exact ⟨fun hw j hj hij ↦ (hall j hj hij).symm.trans (hw j hj hij),
      fun hw j hj hij ↦ (hall j hj hij).trans (hw j hj hij)⟩
  have hs : (S.image C).card ≤ codes.card := by
    have h (w : Finset X) (hw : w ∈ S.image C) : ∃ y ∈ S, C y = w := mem_image.mp hw
    let _ : Nonempty X := ⟨x⟩
    choose! rep hr hd using h
    refine card_le_card_of_injOn (fun w ↦ key (rep w)) (fun _ hw ↦ hmem _ (hr _ hw)) ?_
    intro w hw t ht hwt
    exact (hd w hw).symm.trans ((he _ _ (hr _ hw) (hr _ ht) hwt).trans (hd t ht))
  apply le_trans (by exact_mod_cast hs : ((S.image C).card : ℝ) ≤ codes.card)
  simpa [codes] using code_count hv

end OnlineMetricMatching.SegmentGuides
