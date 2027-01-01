module

public import OnlineMetricMatching.PathAllocation.Service.Feasibility.MatrixRepairFlow
public import OnlineMetricMatching.PathAllocation.Laws.BranchLaw
import Mathlib.Tactic.Linarith

/-!
# Repairing a branch matrix

After trimming rows and columns, retain at most the prescribed total on
each side of the cell. Split the remaining column slack between row deficits.
`repairMatrix` charges both deletion and refill to the initial violations.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation
open Finset
open scoped Classical

variable {X R : Type} [Fintype X] [Fintype R]

/-- Total of a vector inside a cell. -/
def sideMass (v : X → Prop) (a : X → ℝ) := ∑ x, a x * mark (v x)

/-- Column sums of a row-by-site table. -/
def leafMass (M : R → X → ℝ) (x : X) := ∑ r, M r x

variable {v : X → Prop} {a : X → ℝ} {i j b : ℝ} {M : R → X → ℝ}

private theorem sides (v : X → Prop) (a : X → ℝ) :
    sideMass v a + sideMass (fun x ↦ ¬v x) a = ∑ x, a x := by
  unfold sideMass
  rw [← sum_add_distrib]
  exact sum_congr rfl fun x _ ↦ by by_cases h : v x <;> simp [h]

private theorem side_sub (v : X → Prop) (a c : X → ℝ) :
    sideMass v (fun x ↦ a x - c x) = sideMass v a - sideMass v c := by
  simp only [sideMass, sub_mul, sum_sub_distrib]

private theorem takeSides (ha : ∀ x, 0 ≤ a x) (hi : 0 ≤ i) (hj : 0 ≤ j)
    (h : i ≤ sideMass v a) (k : j ≤ sideMass (fun x ↦ ¬v x) a) :
    ∃ u : X → ℝ, (∀ x, 0 ≤ u x) ∧ u ≤ a ∧ sideMass v u = i ∧
      sideMass (fun x ↦ ¬v x) u = j := by
  obtain ⟨s,hs,ls,es⟩ := splitMass (fun x ↦ mul_nonneg (ha x) (mark_nn (v x))) hi h
  obtain ⟨t,ht,lt,et⟩ := splitMass (fun x ↦ mul_nonneg (ha x) (mark_nn (¬v x))) hj k
  let u x := if v x then s x else t x
  refine ⟨u, fun x ↦ by unfold u; split <;> [exact hs x; exact ht x], ?_, ?_, ?_⟩
  · intro x
    by_cases e : v x
    · simpa [u,e] using ls x
    simpa [u,e] using lt x
  · refine Eq.trans (sum_congr rfl fun x _ ↦ ?_) es
    by_cases e : v x
    · simp [u,e]
    have hz := le_antisymm (show s x ≤ 0 by simpa [e] using ls x) (hs x)
    simp [e,hz]
  · refine Eq.trans (sum_congr rfl fun x _ ↦ ?_) et
    by_cases e : v x
    · have hz := le_antisymm (show t x ≤ 0 by simpa [e] using lt x) (ht x)
      simp [e,hz]
    simp [u,e]

/-- Pair two vectors of equal total mass, including the empty case. -/
private theorem pairMass {d : R → ℝ} (hd : ∀ r, 0 ≤ d r) (ha : ∀ x, 0 ≤ a x)
    (h : ∑ r, d r = ∑ x, a x) :
    ∃ P : R → X → ℝ, (∀ r x, 0 ≤ P r x) ∧ (∀ r, ∑ x, P r x = d r) ∧ leafMass P = a := by
  rcases (sum_nonneg (s := univ) fun r _ ↦ hd r).eq_or_lt with he | hp
  · have hd' := (sum_eq_zero_iff_of_nonneg fun r _ ↦ hd r).mp he.symm
    have ha' := (sum_eq_zero_iff_of_nonneg fun x _ ↦ ha x).mp (he.trans h).symm
    exact ⟨fun _ _ ↦ 0, fun _ _ ↦ le_rfl, fun r ↦ by simp [hd' r (mem_univ r)],
      funext fun x ↦ by simp [leafMass,ha' x (mem_univ x)]⟩
  refine ⟨fun r x ↦ d r * a x / ∑ k, d k, fun r x ↦ div_nonneg
    (mul_nonneg (hd r) (ha x)) hp.le, fun r ↦ ?_, funext fun x ↦ ?_⟩
  · simp only [div_eq_mul_inv, ← sum_mul, ← mul_sum, ← h, mul_inv_cancel_right₀ hp.ne']
  unfold leafMass
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [mul_comm _ (a x), mul_inv_cancel_right₀ hp.ne']

/-- Row equality errors. -/
def rowError (b : ℝ) (M : R → X → ℝ) := ∑ r, |(∑ x, M r x) - b|

/-- Violations for row mass b, leaf caps a, and inside and outside totals i and j. -/
def matrixViolation (v : X → Prop) (b : ℝ) (a : X → ℝ) (i j : ℝ) (M : R → X → ℝ) :=
  rowError b M + excess a (Function.swap M) + max (sideMass v (leafMass M) - i) 0 +
    max (sideMass (fun x ↦ ¬v x) (leafMass M) - j) 0

private theorem trimGroups (v : X → Prop) (hn : ∀ r x, 0 ≤ M r x)
    (hi : 0 ≤ i) (hj : 0 ≤ j) :
    ∃ U : R → X → ℝ, (∀ r x, 0 ≤ U r x) ∧ U ≤ M ∧
      sideMass v (leafMass U) ≤ i ∧ sideMass (fun x ↦ ¬v x) (leafMass U) ≤ j ∧
      allocated M - allocated U = max (sideMass v (leafMass M) - i) 0 +
        max (sideMass (fun x ↦ ¬v x) (leafMass M) - j) 0 := by
  have hc (x) : 0 ≤ leafMass M x := sum_nonneg fun r _ ↦ hn r x
  have hs (w) : 0 ≤ sideMass w (leafMass M) :=
    sum_nonneg fun x _ ↦ mul_nonneg (hc x) (mark_nn _)
  obtain ⟨u,hu,hl,he,hf⟩ := takeSides (v := v) hc (le_min (hs _) hi)
    (le_min (hs _) hj) (min_le_left _ _) (min_le_left _ _)
  choose P hP hP' hP'' using fun x ↦ splitMass (fun r ↦ hn r x) (hu x) (hl x)
  have ep : leafMass (Function.swap P) = u := funext hP''
  refine ⟨Function.swap P, fun r x ↦ hP x r, fun r x ↦ hP' x r, ?_⟩
  rw [ep]
  refine ⟨he.trans_le (min_le_right _ _), hf.trans_le (min_le_right _ _), ?_⟩
  have total (N : R → X → ℝ) : allocated N =
      sideMass v (leafMass N) + sideMass (fun x ↦ ¬v x) (leafMass N) := by
    rw [sides]
    exact sum_comm
  have diff (p q : ℝ) : p - min p q = max (p - q) 0 := by
    rcases le_total p q with h | h
    · rw [min_eq_left h, sub_self, max_eq_right (sub_nonpos.mpr h)]
    rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
  rw [total M, total (Function.swap P), ep, he, hf, ← diff, ← diff]
  abel

private theorem refill (hn : ∀ r x, 0 ≤ M r x) (hr : ∀ r, ∑ x, M r x ≤ b)
    (hc : leafMass M ≤ a) (hi : sideMass v (leafMass M) ≤ i)
    (hj : sideMass (fun x ↦ ¬v x) (leafMass M) ≤ j) (h : i ≤ sideMass v a)
    (k : j ≤ sideMass (fun x ↦ ¬v x) a) (ht : i + j = Fintype.card R * b) :
    ∃ Y : R → X → ℝ, M ≤ Y ∧ (∀ r x, 0 ≤ Y r x) ∧ (∀ r, ∑ x, Y r x = b) ∧
      leafMass Y ≤ a ∧ sideMass v (leafMass Y) = i ∧
      sideMass (fun x ↦ ¬v x) (leafMass Y) = j := by
  obtain ⟨u,hu,hl,he,hf⟩ := takeSides (v := v) (fun x ↦ sub_nonneg.mpr (hc x))
    (sub_nonneg.mpr hi) (sub_nonneg.mpr hj)
    (by rw [side_sub]; exact sub_le_sub h le_rfl)
    (by rw [side_sub]; exact sub_le_sub k le_rfl)
  have eq : ∑ r, (b - ∑ x, M r x) = ∑ x, u x := by
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← sides v u, he, hf]
    have tot : sideMass v (leafMass M) + sideMass (fun x ↦ ¬v x) (leafMass M) =
        ∑ r, ∑ x, M r x := (sides v _).trans sum_comm
    linarith only [ht, tot]
  obtain ⟨P,hP,er,ec⟩ := pairMass (fun r ↦ sub_nonneg.mpr (hr r)) hu eq
  let Y r x := M r x + P r x
  have col (x) : leafMass Y x = leafMass M x + u x := by
    rw [← ec]
    exact sum_add_distrib
  have side (w) : sideMass w (leafMass Y) = sideMass w (leafMass M) + sideMass w u := by
    simp only [sideMass,col,add_mul,sum_add_distrib]
  exact ⟨Y, fun r x ↦ le_add_of_nonneg_right (hP r x), fun r x ↦ add_nonneg (hn r x) (hP r x),
    fun r ↦ by simp [Y,sum_add_distrib,er], fun x ↦ by rw [col]; linarith only [hl x],
    by rw [side, he, add_sub_cancel], by rw [side, hf, add_sub_cancel]⟩

private theorem deletion_loss (v : X → Prop) (hn : ∀ r x, 0 ≤ M r x)
    (hb : 0 ≤ b) (ha : ∀ x, 0 ≤ a x) (hi : 0 ≤ i) (hj : 0 ≤ j) :
    ∃ U : R → X → ℝ, (∀ r x, 0 ≤ U r x) ∧ U ≤ M ∧ (∀ r, ∑ x, U r x ≤ b) ∧
      leafMass U ≤ a ∧ sideMass v (leafMass U) ≤ i ∧
      sideMass (fun x ↦ ¬v x) (leafMass U) ≤ j ∧
      allocated M - allocated U ≤ matrixViolation v b a i j M := by
  obtain ⟨N,hN,hNM,hr,hc,hd⟩ := trimTable hn (fun _ ↦ hb) ha
  obtain ⟨U,hU,hUN,he,hf,hg⟩ := trimGroups v hN hi hj
  refine ⟨U,hU,hUN.trans hNM,fun r ↦ (sum_le_sum fun x _ ↦ hUN r x).trans (hr r),
    fun x ↦ (sum_le_sum fun r _ ↦ hUN r x).trans (hc x),he,hf,?_⟩
  have row : excess (fun _ ↦ b) M ≤ rowError b M :=
    sum_le_sum fun _ _ ↦ max_le (le_abs_self _) (abs_nonneg _)
  have group (w) (c : ℝ) : max (sideMass w (leafMass N) - c) 0 ≤
      max (sideMass w (leafMass M) - c) 0 :=
    max_le_max (sub_le_sub (sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_right
      (sum_le_sum fun r _ ↦ hNM r x) (mark_nn _)) le_rfl) le_rfl
  unfold matrixViolation
  unfold flowViolation at hd
  linarith only [hd,hg,row,group v i,group (fun x ↦ ¬v x) j]

/-- Absolute change summed over rows and leaves. -/
def tableDistance (M N : R → X → ℝ) := ∑ r, ∑ x, |M r x - N r x|

private theorem change_bound {U Y : R → X → ℝ} (hm : U ≤ M) (hy : U ≤ Y)
    (hr : ∀ r, ∑ x, Y r x = b) :
    tableDistance M Y ≤ 2 * (allocated M - allocated U) + rowError b M := by
  have ht : tableDistance M Y ≤ ∑ r, ∑ x, ((M r x - U r x) + (Y r x - U r x)) := by
    apply sum_le_sum
    intro r _
    apply sum_le_sum
    intro x _
    have h := abs_sub_le (M r x) (U r x) (Y r x)
    rwa [abs_sub_comm (U r x), abs_of_nonneg (sub_nonneg.mpr (hm r x)),
      abs_of_nonneg (sub_nonneg.mpr (hy r x))] at h
  have he : allocated Y - allocated M ≤ rowError b M := by
    unfold allocated rowError
    rw [← sum_sub_distrib]
    exact sum_le_sum fun r _ ↦ by rw [hr, abs_sub_comm]; exact le_abs_self _
  simp only [sum_add_distrib, sum_sub_distrib] at ht
  unfold allocated at he ⊢
  linarith only [ht,he]

/-- Repair all constraints, charging at most three times the initial violations.
The targets fit the two groups and sum to the total row demand. -/
theorem repairMatrix (hn : ∀ r x, 0 ≤ M r x) (hb : 0 ≤ b) (ha : ∀ x, 0 ≤ a x)
    (hi : 0 ≤ i) (hj : 0 ≤ j) (h : i ≤ sideMass v a) (k : j ≤ sideMass (fun x ↦ ¬v x) a)
    (ht : i + j = Fintype.card R * b) :
    ∃ Y : R → X → ℝ, (∀ r x, 0 ≤ Y r x) ∧ (∀ r, ∑ x, Y r x = b) ∧
      leafMass Y ≤ a ∧ sideMass v (leafMass Y) = i ∧
      sideMass (fun x ↦ ¬v x) (leafMass Y) = j ∧
      tableDistance M Y ≤ 3 * matrixViolation v b a i j M := by
  obtain ⟨U,hu,hle,hr,hc,he,hf,hd⟩ := deletion_loss v hn hb ha hi hj
  obtain ⟨Y,hy,hn',hr',hc',he',hf'⟩ := refill hu hr hc he hf h k ht
  refine ⟨Y,hn',hr',hc',he',hf',?_⟩
  have hv : rowError b M ≤ matrixViolation v b a i j M := by
    unfold matrixViolation
    apply le_add_of_le_of_nonneg _ (le_max_right _ _)
    apply le_add_of_le_of_nonneg _ (le_max_right _ _)
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ le_max_right _ _)
  linarith only [hd,hv,change_bound hle hy hr']

end OnlineMetricMatching.PathAllocation
