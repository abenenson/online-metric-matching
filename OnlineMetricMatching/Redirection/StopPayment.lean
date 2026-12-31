module

public import OnlineMetricMatching.Redirection.EndpointCharges
public import OnlineMetricMatching.Redirection.NodeInjection
public import OnlineMetricMatching.GrowthAndCuts.SegmentNumbers

/-!
# A signed stop payment

If two paths agree through the source stop, they share its cut and segment
number, and hence its stop price. This makes the signed change plus the
source endpoint payment nonnegative even on steps using a different guide.
`GuideDerivatives/SignedStop.lean` bounds the expected signed change.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.SegmentGuides.Online
open Finset Function Real
open Scales (Space L levels ind)
open scoped Classical

variable {X S : Type} [MetricSpace X] [Fintype X] {k j l r c : ℕ} {u : ℝ} {σ : Offset k}
  {N : Nets X} {z : Colors} {x y : X}

variable (k : ℕ) (u : ℝ) (σ : Offset k) (N : Nets X) (z : Colors) (r : ℕ) (x y : X)

def travel := ∑ j ∈ segment k u σ r x, R j * ind (first k u σ N z j x y)

def upper := if present k u σ r x ∧ U k u σ r x < L k then
    m k ^ 2 * R (U k u σ r x + 1) *
      ind (separatedAbove k u σ N z (U k u σ r x + 1) x y) else 0

def lower := Z k u σ r y - Z k u σ r x +
  Z k u σ r x * ind (separatedAbove k u σ N z (D k u σ r x) x y)

def toll := travel k u σ N z r x y + upper k u σ N z r x y + lower k u σ N z r x y

lemma Z_nn : 0 ≤ Z k u σ r x := by unfold Z R; split <;> positivity

variable {k u σ N z r x y}

lemma separated_iff (g : Geometry k u σ N z) (hc : c ≤ L k) :
    separatedAbove k u σ N z c x y ↔ (tree g).cell c x ≠ (tree g).cell c y := by
  constructor
  · rintro ⟨j,hj,hc,hf⟩ he
    exact ((first_iff g).mp hf).2.2
      (same_lower (Nat.le_of_lt (mem_range.mp hj)) hc he)
  intro h
  obtain ⟨j,hj,he,hn⟩ := first_level hc h
  obtain ⟨hl,hu⟩ := mem_Icc.mp hj
  have hm : j ∈ levels k := mem_range.mpr (Nat.lt_succ_of_le hu)
  exact ⟨j,hm,hl,(first_iff g).mpr ⟨hm,he,hn⟩⟩

lemma lower_nn (g : Geometry k u σ N z) : 0 ≤ lower k u σ N z r x y := by
  unfold lower
  by_cases hs : separatedAbove k u σ N z (D k u σ r x) x y
  · simpa [ind,hs] using Z_nn k u σ r y
  rw [ind,ite_eq_right hs,mul_zero,add_zero]
  by_cases hd : 0 < D k u σ r x
  · have hp : present k u σ r x := by
      by_contra h
      simp [D,h] at hd
    obtain ⟨hc,ho⟩ := (D_characterization hd).mp ⟨hp,rfl⟩
    have hl := (segment_mem.mp (D_mem hp)).1
    have he := not_ne_iff.mp (mt (separated_iff g hl).mpr hs)
    have hy : y ∈ child k u σ N z (D k u σ r x) x := by
      change y ∈ (tree g).cell (D k u σ r x) x
      rw [he]
      exact (tree g).mem _ _
    have ht := ordinal_eq (show together k u σ N z (D k u σ r x) x y from
      fun _ hi hj ↦ child_mem.mp hy _ hi hj.le)
    have hi : D k u σ r x ∈ levels k := mem_range.mpr (Nat.lt_succ_of_le hl)
    have hd' := ((D_characterization hd).mpr
      ⟨(cut_eq hy hi).mp hc,ht.symm.trans ho⟩).2
    simp [Z,hd']
  rw [show Z k u σ r x = 0 from ite_eq_right hd,sub_zero]
  exact Z_nn ..

lemma parts (g : Geometry k u σ N z) (r : ℕ) (x y : X) :
    0 ≤ toll k u σ N z r x y ∧
    travel k u σ N z r x y ≤ toll k u σ N z r x y ∧
    upper k u σ N z r x y ≤ toll k u σ N z r x y ∧
    lower k u σ N z r x y ≤ toll k u σ N z r x y := by
  have hl : 0 ≤ lower k u σ N z r x y := lower_nn g
  have ht : 0 ≤ travel k u σ N z r x y := sum_nonneg fun _ _ ↦
    mul_nonneg (R_pos _).le (Scales.ind_nn _)
  have hu : 0 ≤ upper k u σ N z r x y := by
    unfold upper
    split
    · exact mul_nonneg (mul_nonneg (sq_nonneg _) (R_pos _).le) (Scales.ind_nn _)
    exact le_rfl
  unfold toll
  exact ⟨by positivity,by linarith,by linarith,by linarith⟩

lemma move_bounds (g : Geometry k u σ N z) (hj : j ∈ segment k u σ r x)
    (hf : first k u σ N z j x y) :
    dist x y ≤ 8 * toll k u σ N z r x y ∧ Z k u σ r y ≤ toll k u σ N z r x y := by
  constructor
  · apply (g.diam j (segment_mem.mp hj).1 x y hf.2.1).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply le_trans _ (parts g r x y).2.1
    unfold travel
    apply le_trans _ (single_le_sum (fun i _ ↦ mul_nonneg (R_pos i).le
      (Scales.ind_nn _)) hj)
    simp [ind,hf]
  apply le_trans _ (parts g r x y).2.2.2
  have hs : separatedAbove k u σ N z (D k u σ r x) x y := ⟨j,hf.1,D_le hj,hf⟩
  simp [lower,ind,hs]

end OnlineMetricMatching.SegmentGuides.Online
