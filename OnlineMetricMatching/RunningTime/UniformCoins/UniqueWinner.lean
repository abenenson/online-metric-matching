module

public import OnlineMetricMatching.RunningTime.UniformCoins.RectangularLayout

/-!
# Atomless competition on the guide block

The competing centers near any site have distinct colors. Their independent
coin laws assign zero mass to every prescribed score difference. Thus a
deterministic scan and the abstract winner agree almost surely, while the
scan itself still resolves all ties on exceptional tapes.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime
open Finset MeasureTheory Function Filter SegmentGuides
open Scales (Space levels L ind)
open Tree.Plan (clamp)
open scoped Classical

open ProbabilityTheory Competition

lemma coin_ae (b a : ℝ) : ∀ᵐ z ∂Tree.coin b, clamp z = z ∧ z ≠ a := by
  rw [Tree.coin,ae_iff]
  apply withDensity_absolutelyContinuous
  rw [← ae_iff]
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae (show ∀ᵐ z ∂(volume : Measure ℝ), z ≠ a from by simp [ae_iff])] with z hz h
  exact ⟨Tree.Plan.clamp_eq (Set.Ioc_subset_Icc_self hz),h⟩

lemma score_ne {ι : Type} [Fintype ι] {b : ι → ℝ} (hb : ∀ i, 0 < b i)
    {i j : ι} (he : i ≠ j) (x y : ℝ) :
    ∀ᵐ z ∂Measure.pi (fun i ↦ Tree.coin (b i)), x - clamp (z i) ≠ y - clamp (z j) := by
  let ν := fun i ↦ Tree.coin (b i)
  let _ : ∀ i, IsProbabilityMeasure (ν i) := fun i ↦ Tree.coin_probability (hb i)
  have hi : iIndepFun (fun (a : ι) (z : ι → ℝ) ↦ z a) (Measure.pi ν) :=
    iIndepFun_pi (μ := ν) (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
  have hp : MeasurePreserving (fun z : ι → ℝ ↦ (z i,z j)) (Measure.pi ν) ((ν i).prod (ν j)) := by
    refine ⟨by fun_prop,?_⟩
    have hm := (hi.indepFun he).map_prod_eq_prod_map_map
      (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable
    exact hm.trans (congrArg₂ Measure.prod (measurePreserving_eval ν i).map_eq
      (measurePreserving_eval ν j).map_eq)
  have hm : ∀ᵐ z ∂(ν i).prod (ν j), x - clamp z.1 ≠ y - clamp z.2 := by
    rw [Measure.ae_prod_iff_ae_ae (by
      exact (measurableSet_eq_fun (f := fun z : ℝ × ℝ ↦ x - clamp z.1)
        (g := fun z ↦ y - clamp z.2) (by unfold clamp; fun_prop) (by unfold clamp; fun_prop)).compl)]
    apply Eventually.of_forall
    intro a
    filter_upwards [coin_ae (b j) (y - (x - clamp a))] with z hz
    dsimp
    rw [hz.1]
    exact fun h ↦ hz.2 (by linarith)
  exact hp.quasiMeasurePreserving.ae hm

variable {X : Type} [MetricSpace X] [Fintype X] {k j : ℕ} {u : ℝ} {σ : Offset k}
    {N : Nets X}

lemma center_ne (hn : Valid k u σ N) (hj : j ∈ levels k) (x p q : X)
    (hp : p ∈ (N j (group k u σ j x)).centers)
    (hq : q ∈ (N j (group k u σ j x)).centers) (hne : p ≠ q)
    (hd : dist p q ≤ 16 * R j) :
    ∀ᵐ ω ∂μ k N, raw N (colors ω) j (group k u σ j x) x p ≠
      raw N (colors ω) j (group k u σ j x) x q := by
  let g := family u σ hj x
  have h := Nat.le_of_lt_succ (mem_range.mp hj)
  let i : Fin (count N g) := ⟨_,hn.painted j h _ p hp⟩
  let l : Fin (count N g) := ⟨_,hn.painted j h _ q hq⟩
  have he : i ≠ l := fun e ↦ hn.distinct j h _ p hp q hq hne hd (congrArg Fin.val e)
  have ha := score_ne (b := rates) (fun _ ↦ zero_lt_one.trans_le (rates_ge _))
    ((axis (Private k) N g).injective.ne he) (dist x p / R j) (dist x q / R j)
  filter_upwards [ha] with ω hω
  change dist x p / R j - clamp (colors ω g.1 (groupKey g) i) ≠
    dist x q / R j - clamp (colors ω g.1 (groupKey g) l)
  rw [color_val,color_val]
  exact hω

def UniqueCenters (k : ℕ) (u : ℝ) (σ : Offset k) (N : Nets X) (z : Colors) :=
  ∀ j ∈ levels k, ∀ x p, p ∈ minimizers N z j (group k u σ j x) x →
    p = winner k u σ N z j x

theorem unique_centers (hn : Valid k u σ N) :
    ∀ᵐ ω ∂μ k N, UniqueCenters k u σ N (colors ω) := by
  have ht : ∀ᵐ ω ∂μ k N, ∀ j : ↥(levels k), ∀ x p q : X,
      p ∈ (N j (group k u σ j x)).centers → q ∈ (N j (group k u σ j x)).centers →
      p ≠ q → dist p q ≤ 16 * R j →
      raw N (colors ω) j (group k u σ j x) x p ≠ raw N (colors ω) j (group k u σ j x) x q := by
    simp only [ae_all_iff]
    intro j x p q hp hq hne hd
    exact center_ne hn j.property x p q hp hq hne hd
  filter_upwards [ht] with ω ho
  intro j hj x p hp
  have h := Nat.le_of_lt_succ (mem_range.mp hj)
  have hr := R_pos j
  have hq := winner_mem hn (colors ω) h x
  have he : raw N (colors ω) j (group k u σ j x) x p = F k u σ N (colors ω) j x :=
    (mem_filter.mp hp).2
  have hd : dist x p ≤ 2 * R j := by
    apply (div_le_iff₀ hr).mp
    have ha := he.le.trans ((le_abs_self _).trans (F_abs hn _ h x))
    unfold raw at ha
    exact (sub_le_iff_le_add.mp ha).trans
      ((add_le_add_right (clamp_bounds _).2 1).trans (by norm_num))
  by_contra hne
  apply ho ⟨j,hj⟩ x p _ (mem_filter.mp hp).1 hq hne _
    (he.trans (winner_raw hn _ h x).symm)
  exact (dist_triangle_left _ _ x).trans (by linarith [winner_dist hn (colors ω) h x])

theorem unique_centers_tape (hn : Valid k u σ N) {t : ℕ} (e : Coord k N (Private k) ↪ Fin t) :
    ∀ᵐ ω ∂tapeLaw t, UniqueCenters k u σ N (colors (drawBlock e rates ω)) :=
  (guideBlock_law e).quasiMeasurePreserving.ae (unique_centers hn)

end OnlineMetricMatching.RunningTime
