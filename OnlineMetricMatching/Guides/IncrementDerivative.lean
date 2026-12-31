module

public import OnlineMetricMatching.Guides.PrefixProgress
public import OnlineMetricMatching.Prices.WeightedDerivatives
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Increment derivatives at the current server

A guide need only have the same occupied set as some minimizing matching
at each prefix. A touching argument applies to that matching even at ties. Integration on a
coin axis uses the resulting slope identity.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.Guides
open Finset Function Filter
open scoped Classical NNReal

variable {X S : Type} [MetricSpace X] [Fintype S] {b : ℕ}
  (s : S → X) (x : Fin b → X) (hb : b ≤ Fintype.card S)
  {θ : ℝ → X → ℝ} {L₀ : ℝ≥0}

include hb in
theorem value_lipschitz (hl : ∀ y, LipschitzWith L₀ (fun u ↦ θ u y)) :
    LipschitzWith (b * L₀) (fun u ↦ value s (θ u) x) := by
  apply LipschitzWith.of_le_add_mul
  intro u v
  rw [← sub_le_iff_le_add']
  obtain ⟨a, ha, he, _⟩ := attain s (θ v) x hb
  rw [← he]
  apply (sub_le_sub_right (value_le s (θ u) x ha) _).trans
  rw [priced, priced, add_sub_add_left_eq_sub, ← sum_sub_distrib]
  simp only [NNReal.coe_mul, NNReal.coe_natCast, mul_assoc]
  apply (sum_le_sum (s := univ) (g := fun _ ↦ (L₀ : ℝ) * dist u v) ?_).trans_eq
  · simp
  intro i _
  exact (le_abs_self _).trans (by simpa only [Real.dist_eq] using (hl (s (a i))).dist_le_mul u v)

theorem progress_ac (hl : ∀ y, LipschitzWith L₀ (fun u ↦ θ u y)) (i : Fin b) :
    AbsolutelyContinuousOnInterval (fun u ↦ progress s (θ u) x hb i) 0 1 := by
  induction x using Fin.consInduction with
  | elim0 => exact Fin.elim0 i
  | cons y x ih =>
    cases i using Fin.cases with
    | succ i => simpa [progress, push] using ih (Nat.le_of_succ_le hb) i
    | zero =>
      simp only [progress, Fin.cases_zero, Fin.cons_zero, Fin.tail_cons]
      have hn := value_lipschitz s (push y x) hb hl
      have ho := value_lipschitz s x (Nat.le_of_succ_le hb) hl
      exact (hn.lipschitzOnWith.absolutelyContinuousOnInterval.sub
        ho.lipschitzOnWith.absolutelyContinuousOnInterval).sub
          (hl y).lipschitzOnWith.absolutelyContinuousOnInterval

theorem Guide.touch {G : Rule X S} {z : ℝ} (hg : Guide s (θ z) G)
    {d : X → ℝ} (hp : ∀ y, HasDerivAt (fun u ↦ θ u y) (d y) z)
    (ht : DifferentiableAt ℝ (fun u ↦ value s (θ u) x) z) :
    HasDerivAt (fun u ↦ value s (θ u) x) (∑ i, d (s (G.run x hb i))) z := by
  obtain ⟨a, ha, hr, hl⟩ := hg x hb
  have he : priced s x (θ z) a = value s (θ z) x :=
    IsLeast.csInf_eq (s := priced s x (θ z) '' {a | Injective a})
      ⟨⟨a, ha, rfl⟩, by rintro _ ⟨a', ha', rfl⟩; exact hl _ ha'⟩ |>.symm
  have hu : used a = used (G.run x hb) := by ext; rw [mem_used, mem_used, hr]
  have hs : ∑ i, d (s (G.run x hb i)) = ∑ i, d (s (a i)) := by
    have e := congrArg (fun t : Finset S ↦ ∑ j ∈ t, d (s j)) hu
    simpa only [used, sum_image ha.injOn, sum_image (G.legal x hb).injOn] using e.symm
  rw [hs]
  let F := fun u ↦ priced s x (θ u) a
  have hf : HasDerivAt F (∑ i, d (s (a i))) z :=
    (HasDerivAt.fun_sum (A := fun i u ↦ θ u (s (a i))) (fun i _ ↦ hp _)).const_add _
  have hm : IsLocalMin (fun u ↦ F u - value s (θ u) x) z := by
    filter_upwards with u
    unfold F
    rw [he, sub_self]
    exact sub_nonneg.mpr (value_le s (θ u) x ha)
  have h := (hf.sub ht.hasDerivAt).deriv
  rw [show deriv (F - fun u ↦ value s (θ u) x) z = 0 from hm.deriv_eq_zero] at h
  exact ht.hasDerivAt.congr_deriv (sub_eq_zero.mp h.symm).symm

/-- Derivative along a coin line. No independence of the server choice is needed. -/
theorem progress_slope (hl : ∀ y, LipschitzWith L₀ (fun u ↦ θ u y))
    {G : ℝ → Rule X S} (hg : ∀ z, Guide s (θ z) (G z))
    {d : ℝ → X → ℝ} (hd : ∀ᵐ z : ℝ, z ∈ Set.Icc (0 : ℝ) 1 →
      ∀ y, HasDerivAt (fun u ↦ θ u y) (d z y) z) (i : Fin b) :
    ∀ᵐ z : ℝ, z ∈ Set.Icc (0 : ℝ) 1 →
      deriv (fun u ↦ progress s (θ u) x hb i) z = d z (s ((G z).run x hb i)) - d z (x i) := by
  induction x using Fin.consInduction with
  | elim0 => exact Fin.elim0 i
  | cons y x ih =>
    cases i using Fin.cases with
    | succ i =>
      have he (z : ℝ) : (G z).run (push y x) hb i.succ =
          (G z).run x (Nat.le_of_succ_le hb) i := congrFun ((G z).past x y hb) i
      simp only [he, progress, Fin.cases_succ, Fin.tail_cons, Fin.cons_succ]
      exact ih (Nat.le_of_succ_le hb) i
    | zero =>
      have h₁ := (value_lipschitz s (push y x) hb hl).lipschitzOnWith
        (s := Set.uIcc (0 : ℝ) 1) |>.absolutelyContinuousOnInterval
      have h₂ := (value_lipschitz s x (Nat.le_of_succ_le hb) hl).lipschitzOnWith
        (s := Set.uIcc (0 : ℝ) 1) |>.absolutelyContinuousOnInterval
      filter_upwards [h₁.ae_differentiableAt, h₂.ae_differentiableAt, hd] with z h₃ h₄ hp hz
      have hu : z ∈ Set.uIcc (0 : ℝ) 1 := by rwa [Set.uIcc_of_le zero_le_one]
      have ht := (((Guide.touch s (push y x) hb (hg z) (hp hz) (h₃ hu)).sub
        (Guide.touch s x (Nat.le_of_succ_le hb) (hg z) (hp hz) (h₄ hu))).sub (hp hz y)).deriv
      have he (i : Fin _) : (G z).run (push y x) hb i.succ =
          (G z).run x (Nat.le_of_succ_le hb) i := congrFun ((G z).past x y hb) i
      rw [Fin.sum_univ_succ] at ht
      simp only [he, add_sub_cancel_right] at ht
      simp only [progress, Fin.cases_zero, Fin.cons_zero, Fin.tail_cons]
      exact ht

end OnlineMetricMatching.Guides
