module

public import OnlineMetricMatching.RunningTime.UniformCoins.ConditionalCharge

/-!
# Resampling an independent block of tape positions

Replacing a fixed set of positions by the corresponding positions of
an independent tape preserves the product law. The iterated integral form
lets a node expose the children's choices before paying for its own draws.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime
open Finset MeasureTheory Function Filter SegmentGuides
open Scales (Space levels L ind)
open Tree.Plan (clamp)
open scoped Classical

variable {T : ℕ}

def splice (s : Set (Fin T)) (ω z : Tape T) : Tape T :=
  fun i ↦ if i ∈ s then z i else ω i

theorem splice_law (s : Set (Fin T)) :
    MeasurePreserving (fun p : Tape T × Tape T ↦ splice s p.1 p.2)
      ((tapeLaw T).prod (tapeLaw T)) (tapeLaw T) := by
  let e : Fin T ↪ Fin T ⊕ Fin T := ⟨fun i ↦ if i ∈ s then .inr i else .inl i,by
    intro i j h
    dsimp only at h
    split_ifs at h <;> simp_all⟩
  let ν := fun _ : Fin T ⊕ Fin T ↦ uniform
  have hi : ProbabilityTheory.iIndepFun
      (fun (i : Fin T ⊕ Fin T) (ω : Fin T ⊕ Fin T → ℝ) ↦ ω i) (Measure.pi ν) :=
    ProbabilityTheory.iIndepFun_pi (μ := ν) (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
  have hp : MeasurePreserving (fun ω : Fin T ⊕ Fin T → ℝ ↦ fun i ↦ ω (e i))
      (Measure.pi ν) (tapeLaw T) := by
    refine ⟨by fun_prop,?_⟩
    exact ((hi.precomp e.injective).map_fun_eq_pi_map
      (fun i ↦ (measurable_pi_apply (e i)).aemeasurable)).trans
      (congrArg Measure.pi (funext fun i ↦ (measurePreserving_eval ν (e i)).map_eq))
  have he : (fun p : Tape T × Tape T ↦ splice s p.1 p.2) =
      (fun ω : Fin T ⊕ Fin T → ℝ ↦ fun i ↦ ω (e i)) ∘
        (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin T ⊕ Fin T ↦ ℝ)).symm := by
    funext p i
    have hei : e i = if i ∈ s then .inr i else .inl i := rfl
    simp only [splice,comp_apply,hei]
    split <;> rfl
  rw [he]
  exact hp.comp (measurePreserving_sumPiEquivProdPi_symm ν)

theorem integrate_splice (s : Set (Fin T)) {f : Tape T → ℝ} (hf : Integrable f (tapeLaw T)) :
    (∫ ω, f ω ∂tapeLaw T) = ∫ ω, ∫ z, f (splice s ω z) ∂tapeLaw T ∂tapeLaw T := by
  have hm := splice_law s
  conv_lhs => rw [← hm.map_eq]
  rw [integral_map hm.aemeasurable (by rw [hm.map_eq]; exact hf.aestronglyMeasurable)]
  exact integral_prod _ ((show Integrable f _ from hm.map_eq.symm ▸ hf).comp_measurable hm.measurable)

end OnlineMetricMatching.RunningTime
