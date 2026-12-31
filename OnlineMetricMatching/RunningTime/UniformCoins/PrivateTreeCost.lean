module

public import OnlineMetricMatching.RunningTime.UniformCoins.RankedService

/-!
# Redirected requests under continuous private prices

For fixed winners and guide actions, run the private tree directly on
the transformed requests. Its integral is controlled by the same total
charge used in the finite proof, for every legal prefix.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime
open Finset MeasureTheory Function Filter SegmentGuides
open Scales (Space levels L ind)
open Tree.Plan (clamp)
open scoped Classical

namespace Offers
open Competition
variable {X : Type} [MetricSpace X] [Fintype X] {k j : ℕ} {u : ℝ} {σ : Offset k} {N : Nets X}
variable {S : Type} [Fintype S] {n : ℕ}
open Online

variable {T : ℕ} (v : S → X) (s : Fin n → X) (h : n ≤ Fintype.card S)

def redirect (hk : Space k X) (hn : Valid k u σ N) (o : World X S)
    (e : PrivateTree.Slots (tree (geometry hk hn o.1)) T) (r : PrivateTree.Ranking S) (ω : Tape T) : Rule X S :=
  serve v o.2 k u σ N o.1 (PrivateTree.ranked e v r ω)

theorem private_service (hk : Space k X) (hn : Valid k u σ N) (o : World X S)
    (e : PrivateTree.Slots (tree (geometry hk hn o.1)) T) (r : PrivateTree.Ranking S) :
    (∫ ω, cost v s ((redirect v hk hn o e r ω).run s h) ∂tapeLaw T) ≤
      charge k u σ N v s h o := by
  let g := geometry hk hn o.1
  let x := transform v o.2 k u σ N o.1 s h
  let f := fun a : Rule X S ↦ cost v x (a.run x h)
  have hi := PrivateTree.ranked_integrable e v r f
  have hr : ∀ r, Injective ((o.2 r).run s h) := fun _ ↦ Rule.legal ..
  apply le_trans (b := ∫ ω, (∑ i, dist (s i) (x i)) +
      f (PrivateTree.ranked e v r ω) ∂tapeLaw T)
  · apply integral_mono (PrivateTree.ranked_integrable e v r
      (fun a ↦ cost v s ((serve v o.2 k u σ N o.1 a).run s h))) ((integrable_const _).add hi)
    intro ω
    simp only [Pi.add_apply,f,cost,← sum_add_distrib]
    exact sum_le_sum fun i _ ↦ dist_triangle _ (x i) _
  rw [integral_add (integrable_const _) hi,integral_const,probReal_univ,one_smul]
  have ht := PrivateTree.ranked_cost e v r (by norm_num) (diameters g) x h
  apply le_trans (add_le_add le_rfl (ht.trans (mul_le_mul_of_nonneg_left
    (reference_bound (tree g) (ordinal k u σ) v x _ hr
      (fun j hj x y he ↦ g.shared j hj x y ((together_iff g).mpr he))) (by norm_num))))
  rw [mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ ↦ Online.step hk g (s i) (targets v o.2 s h i)

end Offers

end OnlineMetricMatching.RunningTime
