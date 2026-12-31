module

public import OnlineMetricMatching.DistanceReduction.ReplayCost
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Independent finite lotteries

Component simulations and tree nodes use a product to sample independent rules in advance.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.Lottery
open Finset
open scoped Classical
variable {ι : Type} [Fintype ι] {α : ι → Type} (p : ∀ i, Lottery (α i))

/-- Draw all local policies before the first arrival. -/
def joint : Lottery (∀ i, α i) where
  Coin := ∀ i, (p i).Coin
  prob x := ∏ i, (p i).prob (x i)
  nonneg _ := prod_nonneg fun i _ ↦ (p i).nonneg _
  total := by
    rw [← Fintype.prod_sum (fun i ↦ (p i).prob)]
    simp [Lottery.total]
  draw x i := (p i).draw (x i)

theorem marginal (i : ι) (f : α i → ℝ) :
    (joint p).mean (fun r ↦ f (r i)) = (p i).mean f := by
  let g : ∀ j, α j → ℝ := fun j ↦ if h : j = i then h.symm ▸ f else fun _ ↦ 1
  have hg : g i = f := by simp [g]
  have hprod (r : ∀ j, α j) : ∏ j, g j (r j) = f (r i) := by
    rw [prod_eq_single i, hg]
    · intro j _ hj; simp [g, hj]
    · simp
  simp_rw [← hprod]
  unfold mean joint
  dsimp only
  simp_rw [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j x ↦ (p j).prob x * g j ((p j).draw x)), prod_eq_single i, hg]
  · intro j _ hj; simp [g, hj, Lottery.total]
  · simp

theorem mean_sum {β : Type} (q : Lottery β) (f : ι → β → ℝ) :
    q.mean (fun r ↦ ∑ i, f i r) = ∑ i, q.mean (f i) := by
  simp only [mean, mul_sum]
  rw [sum_comm]

end OnlineMetricMatching.Lottery
