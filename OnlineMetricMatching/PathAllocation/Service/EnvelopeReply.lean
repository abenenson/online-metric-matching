module

public import OnlineMetricMatching.PathAllocation.Service.EnvelopeReindex
public import OnlineMetricMatching.PathAllocation.Charge.Sampling.SampleDeletion

/-!
# A pure reply against feasible separate laws

`Upper.reply` applies the old pointwise bound to the deleted laws at extended
prices. The extra copy of the disagreement penalty pays for both deletion
errors. `Upper.reply_last` specializes this to consecutive prefixes.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.Envelope

open SampleTree (H depth)
open SampleMenu (O)
open SampleParameters (Bounds beta delta rho)
open SampleLift (tree state base)
open scoped Classical

variable {X : Type} [Fintype X] [Nonempty X] [MetricSpace X]

/-- Coefficient of the square root of disagreement in the row comparison. -/
def replyRate (D : SiteMetric X) (k : ℕ) (ω : Tape X (topLevel k+1)) : ℝ :=
  ChargeModulus.rate (beta k) *
    ∑ e : Fin (topLevel k+1) × (H D ω).Vertex, (4 : ℝ)^e.1.val

/-- Coefficient of the linear disagreement error in the price extension. -/
def replyFactor (R : Type) [Fintype R] (D : SiteMetric X) (k : ℕ)
    (ω : Tape X (topLevel k+1)) : ℝ :=
  SeparateLaws.liftFactor (H D ω).Vertex (O R (topLevel k) k) (64/3 * (k : ℝ)^2)

private theorem pay_error {a b B₁ E τ : ℝ} (hτ : 0 < τ) (hE : 0 ≤ E)
    (hB : b + a^2 / τ ≤ B₁) : a * √E + (b - B₁) * E ≤ τ := by
  have ha : a^2 ≤ (B₁ - b) * τ :=
    (div_le_iff₀ hτ).mp (le_sub_iff_add_le'.mpr hB)
  have hs : (a * √E)^2 ≤ (B₁ - b) * τ * E := by
    rw [mul_pow, Real.sq_sqrt hE]
    exact mul_le_mul_of_nonneg_right ha hE
  apply le_of_mul_le_mul_right _ hτ
  nlinarith only [hs, sq_nonneg (a * √E - τ / 2), sq_nonneg τ]

variable {R : Type} [Fintype R] {D : SiteMetric X} {k m : ℕ} {ω : Tape X (topLevel k+1)}
  {cap : X → ℕ} {S : Finset X} {z : X → ℝ} {B₁ p τ : ℝ}

omit [MetricSpace X] [Nonempty X] in
private theorem pairing {C : Type} {N : ℕ} (T : RouteTree X C N)
    {f g : T.Vertex → ℝ} (hz : ∀ x ∉ S, z x = 0) (agree : ∀ v ∈ T.support S, g v = f v) :
    ∑ x, z x * g (T.leaf x) = ∑ x, z x * f (T.leaf x) := by
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x ∈ S
  · exact congrArg (z x * ·) (agree (T.leaf x) (Finset.mem_image_of_mem T.leaf hx))
  · simp [hz x hx]

-- Deletion uses classical equality on rows, while ordinal reindexing uses Fin equality.
omit [Fintype R] in
private theorem upper_fintype {i j : Fintype R} {xs : R → X} {charge : R → X → ℝ}
    (h : @Upper X R _ _ _ i _ D ω m k cap xs charge B₁ S z p) :
    @Upper X R _ _ _ j _ D ω m k cap xs charge B₁ S z p := by
  rwa [Subsingleton.elim j i]

local notation "G" => H D ω
local notation "V" => RouteTree.Vertex (H D ω)

/-- Every feasible new plan has a pure service reply at the old inventory.
The certificate is tested only on the surviving rows. -/
theorem Upper.reply {xs : R → X} {charge : R → X → ℝ} (r : R) (mark : ℝ)
    (h : Upper D ω m k cap (fun j : {j // j ≠ r} ↦ xs j.val)
      (fun j ↦ charge j.val) B₁ S z p)
    (hd : ∀ x y, dist x y = (D.dist x y : ℝ)) (hb : ∀ x y, D.dist x y ≤ k^2)
    (hk : Bounds k) (hcard : Fintype.card X ≤ k) (hm : ∑ x, cap x ≤ m)
    (hr : Fintype.card R ≤ k^10) (ha : 1 / (k : ℝ) ≤ mark) (hS : S.Nonempty)
    (hz : ∀ x ∉ S, z x = 0) (hτ : 0 < τ) (hB : 0 ≤ B₁)
    (hpen : replyFactor R D k ω + (replyRate D k ω)^2 / τ ≤ B₁)
    (hc : ∀ x, SampleRow.charge D ω k (depth k) (xs r) mark x ≤ charge r x)
    (laws : SeparateLaws cap (G).cell R) (f : V → ℝ)
    (y : V → O R (topLevel k) k → V → V → ℝ)
    (hf : PriceLip (G).dist f)
    (hy : LiftPlans (tree D ω m laws) (state D ω k (depth k) xs laws S) y) :
    ∃ s : ↥S, liftValue (tree D ω m laws) (state D ω k (depth k) xs laws S)
        (beta k) (delta k) (rho k) f y - (∑ x, z x * f ((G).leaf x)) -
        (∑ j, (laws.μ j).avg (charge j)) -
        (Fintype.card R : ℝ) * B₁ * laws.E (base D ω m) +
        (f ((G).leaf s) + (G).dist ((G).leaf (xs r)) ((G).leaf s) / 2) ≤ p + τ := by
  obtain ⟨s, hs, _, w, hw, cmp⟩ :=
    SampleDeletion.reply D k ω m xs laws S r mark hd hb hk hcard hm hr ha hS hf hy
  refine ⟨⟨s, hs⟩, ?_⟩
  let g := (G).rowExtension S hS f
  obtain ⟨hg, _, agree, _⟩ :=
    largestExtension_spec (G).dist_self (G).dist_tri hf (SampleLift.live (G) hS)
  have old := h (laws.delete r) g w hg hw.plans
  rw [pairing (G) (g := g) hz agree] at old
  simp only [SeparateLaws.delete_μ] at old
  have count : (Fintype.card R : ℝ) = 1 + Fintype.card {j // j ≠ r} := by
    simpa using Fintype.sum_eq_add_sum_subtype_ne (fun _ : R ↦ (1 : ℝ)) r
  have keep := mul_le_mul_of_nonneg_left (laws.delete_E (base D ω m) r)
    (mul_nonneg (Nat.cast_nonneg (Fintype.card {j // j ≠ r}) : (0 : ℝ) ≤ _) hB)
  have err := pay_error hτ (laws.E_nonneg (base D ω m)) hpen
  unfold replyRate replyFactor at err
  rw [Fintype.sum_eq_add_sum_subtype_ne (fun j ↦ (laws.μ j).avg (charge j)) r, count]
  linarith only [old, cmp, (laws.μ r).mono hc, keep, err]

/-- With ordinal rows, take the certificate on the prefix before the last request. -/
theorem Upper.reply_last {t : ℕ} {xs : Fin (t+1) → X} {charge : Fin (t+1) → X → ℝ}
    (mark : ℝ) (h : Upper D ω m k cap (xs ∘ Fin.castSucc) (charge ∘ Fin.castSucc) B₁ S z p)
    (hd : ∀ x y, dist x y = (D.dist x y : ℝ)) (hb : ∀ x y, D.dist x y ≤ k^2)
    (hk : Bounds k) (hcard : Fintype.card X ≤ k) (hm : ∑ x, cap x ≤ m)
    (hr : (t+1) ≤ k^10) (ha : 1 / (k : ℝ) ≤ mark) (hS : S.Nonempty)
    (hz : ∀ x ∉ S, z x = 0) (hτ : 0 < τ) (hB : 0 ≤ B₁)
    (hpen : replyFactor (Fin (t+1)) D k ω + (replyRate D k ω)^2 / τ ≤ B₁)
    (hc : ∀ x, SampleRow.charge D ω k (depth k) (xs (Fin.last t)) mark x ≤
      charge (Fin.last t) x)
    (laws : SeparateLaws cap (G).cell (Fin (t+1))) (f : V → ℝ)
    (y : V → O (Fin (t+1)) (topLevel k) k → V → V → ℝ)
    (hf : PriceLip (G).dist f)
    (hy : LiftPlans (tree D ω m laws) (state D ω k (depth k) xs laws S) y) :
    ∃ s : ↥S, liftValue (tree D ω m laws) (state D ω k (depth k) xs laws S)
        (beta k) (delta k) (rho k) f y - (∑ x, z x * f ((G).leaf x)) -
        (∑ j, (laws.μ j).avg (charge j)) -
        ((t : ℝ) + 1) * B₁ * laws.E (base D ω m) +
        (f ((G).leaf s) + (G).dist ((G).leaf (xs (Fin.last t))) ((G).leaf s) / 2) ≤ p + τ := by
  rw [← Fin.succAbove_last] at h
  have prior := (upper_delete_iff (Fin.last t) xs charge).mpr h
  simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] using
    Upper.reply (Fin.last t) mark (upper_fintype prior) hd hb hk hcard hm
      (by rwa [Fintype.card_fin]) ha hS hz hτ hB hpen hc laws f y hf hy

end OnlineMetricMatching.PathAllocation.Envelope
