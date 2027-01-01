module

public import OnlineMetricMatching.PathAllocation.Service.BatchedPolicy
public import OnlineMetricMatching.PathAllocation.Service.Envelope
public import OnlineMetricMatching.PathAllocation.Service.EnvelopeEnds
public import OnlineMetricMatching.PathAllocation.Service.Transport.TransportEnvelope

/-!
# Chronological comparison for the sampled game

`OneStep` tests the mixed service on a pooled inventory. `comparison` applies it
to the actual trace, keeping the penalty fixed through all unit prefixes.
The comparison assignment is used only for the terminal test.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.SampleTrajectory

open Finset Transport
open SampleTree (H)

variable {X L : Type} [Fintype X] [DecidableEq X] [Fintype L]

omit [Fintype X] in
/-- Repeating each chronological destination fills every scaled capacity exactly,
including when distinct labels occupy the same site. -/
theorem repeated_occ (v : L → X) (b : Fin (Fintype.card L) → L) (hb : Function.Injective b)
    (y : ℕ → X) (hy : ∀ i : Fin (Fintype.card L), y i.val = v (b i)) (M : ℕ) (x : X) :
    occ (fun i : Fin (Fintype.card L * M) ↦ repeatUnits M y i.val) x =
      ((M * BatchedGame.capacity v x : ℕ) : ℝ) := by
  have bij := (Fintype.bijective_iff_injective_and_card b).mpr ⟨hb, Fintype.card_fin _⟩
  have count (z : X) :
      ∑ i ∈ range (Fintype.card L), (if y i = z then 1 else 0 : ℕ) =
        BatchedGame.capacity v z := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Eq.trans (sum_congr rfl fun i _ ↦ ?_)
      ((Equiv.ofBijective b bij).sum_comp (fun l ↦ if z = v l then 1 else 0))
    simp [hy, eq_comm]
  rw [← repeat_capacity (M := M) y _ count, Nat.cast_sum, ← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun i _ ↦ by simp [mark]

variable [Nonempty X] [MetricSpace X] {k : ℕ}
  (D : SiteMetric X) (ω : Tape X (topLevel k + 1)) (v : L → X)
  (u : ℕ → X × ℝ) (c : ℕ → X → ℝ) (B₁ : ℝ)

/-- The same occurrence supplies both the site and the charge table for each of its units. -/
def Bound (t : ℕ) : Finset X → (X → ℝ) → ℝ → Prop :=
  Envelope.Upper D ω (Fintype.card L * k^8) k (fun x ↦ k^8 * BatchedGame.capacity v x)
    (fun i : Fin t ↦ (u (i.val / k^8)).1) (fun i ↦ c (i.val / k^8)) B₁

/-- Distance charged for virtual service and transport. -/
def leafDist (x y : X) : ℝ := (H D ω).dist ((H D ω).leaf x) ((H D ω).leaf y)

variable (g : BatchedGame X (X × ℝ) (k^24) (k^8))

/-- The mixed reply must work for every upper bound at the current pooled inventory.
The support in the new bound is still the one from before service. -/
def OneStep : Prop :=
  ∀ t, t < Fintype.card L * k^8 → ∀ q : X → ℕ,
    (∑ x, q x) = (Fintype.card L * k^8 - t) * k^24 →
    (∀ x, q x = 0 ∨ k^24 ≤ q x) →
    let S := univ.filter fun x ↦ 0 < q x
    let a := g.play t (fun i ↦ u i.val) q
    ∀ p, Bound D ω v u c B₁ t S (fraction (k^24) q) p →
      Bound D ω v u c B₁ (t+1) S (fraction (k^24) q - fraction (k^24) a)
        (p + 100 / (k : ℝ)^16 - Transport.cost (leafDist D ω) (k^24) (u (t / k^8)).1 a / 2)

variable [ScanOrder X]

/-- A local mixed reply suffices for the full comparison with any perfect assignment.
Sites with zero initial capacity can be discarded by shrinking the initial support. -/
theorem comparison (hk : SampleParameters.Bounds k)
    (hd : Geometry (leafDist D ω) (64 / 3 * (k : ℝ)^2))
    (step : OneStep D ω v u c B₁ g)
    (b : Fin (Fintype.card L) → L) (hb : Function.Injective b)
    (y : ℕ → X) (hy : ∀ i : Fin (Fintype.card L), y i.val = v (b i)) :
    ∃ p pooled, (g.trace v u).Comparison (leafDist D ω) (k^24) (Fintype.card L * k^8)
      (repeatUnits (k^8) (Prod.fst ∘ u)) (fun _ ↦ 100 / (k : ℝ)^16) p pooled
      (∑ t ∈ range (Fintype.card L * k^8), repeatUnits (k^8) (fun i ↦ c i (y i)) t) := by
  have valid := g.trace_valid v u
  have total := ticks_total (G := k^24) (M := k^8) _ (BatchedGame.capacity_total v)
  have full : ∑ x, k^8 * BatchedGame.capacity v x = Fintype.card L * k^8 := by
    rw [← mul_sum, BatchedGame.capacity_total, mul_comm]
  refine valid.comparison_of_bound hd g.hG (total.trans (mul_comm _ _))
    (Bound D ω v u c B₁) ?_ ?_ ?_ ?_ ?_
  · have init : fraction (k^24) (ticks (k^24) (k^8) (BatchedGame.capacity v)) =
        fun x ↦ ((k^8 * BatchedGame.capacity v x : ℕ) : ℝ) := by
      funext x
      rw [fraction, ticks, div_eq_iff (by exact_mod_cast g.hG.ne'), ← Nat.cast_mul]
      congr 1
      rw [mul_comm (k^24), ← mul_assoc, mul_comm (BatchedGame.capacity v x)]
    rw [init]
    exact (Envelope.initial D ω k _ _ B₁ full.le).shrink hk.lift (subset_univ _)
  · intro p hp
    rw [← Fin.sum_univ_eq_sum_range]
    exact Envelope.final_le hp ((Fintype.card_fin _).trans full.symm)
      (fun i ↦ repeatUnits (k^8) y i.val) (fun x ↦ (repeated_occ v b hb y hy _ x).le)
  · exact fun _ _ _ _ _ ht h ↦ Envelope.Upper.pool h hk.lift ht
  · exact fun _ _ _ _ _ _ hs h ↦ Envelope.Upper.shrink h hk.lift hs
  · intro t ht P p floor hp
    have remaining : ∑ x, row P x = (Fintype.card L * k^8 - t) * k^24 := by
      rw [Nat.sub_mul, ← total, ← valid.stock t ht.le, Nat.add_sub_cancel, marginal_total]
      simp [P, pool_col]
    have large (x : X) : row P x = 0 ∨ k^24 ≤ row P x :=
      (Nat.eq_zero_or_pos _).imp_right fun hx ↦ floor x (mem_live.mpr hx)
    exact step t ht (row P) remaining large p hp

end OnlineMetricMatching.PathAllocation.SampleTrajectory
