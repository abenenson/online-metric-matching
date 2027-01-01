module

public import OnlineMetricMatching.PathAllocation.Solver.SampleGame
public import OnlineMetricMatching.PathAllocation.Service.Envelope

/-!
# One unit of service from probability updates

`ticks_sum` and `ticks_support` give the integer service constraints.
`ticks_upper` pays half the cost of these same ticks and bounds the envelope
on the current rows, before shrinking the live set.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.SampleGame.Data

open Finset
open scoped Classical

variable {X R : Type} [Fintype X] [Nonempty X] [MetricSpace X] [Fintype R] {k : ℕ}

section Service
variable {n : ℕ} (G : Data X R n k)

/-- The oracle's rounded service, extended by zero to the original sites. -/
def ticks (o : Updates.Oracle G.I ↥G.S ℝ) (η : ℝ) (T : ℕ) (x : X) : ℕ :=
  if h : x ∈ G.S then o.serviceTicks η T (k ^ 24) ⟨x,h⟩ else 0

variable (o : Updates.Oracle G.I ↥G.S ℝ) (η : ℝ) (T : ℕ)

/-- Only a live site can receive positive service. -/
theorem ticks_support (x : X) (hx : 0 < G.ticks o η T x) : x ∈ G.S := by
  by_contra h
  rw [ticks, dite_eq_right h] at hx
  exact lt_irrefl _ hx

/-- Every nonempty run serves exactly one grid unit. -/
theorem ticks_sum (hT : 0 < T) : ∑ x, G.ticks o η T x = k ^ 24 := by
  have hs : ∑ s, o.serviceTicks η T (k ^ 24) s = k ^ 24 :=
    Updates.ticks_sum (Updates.average_prob hT (o.action η)) _ _
  refine (Fintype.sum_of_injective (fun s : ↥G.S ↦ s.val)
    Subtype.val_injective (o.serviceTicks η T (k ^ 24)) (G.ticks o η T) ?_ ?_).symm.trans hs
  · intro x hx
    have hn : x ∉ G.S := fun h ↦ hx ⟨⟨x,h⟩,rfl⟩
    rw [ticks, dite_eq_right hn]
  · intro s
    rw [ticks, dite_eq_left s.property]

/-- Converting the ticks to real units commutes with extension by zero. -/
theorem fraction_ticks :
    Transport.fraction (k ^ 24) (G.ticks o η T) =
      G.extend (Updates.onGrid (k ^ 24) (o.serviceTicks η T (k ^ 24))) := by
  funext x
  simp only [Transport.fraction, ticks, extend, Updates.onGrid]
  split <;> simp

/-- The transport cost is precisely the cost priced by the product game. -/
theorem cost_ticks :
    Transport.cost (fun x y ↦ G.H.dist (G.H.leaf x) (G.H.leaf y))
      (k ^ 24) (G.xs G.r) (G.ticks o η T) =
      G.serviceCost (Updates.onGrid (k ^ 24) (o.serviceTicks η T (k ^ 24))) := by
  rw [← Transport.fraction_cost, G.fraction_ticks, G.sum_extend]
  rfl

end Service

private theorem grid_budget {K c : ℝ} (hk : 1 ≤ K) (hc : c ≤ K) :
    6 * (1 / K ^ 16) + 2 * (64 / 3 * K ^ 2) * (2 * c / K ^ 24) ≤ 100 / K ^ 16 := by
  have hK : 0 < K := zero_lt_one.trans_le hk
  have h₆ : c ≤ K ^ 6 := hc.trans (le_self_pow₀ hk (by decide))
  calc
    _ = (6 * K ^ 6 + 256 / 3 * c) / K ^ 22 := by field_simp; ring
    _ ≤ 100 * K ^ 6 / K ^ 22 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith only [h₆, show 0 ≤ K ^ 6 by positivity]
    _ = _ := by field_simp

variable (G : Data X R (topLevel k) k) {o : Updates.Oracle G.I ↥G.S ℝ}
  {old τ η mag γ : ℝ} {T : ℕ}

/-- One and the same rounded service controls the payoff at every product point. -/
theorem ticks_payoff (h : Updates.Valid (G.game old τ η mag γ) o T)
    (hτ : τ = 1 / (k : ℝ) ^ 16) (hX : Fintype.card X ≤ k) (hk : 1 ≤ k)
    (u : Updates.Point G.I) (hu : Updates.IsPoint u) :
    Updates.payoff G.offset G.slope
      (Updates.onGrid (k ^ 24) (o.serviceTicks η T (k ^ 24))) u ≤
      old + 100 / (k : ℝ) ^ 16 := by
  -- A comparator already supplies nonempty blocks, even without a capacity hypothesis.
  let : ∀ b, Nonempty (G.I b) := fun b ↦ by
    obtain ⟨i, _, _⟩ := exists_ne_zero_of_sum_ne_zero ((hu b).2.trans_ne one_ne_zero)
    exact ⟨i⟩
  have hk' : 0 < k := hk
  have hd := G.H.vertexDiameter_le (SampleLift.diameter G.D hk' G.ω)
  have hs (v : Updates.Point G.I) (hv : Updates.IsPoint v) (s : ↥G.S) :
      |G.slope v s| ≤ 2 * (64 / 3 * (k : ℝ) ^ 2) :=
    (G.slope_bound hv s).trans (mul_le_mul_of_nonneg_left hd (by norm_num))
  have hb := Updates.grid_service h (M := k ^ 24) (by positivity)
    (L := 2 * (64 / 3 * (k : ℝ) ^ 2)) (by positivity) hs
    (fun a ↦ Updates.payoff G.offset G.slope a u) (fun _ _ ↦ ⟨u, hu, le_rfl⟩)
  refine hb.2.2.2.2.trans ?_
  change old + 6 * τ + _ ≤ _
  rw [add_assoc, hτ, Nat.cast_pow]
  have hc : Fintype.card ↥G.S ≤ k := by
    rw [Fintype.card_coe]
    exact G.S.card_le_univ.trans hX
  exact add_le_add le_rfl (grid_budget (by exact_mod_cast hk) (by exact_mod_cast hc))

/-- Serve the distinguished row, keeping every row and the entire live set
in the new envelope. Only inventory and the scalar budget change. -/
theorem ticks_upper (h : Updates.Valid (G.game old τ η mag γ) o T)
    (hτ : τ = 1 / (k : ℝ) ^ 16) (hX : Fintype.card X ≤ k) (hk : 1 ≤ k)
    (hz : ∑ x, G.z x = (↑(∑ x, G.cap x) : ℝ) - Fintype.card R + 1) :
    Envelope.Upper G.D G.ω G.m k G.cap G.xs G.charge G.B₁ G.S
      (G.z - Transport.fraction (k ^ 24) (G.ticks o η T))
      (old + 100 / (k : ℝ) ^ 16 -
        Transport.cost (fun x y ↦ G.H.dist (G.H.leaf x) (G.H.leaf y))
          (k ^ 24) (G.xs G.r) (G.ticks o η T) / 2) := by
  have hk' : 0 < k := hk
  have hm : ∑ x, Transport.fraction (k ^ 24) (G.ticks o η T) x = 1 :=
    (Updates.onGrid_prob (M := k ^ 24) (by positivity) (G.ticks_sum o η T h.rounds)).2
  have hz' : ∑ x, (G.z - Transport.fraction (k ^ 24) (G.ticks o η T)) x =
      (↑(∑ x, G.cap x) : ℝ) - Fintype.card R := by
    simp only [Pi.sub_apply, sum_sub_distrib, hz, hm, add_sub_cancel_right]
  apply (Envelope.upper_iff_normalized hz').mpr
  rw [G.fraction_ticks, G.cost_ticks]
  intro laws f y hf hroot hy
  exact G.test_le_of_payoff_le laws f y (G.ticks_payoff h hτ hX hk) hf hroot hy

end OnlineMetricMatching.PathAllocation.SampleGame.Data
