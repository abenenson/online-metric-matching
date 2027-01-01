module

public import OnlineMetricMatching.PathAllocation.Solver.GameExpansion
public import OnlineMetricMatching.PathAllocation.Solver.GameMinimizer
public import OnlineMetricMatching.PathAllocation.Service.GameTicks
public import OnlineMetricMatching.PathAllocation.Solver.GameWitness
public import OnlineMetricMatching.PathAllocation.Service.SampleEngine
public import OnlineMetricMatching.PathAllocation.Solver.SolverCaps

/-!
# Service by the explicit sampled solver

`engine` runs the finite atom tables at the integer settings determined by the
site budget. The previous envelope and the mark enter only the proof of the
new upper bound. `run_eq` identifies the actual service for every legal call.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ConcreteEngine

open Finset SolverCaps
open SolverSettings (etaDen mag T)
open scoped Classical

variable {k : ℕ}

private theorem cap_large (hk : 1 ≤ k) : 2 ≤ U k :=
  ((by decide : 2 ≤ 1000).trans (P_large hk)).trans (P_le_U k)

/-- A positive site budget gives at least one update, even on small inputs. -/
theorem rounds_pos (hk : 1 ≤ k) : 0 < T (U k) :=
  Nat.mul_pos (Nat.pow_pos (U_pos k)) (SolverSettings.denominators_pos (cap_large hk)).2

private theorem tolerance (hk : 1 ≤ k) : 1 / (U k : ℝ) ≤ τ k := by
  have h : 0 < k := hk
  apply one_div_le_one_div_of_le (by positivity : 0 < (k : ℝ)^16)
  exact_mod_cast (pow_le_P k (n := 16) (by decide)).trans (P_le_U k)

private theorem cast_P (k : ℕ) : (P k : ℝ) = SampleRouteBounds.u k := by
  rw [P, Nat.cast_pow, Nat.cast_add, Nat.cast_one, SampleRouteBounds.u]

private theorem cap_power (k n : ℕ) : ((k : ℝ)+1)^(100*n) = (P k : ℝ)^n := by
  rw [cast_P, SampleRouteBounds.u, pow_mul]

private theorem charge_le {a : ℝ} (h : |a| ≤ ((k : ℝ)+1)^200) :
    |a| ≤ (P k : ℝ)^10 := by
  rw [← cap_power]
  exact h.trans (pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg k)) (by decide))

private theorem inventory_le {X : Type} [Fintype X] {z : X → ℝ} {m t : ℕ}
    (hm : m ≤ P k) (hz : ∀ x, 0 ≤ z x)
    (mass : ∑ x, z x = (m : ℝ) - Fintype.card (Fin (t+1)) + 1) (x : X) :
    |z x| ≤ P k := by
  rw [abs_of_nonneg (hz x)]
  refine (single_le_sum (f := z) (fun y _ ↦ hz y) (mem_univ x)).trans ?_
  rw [mass, Fintype.card_fin, Nat.cast_add_one, ← sub_sub, sub_add_cancel]
  exact (sub_le_self _ (Nat.cast_nonneg t)).trans (Nat.cast_le.mpr hm)

/-- A fixed iteration count and atom tables suffice for every nonempty live
set. Legality does not depend on any hypotheses used by the comparison. -/
def engine (X : Type) [Fintype X] [Nonempty X] [MetricSpace X] [ScanOrder X]
    (hk : 1 ≤ k) : SampleService.Engine X k where
  run G hS _ := G.ticks (G.solver hS (U k) (GameExpansion.c G) (GameExpansion.a G))
    (1 / (etaDen (U k) : ℝ)) (T (U k))
  legal G _ _ := ⟨G.ticks_sum _ _ _ (rounds_pos hk), G.ticks_support _ _ _⟩
  upper := by
    intro t G hS hcap p mark hd hb hk' bounds hX hlast hcm hm h₁ h₂ hmark hcharge hrow
      hz hzero mass prior
    have hR : Fintype.card (Fin (t+1)) ≤ ∑ x, G.cap x := by rwa [Fintype.card_fin]
    let : ∀ b, Nonempty (G.I b) := GameProduct.nonempty G.cap G.H.cell _ _ hR
    have small := hcm.trans hm
    have hc := small.trans (pow_le_P k (by decide))
    have cast {n : ℕ} (h : (n : ℝ) ≤ SampleRouteBounds.u k) : n ≤ P k :=
      Nat.cast_le.mp (h.trans_eq (cast_P k).symm)
    have hv := cast (SampleRouteBounds.card_vertex bounds G.D G.ω hX)
    have ho := cast (SampleRouteBounds.card_offer bounds (hR.trans small))
    have hx : Fintype.card X ≤ P k := by
      have hs := cast (SampleRouteBounds.card_step bounds G.D G.ω hX)
      rw [Fintype.card_sum] at hs
      exact (Nat.le_add_left _ _).trans hs
    have hr := hR.trans hc
    have blocks := blocks_le G bounds hv ho hr
    have entries := entries_le G bounds hv ho hx hr hc
    have b₁ := h₁.trans (cap_power k 14)
    have b₂ := h₂.trans (cap_power k 30)
    have hu := cap_large hk'
    have hγ := Smooth.mixLimit_range (show (2 : ℝ) ≤ U k by exact_mod_cast hu)
    have expansion := GameExpansion.expansion G p (τ k) (1 / (etaDen (U k) : ℝ))
      (mag (U k)) (Smooth.mixLimit (U k)) bounds hX hR hcm hm blocks b₁ b₂
      (inventory_le hc hz mass) (fun r x ↦ charge_le (hcharge r x)) hγ.1 hγ.2
    have eq₁ : G.B₁ = (B₁ k : ℝ) := by rw [B₁, Nat.cast_pow, b₁]
    have eq₂ : G.B₂ = (B₂ k : ℝ) := by rw [B₂, Nat.cast_pow, b₂]
    have pay₁ := penalty₁ G bounds hv ho
    have pay₂ := penalty₂ G bounds hv ho hx hr
    rw [← eq₁] at pay₁
    rw [← eq₁, ← eq₂, cast_P] at pay₂
    rw [hlast] at hrow
    have witness := G.witness hlast mark prior hd hb bounds hX hcap hcm (hcap.trans small)
      hmark hS hzero (τ_pos hk') (by rw [eq₁]; exact Nat.cast_nonneg _) pay₁ pay₂ hrow
    have valid := G.solver_valid hS (U k) (GameExpansion.c G) (GameExpansion.a G)
      expansion hu blocks entries (tolerance hk') witness
    exact G.ticks_upper valid rfl hX hk' mass

/-- The service call uses exactly the solver's rounded ticks. Neither the
capacity proof nor a choice of an old envelope enters the computation. -/
theorem run_eq {X : Type} [Fintype X] [Nonempty X] [MetricSpace X] [ScanOrder X]
    (hk : 1 ≤ k) {t : ℕ} (G : SampleGame.Data X (Fin (t+1)) (topLevel k) k)
    (hS : G.S.Nonempty) (hcap : t+1 ≤ ∑ x, G.cap x) :
    (engine X hk).run G hS hcap =
      G.ticks (G.solver hS (U k) (GameExpansion.c G) (GameExpansion.a G))
        (1 / (etaDen (U k) : ℝ)) (T (U k)) := rfl

end OnlineMetricMatching.PathAllocation.ConcreteEngine
