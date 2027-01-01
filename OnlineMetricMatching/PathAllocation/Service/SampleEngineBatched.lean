module

public import OnlineMetricMatching.PathAllocation.Service.SampleEngine
public import OnlineMetricMatching.PathAllocation.Service.BatchedPolicy
public import OnlineMetricMatching.PathAllocation.Charge.ChargeGrid

/-! `Engine.batched` reads one marked request per batch. Every row of the
service game, including the distinguished last row, comes from this prefix. -/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.SampleService

open Finset
open scoped Classical

variable {X L : Type} [Fintype X] [Nonempty X] [MetricSpace X] [Fintype L] {k t : ℕ}
  (D : SiteMetric X) (ω : Tape X (topLevel k + 1)) (v : L → X)

/-- Index of the original request responsible for a given unit of the prefix. -/
def batchIndex (k : ℕ) (j : Fin (t+1)) : Fin (t / k^8 + 1) :=
  ⟨j.val / k^8, Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt_succ j.isLt))⟩

/-- The game immediately before service of unit `t`. -/
def prefixData (t : ℕ) (y : Fin (t / k^8 + 1) → X × ℝ) (q : X → ℕ) :
    SampleGame.Data X (Fin (t+1)) (topLevel k) k where
  D := D
  ω := ω
  m := Fintype.card L * k^8
  cap x := k^8 * BatchedGame.capacity v x
  xs j := (y (batchIndex k j)).1
  r := Fin.last t
  charge j := ChargeGrid.charge D ω k (SampleTree.depth k)
    (y (batchIndex k j)).1 (y (batchIndex k j)).2
  B₁ := ((k : ℝ)+1)^(100*14)
  B₂ := ((k : ℝ)+1)^(100*30)
  S := univ.filter fun x ↦ 0 < q x
  z := Transport.fraction (k^24) q

variable (y : Fin (t / k^8 + 1) → X × ℝ) (q : X → ℕ)

theorem prefix_capacity :
    (∑ x, (prefixData D ω v t y q).cap x) = Fintype.card L * k^8 := by
  change (∑ x, k^8 * BatchedGame.capacity v x) = _
  rw [← mul_sum, BatchedGame.capacity_total, mul_comm]

theorem prefix_live (h : ∃ x, 0 < q x) : (prefixData D ω v t y q).S.Nonempty := by
  obtain ⟨x, hx⟩ := h
  exact ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩

namespace Engine
variable [ScanOrder X] (E : Engine X k)

/-- On a nonempty inventory past the horizon, spend the ticks at the
first live site. Empty inventories receive the zero vector. -/
def play (t : ℕ) (y : Fin (t / k^8 + 1) → X × ℝ) (q : X → ℕ) : X → ℕ :=
  if h : ∃ x, 0 < q x then
    if ht : t < Fintype.card L * k^8 then
      E.run (prefixData D ω v t y q) (prefix_live D ω v y q h)
        (by rw [prefix_capacity]; exact ht)
    else fun x ↦ if x = (pick h).val then k^24 else 0
  else 0

/-- Legality needs no geometric, mark or inventory size assumptions. -/
theorem play_legal (h : ∃ x, 0 < q x) :
    (∑ x, E.play D ω v t y q x) = k^24 ∧ ∀ x, 0 < E.play D ω v t y q x → 0 < q x := by
  rw [play, dite_eq_left h]
  split
  · rename_i ht
    obtain ⟨total, live⟩ := E.legal (prefixData D ω v t y q) (prefix_live D ω v y q h)
      (by rw [prefix_capacity]; exact ht)
    exact ⟨total, fun x hx ↦ (mem_filter.mp (live x hx)).2⟩
  · refine ⟨by simp, fun x hx ↦ ?_⟩
    by_cases he : x = (pick h).val
    · exact he.symm ▸ (pick h).property
    · simp [he] at hx

/-- The causal policy uses the marked history and the current pooled ticks only. -/
def batched (hk : 1 ≤ k) : BatchedGame X (X × ℝ) (k^24) (k^8) where
  hG := Nat.pow_pos hk
  hM := Nat.pow_pos hk
  play := E.play D ω v
  legal _ y q h _ := E.play_legal D ω v y q h

end Engine
end OnlineMetricMatching.PathAllocation.SampleService
