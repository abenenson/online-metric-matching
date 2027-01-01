module

public import OnlineMetricMatching.PathAllocation.Coverage.SampleMenuTable

/-! Unique dyadic names and the row-charge level of an actual sampled partition. -/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.SampleMenu
open Finset
open scoped Classical BigOperators
open SampleTree (H K budgetTape exponents cellData)
open OfferBudget (level level_pos dyad dyad_pos below radii nearWeight farWeight splitAt)

variable {X : Type} [Fintype X] [MetricSpace X] {n : ℕ}
  (D : SiteMetric X) (ω : Tape X (n+1)) (k J : ℕ) (x : X) (i : Fin (n+1))


def InBin {k : ℕ} (a : B k) (d : ℝ) := lo a ≤ d ∧ d < 2*lo a

theorem unique_bin {k : ℕ} {a b : B k} {d : ℝ} (ha : InBin a d) (hb : InBin b d) : a = b := by
  apply Subtype.ext
  rcases lt_trichotomy a.val b.val with h | h | h
  · exact ((ha.2.trans_le ((OfferBudget.dyad_gap h).trans hb.1)).false).elim
  · exact h
  · exact ((hb.2.trans_le ((OfferBudget.dyad_gap h).trans ha.1)).false).elim

def bins (y : X) : Option (B k) :=
  if h : ∃ a : B k, InBin a (dist x y) then some h.choose else none

omit [Fintype X] in
theorem bins_some (y : X) (a : B k) : bins k x y = some a ↔ InBin a (dist x y) := by
  unfold bins
  split
  · rename_i h
    rw [Option.some.injEq]
    exact ⟨fun he => he ▸ h.choose_spec, fun ha => unique_bin h.choose_spec ha⟩
  · rename_i h
    exact ⟨by simp, fun ha => (h ⟨a,ha⟩).elim⟩

variable (hd : ∀ x y, dist x y = (D.dist x y : ℝ)) (hb : ∀ x y, D.dist x y ≤ k^2)

omit [Fintype X] in
include hd hb in
theorem bin_positive {y : X} (hy : 0 < dist x y) :
    ∃ a : B k, bins k x y = some a ∧ InBin a (dist x y) := by
  have hl : 1 ≤ dist x y := by
    rw [hd] at hy ⊢
    exact_mod_cast (show 0 < D.dist x y by exact_mod_cast hy)
  have hu : dist x y ≤ 16*(k : ℝ)^12 := by
    rw [hd]
    have hk : 0 < k := by
      by_contra! he
      have hz : k = 0 := by omega
      have h := hb x y
      rw [hd] at hy
      simp [hz] at h
      simp [h] at hy
    have hp : k^2 ≤ k^12 := Nat.pow_le_pow_right hk (by decide)
    exact_mod_cast (show D.dist x y ≤ 16*k^12 by have := hb x y; omega)
  obtain ⟨h,hm,hs⟩ := SampleTree.bin k hl hu
  exact ⟨⟨h,hm⟩,(bins_some k x y _).mpr hs,hs⟩

omit [Fintype X] in
include hd hb in
theorem bins_none (y : X) : bins k x y = none ↔ dist x y = 0 := by
  constructor
  · intro he
    by_contra hn
    obtain ⟨a,ha,_⟩ := bin_positive D k x hd hb (lt_of_le_of_ne dist_nonneg (Ne.symm hn))
    rw [he] at ha
    contradiction
  · intro he
    unfold bins
    split
    · rename_i h
      obtain ⟨a,ha⟩ := h
      exact ((lo_pos a).not_ge (ha.1.trans_eq he)).elim
    · rfl

structure Ref where
  val : (H D ω).Vertex → ℝ
  nn : ∀ v, 0 ≤ val v
  total : ∑ v, val v ≤ 1
  pos : ∀ y, 0 < val ((H D ω).node i.val y)

def lev (ref : Ref D ω i) : RowCharge.Level X (H D ω).Vertex (B k) (Choice n k)
    x (bins k x) (5 * J) where
  r := level i
  radius := (level_pos i).le
  cell := (H D ω).node i.val
  localBin y he := by
    have h := dist_eq_zero.mp ((bins_none D k x hd hb y).mp he)
    rw [h]
  weight := weight D ω k J x i
  budget := budget D ω k J x i
  nn := weight_nn D ω k J x i
  large := large D ω k J x i
  limit := limit D ω k J x i
  ref := ref.val
  ref_nn := ref.nn
  ref_sum := ref.total
  ref_pos := ref.pos

include hd hb in
theorem lev_F (ref : ∀ i, Ref D ω i) (a : B k) :
    ∑ i, (lev D ω k J x i hd hb (ref i)).F a =
      OfferBudget.F (budgetTape D (n+1)) x (exponents k) J (K k) (lo a) ω :=
  total_budget D ω k J x a

end OnlineMetricMatching.PathAllocation.SampleMenu
