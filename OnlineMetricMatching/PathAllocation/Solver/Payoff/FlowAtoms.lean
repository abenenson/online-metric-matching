module

public import OnlineMetricMatching.PathAllocation.Solver.Payoff.FlowAtomsValue
import Mathlib.Tactic.GCongr

/-!
# Size and smoothness of the routed atoms

The range estimates use only valid observations. The total visible mass
of an offer bounds every one of its terminal contributions, even when
neither family of margins is feasible.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.FlowAtoms

open Finset Updates Planes AffineTests
open SampleTree (depth)
open SampleParameters (beta delta rho)
open SampleMenu (O)
open scoped Classical

variable {X R : Type} [Fintype X] [Nonempty X] [MetricSpace X] [Fintype R]
  {n k : ℕ} (G : SampleGame.Data X R n k)

variable {P : ℕ} {U : ℝ}

/-- The numerical inputs used by the routed part of the game. The weight
and paid length fields are independent of the choice of common law. -/
structure Bounds (P : ℕ) : Prop where
  large : 1000 ≤ P
  params : SampleParameters.Bounds k
  rows : Fintype.card R ≤ ∑ x, G.cap x
  cap : ∑ x, G.cap x ≤ G.m
  size : G.m ≤ P
  vertices : Fintype.card G.H.Vertex ≤ P
  offers : Fintype.card (O R n k) ≤ P
  steps : Fintype.card (G.H.Vertex ⊕ X) ≤ P
  delta_inv : (delta k)⁻¹ ≤ P
  weight : ∀ e : Edge G, ∀ o, ((fixed G).routes e.val).weight o ≤ 1
  weight_inv : ∀ e : Edge G, ∀ o, 0 < ((fixed G).routes e.val).weight o →
    (((fixed G).routes e.val).weight o)⁻¹ ≤ P
  paid : ∀ e : Edge G, ∀ i, |step G e.val i| ≤ P
  penalty : G.B₂ ∈ Set.Icc 0 ((P : ℝ) ^ 30)

theorem weight_eq (e : Edge G) (o : O R n k) :
    ((fixed G).routes e.val).weight o =
      (SampleMenu.offers G.D G.ω k (depth k) G.xs e.val (height G e)).weight o := by
  simp only [fixed, state, RouteTree.state, RouteTree.routes, SampleMenu.treeOffers,
    SampleMenu.treeOffersBy, height G e, ↓reduceDIte]

theorem weight_nonneg (e : Edge G) (o : O R n k) :
    0 ≤ ((fixed G).routes e.val).weight o := by
  rw [weight_eq]
  exact (SampleMenu.offers G.D G.ω k (depth k) G.xs e.val (height G e)).nonneg o

theorem price_mem {u : Point G.I} (hu : IsPoint u) (v : G.H.Vertex) (i : G.H.Vertex ⊕ X) :
    price G v i u ∈ priceRange := by
  unfold price fixed state
  exact G.H.signPrice_fits _ _ _ _ (GameProduct.sign_prob hu) i

theorem valid [∀ b, Nonempty (G.I b)] (j : Ix G) : (a G j).Valid := by
  rcases j with ⟨e, ⟨o,i⟩ | m⟩
  · refine ⟨SampleParameters.delta_pos k, (SampleParameters.delta_le k).trans (by norm_num),
      fun u hu ↦ ⟨?_, ?_⟩⟩
    · exact scaled_sum_mem (I := G.I) (.route e.val o) (mask G e.val o i)
        (mul_nonneg (by norm_num) (weight_nonneg G e o)) hu
    · rw [(price_affine G e.val i).eval_canonical hu]
      exact price_mem G hu _ _
  · trivial

theorem card_le (h : Bounds G P) : Fintype.card (Ix G) ≤ P ^ 10 := by
  have hp : 3 ≤ P := le_trans (by decide) h.large
  have he : Fintype.card (Edge G) ≤ P := by
    rw [Fintype.card_coe]
    exact (card_le_univ _).trans h.vertices
  have hs : Fintype.card (Slot G) ≤ P ^ 3 := by
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod]
    calc
      _ ≤ P * P + (P + P) := Nat.add_le_add (Nat.mul_le_mul h.offers h.steps)
        (Nat.add_le_add h.offers h.vertices)
      _ ≤ P ^ 3 := by nlinarith [Nat.mul_le_mul_right (P * P) hp]
  rw [Fintype.card_prod]
  calc
    _ ≤ P * P ^ 3 := Nat.mul_le_mul he hs
    _ = P ^ 4 := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)

private theorem factor_mem (h : SampleParameters.Bounds k) (v : G.H.Vertex) :
    factor G v ∈ Set.Icc 0 8 := by
  have hb : beta k ≤ 1 := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
    (one_le_pow₀ (show (1:ℝ) ≤ SampleTree.L k by linarith [h.large]) (n := 5))
    |>.trans (by norm_num)
  exact ⟨mul_nonneg (mul_nonneg (by norm_num) h.lift.beta.le) (pow_nonneg h.lift.rho.le _),
    (mul_le_of_le_one_right (mul_nonneg (by norm_num) h.lift.beta.le)
      (pow_le_one₀ h.lift.rho.le h.unit)).trans (mul_le_of_le_one_right (by norm_num) hb)⟩

theorem c_mem (h : Bounds G P) (j : Ix G) : c G j ∈ Set.Icc 0 ((P : ℝ) ^ 50) := by
  have hp : (1000 : ℝ) ≤ P := by exact_mod_cast h.large
  have hp' : (1 : ℝ) ≤ P := by linarith
  rcases j with ⟨e, ⟨o,i⟩ | m⟩
  · have hl : 0 < ((fixed G).routes e.val).len i := by
      cases i with
      | inl w => exact G.H.len_pos w
      | inr x => exact G.H.len_pos (G.H.terminal (depth k) e.val x)
    have hs : 0 ≤ step G e.val i :=
      (mul_pos (liftCoeff_pos h.params.lift.delta h.params.lift.lt_one _) hl).le
    have hf := factor_mem G h.params e.val
    refine ⟨mul_nonneg hf.1 hs, ?_⟩
    calc
      factor G e.val * step G e.val i ≤ (P : ℝ) * P :=
        mul_le_mul (hf.2.trans (by linarith)) (le_of_abs_le (h.paid e i)) hs (by positivity)
      _ ≤ _ := by rw [← sq]; exact pow_le_pow_right₀ hp' (by decide)
  · exact ⟨h.penalty.1, h.penalty.2.trans (pow_le_pow_right₀ hp' (by decide))⟩

variable {u : Point G.I}

private theorem row_mem (h : Bounds G P) (hu : IsPoint u) (e : Edge G) (o : O R n k) :
    (∑ t, through G e.val o t u) ∈ Set.Icc (0:ℝ) 2 := by
  have hw := mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (weight_nonneg G e o)
  exact ⟨sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦
    FlowCoordinates.nonneg (GameProduct.flow_point hu) hw _ _,
    (FlowCoordinates.total_le (GameProduct.flow_point hu) hw).trans
      (mul_le_of_le_one_right (by norm_num) (h.weight e o))⟩

private theorem supply_mem (h : Bounds G P) (hu : IsPoint u) (e : Edge G) (o : O R n k) :
    supply G o e u ∈ Set.Icc (0:ℝ) 2 := by
  have hw := h.weight e o
  rw [weight_eq] at hw
  let F := SampleMenu.offers G.D G.ω k (depth k) G.xs e.val (height G e)
  exact ⟨mul_nonneg (mul_nonneg (by norm_num) (F.nonneg o)) (sum_nonneg fun x _ ↦
      mul_nonneg ((hu (.common (F.row o))).1 x) (mark_nn _)),
    (SampleMenu.supply_le G.D G.ω k (depth k) G.xs e.val (height G e)
      (GameProduct.counts u hu).μ o).trans (mul_le_of_le_one_right (by norm_num) hw)⟩

private theorem column_mem (h : Bounds G P) (hu : IsPoint u) (e : Edge G) (t : G.H.Vertex) :
    (∑ o, through G e.val o t u) ∈ Set.Icc (0:ℝ) (2 * P) := by
  have hn (o : O R n k) (d : G.H.Vertex) : 0 ≤ through G e.val o d u :=
    sum_nonneg fun _ _ ↦ FlowCoordinates.nonneg (GameProduct.flow_point hu)
      (mul_nonneg (by norm_num) (weight_nonneg G e o)) _ _
  refine ⟨sum_nonneg fun o _ ↦ hn o t, ?_⟩
  calc
    _ ≤ ∑ _ : O R n k, (2:ℝ) := sum_le_sum fun o _ ↦
      (single_le_sum (fun d _ ↦ hn o d) (mem_univ t)).trans (row_mem G h hu e o).2
    _ ≤ _ := by
      rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h.offers) (by norm_num)

theorem margin_bound (h : Bounds G P) (hu : IsPoint u) (e : Edge G)
    (j : O R n k ⊕ G.H.Vertex) : |margin G e j u| ≤ 2 * P := by
  have hp : (1000 : ℝ) ≤ P := by exact_mod_cast h.large
  cases j with
  | inl o =>
    obtain ⟨h₀,h₁⟩ := row_mem G h hu e o
    obtain ⟨h₂,h₃⟩ := supply_mem G h hu e o
    rw [margin, abs_le]
    constructor <;> linarith
  | inr t =>
    obtain ⟨h₀,h₁⟩ := column_mem G h hu e t
    have hm : demand G t u ∈ Set.Icc (0:ℝ) P := by
      rw [demand_eq G t hu]
      have hb := (GameProduct.counts u hu).mean_mem (base G) h.rows h.cap t
      exact ⟨hb.1, hb.2.trans (Nat.cast_le.mpr (h.cap.trans h.size))⟩
    rw [margin, abs_le]
    constructor <;> linarith [hm.1, hm.2]

private theorem route_card (h : Bounds G P) (e : Edge G) (o : O R n k) :
    (Fintype.card (G.I (.route e.val o)) : ℝ) ≤ (P:ℝ)^3 := by
  change (Fintype.card (Option (G.H.Vertex × G.H.Vertex)) : ℝ) ≤ _
  rw [Fintype.card_option, Fintype.card_prod]
  have hp : 2 ≤ P := le_trans (by decide) h.large
  have hc : Fintype.card G.H.Vertex * Fintype.card G.H.Vertex + 1 ≤ P ^ 3 := by
    refine (Nat.add_le_add_right (Nat.mul_le_mul h.vertices h.vertices) 1).trans ?_
    nlinarith [Nat.mul_le_mul_right (P * P) hp]
  exact_mod_cast hc

variable [∀ b, Nonempty (G.I b)]

private theorem small (h : Bounds G P) (hU : (P:ℝ)^60 ≤ U) {F : Point G.I → ℝ}
    (hf : ∀ u, IsPoint u → |F u| ≤ 2 * P) : Smooth.Small U (canonical F) := by
  have hp : (1000 : ℝ) ≤ P := by exact_mod_cast h.large
  intro b j
  calc
    _ ≤ 2 * (2 * P : ℝ) := small_canonical hf b j
    _ ≤ (P:ℝ)^2 := by nlinarith
    _ ≤ U := (pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ P) (by decide : 2 ≤ 60)).trans hU

theorem capped (h : Bounds G P) (hU : (P:ℝ)^60 ≤ U) (j : Ix G) :
    Smooth.Capped U (a G j) := by
  have hp : (1000 : ℝ) ≤ P := by exact_mod_cast h.large
  have hp' : (1 : ℝ) ≤ P := by linarith
  have hpu : (P:ℝ) ≤ U := (le_self_pow₀ hp' (by decide : 60 ≠ 0)).trans hU
  rcases j with ⟨e, ⟨o,i⟩ | m⟩
  · have hw := h.weight e o
    have hn := weight_nonneg G e o
    refine ⟨h.delta_inv.trans hpu, hw.trans (hp'.trans hpu),
      fun ho ↦ (h.weight_inv e o ho).trans hpu, small G h hU ?_, small G h hU ?_, ?_⟩
    · intro u hu
      have hr := scaled_sum_mem (I := G.I) (.route e.val o) (mask G e.val o i)
        (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hn) hu
      change (canonical (pathMass G e.val o i)).eval u ∈ _ at hr
      rw [(pathMass_affine G e.val o i).eval_canonical hu] at hr
      rw [abs_of_nonneg hr.1]
      exact hr.2.trans (mul_le_mul_of_nonneg_left (hw.trans hp') (by norm_num))
    · intro u hu
      exact (abs_le.mpr (price_mem G hu e.val i)).trans (by linarith)
    · refine separated_route_sum (I := G.I) (.route e.val o) (mask G e.val o i) hn ?_
      intro ho
      calc
        _ ≤ (P:ℝ)^3 * P := mul_le_mul (route_card G h e o) (h.weight_inv e o ho)
          (inv_nonneg.mpr hn) (by positivity)
        _ = (P:ℝ)^4 := by ring
        _ ≤ U := (pow_le_pow_right₀ hp' (by decide : 4 ≤ 60)).trans hU
  · exact small G h hU (fun _ hu ↦ margin_bound G h hu e m)

end OnlineMetricMatching.PathAllocation.FlowAtoms
