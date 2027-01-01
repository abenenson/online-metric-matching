module

public import OnlineMetricMatching.PathAllocation.Solver.Payoff.TreeAtoms
public import OnlineMetricMatching.PathAllocation.Solver.Payoff.MatrixAtomsBounds
public import OnlineMetricMatching.PathAllocation.Solver.Payoff.FlowAtoms
public import OnlineMetricMatching.PathAllocation.Service.Feasibility.SampleRouteBounds
public import OnlineMetricMatching.PathAllocation.Solver.Updates.SmoothOracle

/-!
# The sampled game as a sum of atoms

`value_eq` assembles the tree, matrix and route tables on the full product of
simplexes. The two penalties for violations combine with the same multiplier.
`expansion` verifies both evaluations and the numerical bounds for the smooth oracle.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.GameExpansion

open Finset Updates Planes
open scoped Classical

variable {X R : Type} [Fintype X] [Nonempty X] [MetricSpace X] [Fintype R]
  {k : ℕ} (G : SampleGame.Data X R (topLevel k) k)

/-- The order of the three tables in a single oracle evaluation. -/
abbrev Ix := TreeAtoms.Ix G ⊕ MatrixAtoms.Ix G ⊕ FlowAtoms.Ix G

/-- All weights are independent of the service reply. -/
def c (_s : ↥G.S) : Ix G → ℝ :=
  Sum.elim (TreeAtoms.c G) (Sum.elim (MatrixAtoms.c G) (FlowAtoms.c G))

/-- The service argument is used only by the first table. -/
def a (s : ↥G.S) : Ix G → Atom G.I :=
  Sum.elim (TreeAtoms.a G s) (Sum.elim (MatrixAtoms.a G) (FlowAtoms.a G))

private theorem split_value (s : ↥G.S) (u : Point G.I) :
    value (c G s) (a G s) u =
      value (TreeAtoms.c G) (TreeAtoms.a G s) u +
        (value (MatrixAtoms.c G) (MatrixAtoms.a G) u +
          value (FlowAtoms.c G) (FlowAtoms.a G) u) := by
  rw [value, Fintype.sum_sum_type, Fintype.sum_sum_type (α₁ := MatrixAtoms.Ix G)]
  rfl

private theorem combine (root tree route z charge service rows b₁ e b₂ matrix flow : ℝ) :
    root + tree - z - charge + service +
      ((-rows * b₁ * e - b₂ * matrix) + (route - b₂ * flow)) =
    root + (tree + route) - z - charge - rows * b₁ * e - b₂ * (matrix + flow) + service := by
  ring

section
variable [∀ b, Nonempty (G.I b)]

/-- Every valid product point gives the exact pure payoff, including both penalties. -/
theorem value_eq (s : ↥G.S) {u : Point G.I} (hu : IsPoint u) :
    value (c G s) (a G s) u = G.offset u + G.slope u s := by
  rw [split_value, TreeAtoms.value_eq G s hu, MatrixAtoms.value_eq G hu,
    FlowAtoms.value_eq G hu, G.offset_eq hu]
  simp only [SampleGame.Data.offsetAt, liftValue, sum_add_distrib]
  exact combine _ _ _ _ _ _ _ _ _ _ _ _

end

/-- Integer cap for the sampled geometry and individual table inputs. -/
def P (k : ℕ) : ℕ := (k + 1) ^ 100

/-- Integer cap shared with the smooth oracle. -/
def U (k : ℕ) : ℕ := P k ^ 60

private theorem cast_P (k : ℕ) : (P k : ℝ) = SampleRouteBounds.u k := by
  rw [P, Nat.cast_pow, Nat.cast_add, Nat.cast_one, SampleRouteBounds.u]

private theorem large (hk : SampleParameters.Bounds k) : 1000 ≤ P k := by
  have h : 32 ≤ k + 1 := by exact_mod_cast SampleRouteBounds.base_large hk
  exact (show 1000 ≤ 32 ^ 2 by decide).trans
    ((Nat.pow_le_pow_left h 2).trans (Nat.pow_le_pow_right (by omega) (by decide)))

private theorem length_le (hk : SampleParameters.Bounds k) (v : G.H.Vertex) :
    G.H.len v ≤ P k := by
  have ht : (4 : ℝ)^topLevel k ≤ 8 * (k : ℝ)^2 := by exact_mod_cast hk.scales.levels
  rw [cast_P]
  calc
    _ ≤ (4 : ℝ) ^ (topLevel k + 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (G.H.present v).1
    _ ≤ 2 * (64/3 * (k : ℝ)^2) := by rw [pow_succ]; linarith [sq_nonneg (k : ℝ)]
    _ ≤ _ := SampleRouteBounds.twice_diameter_le hk

private theorem count_le {p t m f : ℕ} (hp : 1000 ≤ p)
    (ht : t ≤ p ^ 10) (hm : m ≤ p ^ 10) (hf : f ≤ p ^ 10) :
    t + (m + f) ≤ p ^ 60 := by
  calc
    _ ≤ 3 * p ^ 10 := by omega
    _ ≤ p * p ^ 10 := Nat.mul_le_mul_right _ (by omega)
    _ = p ^ 11 := (pow_succ' p 10).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)

variable [∀ b, Nonempty (G.I b)]

private theorem flow_bounds (hk : SampleParameters.Bounds k) (hX : Fintype.card X ≤ k)
    (hR : Fintype.card R ≤ ∑ x, G.cap x) (hcap : ∑ x, G.cap x ≤ G.m)
    (hm : G.m ≤ k ^ 10) (h₂ : G.B₂ = (P k : ℝ) ^ 30) :
    FlowAtoms.Bounds G (P k) := by
  let μ := (GameProduct.counts (uniform G.I) uniform_valid).μ
  have cast {d : ℕ} (hd : (d : ℝ) ≤ SampleRouteBounds.u k) : d ≤ P k :=
    Nat.cast_le.mp (hd.trans_eq (cast_P k).symm)
  refine ⟨large hk, hk, hR, hcap, ?_, cast (SampleRouteBounds.card_vertex hk G.D G.ω hX),
    cast (SampleRouteBounds.card_offer hk (hR.trans (hcap.trans hm))),
    cast (SampleRouteBounds.card_step hk G.D G.ω hX),
    (SampleRouteBounds.delta_inv hk).trans_eq (cast_P k).symm,
    fun e o ↦ (SampleRouteBounds.weight_mem G.D G.ω G.xs μ G.S e.val o).2,
    fun e o ho ↦ (SampleRouteBounds.weight_inv G.D G.ω G.xs μ G.S hk e.val o ho).trans_eq
      (cast_P k).symm,
    fun e i ↦ (SampleRouteBounds.step_le G.D G.ω G.xs μ G.S hk e.val
      (FlowAtoms.height G e) i).trans_eq (cast_P k).symm, ?_⟩
  · exact hm.trans ((Nat.pow_le_pow_left (Nat.le_succ k) 10).trans
      (Nat.pow_le_pow_right (by omega) (by decide)))
  · rw [h₂]
    exact ⟨by positivity, le_rfl⟩

/-- The two game evaluations use the same finite table. All geometric bounds
follow from the sampled tree and the size of the prefix. -/
theorem expansion (old τ η mag γ : ℝ) (hk : SampleParameters.Bounds k)
    (hX : Fintype.card X ≤ k) (hR : Fintype.card R ≤ ∑ x, G.cap x)
    (hcap : ∑ x, G.cap x ≤ G.m) (hm : G.m ≤ k ^ 10)
    (hblocks : Fintype.card (GameProduct.Block R G.H.Vertex (SampleMenu.O R (topLevel k) k)) ≤ U k)
    (h₁ : G.B₁ = (P k : ℝ) ^ 14) (h₂ : G.B₂ = (P k : ℝ) ^ 30)
    (hz : ∀ x, |G.z x| ≤ P k) (hcharge : ∀ r x, |G.charge r x| ≤ (P k : ℝ) ^ 10)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    Smooth.Expansion (G.game old τ η mag γ) (U k : ℝ) γ (c G) (a G) := by
  refine ⟨fun s ↦ ?_, fun s _ hu ↦ (value_eq G s hu).symm,
    fun s _ hu ↦ (value_eq G s (mix_valid hγ.le hγ1 hu)).symm⟩
  have hf := flow_bounds G hk hX hR hcap hm h₂
  have hp := hf.large
  have hp1 : 1 ≤ P k := le_trans (by decide) hp
  have hu : (P k : ℝ) ^ 60 ≤ (U k : ℝ) := by rw [U, Nat.cast_pow]
  have htotal := hcap.trans hf.size
  have hr := hR.trans htotal
  have hx : Fintype.card X ≤ P k := by
    have hs := hf.steps
    rw [Fintype.card_sum] at hs
    exact (Nat.le_add_left _ _).trans hs
  refine ⟨?_, Nat.cast_le.mpr hblocks, Nat.cast_le.mpr ?_, ?_, ?_, ?_⟩
  · have h : 2 ≤ U k := (le_trans (by decide : 2 ≤ 1000) hp).trans
      (le_self_pow₀ hp1 (by decide : 60 ≠ 0))
    exact_mod_cast h
  · rw [Fintype.card_sum, Fintype.card_sum (α := MatrixAtoms.Ix G)]
    exact count_le hp (TreeAtoms.card_le G hp hf.size hf.vertices hx hr)
      (MatrixAtoms.card_le G hp htotal hr hx hf.vertices) (FlowAtoms.card_le G hf)
  · intro j
    have hw : c G s j ∈ Set.Icc 0 ((P k : ℝ) ^ 50) := by
      rcases j with j | j | j
      · exact TreeAtoms.weight_mem G hp hk (length_le G hk) j
      · exact MatrixAtoms.c_mem G hp hr (by rw [h₁]; exact ⟨by positivity, le_rfl⟩) hf.penalty j
      · exact FlowAtoms.c_mem G hf j
    have h : 1 ≤ (P k : ℝ) := by exact_mod_cast hp1
    exact ⟨hw.1, hw.2.trans ((pow_le_pow_right₀ h (by decide : 50 ≤ 60)).trans hu)⟩
  · rintro (j | j | j)
    · exact TreeAtoms.valid G s hk j
    · exact MatrixAtoms.valid G j
    · exact FlowAtoms.valid G j
  · rintro (j | j | j)
    · refine TreeAtoms.capped G s hp hu htotal
        ((SampleRouteBounds.beta_inv hk).trans_eq (cast_P k).symm) ?_ hz hcharge j
      exact fun v w ↦ ((SampleRouteBounds.dist_le hk G.D G.ω v w).trans
        (SampleRouteBounds.diameter_le hk)).trans_eq (cast_P k).symm
    · exact MatrixAtoms.capped G hp htotal hr hx hu j
    · exact FlowAtoms.capped G hf hu j

end OnlineMetricMatching.PathAllocation.GameExpansion
