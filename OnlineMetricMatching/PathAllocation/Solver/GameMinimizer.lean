module

public import OnlineMetricMatching.PathAllocation.Rounding.EnsembleOrder
public import OnlineMetricMatching.PathAllocation.Solver.SampleGameData
public import OnlineMetricMatching.PathAllocation.Solver.SolverSettings

/-!
# First live reply and the sample game solver

`chooseReply_eq_iff` specifies both comparisons needed to resolve ties.
`solver_valid` verifies the resulting update oracle given the payoff expansion
and the pointwise service bound. Only the oracle data enter the iteration.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.SampleGame.Data

open Updates SolverSettings

variable {X R : Type} [Fintype X] [Nonempty X] [MetricSpace X] [Fintype R] [ScanOrder X]
  {n k : ℕ} (G : Data X R n k) (hS : G.S.Nonempty)

/-- A successful scan test consists of membership and the live comparisons. -/
theorem exists_live_min {α : Type} {S : Finset α} (h : S.Nonempty) (f : ↥S → ℝ) :
    ∃ x, x ∈ S ∧ ∀ hx : x ∈ S, ∀ t, f ⟨x, hx⟩ ≤ f t := by
  let := h.coe_sort
  obtain ⟨s, hs⟩ := Finite.exists_min f
  exact ⟨s.val, s.property, fun _ ↦ hs⟩

/-- At every round take the first live minimizer in the supplied site order. -/
def chooseReply (γ : ℝ) (_j : ℕ) (v : Point G.I) : ↥G.S :=
  let m := pick (exists_live_min hS (G.slope (Planes.mix γ v)))
  ⟨m.val, m.property.1⟩

/-- A scan can test membership and compare prices without computing the offset. -/
theorem chooseReply_scan (γ : ℝ) (j : ℕ) (v : Point G.I) (test : X → Bool)
    (ok : ∀ x, test x = true ↔ x ∈ G.S ∧ ∀ hx : x ∈ G.S, ∀ t,
      G.slope (Planes.mix γ v) ⟨x, hx⟩ ≤ G.slope (Planes.mix γ v) t) :
    (ScanOrder.slots X).find? test = some (G.chooseReply hS γ j v).val :=
  pick_scan (exists_live_min hS (G.slope (Planes.mix γ v))) test ok

/-- Ties are allowed only with sites later in the scan. -/
theorem chooseReply_eq_iff (γ : ℝ) (j : ℕ) (v : Point G.I) (s : ↥G.S) :
    G.chooseReply hS γ j v = s ↔
      (∀ t, G.slope (Planes.mix γ v) s ≤ G.slope (Planes.mix γ v) t) ∧
      ∀ t : ↥G.S, ScanOrder.index t.val < ScanOrder.index s.val →
        G.slope (Planes.mix γ v) s < G.slope (Planes.mix γ v) t := by
  rw [Subtype.ext_iff]
  change (pick (exists_live_min hS (G.slope (Planes.mix γ v)))).val = s.val ↔ _
  rw [pick_eq_iff]
  constructor
  · rintro ⟨⟨_, h⟩, first⟩
    refine ⟨h s.property, fun t lt ↦ lt_of_not_ge fun le ↦ first t.val lt ?_⟩
    exact ⟨t.property, fun _ u ↦ le.trans (h s.property u)⟩
  · rintro ⟨h, strict⟩
    refine ⟨⟨s.property, fun _ ↦ h⟩, ?_⟩
    rintro x lt ⟨hx, best⟩
    exact (strict ⟨x, hx⟩ lt).not_ge (best hx s)

/-- The pure minimizer works independently of all certificates and rates. -/
theorem chooseReply_minimizes (old τ η mag γ : ℝ) :
    Smooth.Minimizes (G.game old τ η mag γ) γ (G.chooseReply hS γ) :=
  fun j v _ ↦ ((G.chooseReply_eq_iff hS γ j v _).mp rfl).1

variable {J : Type} [Fintype J] (U : ℕ) (c : ↥G.S → J → ℝ) (a : ↥G.S → J → Planes.Atom G.I)

/-- The solver requires the live set, cap and atom tables only. -/
def solver : Oracle G.I ↥G.S ℝ :=
  Smooth.oracle U (Smooth.mixLimit U) (SolverSettings.D U) (SolverSettings.n U) c a
    (G.chooseReply hS (Smooth.mixLimit U))

/-- Service uses the reciprocal mixing denominator. -/
theorem solver_reply (j : ℕ) (v : Point G.I) :
    (G.solver hS U c a).reply j v = G.chooseReply hS (1 / (gammaDen U : ℝ)) j v := by
  simp only [solver, Smooth.oracle, mixLimit_eq]

/-- Evaluate the selected atoms by finite series and round once to the signed grid. -/
theorem solver_grad (j : ℕ) (v : Point G.I) (s : ↥G.S) (b) (i : G.I b) :
    (G.solver hS U c a).grad j v s b i =
      Smooth.roundUp (mag U) (SolverSettings.D U)
        (Smooth.approxGradient (c s) (a s) (1 / (gammaDen U : ℝ)) v (SolverSettings.n U) b i) := by
  simp only [solver, Smooth.oracle, limit_eq]
  rw [mixLimit_eq]

local notation "𝒪" => (G.solver hS U c a)
local notation "η" => (1 / (etaDen U : ℝ))

/-- Every entry starts at one. -/
theorem solver_initial (b) (i : G.I b) : (𝒪).weights η 0 b i = 1 := rfl

/-- The comparison and gradient calls see the same block normalization. -/
theorem solver_point (j : ℕ) (b) (i : G.I b) :
    (𝒪).point η j b i = (𝒪).weights η j b i / ∑ l, (𝒪).weights η j b l := rfl

/-- The actual action at round `j` uses the first minimum at the normalized point. -/
theorem solver_action (j : ℕ) :
    (𝒪).action η j = G.chooseReply hS (1 / (gammaDen U : ℝ)) j ((𝒪).point η j) :=
  G.solver_reply hS U c a j _

/-- An exact comparison specification for the action taken by the iterator. -/
theorem solver_action_eq_iff (j : ℕ) (s : ↥G.S) :
    (𝒪).action η j = s ↔
      let f := G.slope (Planes.mix (1 / (gammaDen U : ℝ)) ((𝒪).point η j))
      (∀ t, f s ≤ f t) ∧ ∀ t : ↥G.S, ScanOrder.index t.val < ScanOrder.index s.val →
        f s < f t := by
  rw [solver_action]
  exact G.chooseReply_eq_iff hS _ j _ s

/-- The actual gradient uses the very same action and point. -/
theorem solver_gradient (j : ℕ) (b) (i : G.I b) :
    (𝒪).gradient η j b i =
      Smooth.roundUp (mag U) (SolverSettings.D U) (Smooth.approxGradient (c ((𝒪).action η j))
        (a ((𝒪).action η j)) (1 / (gammaDen U : ℝ)) ((𝒪).point η j) (SolverSettings.n U) b i) :=
  G.solver_grad hS U c a j _ _ b i

/-- Multiplicative update at the reciprocal integer learning rate. -/
theorem solver_step (j : ℕ) (b) (i : G.I b) :
    (𝒪).weights η (j + 1) b i = (𝒪).weights η j b i * (1 + η * (𝒪).gradient η j b i) :=
  Oracle.step _ _ _ _ _

/-- Validity of the concrete solver for the pointwise bounded sample game. -/
theorem solver_valid [∀ b, Nonempty (G.I b)] {old τ : ℝ}
    (h : Smooth.Expansion (G.game old τ η (mag U) (Smooth.mixLimit U))
      U (Smooth.mixLimit U) c a)
    (hU : 2 ≤ U)
    (hb : Fintype.card (GameProduct.Block R G.H.Vertex (SampleMenu.O R n k)) ≤ U)
    (he : (∑ b, Fintype.card (G.I b)) ≤ U) (ht : 1 / (U : ℝ) ≤ τ)
    (witness : ∀ u, IsPoint u → ∃ s, G.offset u + G.slope u s ≤ old + 2 * τ) :
    Valid (G.game old τ η (mag U) (Smooth.mixLimit U)) 𝒪 (T U) :=
  Smooth.oracle_valid h (settings hU hb he ht rfl rfl) witness _
    (G.chooseReply_minimizes hS old τ η (mag U) (Smooth.mixLimit U))

end OnlineMetricMatching.PathAllocation.SampleGame.Data
