module

public import OnlineMetricMatching.PathAllocation.Execution.Policy.Driver
public import OnlineMetricMatching.PathAllocation.Transfer.Reduction

/-!
# From a normalized component policy to both matching bounds

`bounds_of_normalizedPolicy` reduces both matching targets to a single command
and a finite lottery representing its rule on each normalized component.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation

section Matching

open Function RunningTime RunningTime.Doubling RunningTime.RAM

/-- One tape rule for all feasible prefixes of a numbered normalized component.
The command must realize it even on null tapes. The cost estimate concerns the
finite lottery representing that very rule, including histories with zero optimum. -/
def NormalizedPolicy (k T : ℕ) (cmd : Cmd) (B : ℕ) (R : ℝ) : Prop :=
  ∀ {Y S : Type} [MetricSpace Y] [Fintype Y] [Fintype S] (v : S → Y),
    Surjective v → 0 < Fintype.card S → Fintype.card S ≤ k →
    (∀ x y : Y, x ≠ y → 1 ≤ dist x y ∧ dist x y ≤ (k : ℝ) ^ 2) →
    ∀ f : S ≃ Fin (Fintype.card S), ∃ G : Tape T → Rule Y S,
      Plays v f k cmd B G ∧ ObservableRule G ∧
      ∃ p : Algorithm Y S, Represents G p ∧ Competitive v p R

variable {k T B : ℕ} {cmd : Cmd} {R : ℝ}

/-- Replay uses the integral of the realized rule with the same local ratio. -/
theorem NormalizedPolicy.componentPolicy (h : NormalizedPolicy k T cmd B R) :
    ComponentPolicy k T cmd B R := by
  intro Y S _ _ _ v hv hn hk hd f
  obtain ⟨G, play, obs, p, rep, hc⟩ := h v hv hn hk hd f
  refine ⟨G, play, obs, ?_⟩
  intro n x hx
  rw [rep.cost_eq]
  exact hc x hx

/-- The cost reduction also asks for zero copies. There the sole feasible
history has zero cost, so a deterministic lottery suffices without running the command. -/
theorem NormalizedPolicy.integerNormalized (h : NormalizedPolicy k T cmd B R) :
    IntegerNormalized k R := by
  intro Y S _ _ _ v hv hk hd
  let _ := Fintype.ofFinite Y
  rcases Nat.eq_zero_or_pos (Fintype.card S) with hz | hn
  · let : IsEmpty S := Fintype.card_eq_zero_iff.mp hz
    let : LinearOrder S := LinearOrder.ofSubsingleton
    let r := orderedRule Y S
    refine ⟨⟨Unit, fun _ ↦ 1, fun _ ↦ zero_le_one, by simp, fun _ ↦ r⟩, ?_⟩
    intro x hx
    have hzero : cost v x (r.run x le_rfl) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ isEmptyElim (r.run x le_rfl i)
    exact (hx.not_ge ((opt_le (r.legal x le_rfl)).trans_eq hzero)).elim
  obtain ⟨_, _, _, p, _, hc⟩ := h v hv hn hk
    (fun x y hxy ↦ ⟨(hd x y hxy).1, (hd x y hxy).2.1⟩) (Fintype.equivFin S)
  exact ⟨p, fun x _ ↦ hc x le_rfl⟩

/-- A uniform command and clock give both targets. For the lottery reduction
we may fix the shortest admissible tape, while replay uses its full time budget. -/
theorem bounds_of_normalizedPolicy (policy : Cmd) (clock : ℕ → ℕ)
    (hp : Poly clock) {C : ℝ} (hC : 1 ≤ C)
    (localBound : ∀ k T : ℕ, 1 ≤ k → (k + 1) ^ 29 ≤ T →
      NormalizedPolicy k T policy (clock k)
        (C * (10 + Real.log k) * (1 + Real.log (10 + Real.log k)) ^ logLogPower)) :
    MatchingBound ∧ PolynomialMatchingBound := by
  constructor
  · exact matchingBound_of_integer
      ⟨C, hC, fun k hk ↦ NormalizedPolicy.integerNormalized (localBound k _ hk le_rfl)⟩
  exact polynomialMatchingBound_of_componentPolicy policy clock hp (zero_le_one.trans hC)
    fun k T hk ht ↦ NormalizedPolicy.componentPolicy (localBound k T hk ht)

end Matching

end OnlineMetricMatching.PathAllocation
