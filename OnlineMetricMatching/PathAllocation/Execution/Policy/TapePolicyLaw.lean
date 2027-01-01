module

public import OnlineMetricMatching.PathAllocation.Execution.Policy.TapePolicyLocal
public import OnlineMetricMatching.PathAllocation.Execution.Randomness.FiniteCoins
public import OnlineMetricMatching.PathAllocation.Transfer.TapePolicyIdeal

/-!
# An observable rule on the component tape

`large` runs the two services on disjoint regions of the cached tape and
repairs their physical output. `small` uses the same repair in label order.
`large_law` absorbs the tape error on full positive inputs, then removes both
restrictions and transfers from integral distances without changing the rule.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.TapePolicy

open RunningTime TwoPass Finset MeasureTheory
open scoped Classical BigOperators

variable {X S : Type} [Fintype S] {k T e : ℕ} {C : ℝ}

/-- Observable output and the exact joint law on rules, with its cost guarantee. -/
def LawBound [MetricSpace X] (v : S → X) (G : RunningTime.Tape T → Rule X S) (R : ℝ) :=
  ObservableRule G ∧ ∃ p : Algorithm X S, Represents G p ∧ Competitive v p R

variable (v : S → X) (f : S ≃ Fin (Fintype.card S))

/-- Virtual labels in the given order, repaired on every tape. -/
def small (_ : RunningTime.Tape T) : Rule X S := repair v f (chronological X f)

private lemma map_repair {G : RunningTime.Tape T → Rule X S} {p : Algorithm X S}
    (h : Represents G p) :
    Represents (fun ω ↦ repair v f (G ω)) (p.map (repair v f)) :=
  fun F ↦ h (fun r ↦ F (repair v f r))

theorem small_law [MetricSpace X] {N : ℕ} (hm : Fintype.card S ≤ k)
    (g : Geometry X k) (h : k ≤ N) :
    LawBound v (small (T := T) v f) ((N : ℝ) ^ 3) := by
  let q : Algorithm X S := ⟨Unit, fun _ ↦ 1, fun _ ↦ zero_le_one, by simp,
    fun _ ↦ chronological X f⟩
  have rep : Represents (fun _ : RunningTime.Tape T ↦ chronological X f) q := by
    intro F
    simp [q, Lottery.mean]
  refine ⟨?_, _, map_repair v f rep,
    competitive_repair v f (initial_range hm g (Or.inl h) v q)⟩
  intro n x hn i a
  by_cases h : (repair v f (chronological X f)).run x hn i = a <;> simp [small, h]

variable [Fintype X] (hk : 1 ≤ k) (hn : Fintype.card X ≤ k) (ht : (k + 1)^29 ≤ T)
  (sites : Fin (Fintype.card X) ≃ X) (σ : Seed X k → Rule (X × ℝ) S) (M : Marker X S)

/-- The first draw determines marks. Only the second service supplies virtual labels. -/
def virtualRule (hk : 1 ≤ k) (hn : Fintype.card X ≤ k) (ht : (k + 1)^29 ≤ T)
    (sites : Fin (Fintype.card X) ≃ X) (σ : Seed X k → Rule (X × ℝ) S)
    (M : Marker X S) (ω : RunningTime.Tape T) : Rule X S :=
  let d := FiniteCoins.draw hk hn (FiniteCoins.levels_le hk) ht sites ω
  compose k M (σ (d 0)) (σ (d 1))

/-- The large-component tape rule uses the caller's enumeration and numbering. -/
def large (hk : 1 ≤ k) (hn : Fintype.card X ≤ k) (ht : (k + 1)^29 ≤ T)
    (v : S → X) (f : S ≃ Fin (Fintype.card S)) (sites : Fin (Fintype.card X) ≃ X)
    (σ : Seed X k → Rule (X × ℝ) S) (M : Marker X S) (ω : RunningTime.Tape T) : Rule X S :=
  repair v f (virtualRule hk hn ht sites σ M ω)

theorem observable_large : ObservableRule (large hk hn ht v f sites σ M) :=
  FiniteCoins.observable hk hn (FiniteCoins.levels_le hk) ht sites
    (fun d ↦ repair v f (compose k M (σ (d 0)) (σ (d 1))))

variable [MetricSpace X]

/-- The error of eight is paid only after fixing a full positive input. -/
theorem virtual_full (hm : Fintype.card S ≤ k) (g : Geometry X k) (hC : 0 ≤ C)
    (hp : Primitive k e C v (ideal hk σ)) (hM : MarkBounds k C v M)
    (hs : L k ^ e ≤ K₀ k ^ 3) {p : Algorithm X S}
    (hrep : Represents (virtualRule hk hn ht sites σ M) p) :
    FullPositive v p ((TwoPass.factor C e + 8) * TwoPass.star k * ell k ^ (e + 1)) := by
  intro x hx
  let : NeZero k := ⟨Nat.ne_of_gt hk⟩
  let F (a b : Seed X k) := cost v x ((compose k M (σ a) (σ b)).run x le_rfl)
  have h := FiniteCoins.iterated_le hk hn (FiniteCoins.levels_le hk) ht sites F
    (fun _ _ ↦ cost_nonneg) (fun _ _ ↦ g.cost_cap hm (Or.inl le_rfl) v x _)
  have hq := fullPositive hk hm g hC hp hM hs x hx
  unfold ideal at hq
  rw [expected_uniform] at hq
  rw [← hrep.cost_eq]
  apply h.trans
  have h1 := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (scales hk).star_one (one_le_pow₀ (n := e + 1) (scales hk).ell_one)) (g.one_le_opt le_rfl hx)
  apply (add_le_add_left hq 8).trans
  linarith

omit [Fintype X] in
/-- The cap is inactive under the supplied diameter bound. Rounding costs
a factor of two only on the comparison and preserves every label. -/
theorem transfer (g : Geometry X k) {p : Algorithm X S} {R : ℝ} (hR : 0 ≤ R)
    (hp : @Competitive X S (rounded X hk) _ v p R) : Competitive v p (2 * R) := by
  rw [← one_mul (2 : ℝ)]
  refine competitive_of_rounded hk zero_le_one hR ?_ hp
  intro x y h
  obtain ⟨hl, hu⟩ := g x y h
  dsimp only
  rw [one_mul, min_eq_left hu]
  exact ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one dist_nonneg).le.trans (by linarith)⟩

/-- Exact representation of the repaired rule on the original sites and labels.
Compress the virtual rule once and apply the same repair to every draw. -/
theorem large_law (hm : Fintype.card S ≤ k) (g : Geometry X k) (hC : 0 ≤ C)
    (hp : Estimates hk e C v σ M) (hs : L k ^ e ≤ K₀ k ^ 3) :
    LawBound v (large hk hn ht v f sites σ M)
      (2 * ((TwoPass.factor C e + 8) * TwoPass.star k * ell k ^ (e + 1))) := by
  have obs : ObservableRule (virtualRule hk hn ht sites σ M) :=
    FiniteCoins.observable hk hn (FiniteCoins.levels_le hk) ht sites
      (fun d ↦ compose k M (σ (d 0)) (σ (d 1)))
  obtain ⟨q, hq⟩ := compressUniform _ obs
  have hf := @virtual_full X S _ k T e C v _ hk hn ht sites σ M (rounded X hk)
    hm (rounded_geometry hk g).1 hC hp.1 hp.2 hs q hq
  refine ⟨observable_large v f hk hn ht sites σ M, _, map_repair v f hq, ?_⟩
  apply transfer v hk g
  · have hu := (scales hk).star_one
    have hl := (scales hk).ell_one
    unfold TwoPass.factor
    positivity
  · exact @competitive_repair X S _ v f (rounded X hk) q _ hf

end OnlineMetricMatching.PathAllocation.TapePolicy
