module

public import OnlineMetricMatching.PathAllocation.Execution.Policy.ArrayPolicy
public import OnlineMetricMatching.PathAllocation.Execution.Randomness.FairTape
public import OnlineMetricMatching.PathAllocation.Execution.Language.LocalClearPolicy

/-!
# Replay and scalar checks for a cleaned component policy

`bounds_clean` and `fair_bounds_clean` use the same label repair, copy-out and sweep.
The depth is arbitrary for replay. For a sweep covering the entire workspace, apply
`exists_clean_depth` to `budget_poly`. The logical part of that call is covered by
`final_safety` and `final_checks` on the original normalized input.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayPolicy

open LocalArrays TwoPass TapePolicy RunningTime RunningTime.RAM
open RunningTime.Doubling (LocalInput respondCmd)
open scoped Classical BigOperators

variable {c : Stmt} {B : ℕ → ℕ}

/-- Copy the repaired labels before clearing real scratch. -/
def cleanPolicy (c : Stmt) (d : ℕ) : Cmd := (command c).cleaned 8 d

/-- Include the dispatch and all iterations of the sweep. -/
def cleanClock (c : Stmt) (d : ℕ) (B : ℕ → ℕ) :=
  (command c).cleanedClock 8 d (budget B)

/-- The sweep depth is fixed independently of the input size. -/
theorem cleanClock_poly (c : Stmt) (d : ℕ) (hp : Poly B) : Poly (cleanClock c d B) :=
  (command c).cleanedClock_poly 8 d (budget_poly hp)

variable {X S : Type} [MetricSpace X] [Fintype X] [Fintype S] {k T n : ℕ}

/-- The same logical execution supplies both safety for simulation and labels for replay. -/
private theorem final_spec [Nonempty X] (h : Large c B) (hk : 1 ≤ k) (ht : (k+1)^29 ≤ T)
    (v : S → X) (hv : Function.Surjective v) (hm : 0 < Fintype.card S)
    (hs : Fintype.card S ≤ k) (g : Geometry X k) (f : S ≃ Fin (Fintype.card S))
    (D : SiteMetric X) (hd : ∀ x y, (rounded X hk).dist x y = (D.dist x y : ℝ))
    (hb : ∀ x y, D.dist x y ≤ k^2) (ω : RunningTime.Tape T)
    (x : Fin n → X) (hn : n ≤ Fintype.card S) (u : Input) (desc : u.Describes v f k ω x)
    (a : Mem) :
    let p := if cutoff ≤ k then
        virtualRule hk ((Fintype.card_le_of_surjective v hv).trans hs) ht
          (ArraySites.enum f hv) (sigma hk v hv f D) (marker hk v f) ω
      else chronological X f
    (command c).Safe u (budget B k) a ∧ ∀ i : Fin n,
      ((command c).run u a).nat (8 + i.rev.val) = (f ((repair v f p).run x hn i)).val := by
  intro p
  have room : ArrayFinalLabels.budget k ≤ budget B k := Nat.le_add_left _ _
  have hc : cutoff ≤ budget B k := (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have one : 1 ≤ budget B k := by unfold ArrayFinalLabels.budget at room; omega
  have tr : Transcript (if cutoff ≤ k then c else ordered) u (budget B k) f p x hn := by
    by_cases ge : cutoff ≤ k
    · simp only [p, ge, ↓reduceIte]
      intro m
      exact h k T hk ht (cutoff_spec ge) v hv hm hs g f D hd hb ω x hn u desc m _
        ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    simp only [p, ge, ↓reduceIte]
    exact ordered_spec f x hn hs desc.rows room
  obtain ⟨safe, ans⟩ := switch_spec desc.size hc one tr a
  obtain ⟨ok, packed⟩ := ArrayFinalLabels.spec p desc hn hs room ans
  rw [command, Stmt.Safe, Stmt.run]
  exact ⟨⟨safe, ok⟩, packed⟩

/-- Every sweep depth realizes the repaired service on every tape. -/
theorem implementation_clean (h : Large c B) (d : ℕ) :
    Implementation cutoff 12 EngineSupply.constant (cleanPolicy c d) (cleanClock c d B) := by
  intro k T hk ht X S _ _ _ v hv hm hs g f
  let : Nonempty X := (Fintype.card_pos_iff.mp hm).map v
  obtain ⟨D, hd, hb, _⟩ := CostBridge.rounded_siteMetric hk g
  let sites := ArraySites.enum f hv
  let σ := sigma hk v hv f D
  let M := marker hk v f
  have hx := (Fintype.card_le_of_surjective v hv).trans hs
  have play := Stmt.cleaned_plays (command c) 8 d (budget B)
    (v := v) (f := f)
    (G := fun ω ↦ repair v f (if cutoff ≤ k then virtualRule hk hx ht sites σ M ω
      else chronological X f)) hs
    (fun ω {_} x hn u desc ↦ final_spec h hk ht v hv hm hs g f D hd hb ω x hn u desc)
  split
  · rename_i lt
    simp only [ite_eq_right (not_le.mpr lt)] at play
    exact play
  rename_i ge
  have lower := le_of_not_gt ge
  simp only [ite_eq_left lower] at play
  exact ⟨sites, σ, M, estimates hk v hv f D g (cutoff_spec lower) hm hs hd hb, play⟩

private theorem constant_nonneg : 0 ≤ EngineSupply.constant :=
  (by norm_num : (0 : ℝ) ≤ 4).trans EngineSupply.four_le_constant

/-- A common cost coefficient on all normalized components, even without a clock bound. -/
theorem cost_clean (h : Large c B) (d : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ k T : ℕ, 1 ≤ k → (k + 1)^29 ≤ T →
      NormalizedPolicy k T (cleanPolicy c d) (cleanClock c d B k)
        (C * TwoPass.star k * ell k ^ logLogPower) :=
  TapePolicy.normalizedPolicy constant_nonneg (implementation_clean h d)

/-- The finite lottery bound requires no polynomial address estimate. -/
theorem matchingBound_clean (h : Large c B) (d : ℕ) : MatchingBound := by
  obtain ⟨C, hC, localBound⟩ := cost_clean h d
  exact matchingBound_of_integer
    ⟨C, hC, fun k hk ↦ NormalizedPolicy.integerNormalized (localBound k _ hk le_rfl)⟩

/-- The finite lottery and the polynomial real RAM guarantees. -/
theorem bounds_clean (h : Large c B) (hp : Poly B) (d : ℕ) :
    MatchingBound ∧ PolynomialMatchingBound :=
  TapePolicy.bounds (cleanClock_poly c d hp) constant_nonneg (implementation_clean h d)

/-- Fair words and real tapes use the same driver, time bound and cost coefficient. -/
theorem fair_bounds_clean (h : Large c B) (hp : Poly B) (d : ℕ) :
    ∃ (A e : ℕ) (C : ℝ), 0 < C ∧
      ∀ (Y : Type) [MetricSpace Y] (k : ℕ), 1 ≤ k → ∀ v : Fin k → Y,
        let P := driver 29 40 (respondCmd (cleanPolicy c d))
        let T := A * (k + 1)^e
        let ratio := C * (10 + Real.log k) * (1 + Real.log (10 + Real.log k)) ^ logLogPower
        Solves P v T ratio ∧ ∃ R : (Fin T → Fin 2) → Rule Y (Fin k),
          (∀ w, Realizes P v (FairTape.embed w) (R w)) ∧
          ∀ {m : ℕ} (x : Fin m → Y) (hn : m ≤ Fintype.card (Fin k)),
            (𝔼 w, cost v x ((R w).run x hn)) ≤ ratio * opt v x :=
  FairTape.bounds (cleanClock_poly c d hp) constant_nonneg (implementation_clean h d)

/-- The premises of `Large` with just the scalar obligations of the virtual command.
Checks apply to the pre-state of each operation reached on this input. -/
def GoodChecks (Q : ℕ → ScalarChecks) (c : Stmt) (B : ℕ → ℕ) : Prop :=
  ∀ (k T : ℕ) (hk : 1 ≤ k), (k+1)^29 ≤ T → SampleParameters.Bounds k →
    ∀ {X S : Type} [MetricSpace X] [Fintype X] [Nonempty X] [Fintype S]
      (v : S → X), Function.Surjective v → 1 ≤ Fintype.card S →
      Fintype.card S ≤ k → Geometry X k →
      ∀ (f : S ≃ Fin (Fintype.card S)) (D : SiteMetric X),
        (∀ x y, (rounded X hk).dist x y = (D.dist x y : ℝ)) →
        (∀ x y, D.dist x y ≤ k^2) →
        ∀ (ω : RunningTime.Tape T) {n : ℕ} (x : Fin n → X), n ≤ Fintype.card S →
          ∀ u : Input, u.Describes v f k ω x → ∀ (a : Mem) (b : ℕ), B k ≤ b →
            c.checks (Q k) u a

/-- Safety includes dispatch, the selected virtual computation and physical label repair. -/
theorem final_safety (h : Large c B) (hk : 1 ≤ k) (ht : (k+1)^29 ≤ T)
    (v : S → X) (hv : Function.Surjective v) (hm : 0 < Fintype.card S)
    (hs : Fintype.card S ≤ k) (g : Geometry X k) (f : S ≃ Fin (Fintype.card S))
    (p : Ports k T) (x : Fin n → X) (hn : n ≤ Fintype.card S) (s : State)
    (hi : LocalInput v f k p.tape x s) :
    (command c).Safe (input s) (budget B k) (scratch s) := by
  let : Nonempty X := (Fintype.card_pos_iff.mp hm).map v
  obtain ⟨D, hd, hb, _⟩ := CostBridge.rounded_siteMetric hk g
  exact (final_spec h hk ht v hv hm hs g f D hd hb p.tape x hn _ (describes hi) (scratch s)).1

/-- The surrounding operations may be checked uniformly in memory. Only the large
branch needs the normalized geometry and the contents of the tape cache. -/
theorem final_checks (Q : ℕ → ScalarChecks) (h : GoodChecks Q c B)
    (hk : 1 ≤ k) (ht : (k+1)^29 ≤ T)
    (v : S → X) (hv : Function.Surjective v) (hm : 0 < Fintype.card S)
    (hs : Fintype.card S ≤ k) (g : Geometry X k) (f : S ≃ Fin (Fintype.card S))
    (p : Ports k T) (x : Fin n → X) (hn : n ≤ Fintype.card S) (s : State)
    (hi : LocalInput v f k p.tape x s)
    (ho : ∀ a, ordered.checks (Q k) (input s) a)
    (h₀ : ∀ a, (Q k).nat (input s) a (.direct 0) (.lit cutoff))
    (h₁ : ∀ a, (Q k).nat (input s) a (.direct 1) .size)
    (hg : ∀ a, (Q k).branch (input s) a (.natLE 0 1))
    (hf : ∀ a, ArrayFinalLabels.cmd.checks (Q k) (input s) a) :
    (command c).checks (Q k) (input s) (scratch s) := by
  rw [command, Stmt.checks]
  refine ⟨?_, hf _⟩
  simp only [switch, Stmt.checks, Stmt.run, Addr.get, N.eval]
  refine ⟨h₀ _, h₁ _, hg _, ?_, fun _ ↦ ho _⟩
  intro test
  have ge : cutoff ≤ k := by
    simpa [Guard.holds, Mem.putN, input, hi.size] using test
  let : Nonempty X := (Fintype.card_pos_iff.mp hm).map v
  obtain ⟨D, hd, hb, _⟩ := CostBridge.rounded_siteMetric hk g
  exact h k T hk ht (cutoff_spec ge) v hv hm hs g f D hd hb p.tape x hn _ (describes hi)
    _ (B k) le_rfl

end OnlineMetricMatching.PathAllocation.ArrayPolicy
