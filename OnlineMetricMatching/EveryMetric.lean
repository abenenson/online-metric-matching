module

public import OnlineMetricMatching.MatchingBound
public import OnlineMetricMatching.RunningTime.PolynomialTime

/-!
# Online matching in every metric space

For one history the copies and requests span a finite subspace. The program
returns the same transcript there, so its output labels define a single rule
on the ambient space. The finite lottery bound follows separately by reducing
to occupied sites before applying the guide estimates.
-/

public section
namespace OnlineMetricMatching.EveryMetric

open RunningTime MeasureTheory

variable {X : Type} [MetricSpace X] {k n T : ℕ} {P : Program} {v : Fin k → X}
  {ω : Tape T} {ratio : ℝ}

/-- Passing to a subspace preserves every queried distance, hence the state
and all answers, including any failure. -/
private lemma run_subspace {s : Set X} (w : Fin k → s) (x : Fin n → s) :
    P.run w ω x = P.run (fun i ↦ (w i : X)) ω (fun i ↦ (x i : X)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Program.run, Program.run, ih (Fin.tail x)]
    rfl

/-- The program determines the matching of a prefix even when the two
runs are analyzed in different finite subspaces. -/
private lemma tail_eq {x : Fin n → X} {y : X} {a : Fin n → Fin k}
    {b : Fin (n + 1) → Fin k} {s t : State}
    (ha : P.run v ω x = some (s, fun i ↦ (a i).val))
    (hb : P.run v ω (push y x) = some (t, fun i ↦ (b i).val)) :
    Fin.tail b = a := by
  rw [Program.run, show Fin.tail (push y x) = x from Fin.tail_cons _ _, ha] at hb
  cases he : P.arrive v ω y s with
  | none => simp [he] at hb
  | some u =>
    simp [he] at hb
    funext i
    apply Fin.ext
    exact (congrFun hb.2 i.succ).symm

/-- A fixed history needs only the finite set of copies and requests. The
subspace metric computes exactly the same objective for every assignment,
so the offline optimum and all the probability statements transfer too. -/
private lemma history
    (h : ∀ (Y : Type) [MetricSpace Y] [Finite Y] (w : Fin k → Y), Solves P w T ratio)
    (v : Fin k → X) (x : Fin n → X) (hn : n ≤ Fintype.card (Fin k)) :
    ∃ a : Tape T → Fin n → Fin k,
      (∀ ω, Function.Injective (a ω)) ∧
      (∀ ω, ∃ s : State, P.run v ω x = some (s, fun i ↦ (a ω i).val) ∧ s.ticks ≤ T) ∧
      (∀ i, Measurable fun ω ↦ (a ω i).val) ∧
      Integrable (fun ω ↦ cost v x (a ω)) (tapeLaw T) ∧
      (∫ ω, cost v x (a ω) ∂tapeLaw T) ≤ ratio * opt v x := by
  let s := Set.range v ∪ Set.range x
  let : Finite s := ((Set.finite_range v).union (Set.finite_range x)).to_subtype
  let w : Fin k → s := fun i ↦ ⟨v i, Or.inl ⟨i, rfl⟩⟩
  let z : Fin n → s := fun i ↦ ⟨x i, Or.inr ⟨i, rfl⟩⟩
  obtain ⟨R, hr, hc⟩ := h s w
  refine ⟨fun ω ↦ (R ω).run z hn, fun ω ↦ (R ω).legal z hn, ?_, hc z hn⟩
  intro ω
  obtain ⟨t, ht, htick⟩ := hr ω z hn
  exact ⟨t, (run_subspace w z).symm.trans ht, htick⟩

/-- The finite-space guarantee for a fixed program extends to the ambient
space with exactly the same time budget and ratio. -/
private lemma solves
    (h : ∀ (Y : Type) [MetricSpace Y] [Finite Y] (w : Fin k → Y), Solves P w T ratio)
    (v : Fin k → X) : Solves P v T ratio := by
  choose a ha using fun (m : ℕ) (z : Fin m → X) hn ↦ history h v z hn
  let R (ω : Tape T) : Rule X (Fin k) :=
    { run := fun x hn ↦ a _ x hn ω
      legal := fun x hn ↦ (ha _ x hn).1 ω
      past := fun x y hn ↦ by
        obtain ⟨s, hs, _⟩ := (ha _ x (Nat.le_of_succ_le hn)).2.1 ω
        obtain ⟨t, ht, _⟩ := (ha _ (push y x) hn).2.1 ω
        exact tail_eq hs ht }
  exact ⟨R, fun ω _ x hn ↦ (ha _ x hn).2.1 ω, fun {_} x hn ↦ (ha _ x hn).2.2⟩

/-- One program and one set of constants work for all metric spaces. -/
theorem polynomialMatchingBound :
    ∃ (P : RunningTime.Program) (A d : ℕ) (C : ℝ), 0 < C ∧
    ∀ (X : Type) [MetricSpace X] (k : ℕ), 1 ≤ k →
      ∀ v : Fin k → X, RunningTime.Solves P v (A * (k + 1) ^ d)
        (C * (10 + Real.log k) ^ (4 / 3 : ℝ) * (1 + Real.log (10 + Real.log k)) ^ 11) := by
  obtain ⟨Q, A, d, C, hC, h⟩ := RunningTime.polynomialMatchingBound
  refine ⟨Q, A, d, C, hC, ?_⟩
  intro Y _ b hb w
  exact solves (fun Z _ _ ↦ h Z b hb) w

/-- A single finite lottery per placement suffices for all feasible histories,
even when the set of possible requests is infinite. -/
theorem matchingBound :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : Type) [MetricSpace X] (k : ℕ), 1 ≤ k →
      ∀ v : Fin k → X, ∃ p : Algorithm X (Fin k),
        Competitive v p (C * (10 + Real.log k) ^ (4 / 3 : ℝ) *
          (1 + Real.log (10 + Real.log k)) ^ 11) := by
  refine ⟨10 ^ 57, by positivity, ?_⟩
  intro Y _ b hb w
  obtain ⟨C, E, h⟩ := guide_estimates b
  exact SegmentGuides.Online.explicit_ratio hb h w

/-- info: 'OnlineMetricMatching.EveryMetric.polynomialMatchingBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms polynomialMatchingBound

/-- info: 'OnlineMetricMatching.EveryMetric.matchingBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms matchingBound

end OnlineMetricMatching.EveryMetric
