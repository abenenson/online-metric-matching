module

public import OnlineMetricMatching.PathAllocation.Statement
public import OnlineMetricMatching.RunningTime.ReplayCommands.ResponseTime

/-!
# A uniform program from one component command

`ComponentPolicy` specifies the local computation on a normalized metric.
`ComponentPolicy.solves` gives the replay guarantee for any nonnegative ratio.
`polynomialMatchingBound_of_componentPolicy` specializes it to the path allocation bound.

All calls read the same cached tape. We choose the rule for each budget and component
before seeing the tape, then use its marginal cost bound. No step requires independent calls.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation

open Finset Function Local MeasureTheory RunningTime
open RunningTime.Doubling RunningTime.RAM
open scoped Classical

/-- One numbered component with between one and `k` copies. The command gets the real
distance table with nonzero entries in `[1, k²]`. The same rule on a given tape must
implement every feasible prefix, including on tapes of probability zero. `Plays` uses
the original cache of `(k+1)^29` draws, stride `(k+1)^40` and scratch pointer in cell 31.
Only coordinate events need measurability, since labels and histories are finite. -/
def ComponentPolicy (k T : ℕ) (cmd : Cmd) (B : ℕ) (R : ℝ) : Prop :=
  ∀ {Y S : Type} [MetricSpace Y] [Fintype Y] [Fintype S] (v : S → Y),
    Surjective v → 0 < Fintype.card S → Fintype.card S ≤ k →
    (∀ x y : Y, x ≠ y → 1 ≤ dist x y ∧ dist x y ≤ (k : ℝ) ^ 2) →
    ∀ f : S ≃ Fin (Fintype.card S), ∃ G : Tape T → Rule Y S,
      Plays v f k cmd B G ∧ ObservableRule G ∧
      ∀ {n : ℕ} (x : Fin n → Y) (hx : n ≤ Fintype.card S),
        (∫ ω, cost v x ((G ω).run x hx) ∂tapeLaw T) ≤ R * opt v x

variable {k T B : ℕ} {cmd : Cmd} {R : ℝ} {X : Type} [MetricSpace X]

private lemma ComponentPolicy.cell (h : ComponentPolicy k T cmd B R) (hk : 1 ≤ k)
    (hR : 0 ≤ R) [Fintype X] {v : Fin k → X} (hv : Surjective v)
    (b : Budgets v) (c : Part X b.val) :
    ∃ G : Tape T → Rule (Point (Fin k) c) (Index v c), ObservableRule G ∧
      (∀ {n : ℕ} (x : Fin n → Point (Fin k) c) (hx : n ≤ Fintype.card (Index v c)),
        (∫ ω, cost (supply v c) x ((G ω).run x hx) ∂tapeLaw T) ≤ R * opt (supply v c) x) ∧
      ∀ (p : Ports k T), 0 < b.val → ∀ e : Numbering v c, 0 < Fintype.card (Index v c) →
        ∀ {n : ℕ} (x : Fin n → Point (Fin k) c)
          (hx : n ≤ Fintype.card (Index v c)) (s : State), PolicyInput 29 40 p.tape e x s →
          Exec p cmd s B (fun t ↦ PolicyFrame s t ∧
            ∀ r, t.nat (s.nat 88 + r.rev.val) = (e ((G p.tape).run x hx r)).val) := by
  by_cases he : 0 < b.val ∧ 0 < Fintype.card (Index v c)
  · let Y := Point (Fin k) c
    let _ : Fintype Y := Fintype.ofFinite _
    let e : Numbering v c := (monoEquivOfFin _ rfl).symm
    have hs : Surjective (supply v c) := by
      intro x
      obtain ⟨i, hi⟩ := hv x.point
      exact ⟨⟨i, by rw [hi]; exact x.inside⟩, Cell.ext_point hi⟩
    have hS : Fintype.card (Index v c) ≤ k := by
      simpa only [Fintype.card_fin] using
        Fintype.card_le_of_injective _ (Subtype.val_injective (p := fun i ↦ label b.val (v i) = c))
    have hu : 0 < b.val / (k : ℝ) := div_pos he.1 (by positivity)
    have hd (x y : Y) (hne : x ≠ y) :
        1 ≤ dist x y / (b.val / k) ∧ dist x y / (b.val / k) ≤ (k : ℝ) ^ 2 := by
      rw [le_div_iff₀ hu, one_mul, div_le_iff₀ hu]
      simpa only [Fintype.card_fin] using
        aspect (Fintype.card_le_of_surjective v hv) he.1 x y hne
    obtain ⟨G, hG, hm, hc⟩ := @h Y _ (rescaled Y hu) _ _ (supply v c) hs he.2 hS hd e.toEquiv
    obtain ⟨P, hp⟩ := compressUniform G hm
    have hP : Competitive (supply v c) P R := by
      apply transfer _ hu
      intro n x hx
      let _ : MetricSpace Y := rescaled Y hu
      rw [← hp.cost_eq]
      exact hc x hx
    refine ⟨G, hm, fun x hx ↦ ?_, ?_⟩
    · rw [hp.cost_eq]
      exact hP x hx
    · intro p _ f _ n x hx s hi
      rw [Subsingleton.elim f e] at hi ⊢
      let _ : MetricSpace Y := rescaled Y hu
      exact hG p x hx s
        ⟨hi.toReady, hi.scratch, hi.copies, hi.rows, hi.pointers, hi.requests, hi.metric⟩
  -- With no labels every feasible history is empty. At zero budget every site coincides.
  refine ⟨fun _ ↦ orderedRule _ _, fun _ _ _ _ ↦ MeasurableSet.const _, ?_,
    fun _ hp _ hn ↦ (he ⟨hp, hn⟩).elim⟩
  intro n x hx
  have hz (a : Fin n → Index v c) : cost (supply v c) x a = 0 := by
    apply sum_eq_zero
    intro i _
    have hb : b.val = 0 := le_antisymm
      (not_lt.mp fun hp ↦ he ⟨hp, (Nat.zero_lt_of_lt i.isLt).trans_le hx⟩) (current_nonneg b)
    have hd := component_diameter (current_nonneg b)
      ((x i).inside.trans (supply v c (a i)).inside.symm)
    conv_rhs at hd => rw [hb, mul_zero]
    exact dist_eq_zero.mpr (Cell.ext_point (dist_eq_zero.mp (le_antisymm hd dist_nonneg)))
  simp only [hz, integral_zero]
  exact mul_nonneg hR (opt_nonneg hx)

/-- Projection, doubling and replay with an arbitrary nonnegative local cost factor.
The total budget covers the cache and the clock on every tape. -/
theorem ComponentPolicy.solves (h : ComponentPolicy k T cmd B R) (hk : 1 ≤ k)
    (hR : 0 ≤ R) (ht : (k + 1) ^ 29 ≤ T) (hw : total k 29 40 (responseTime k B) ≤ T)
    [Finite X] (v : Fin k → X) :
    Solves (driver 29 40 (respondCmd cmd)) v T (1 + 24 * R) := by
  let _ := Fintype.ofFinite (Set.range v)
  have hv : Surjective (sites v) := by
    rintro ⟨_, i, rfl⟩
    exact ⟨i, rfl⟩
  choose G hm hb he using h.cell hk hR hv
  let F : Tape T → Doubling.Family (sites v) := fun ω b c ↦ G b c ω
  have ho : ObservableComponents F := hm
  have hc : Marginals F R := hb
  apply replay_solves v hk hR ho.ordered hc.ordered
  intro ω
  apply driver_realizes v ω _ _ ht hw (fun x hn ↦ Persistent v hk (F ω) 29 40 ω x hn)
  · intro x _ s hs
    exact Persistent.init hk (F ω) (fun _ _ ↦ rfl) hs x
  · intro n x y hn s hs
    have hp : PolicySpec (request v ω y) cmd (F ω) 29 40 B :=
      fun b hpos c ↦ he b c (request v ω y) hpos
    have step := respond_spec k T cmd B v hk (F ω) (request v ω y) y
      (fun _ _ ↦ rfl) rfl hp x hn _ hs.receive rfl
    exact step.post fun _ q ↦ ⟨q.1.tick, q.2⟩

/-- A single command and polynomial local clock suffice for all placements and lengths.
A local constant `C` gives the global constant `1 + 24 * C`. -/
theorem polynomialMatchingBound_of_componentPolicy (policy : Cmd) (clock : ℕ → ℕ)
    (hp : Poly clock) {C : ℝ} (hC : 0 ≤ C)
    (localBound : ∀ k T : ℕ, 1 ≤ k → (k + 1) ^ 29 ≤ T →
      ComponentPolicy k T policy (clock k)
        (C * (10 + Real.log k) * (1 + Real.log (10 + Real.log k)) ^ logLogPower)) :
    PolynomialMatchingBound := by
  obtain ⟨A, d, hd⟩ := driver_budget (responseTime_poly hp) 29 40
  apply polynomialMatchingBound_of_finite
  refine ⟨driver 29 40 (respondCmd policy), A, d, 1 + 24 * C, by positivity, ?_⟩
  intro Y _ _ k hk v
  obtain ⟨ht, hw⟩ := hd k
  have hl := Real.log_nonneg (show (1 : ℝ) ≤ k by exact_mod_cast hk)
  have hK : 1 ≤ 10 + Real.log k := by linarith
  have hL : 1 ≤ 1 + Real.log (10 + Real.log k) :=
    le_add_of_nonneg_right (Real.log_nonneg hK)
  have hfactor := one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ (n := logLogPower) hL)
  obtain ⟨G, hr, hc⟩ := ComponentPolicy.solves (localBound k _ hk ht) hk (by positivity) ht hw v
  refine ⟨G, hr, ?_⟩
  intro n x hx
  obtain ⟨hm, hi, he⟩ := hc x hx
  refine ⟨hm, hi, he.trans (mul_le_mul_of_nonneg_right ?_ (opt_nonneg hx))⟩
  rw [mul_assoc (1 + 24 * C), add_mul 1, one_mul, mul_assoc 24, mul_assoc C]
  exact add_le_add hfactor le_rfl

end OnlineMetricMatching.PathAllocation
