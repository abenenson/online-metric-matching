module

public import OnlineMetricMatching.RunningTime.UniformCoins.TapeBlocks
public import OnlineMetricMatching.Redirection.FiniteLotteries

/-!
# A single finite law of observable outputs

One tape specifies decisions on all histories simultaneously. Compression
is used only for integrating a measurable table. The resulting lottery
preserves every observable of the table, including costs on arbitrary
finite metric spaces with requests away from the server sites.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime
open MeasureTheory Real Set
open Tree.Plan (clamp)
open scoped Classical

variable {X S Ω : Type} [Fintype S] [MeasurableSpace Ω] {T k : ℕ}

def ObservableRule (G : Ω → Rule X S) :=
  ∀ {n : ℕ} (x : Fin n → X) (h : n ≤ Fintype.card S) (i : Fin n) (a : S),
    MeasurableSet {ω | (G ω).run x h i = a}

theorem observable_cost [MetricSpace X] {G : Ω → Rule X S} (hG : ObservableRule G)
    (μ : Measure Ω) [IsFiniteMeasure μ] (v : S → X)
    {n : ℕ} (x : Fin n → X) (h : n ≤ Fintype.card S) :
    Integrable (fun ω ↦ cost v x ((G ω).run x h)) μ := by
  apply integrable_finsetSum
  intro i _
  have he : (fun ω ↦ dist (x i) (v ((G ω).run x h i))) =
      fun ω ↦ ∑ a : S, {z | (G z).run x h i = a}.indicator (fun _ ↦ dist (x i) (v a)) ω := by
    funext ω
    simp [Set.indicator]
  rw [he]
  exact integrable_finsetSum _ fun a _ ↦ (integrable_const _).indicator (hG x h i a)

def Represents (G : Tape T → Rule X S) (p : Algorithm X S) :=
  ∀ f : Rule X S → ℝ, p.mean f = ∫ ω, f (G ω) ∂tapeLaw T

theorem compressUniform [Finite X] (G : Tape T → Rule X S) (hG : ObservableRule G) :
    ∃ p : Algorithm X S, Represents G p := by
  let _ := Fintype.ofFinite X
  let J := Σ n : Fin (Fintype.card S + 1), (Fin n.val → X) × Fin n.val × S
  let Q := fun (a : J) (ω : Tape T) ↦
    (G ω).run a.2.1 (Nat.le_of_lt_succ a.1.isLt) a.2.2.1 = a.2.2.2
  obtain ⟨P,hP⟩ := Redirection.compress (tapeLaw T) Q
    (fun a ↦ hG a.2.1 _ _ _) (fun _ ↦ True) (Filter.Eventually.of_forall fun _ ↦ trivial)
  refine ⟨⟨P.Coin,P.prob,P.nonneg,P.total,fun i ↦ G (P.draw i).val⟩,fun f ↦
    hP (fun ω ↦ f (G ω)) ?_⟩
  intro ω z _ _ he
  have hh : @(G ω).run = @(G z).run := by
    funext n x h i
    exact (he ⟨⟨n,Nat.lt_succ_of_le h⟩,x,i,(G z).run x h i⟩).mpr rfl
  apply congrArg f
  generalize G ω = a, G z = b at hh ⊢
  cases a; cases b; congr

theorem Represents.cost_eq [MetricSpace X] {G : Tape T → Rule X S} {p : Algorithm X S}
    (hp : Represents G p) (v : S → X) {n : ℕ} (x : Fin n → X) (h : n ≤ Fintype.card S) :
    (∫ ω, cost v x ((G ω).run x h) ∂tapeLaw T) = expected v p x h :=
  (hp (fun a ↦ cost v x (a.run x h))).symm

theorem solves_of_lottery [MetricSpace X] {P : Program} {v : Fin k → X}
    {G : Tape T → Rule X (Fin k)} {p : Algorithm X (Fin k)} {C : ℝ}
    (hr : ∀ ω, Realizes P v ω (G ω)) (hm : ObservableRule G)
    (hp : Represents G p) (hc : Competitive v p C) : Solves P v T C := by
  refine ⟨G,hr,fun x h ↦ ⟨?_,observable_cost hm _ v x h,?_⟩⟩
  · intro i
    apply measurable_to_countable'
    intro a
    by_cases ha : a < k
    · simpa [Set.preimage,Fin.ext_iff] using hm x h i ⟨a,ha⟩
    have he : (fun ω ↦ ((G ω).run x h i).val) ⁻¹' {a} = ∅ := by
      ext ω
      simp only [mem_preimage,mem_singleton_iff,notMem_empty,iff_false]
      exact fun e ↦ ha (e ▸ ((G ω).run x h i).isLt)
    rw [he]
    exact MeasurableSet.empty
  rw [hp.cost_eq]
  exact hc x h

end OnlineMetricMatching.RunningTime
