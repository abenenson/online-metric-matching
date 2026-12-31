module

public import OnlineMetricMatching.RunningTime.UniformCoins.OuterCost
public import OnlineMetricMatching.RunningTime.UniformCoins.PrivateTreeCost

/-!
# Uniform draws for the normalized matching algorithm

Two positions select the growth threshold and residue. Separate regions
supply the guide prices and private tree orders. The guide addresses may
depend on the selected nets. This single tape fixes a legal online rule
before the requests arrive, without sampling any of the proof lotteries.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime
open Finset MeasureTheory Function Filter SegmentGuides
open Scales (Space levels L ind)
open Tree.Plan (clamp)
open scoped Classical

open Online
variable {X S : Type} [MetricSpace X] [Fintype X] [Fintype S] {k n t : ℕ}
  {B : Family k X}
open Competition Offers

structure Layout (B : Family k X) (t : ℕ) where
  threshold : Fin t
  residue : Fin t
  distinct : threshold ≠ residue
  block : Set (Fin t)
  outside₁ : threshold ∉ block
  outside₂ : residue ∉ block
  guides : ∀ u σ, Coord k (B u σ) (Private k) ↪ Fin t
  inside : ∀ u σ a, guides u σ a ∈ block
  pick : PrivateTree.Picker X
  nodes : (Fin (L k+1) × Fin (L k+1) × X) ↪ Fin t
  away : ∀ a, nodes a ∉ block ∧ threshold ≠ nodes a ∧ residue ≠ nodes a

variable (hk : Space k X) (hn : ∀ u σ, Valid k u σ (B u σ)) (v : S → X)
    (G : ∀ u σ, FamilyOfRules k (B u σ) S) (D : Layout B t) (rank : PrivateTree.Ranking S)

def act (u : ℝ) (σ : Offset k) (o : World X S) (z : Tape t) :=
  redirect v hk (hn u σ) o ⟨D.nodes,D.pick⟩ rank z

def fixed (u : ℝ) (σ : Offset k) (y z : Tape t) : Rule X S :=
  act hk hn v D rank u σ (outcome (G u σ) (drawBlock (D.guides u σ) rates y)) z

def uniformRule (ω : Tape t) : Rule X S :=
  fixed hk hn v G D rank (clamp (ω D.threshold)) (offset k (clamp (ω D.residue))) ω ω

omit [MetricSpace X] [Fintype X] [Fintype S] in
lemma Layout.read (ω y z : Tape t) (i : Fin t) (hi : i ∉ D.block) (he : ∀ a, i ≠ D.nodes a) :
    splice (Set.range D.nodes) (splice D.block ω y) z i = ω i := by
  have ha : i ∉ Set.range D.nodes := by
    rintro ⟨a,ha⟩
    exact he a ha.symm
  simp [splice,ha,hi]

lemma split_tape (ω y z : Tape t) :
    uniformRule hk hn v G D rank (splice (Set.range D.nodes) (splice D.block ω y) z) =
    fixed hk hn v G D rank (clamp (ω D.threshold)) (offset k (clamp (ω D.residue))) y z := by
  rw [uniformRule,D.read ω y z _ D.outside₁ (fun a ↦ (D.away a).2.1),
    D.read ω y z _ D.outside₂ (fun a ↦ (D.away a).2.2)]
  let w := splice (Set.range D.nodes) (splice D.block ω y) z
  have he (u σ) : drawBlock (D.guides u σ) rates w = drawBlock (D.guides u σ) rates y := by
    funext a
    have h : D.guides u σ a ∉ Set.range D.nodes := by
      rintro ⟨i,hi⟩
      exact (D.away i).1 (hi.symm ▸ D.inside u σ a)
    simp only [w,drawBlock,splice,h,ite_false,D.inside,ite_true]
  unfold fixed
  rw [he]
  unfold act redirect
  apply congrArg
  apply congrArg (PrivateTree.relabel _)
  apply PrivateTree.policy_eq
  intro a
  exact ite_eq_left (Set.mem_range_self a)

variable (hm : ∀ u σ r, ObservableRule (G u σ r))
    (hg : ∀ u σ, Optimal (G u σ) hk (hn u σ) v) (s : Fin n → X) (h : n ≤ Fintype.card S)

include hm hg in
theorem fixed_cost (u : ℝ) (σ : Offset k) :
    (∫ y, ∫ z, cost v s ((fixed hk hn v G D rank u σ y z).run s h) ∂tapeLaw t ∂tapeLaw t) ≤
      comparison B v s u σ := by
  apply conditional_charge (G u σ) v s h hk (hn u σ) (hm u σ) (hg u σ) (D.guides u σ)
  exact Eventually.of_forall fun _ ↦
    ⟨integral_nonneg fun _ ↦ cost_nonneg,private_service v s h hk (hn u σ) _ ⟨D.nodes,D.pick⟩ rank⟩

include hm hg in
theorem uniform_cost (hi : Integrable
    (fun ω ↦ cost v s ((uniformRule hk hn v G D rank ω).run s h)) (tapeLaw t)) :
    (∫ ω, cost v s ((uniformRule hk hn v G D rank ω).run s h) ∂tapeLaw t) ≤
      normalizedRatio k * opt v s := by
  let a := Set.range D.nodes
  let f := fun ω ↦ cost v s ((uniformRule hk hn v G D rank ω).run s h)
  have hr := resample_integrable a hi
  rw [integrate_splice a hi]
  change (∫ ω, resample a f ω ∂tapeLaw t) ≤ _
  rw [integrate_splice D.block hr]
  apply outer_cost hk hn v s h D.threshold D.residue D.distinct (resample D.block (resample a f))
    (resample_integrable D.block hr)
    (resample_nn D.block (resample_nn a fun _ ↦ cost_nonneg))
  intro ω
  simp only [resample,f,a,split_tape]
  exact fixed_cost hk hn v G D rank hm hg s h _ _

include hm hg in
theorem uniform_lottery (ho : ObservableRule (uniformRule hk hn v G D rank)) :
    ∃ p : Algorithm X S, Represents (uniformRule hk hn v G D rank) p ∧ Competitive v p (normalizedRatio k) := by
  obtain ⟨p,hp⟩ := compressUniform _ ho
  refine ⟨p,hp,?_⟩
  intro n x h
  rw [← hp.cost_eq]
  exact uniform_cost hk hn v G D rank hm hg x h (observable_cost ho _ v x h)

end OnlineMetricMatching.RunningTime
