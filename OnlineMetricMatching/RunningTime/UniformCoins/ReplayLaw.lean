module

public import OnlineMetricMatching.RunningTime.UniformCoins.SharedTape
public import OnlineMetricMatching.RunningTime.DoublingReplay

/-!
# From component marginals to general metric replay

Couple all component policies on the same tape. A single finite table
preserves all their answers and hence the entire doubling replay. Component
expectations suffice, with no independence across components or budgets.
Projection by the nearest copy allows requests outside the server sites.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime
open Finset MeasureTheory Function Filter SegmentGuides
open Scales (Space levels L ind)
open Tree.Plan (clamp)
open scoped Classical

namespace Doubling
open Local

variable {X S : Type} [MetricSpace X] [Fintype S] {t k : ℕ} {v : S → X} {C : ℝ}

def ObservableComponents (F : Tape t → Family v) :=
  ∀ b c, ObservableRule (fun ω ↦ F ω b c)

def Marginals (F : Tape t → Family v) (C : ℝ) :=
  ∀ b c, ∀ {n : ℕ} (x : Fin n → Point S c) (h : n ≤ Fintype.card (Index v c)),
    (∫ ω, cost (supply v c) x ((F ω b c).run x h) ∂tapeLaw t) ≤ C * opt (supply v c) x

abbrev Query (v : S → X) :=
  Σ b : Budgets v, Σ c : Part X b.val, Σ n : Fin (Fintype.card (Index v c) + 1),
    (Fin n.val → Point S c) × Fin n.val × Index v c

def test (a : Query v) (p : Family v) :=
  (p a.1 a.2.1).run a.2.2.2.1 (Nat.le_of_lt_succ a.2.2.1.isLt) a.2.2.2.2.1 = a.2.2.2.2.2

lemma answers_eq {p q : Family v} (he : ∀ a, test a p ↔ test a q) : p = q := by
  funext b c
  have hh : @(p b c).run = @(q b c).run := by
    funext n x h i
    exact (he ⟨b,c,⟨n,Nat.lt_succ_of_le h⟩,x,i,(q b c).run x h i⟩).mpr rfl
  generalize p b c = a, q b c = d at hh ⊢
  cases a; cases d; congr

lemma joint_law [Finite X] {F : Tape t → Family v} (hm : ObservableComponents F) :
    ∃ p : Lottery (Family v), ∀ f : Family v → ℝ, p.mean f = ∫ ω, f (F ω) ∂tapeLaw t := by
  have : Finite (Budgets v) := by unfold Budgets; infer_instance
  let _ := Fintype.ofFinite (Query v)
  obtain ⟨P,hP⟩ := Redirection.compress (tapeLaw t) (fun a ω ↦ test a (F ω))
    (fun a ↦ hm a.1 a.2.1 _ _ _ _) (fun _ ↦ True) (Eventually.of_forall fun _ ↦ trivial)
  exact ⟨P.map (fun ω ↦ F ω.val),fun f ↦ hP (fun ω ↦ f (F ω))
    fun _ _ _ _ he ↦ congrArg f (answers_eq he)⟩

theorem policy_law [Finite X] {F : Tape t → Family v} (hc : 0 ≤ C)
    (hm : ObservableComponents F) (hb : Marginals F C) :
    ∃ p : Lottery (Family v), PolicyBound p C ∧
      ∀ f : Family v → ℝ, p.mean f = ∫ ω, f (F ω) ∂tapeLaw t := by
  obtain ⟨p,hp⟩ := joint_law hm
  refine ⟨p,?_,hp⟩
  intro b n x h he
  let _ := Fintype.ofFinite (Part X b.val)
  apply (p.mono fun r ↦ sum_play x h he (r b)).trans
  rw [Lottery.mean_sum]
  apply le_trans (b := ∑ c : Part X b.val, C * opt (supply v c) (input S x c))
  · apply sum_le_sum
    intro c _
    rw [hp]
    exact hb b c _ _
  rw [← mul_sum]
  linarith [mul_le_mul_of_nonneg_left (sum_opt x h he) hc]

variable (w : Fin k → X) (hk : 1 ≤ k)

def tapeReplay (F : Tape t → Family (sites w)) (ω : Tape t) :=
  (replay (F ω)).rule.pull (nearest w hk)

theorem replay_law {F : Tape t → Family (sites w)} (hc : 0 ≤ C)
    (hm : ObservableComponents F) (hb : Marginals F C) :
    ∃ p : Algorithm X (Fin k), Represents (tapeReplay w hk F) p ∧ Competitive w p (1 + 24 * C) := by
  obtain ⟨q,hq,he⟩ := policy_law hc hm hb
  exact ⟨algorithm w hk (q.map replay),fun f ↦ he fun r ↦ f ((replay r).rule.pull (nearest w hk)),
    replay_competitive w hk _ hc fun x h ↦
      hq (current (sites w) x h) x h (le_budget (sites w) x h)⟩

theorem replay_cost {F : Tape t → Family (sites w)} (hc : 0 ≤ C)
    (hm : ObservableComponents F) (hb : Marginals F C)
    {n : ℕ} (x : Fin n → X) (h : n ≤ Fintype.card (Fin k)) :
    (∫ ω, cost w x ((tapeReplay w hk F ω).run x h) ∂tapeLaw t) ≤
      (1 + 24 * C) * opt w x := by
  obtain ⟨p,hp,he⟩ := replay_law w hk hc hm hb
  rw [hp.cost_eq]
  exact he x h

lemma family_event [Finite X] {F : Tape t → Family v} (hm : ObservableComponents F)
    (P : Family v → Prop) : MeasurableSet {ω | P (F ω)} := by
  have : Finite (Budgets v) := by unfold Budgets; infer_instance
  let _ := Fintype.ofFinite (Query v)
  let c := fun (ω : Tape t) (a : Query v) ↦ if test a (F ω) then true else false
  have hc : Measurable c := by
    refine Measurable.of_eval fun a ↦ ?_
    exact Measurable.ite (hm a.1 a.2.1 _ _ _ _) measurable_const measurable_const
  let E := c '' {ω | P (F ω)}
  have he : {ω | P (F ω)} = c ⁻¹' E := by
    ext ω
    refine ⟨fun h ↦ ⟨ω,h,rfl⟩,?_⟩
    rintro ⟨z,hz,he⟩
    have he' : F z = F ω := answers_eq fun a ↦ by simpa [c] using congrFun he a
    exact (congrArg P he').mp hz
  rw [he]
  exact hc (Set.toFinite E).measurableSet

theorem replay_observable {F : Tape t → Family (sites w)} (hm : ObservableComponents F) :
    ObservableRule (tapeReplay w hk F) := by
  intro n x h i a
  exact family_event hm fun r ↦ ((replay r).rule.pull (nearest w hk)).run x h i = a

theorem replay_solves {F : Tape t → Family (sites w)} {P : Program} (hc : 0 ≤ C)
    (hm : ObservableComponents F) (hb : Marginals F C)
    (hr : ∀ ω, Realizes P w ω (tapeReplay w hk F ω)) : Solves P w t (1 + 24 * C) := by
  obtain ⟨_,hp,he⟩ := replay_law w hk hc hm hb
  exact solves_of_lottery hr (replay_observable w hk hm) hp he

end Doubling

end OnlineMetricMatching.RunningTime
