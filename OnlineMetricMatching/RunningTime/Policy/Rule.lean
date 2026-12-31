module

public import OnlineMetricMatching.RunningTime.Policy.Instance
public import OnlineMetricMatching.RunningTime.Assembly.Observable
public import OnlineMetricMatching.RunningTime.Redirection.Agreement

/-!
# Cost of the rule with deterministic center ties

Redirect with the winning IDs from the actual scan and serve on its
recorded hierarchy, giving a legal rule on every tape. Simultaneous
uniqueness identifies it with the analyzed rule almost everywhere.
Measurability follows from execution, including on the exceptional set.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM

open Finset Function Cmd SegmentGuides
open Tree.Plan (clamp)
open Scales (L Space levels)
open scoped Classical

local infixr:60 " ;; " => Cmd.seq

open Competition Offers TreeCommands
variable {X S : Type} [MetricSpace X] [Fintype X] [Fintype S] {k T n : ℕ}

def redirectBy (v : S → X) (q : ℕ → Rule X S) (d : (ℕ → X) → X → X) (a : Rule X S) :
    Rule X S where
  run x h := a.run (fun i ↦ d (Online.targets v q x h i) (x i)) h
  legal _ _ := a.legal _ _
  past x y h := by
    let r := fun i ↦ d (Online.targets v q (push y x) h i) (push y x i)
    have ht : Fin.tail r =
        fun i ↦ d (Online.targets v q x (Nat.le_of_succ_le h) i) (x i) := by
      funext i
      apply congrArg (fun t ↦ d t (x i))
      exact funext fun j ↦ congrArg v (congrFun ((q j).past x y h) i)
    have ha := a.past (Fin.tail r) (r 0) h
    rw [push,Fin.cons_self_tail,ht] at ha
    exact ha

namespace Job

variable (A : Job k T X S) (ω : Tape T)

def direction := Route.direct (L k+1) (A.tag ω) (ordinal k (A.info ω).u (A.info ω).σ)

def rule : Rule X S := redirectBy A.v (A.rules ω) (A.direction ω) (A.service ω)

lemma direction_eq (hz : UniqueCenters k (A.info ω).u (A.info ω).σ (A.net ω)
    (colors (A.draws ω))) :
    A.direction ω = move k (A.info ω).u (A.info ω).σ (A.net ω) (colors (A.draws ω)) := by
  funext y x
  apply Route.direct_move
  intro j hj w z
  unfold tag
  rw [winnerID_eq A.onto A.order A.size]
  simp only [label,(A.chosen ω).eq hz j hj]

lemma ranked_congr (H G : Tree.Hierarchy X) (h : H = G)
    (m : (Fin (H.J+1) × Fin (H.J+1) × X) ↪ Fin T)
    (n : (Fin (G.J+1) × Fin (G.J+1) × X) ↪ Fin T) (e : HEq m n) :
    PrivateTree.ranked (H := H) ⟨m,A.layout.pick⟩ A.v A.order ω =
    PrivateTree.ranked (H := G) ⟨n,A.layout.pick⟩ A.v A.order ω := by
  subst G
  cases eq_of_heq e
  rfl

theorem rule_ae : A.rule =ᵐ[tapeLaw T]
    uniformRule A.space A.valid A.v A.guidesAt A.layout A.order := by
  filter_upwards [unique_centers_all A.valid A.palette A.layout] with t h
  have hz : UniqueCenters k (A.info t).u (A.info t).σ (A.net t) (colors (A.draws t)) := h _ _
  have hh : A.cells t = Online.tree (Online.geometry A.space (A.net_valid t) (colors (A.draws t))) :=
    hierarchy_eq A.space (A.net_valid t) (A.chosen t) hz
  have hr := A.ranked_congr t _ _ hh A.layout.nodes A.layout.nodes HEq.rfl
  unfold rule service slots
  rw [A.direction_eq t hz,hr]
  rfl

theorem competitive {cmd : Cmd} {B : ℕ} (h : Doubling.Plays A.v A.order k cmd B A.rule) :
    ObservableRule A.rule ∧ ∃ P, Represents A.rule P ∧ Competitive A.v P (normalizedRatio k) := by
  have ho : ObservableRule A.rule := h.observable A.space.positive A.size A.onto A.room
  exact ⟨ho,ranked_lottery A.space A.valid A.v A.guidesAt A.layout A.order
    (fun _ _ ↦ recommendations_observable A.v A.order A.space (A.valid _ _)) (fun _ _ ↦ recommendations_optimal A.v A.order A.space (A.valid _ _)) ho A.rule_ae⟩

end Job

end OnlineMetricMatching.RunningTime.RAM
