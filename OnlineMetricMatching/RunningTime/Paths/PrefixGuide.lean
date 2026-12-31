module

public import OnlineMetricMatching.RunningTime.AugmentingPaths
public import OnlineMetricMatching.Guides.MeasurableRule

/-!
# Online recommendations from successive augmentations

Use a single optimizer for ordinary and priced edges. A state stores
the current optimal injection separately from the irrevocable sequence
of free labels. Their occupied sets coincide. Both constructions allow
requests at arbitrary points, and no site enumeration is required.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.Paths
open Finset Function

variable {X : Type} {n k : ℕ}

structure State (C : Fin n → Fin k → ℝ) where
  best : Fin n → Fin k
  optimal : Optimal C best
  run : Fin n → Fin k
  legal : Injective run
  same : used best = used run

def start (C : Fin 0 → Fin k → ℝ) : State C where
  best := Fin.elim0
  optimal := ⟨fun i ↦ Fin.elim0 i,by simp [score]⟩
  run := Fin.elim0
  legal := fun i ↦ Fin.elim0 i
  same := rfl

def extend {C : Fin n → Fin k → ℝ} (p : State C) (w : Fin k → ℝ) (hk : n < k) :
    State (push w C) :=
  let q := augment C w p.best p.optimal hk
  have hq := augment_spec C w p.best p.optimal hk
  ⟨q.best,hq.1,push q.fresh p.run,inj_push.mpr ⟨by rw [← p.same]; exact hq.2.1,p.legal⟩,
    hq.2.2.1.trans (by rw [used_push,p.same])⟩

def optimize : {n : ℕ} → (C : Fin n → Fin k → ℝ) → n ≤ k → State C
  | 0, C, _ => start C
  | _ + 1, C, h =>
    (show push (C 0) (Fin.tail C) = C from Fin.cons_self_tail C) ▸
      extend (optimize (Fin.tail C) (Nat.le_of_succ_le h)) (C 0) h

lemma optimize_push (C : Fin n → Fin k → ℝ) (w : Fin k → ℝ) (h : n+1 ≤ k) :
    optimize (push w C) h = extend (optimize C (Nat.le_of_succ_le h)) w h := by
  rw [optimize]
  simp [push]
  rfl

def rule (E : X → Fin k → ℝ) : Rule X (Fin k) where
  run x h := (optimize (E ∘ x) (by simpa using h)).run
  legal x h := (optimize (E ∘ x) (by simpa using h)).legal
  past x y h := by
    rw [push,Fin.comp_cons,optimize_push]
    exact Fin.tail_cons _ _

variable [MetricSpace X] (v : Fin k → X) (θ : X → ℝ)
  (x : Fin n → X) (h : n ≤ Fintype.card (Fin k))

def pricedEdge (y : X) (s : Fin k) := dist y (v s) + θ (v s)

lemma score_priced (a : Fin n → Fin k) :
    score (pricedEdge v θ ∘ x) a = Guides.priced v x θ a := by
  simp [score,pricedEdge,Guides.priced,cost,sum_add_distrib]

def guideState : Guides.Prefix.State v θ x :=
  let p := optimize (pricedEdge v θ ∘ x) (by simpa using h)
  ⟨p.run,p.legal,p.best,p.optimal.1,
    by convert p.same using 1 <;> congr 1 <;> exact Subsingleton.elim ..,by
    obtain ⟨b,hb,he,_⟩ := Guides.attain v θ x h
    apply le_antisymm _ (Guides.value_le v θ x p.optimal.1)
    rw [← he,← score_priced,← score_priced]
    exact p.optimal.2 _ hb⟩

theorem guide_rule : Guides.Guide v θ (rule (pricedEdge v θ)) := by
  intro m y hy
  let p := optimize (pricedEdge v θ ∘ y) (by simpa using hy)
  refine ⟨p.best,p.optimal.1,?_,fun b hb ↦ by simpa only [score_priced] using p.optimal.2 b hb⟩
  change Set.range p.best = Set.range p.run
  ext
  rw [← mem_used,← mem_used,p.same]

theorem guide_law {Ω : Type} [MeasurableSpace Ω] {price : Ω → X → ℝ}
    (hm : ∀ y, Measurable (fun ω ↦ price ω y)) (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsFiniteMeasure μ] (hl : ∀ ω, LipschitzWith 1 (price ω)) :
    Guides.GuideLaw μ v x h price (fun ω ↦ rule (pricedEdge v (price ω))) :=
  ⟨hl,fun ω ↦ guide_rule v (price ω),Guides.integrable_progress v x h hm μ hl⟩

def ordinary (y : X) (s : Fin k) := dist y (v s)

def prefixCost := score (ordinary v ∘ x)
  (optimize (ordinary v ∘ x) (by simpa using h)).best

theorem prefixCost_eq : prefixCost v x h = opt v x := by
  let p := optimize (ordinary v ∘ x) (by simpa using h)
  obtain ⟨b,hb,he,_⟩ := exists_optimal v x h
  exact le_antisymm ((p.optimal.2 b hb).trans_eq he) (opt_le p.optimal.1)

end OnlineMetricMatching.RunningTime.Paths
