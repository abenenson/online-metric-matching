module

public import OnlineMetricMatching.PathAllocation.Coverage.SampleMenuLevel

/-! Events, eligibility and coverage for the three offer families. -/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.SampleMenu
open Finset
open scoped Classical BigOperators
open SampleTree (H K budgetTape exponents cellData)
open OfferBudget (level level_pos dyad dyad_pos below radii nearWeight farWeight splitAt)

variable {X : Type} [Fintype X] [MetricSpace X] {n : ℕ}
  (D : SiteMetric X) (ω : Tape X (n+1)) (k J : ℕ) (x : X) (i : Fin (n+1))


def localWeight : Local n k → ℝ :=
  Sum.elim (fun _ => 1) (fun p => weight D ω k J x i p.1 p.2)

def localBudget : Local n k → ℝ :=
  Sum.elim (fun _ => level i) (fun p => budget D ω k J x i p.1 p.2)

theorem local_bounds (o : Local n k) :
    localWeight D ω k J x i o ∈ Set.Icc (0:ℝ) 1 ∧
      level i ≤ localBudget D ω k J x i o := by
  rcases o with _ | ⟨a,c⟩
  · exact ⟨⟨zero_le_one,le_rfl⟩,le_rfl⟩
  exact ⟨(bounds D ω k J x i a c).1, large D ω k J x i a c⟩

/-- Only a far offer specifies the radius of its witness. -/
def accepts {n k : ℕ} : Local n k → ℝ → Prop
  | .inr (_,_,some h), r => r = lo h
  | _, _ => True

variable {R : Type} (xs : R → X) (v : (H D ω).Vertex) (hv : (H D ω).ht v < n+1)

def tag (z : X) (t : (H D ω).Vertex) :=
  t ∈ (H D ω).terminals J v ∧ (H D ω).cell t z

def event : Local n k → X → Prop
  | .inl _, y => ¬ ((H D ω).cell v x ↔ (H D ω).cell v y)
  | .inr (a,_), y => bins k x y = some a ∧ ((H D ω).cell v x ∨ (H D ω).cell v y)

def offers : Offers X R (O R n k) (H D ω).Vertex where
  row := Prod.fst
  weight o := localWeight D ω k J (xs o.1) ⟨_,hv⟩ o.2
  nonneg o := (local_bounds D ω k J (xs o.1) ⟨_,hv⟩ o.2).1.1
  budget o := localBudget D ω k J (xs o.1) ⟨_,hv⟩ o.2
  event o := event D ω k (xs o.1) v o.2
  ok o t := ∃ z r, tag D ω J v z t ∧
    (cellData D ω k J v hv).Witness (xs o.1) z r (localBudget D ω k J (xs o.1) ⟨_,hv⟩ o.2) ∧
    accepts o.2 r

theorem ok_iff (o : O R n k) (t : (H D ω).Vertex) :
    (offers D ω k J xs v hv).ok o t ↔ ∃ z r, tag D ω J v z t ∧
      (cellData D ω k J v hv).Witness (xs o.1) z r ((offers D ω k J xs v hv).budget o) ∧
      accepts o.2 r := Iff.rfl

theorem offer_target {o : O R n k} {t : (H D ω).Vertex}
    (he : (offers D ω k J xs v hv).ok o t) : t ∈ (H D ω).terminals J v := by
  obtain ⟨_,_,ht,_⟩ := he
  exact ht.1

private theorem listed {r : R} {y : X} {a : B k} {c : Choice n k} {d b u : ℝ}
    (home : (H D ω).cell v (xs r) ∨ (H D ω).cell v y)
    (bin : bins k (xs r) y = some a) (ha : accepts (.inr (a,c)) d)
    (he : table D ω k J (xs r) ⟨_,hv⟩ a c = (u,b)) :
    (cellData D ω k J v hv).Listed (tag D ω J v) xs (offers D ω k J xs v hv) r y d b u := by
  refine ⟨(r,.inr (a,c)), rfl, ⟨bin,home⟩, ?_, ?_, fun z t ht hw => ⟨z,d,ht,hw,ha⟩⟩
  · exact (congrArg Prod.fst he).symm.le
  · exact (congrArg Prod.snd he).symm.le

/-- The bin is fixed before the choice of finer level and witness radius. -/
theorem menu (hd : ∀ x y, dist x y = (D.dist x y : ℝ)) (hb : ∀ x y, D.dist x y ≤ k^2) :
    (cellData D ω k J v hv).Menu (tag D ω J v) xs (offers D ω k J xs v hv) where
  terminal z hz := ⟨_, (H D ω).terminal_spec hz J⟩
  cross r y d _ hc := by
    refine ⟨(r,.inl ()), rfl, hc, le_rfl, le_rfl, ?_⟩
    exact fun z t ht hw => ⟨z,d,ht,hw,trivial⟩
  bins r y home hy := by
    obtain ⟨a,ha,hl,hu⟩ := bin_positive D k (xs r) hd hb hy
    refine ⟨lo a,hl,hu,?_⟩
    intro q hq d hd'
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hq
    rw [SampleTree.cellData_raw]
    constructor
    · intro h
      apply listed D ω k J xs v hv (c := (j,none)) home ha trivial
      exact ite_eq_left ⟨hj,h⟩
    · intro h₁ h₂ hs h
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hd'
      let b : B k := ⟨m,hm⟩
      apply listed D ω k J xs v hv (c := (j,some b)) home ha rfl
      have hr : m ∈ radii (exponents k) (lo a) (level j) :=
        mem_filter.mpr ⟨hm,h₁,h₂⟩
      exact ite_eq_left ⟨⟨hj,hr,hs⟩,h⟩

end OnlineMetricMatching.PathAllocation.SampleMenu
