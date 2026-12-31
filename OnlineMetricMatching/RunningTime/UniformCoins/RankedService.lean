module

public import OnlineMetricMatching.RunningTime.UniformCoins.TreeSpend

/-!
# Private service with specified tie rankings

Rename the copies once so that the abstract tree order reads exactly
the supplied ranks. Pool counts, the weighted bill and service costs
are invariant. A completion can be verified just by comparing the last
optional copy with each unselected candidate.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime
open Finset MeasureTheory Function Filter SegmentGuides
open Scales (Space levels L ind)
open Tree.Plan (clamp)
open scoped Classical

namespace PrivateTree
open OnlineMetricMatching.Tree
variable {X S : Type} [Fintype X] [Fintype S] {T n : ℕ}
  {H : Hierarchy X} {v : S → X} {j l : ℕ} {u : Finset X}

abbrev Ranking (S : Type) [Fintype S] := S ≃ Fin (Fintype.card S)

def decode (r : Ranking S) : Equiv.Perm S := (Fintype.equivFin S).trans r.symm

omit [Fintype X] in
lemma index_decode (r : Ranking S) (a : S) : Tree.index a = (r (decode r a)).val := by
  simp [decode,Tree.index]

omit [Fintype X] in
theorem chosen_of_rank (r : Ranking S) (A : Tree.Task S) (p : S → ℝ) (U : Finset S)
    (hf : A.forced ⊆ U) (hp : U ⊆ A.pool) (hc : U.card = A.size)
    (ho : ∀ a ∈ U, a ∉ A.forced → ∀ b ∈ A.pool, b ∉ U →
      toLex (p a,(r (decode r a)).val) < toLex (p b,(r (decode r b)).val)) :
    U = A.chosen p := by
  have h := A.fill p
  apply eq_of_subset_of_card_le _ (by rw [hc,h.size])
  intro a ha
  by_contra hn
  obtain ⟨b,hb,hb'⟩ := not_subset.mp (show ¬ A.chosen p ⊆ U from
    fun he ↦ hn ((eq_of_subset_of_card_le he (by rw [hc,h.size])).symm ▸ ha))
  have h₁ := h.cheaper hb (fun e ↦ hb' (hf e)) (hp ha) hn
  rw [index_decode r,index_decode r] at h₁
  exact (ho a ha (fun e ↦ hn (h.forced e)) b (h.inside hb) hb').not_ge h₁.le

def relabel (r : Ranking S) (a : Rule X S) : Rule X S where
  run x h := decode r ∘ a.run x h
  legal x h := (decode r).injective.comp (a.legal x h)
  past x y h := congrArg (fun f ↦ decode r ∘ f) (a.past x y h)

variable (e : Slots H T) (v : S → X) (r : Ranking S)

def ranked (ω : Tape T) := relabel r (policy e (v ∘ decode r) ω)

omit [Fintype X] in
lemma pool_card (w : Finset X) : (pool (v ∘ decode r) w).card = (pool v w).card := by
  apply card_bij' (fun a _ ↦ decode r a) (fun a _ ↦ (decode r).symm a)
  · simp [mem_pool]
  · simp [mem_pool]
  · simp
  · simp

lemma bill_eq (x : Fin n → X) :
    H.bill (v ∘ decode r) x = H.bill v x := by
  simp only [Hierarchy.bill,Hierarchy.excess,Split.excess,pool_card]

theorem ranked_cost [MetricSpace X] {A : ℝ} (ha : 0 ≤ A) (hd : H.Diameters A)
    (x : Fin n → X) (h : n ≤ Fintype.card S) :
    (∫ ω, cost v x ((ranked e v r ω).run x h) ∂tapeLaw T) ≤
      4 * A * H.bill v x (H.J+1) univ := by
  rw [← bill_eq v r x]
  exact tree_cost e (v ∘ decode r) ha hd x h

theorem ranked_integrable (f : Rule X S → ℝ) :
    Integrable (fun ω ↦ f (ranked e v r ω)) (tapeLaw T) :=
  policy_integrable e (v ∘ decode r) (f ∘ relabel r)

omit [Fintype S] in
lemma price_at (hj : j ≤ H.J) (hu : H.Node (j+1) u) (ω : Tape T) {s : S} (hs : v s ∈ u) :
    prices e v hj hu ω s = -∑ d : Fin (j+1), Tree.tilt d.val * clamp
      (uniformToCoin (Tree.rate (H.count j u d))
        (ω (e.positions (⟨j,Nat.lt_succ_of_le hj⟩,Fin.castLE (Nat.succ_le_succ hj) d,
          e.pick (H.cell (j-d.val) (v s)) ⟨v s,H.mem _ _⟩)))) := by
  unfold prices Plan.price
  congr 1
  apply sum_congr rfl
  intro d _
  simp only [drawBlock,addr,Plan.addr,Hierarchy.plan,dite_eq_left hs]
  change _ * clamp (uniformToCoin _ (ω (e.positions (_,_,point e
    ((H.number j u d).symm ((H.number j u d) ⟨_,mem_image_of_mem _ hs⟩)))))) = _
  rw [Equiv.symm_apply_apply]
  rfl

end PrivateTree

end OnlineMetricMatching.RunningTime
