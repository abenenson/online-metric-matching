module

public import OnlineMetricMatching.RunningTime.Policy.Rule
public import OnlineMetricMatching.RunningTime.TreeCommands.Physical
public import OnlineMetricMatching.RunningTime.GuideCommands.WinnerTables

/-!
# Chronological buffers for the tree driver

Request rows in memory are chronological, while histories in the
cost theorem put the newest entry first. Reversing the indices exactly
once gives the guide answer and the redirected site for each row. The
result is independent of which copy at a repeated site indexed the row.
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

namespace Job

variable (A : Job k T X S) (ω : Tape T) (x : Fin n → X) (h : n ≤ Fintype.card S)

def point (i : Fin (Fintype.card S)) := A.v (A.order.symm i)

def advice (r : ℕ) (i : Fin n) := A.order ((A.rules ω r).run x h i.rev)

def routes (a : Fin n → S) (i : Fin n) : Route.Data (Fintype.card S) where
  height := L k + 1
  rank := (A.info ω).rank ∘ A.point
  id j := A.tag ω j ∘ A.point
  ordinal j := ordinal k (A.info ω).u (A.info ω).σ j ∘ A.point
  target r := A.advice ω x h r i
  request := A.order (a i.rev)
  row := i.val

def model := TreeCommands.model A.space (A.net_valid ω) (A.chosen ω) (A.slots ω) ω A.onto A.order

lemma redirected {a : Fin n → S} (ha : ∀ i, A.v (a i) = x i) :
    (fun i : Fin n ↦ (A.model ω).site ((A.routes ω x h a) i.rev).result) =
    fun i ↦ A.direction ω (Online.targets A.v (A.rules ω) x h i) (x i) := by
  funext i
  change A.point ((A.routes ω x h a) i.rev).result = _
  rw [Route.result_eq (A.routes ω x h a i.rev) A.point (A.tag ω) (ordinal k (A.info ω).u (A.info ω).σ)
    (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl)]
  simp [routes,point,advice,ha,direction,Function.comp_def]
  rfl

lemma table_answer {a : Fin n → S} (ha : ∀ i, A.v (a i) = x i) (i : Fin n) :
    ((A.model ω).f ((A.model ω).rule.run
      (fun j ↦ (A.model ω).site ((A.routes ω x h a) j.rev).result) h i.rev)).val =
    (A.order ((A.rule ω).run x h i.rev)).val := by
  rw [A.redirected ω x h ha,TreeCommands.Data.rule]
  have he : (A.model ω).rank = A.order := model_rank ..
  rw [he]
  rfl

lemma ordinal_bound (u : ℝ) (σ : Offset k) (j : ℕ) (y : X) :
    ordinal k u σ j y ≤ L k+1 := by
  have h₁ := (mem_Icc.mp (ordinal_mem σ u j y)).2
  have h₂ : ⌈(L k : ℝ) / m k⌉₊ ≤ L k :=
    Nat.ceil_le.mpr (div_le_self (Nat.cast_nonneg _) (m_ge k))
  omega

def Answers (s : State) : Prop :=
  ∀ r ∈ guides k, ∀ i : Fin n, s.nat (s.nat 21 + r * Fintype.card S + i.val) =
    (A.advice ω x h r i).val

def WinnersAt (s : State) : Prop :=
  ∀ j < L k+1, ∀ i : Fin (Fintype.card S),
    s.nat (s.nat 24 + j * Fintype.card S + i.val) = A.tag ω j (A.point i)

lemma slot_eq (k j i : ℕ) : Doubling.slot k 29 40 (96+j)+i = Geometry.addr k (9+j) i := by
  unfold Doubling.slot Geometry.addr Geometry.stride
  ring

variable {s : State}

lemma physical (hl : Doubling.LocalInput A.v A.order k ω x s)
    (hp : Pointers k s) (hh : s.nat 23 = L k+1)
    (g : Geometry.Tables (A.info ω) (A.net ω) s) (z : A.Answers ω x h s)
    (a : Fin n → S)
    (hm : ∀ i, s.nat (s.nat 85+i.rev.val) = (A.order (a i)).val) :
    Physical k (A.routes ω x h a) s := by
  refine ⟨hp,hl.one,hl.zero,hl.copies,hh,hl.rows,?_,fun _ ↦ rfl,fun _ ↦ rfl,?_,?_,?_,?_,?_⟩
  · intro i
    simpa only [Fin.rev_rev,routes] using hm i.rev
  · exact fun i ↦ (A.info ω).rank_lt _
  · exact fun i j _ ↦ ordinal_bound _ _ _ (A.point (A.order (a i.rev)))
  · intro i
    rw [hp.ranks,slot_eq]
    change s.nat (Geometry.addr k 169 (A.order (a i.rev)).val) =
      (A.info ω).rank (A.point (A.order (a i.rev)))
    rw [point,Equiv.symm_apply_apply]
    exact g.ranked _
  · intro i j hj
    rw [hp.ordinals,Nat.add_assoc,slot_eq]
    exact g.segment _ j (Nat.le_of_lt_succ hj)
  · intro i j _
    exact z _ (ordinal_mem _ _ _ (A.point (A.order (a i.rev)))) i

theorem finish (p : Ports k T) (hl : Doubling.LocalInput A.v A.order k ω x s)
    (hp : Pointers k s) (hh : s.nat 23 = L k+1)
    (g : Geometry.Tables (A.info ω) (A.net ω) s) (z : A.Answers ω x h s)
    (w : A.WinnersAt ω s) :
    Exec p history s (historyCost ((k+1)^50)) (fun t ↦ Doubling.PolicyFrame s t ∧
      ∀ i, t.nat (s.nat 88 + i.rev.val) = (A.order ((A.rule ω).run x h i)).val) := by
  choose a ha hm using hl.requests
  have batch := physical_batch A.space (A.net_valid ω) (A.chosen ω) (A.slots ω)
    ω A.onto A.order A.size A.space.positive rfl (fun _ ↦ rfl) hl.cache h
    (A.physical ω x h hl hp hh g z a hm) w (fun _ _ _ _ ↦ rfl)
  apply (history_spec p batch).post
  rintro t ⟨hf,hq⟩
  refine ⟨hf.policyFrame hl.rows hl.scratch hp.occupied,?_⟩
  intro i
  exact (hq i.rev).trans (by
    have he := A.table_answer ω x h ha i.rev
    rw [Fin.rev_rev] at he ⊢
    exact he)

end Job

end OnlineMetricMatching.RunningTime.RAM
