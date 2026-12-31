module

public import OnlineMetricMatching.RunningTime.TreeCommands.Canonical

/-!
# From the shared tape cache to the private service interface

The cache starts at real address 256. The two scalars and two cubes
precede the tree block. The address calculation uses the same first
site label as the on-demand cell scan.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM.TreeCommands
open Finset Function OnlineMetricMatching.Tree PrivateTree
open scoped Classical
open SegmentGuides
open Scales (Space L levels)

variable {X : Type} [MetricSpace X] [Fintype X] {k : ℕ} {u : ℝ} {σ : Offset k}
  {N : Nets X} {z : Colors} {c : ℕ → X → X}

variable {S : Type} [Fintype S] {v : S → X} {T : ℕ}
  (hk : Space k X) (hn : Valid k u σ N) (hc : Chosen k u σ N z c)
  (e : Slots (hierarchy hk hn hc) T) (ω : Tape T)
  (hv : Surjective v) (f : S ≃ Fin (Fintype.card S)) (hcard : Fintype.card S ≤ k)

/-- The first private draw in the real bank. -/
def treeBase (k : ℕ) := 256 + (2 + 2 * Layout.stride k ^ 3)

/-- The natural registers needed in addition to the existing real cache. -/
structure Registers (k M : ℕ) (u : ℝ) (σ : Offset k) (c : ℕ → X → X)
    (hv : Surjective v) (f : S ≃ Fin (Fintype.card S)) (s : State) : Prop where
  one : s.nat 3 = 1
  zero : s.nat 4 = 0
  size : s.nat 81 = Fintype.card S
  height : s.nat 23 = L k + 1
  base : 230 ≤ s.nat 24
  top : s.nat 24 ≤ M
  wins : ∀ j < L k+1, ∀ i : Fin (Fintype.card S),
    s.nat (s.nat 24+j*Fintype.card S+i.val) = winnerID k u σ c hv f j (v (f.symm i))
  width : s.nat 26 = Layout.stride k
  dim : Layout.stride k ≤ M
  tape : s.nat 25 = treeBase k
  high : treeBase k ≤ M
  baseBit : 230 ≤ s.nat 200
  topBit : s.nat 200 ≤ M
  apart : s.nat 24+(L k+1)*Fintype.card S ≤ s.nat 200 ∨
    s.nat 200+(L k+2)*Fintype.card S ≤ s.nat 24

/-- Derive every price read from the same cached tape and the chosen representatives. -/
theorem ready_from_cache {M : ℕ} {s : State} (h₁ : 1 ≤ k)
    (hpick : e.pick = pickSite hv f)
    (hpos : ∀ a, (e.positions a).val = Layout.treeIndex (siteIndex hv f hcard) a)
    (h : Registers k M u σ c hv f s) (cache : Cached ω ((k+1)^29) s) :
    Ready (table hk hn hc e ω hv f hcard) M s := by
  have hd := Layout.dimensions h₁
  refine ⟨⟨h.one,h.zero,h.size,h.height,hcard.trans (hd.2.2.le.trans h.dim),
    le_trans hd.1 h.dim,h.base,h.top,h.wins,h.width,h.dim,h.tape.le.trans h.high,?_,
    by rw [h.tape,treeBase]; omega⟩,h.baseBit,h.topBit,h.apart⟩
  intro j hj d i
  let H := hierarchy hk hn hc
  let x := v (f.symm i)
  let q := H.cell (j-d.val) x
  have hq : q.Nonempty := ⟨x,H.mem _ x⟩
  let a : Fin (H.J+1) × Fin (H.J+1) × X :=
    (⟨j,Nat.lt_succ_of_le hj⟩,Fin.castLE (Nat.succ_le_succ hj) d,e.pick q hq)
  have ht : (e.positions a).val < (k+1)^29 := by
    rw [hpos]
    exact (Layout.tree_bounds h₁ _ _).2.trans_le (Layout.space_needed h₁)
  refine Eq.trans (congrArg s.real ?_) (cache _ ht)
  change _ = 256 + (e.positions a).val
  rw [h.tape,treeBase,hpos]
  change 256 + (2 + 2 * Layout.stride k ^ 3) + (j*Layout.stride k+d.val)*Layout.stride k +
    siteRank hv f (pickSite hv f q hq) =
    256 + (2 + 2 * Layout.stride k ^ 3 + (j*Layout.stride k+d.val)*Layout.stride k +
      siteRank hv f (e.pick q hq))
  rw [hpick]
  omega

omit [MetricSpace X] in
/-- Relabeling the actual hierarchy is immaterial whenever its cells agree. -/
lemma ranked_congr {H H' : Hierarchy X} (he : H = H') (a : Slots H T) (a' : Slots H' T)
    (hp : a.pick = a'.pick)
    (ha : ∀ j d x hj hd hj' hd', a.positions (⟨j,hj⟩,⟨d,hd⟩,x) =
      a'.positions (⟨j,hj'⟩,⟨d,hd'⟩,x)) (v : S → X) (r : Ranking S) (ω : Tape T) :
    ranked a v r ω = ranked a' v r ω := by
  subst H'
  have he : a.positions = a'.positions := by
    ext ⟨⟨j,hj⟩,⟨d,hd⟩,x⟩
    exact congrArg Fin.val (ha j d x hj hd hj hd)
  cases a
  cases a'
  simp only at hp he
  congr

lemma ranked_eq (hz : UniqueCenters k u σ N z) :
    ranked e v f ω = ranked (H := Online.tree (Online.geometry hk hn z))
      ⟨e.positions,e.pick⟩ v f ω :=
  ranked_congr (hierarchy_eq hk hn hc hz) _ _ rfl (fun _ _ _ _ _ _ _ ↦ rfl) _ _ _

end OnlineMetricMatching.RunningTime.RAM.TreeCommands
