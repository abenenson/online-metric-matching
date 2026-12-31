module

public import OnlineMetricMatching.RunningTime.GuideTables
public import OnlineMetricMatching.RunningTime.GuideCommands.Distance
public import OnlineMetricMatching.RunningTime.Paths.PrefixGuide

/-!
# The chronological guide cost matrix

Each normalized request is represented by any local copy at that site.
Copies at the same site can have different labels. Their prices and
distances are read through their own rows of the guide tables.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM.GuideMatrix
open Finset Cmd SegmentGuides Tables
open Scales (Space levels L)
open scoped Classical

variable {X : Type} [MetricSpace X] [Fintype X] {k T n b i j : ℕ}
  {ports : Ports k T} {s t u : State} {g : Guide k X} {v : Fin b → X} {x : Fin n → X}

/-- Priced edges in the guide metric used by the prefix optimizer. -/
def edge (g : Guide k X) (v : Fin b → X) (y : X) (i : Fin b) :=
  guideDist k g.u g.σ g.nets g.r y (v i) + priceVal g (v i)

lemma edge_eq (h : Config g) (hv : Valid k g.u g.σ g.nets) :
    edge g v = @Paths.pricedEdge X b (Auxiliary.metric h.space hv g.r) v (priceVal g) := rfl

structure Data (g : Guide k X) (v : Fin b → X) (x : Fin n → X) (s : State) : Prop where
  valid : Valid k g.u g.σ g.nets
  rows : s.nat 82 = n
  small : n ≤ b
  reqBase : 256 ≤ s.nat 85
  reqEnd : s.nat 85 + n ≤ g.base
  distBase : 256 ≤ s.nat 87
  distEnd : s.nat 87 + b*b ≤ g.base
  requests : ∀ t : Fin n, ∃ l : Fin b, v l = x t.rev ∧ s.nat (s.nat 85 + t.val) = l.val
  metric : ∀ l i : Fin b, s.real (s.nat 87 + l.val*b+i.val) = dist (v l) (v i)
  centers : ∀ (l : Fin b) j, j ∈ levels k → ∃ (A : RAM.Row) (a : ℕ → X),
    A.Models k g.u g.σ g.nets j (v l) a ∧ A.Read s (g.head (v l) j) ∧
      g.head (v l) j + 2 + A.len ≤ slot g 230

structure Inputs (g : Guide k X) (v : Fin b → X) (x : Fin n → X) (s : State) : Prop where
  tables : Tables.Inputs g v s
  data : Data g v x s

structure Ready (g : Guide k X) (v : Fin b → X) (x : Fin n → X) (s : State) : Prop
    extends Inputs g v x s where
  weights : ∀ (i : Fin b) (j : ℕ), j ∈ levels k →
    s.real (slot g 230 + (i.val*(L k+1)+j)) = pVal g (v i) j
  pointers : ∀ (i : Fin b) (j : ℕ), j ∈ levels k →
    s.nat (slot g 230 + (i.val*(L k+1)+j)) = g.head (v i) j
  stop : ∀ i : Fin b, s.real (slot g 231 + i.val) = zVal g (v i)
  price : ∀ i : Fin b, s.real (slot g 232 + i.val) = priceVal g (v i)

lemma Data.move (h : Data g v x s) (hc : Config g)
    (hn : ∀ i, Live i → i < slot g 230 → t.nat i = s.nat i)
    (hr : ∀ i, Live i → i < slot g 230 → t.real i = s.real i) : Data g v x t := by
  have hh := hc.large 230
  have hb : g.base ≤ slot g 230 := by unfold slot; omega
  have h₁ := hn 85 (by unfold Live; decide) (by omega)
  have h₂ := hn 87 (by unfold Live; decide) (by omega)
  refine ⟨h.valid,(hn _ (by unfold Live; decide) (by omega)).trans h.rows,h.small,
    h.reqBase.trans_eq h₁.symm,by rw [h₁]; exact h.reqEnd,
    h.distBase.trans_eq h₂.symm,by rw [h₂]; exact h.distEnd,?_,?_,?_⟩
  · intro i
    obtain ⟨l,he,hl⟩ := h.requests i
    have := h.reqBase
    have := h.reqEnd
    refine ⟨l,he,?_⟩
    rw [h₁,hn _ (by unfold Live; omega) (by omega),hl]
  · intro l i
    have := Layout.pack_lt l.isLt i.isLt
    have := h.distBase
    have := h.distEnd
    rw [h₂,hr _ (by unfold Live; omega) (by omega),h.metric]
  · intro l j hj
    obtain ⟨A,a,hm,ha,ht⟩ := h.centers l j hj
    have := ha.high
    exact ⟨A,a,hm,⟨ha.high,(hn _ (by unfold Live; omega) (by omega)).trans ha.len,
      (hn _ (by unfold Live; omega) (by omega)).trans ha.tag,
      fun i hi ↦ (hn _ (by unfold Live; omega) (by omega)).trans (ha.color i hi),
      fun i hi ↦ (hr _ (by unfold Live; omega) (by omega)).trans (ha.gap i hi)⟩,ht⟩

lemma Inputs.ready (h : Inputs g v x s) (ht : Tables.Outputs g v s t) : Ready g v x t := by
  have hp (i) (hi : Live i) (hl : i < slot g 230) : Protected g i := by
    refine ⟨hi,.inl hl,.inl ?_,.inl ?_⟩ <;> unfold slot at * <;> omega
  exact ⟨⟨ht.inputs,h.data.move h.tables.toConfig
    (fun i hi hl ↦ ht.nat i (hp i hi hl)) (fun i hi hl ↦ ht.real i (hp i hi hl))⟩,
    ht.slopes,ht.headers,ht.stops,ht.prices⟩

lemma Ready.move (h : Ready g v x s) (hf : Kept g 233 s t) : Ready g v x t := by
  have he (i) (hl : i < slot g 230) : Outside g 233 i := by
    left
    unfold slot at *
    omega
  have hh := h.tables
  have hs (l : Fin b) : l.val < g.step :=
    (l.isLt.trans_le hh.sizeBound).trans hh.toConfig.stride.1
  have hp (l : Fin b) j (hj : j ∈ levels k) : l.val*(L k+1)+j < g.step :=
    (Layout.pack_lt (l.isLt.trans_le hh.sizeBound) (mem_range.mp hj)).trans_le
      hh.toConfig.stride.2
  refine ⟨⟨hh.move hf (by decide),h.data.move hh.toConfig
    (fun i hi hl ↦ hf.nat i hi (he i hl)) (fun i hi hl ↦ hf.real i hi (he i hl))⟩,?_,?_,?_,?_⟩
  · exact fun l j hj ↦ (hf.real _ (hh.live _ _) (other_slot g (by decide) (hp l j hj))).trans
      (h.weights l j hj)
  · exact fun l j hj ↦ (hf.nat _ (hh.live _ _) (other_slot g (by decide) (hp l j hj))).trans
      (h.pointers l j hj)
  · exact fun l ↦ (hf.real _ (hh.live _ _) (other_slot g (by decide) (hs l))).trans (h.stop l)
  · exact fun l ↦ (hf.real _ (hh.live _ _) (other_slot g (by decide) (hs l))).trans (h.price l)

def rowBase (g : Guide k X) (i : ℕ) := slot g 230 + i*(L k+1)

lemma Ready.getRows (h : Ready g v x s) (l : Fin b) :
    RAM.Rows s (rowBase g l) k g.u g.σ g.nets g.r (v l) := by
  intro j hj
  have hj' : j ∈ levels k := mem_range.mpr hj
  obtain ⟨A,a,hm,ha,_⟩ := h.data.centers l j hj'
  rw [rowBase,Nat.add_assoc]
  refine ⟨by have := h.tables.large 230; omega,h.weights l j hj',A,?_,a,hm⟩
  rw [h.pointers l j hj']
  exact ha

end OnlineMetricMatching.RunningTime.RAM.GuideMatrix
