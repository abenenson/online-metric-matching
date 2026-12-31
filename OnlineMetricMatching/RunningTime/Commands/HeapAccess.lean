module

public import OnlineMetricMatching.RunningTime.Commands.HeapExecution

/-!
# Costs of indirect reads and writes

The time of an access depends on its indices and address. A row and
its flattened offset bounded by one slot give a common polynomial
charge even for a vector of width zero.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM
open Finset Function

open Cmd Paths.Code
variable {k T : ℕ} {p : Ports k T} {L : Layout} {h g : Heap}
    {Q P : Heap → Prop} {c a b : Cmd} {A B D : ℕ}

def Layout.charge (L : Layout) := 9 + 4*L.width + 2*L.cap

variable {d j w r c' x : ℕ}

structure Access (L : Layout) (h : Heap) (j w r c x : ℕ) : Prop where
  live : L.active j
  base : h.n j = L.base j
  eqn : h.n r * h.n w + h.n c = x
  row : h.n r ≤ L.width
  lt : x < L.width

structure Reg (i : ℕ) : Prop where
  lt : i < 256
  ne : i ≠ 1

lemma Access.address (a : Access L h j w r c' x) (hj : Reg j) (hw : Reg w)
    (hr : Reg r) (hc : Reg c') {s : State} (hs : Rep L h s) :
    index s j w r c' = L.base j + x ∧ addressTicks s j w r c' + 2 ≤ L.charge := by
  simp only [index,addressTicks,hs.n _ hj.lt hj.ne,hs.n _ hw.lt hw.ne,hs.n _ hr.lt hr.ne,
    hs.n _ hc.lt hc.ne,a.base,Layout.charge]
  have := a.eqn
  have := L.stop j a.live
  have := a.lt
  have := a.row
  rw [Nat.add_assoc (L.base j),Nat.mul_add,Nat.mul_left_comm (h.n r) 2]
  omega

lemma Step.readN (hd : d < 256) (hj : Reg j) (hw : Reg w)
    (hr : Reg r) (hc : Reg c') (a : Access L h j w r c' x) :
    Step p L (RAM.readN d j w r c') h L.charge
      (h.set d (h.N j x)) := by
  intro s hs
  obtain ⟨he,ht⟩ := a.address hj hw hr hc hs
  have ha := L.start j a.live
  have hi : index s j w r c' ≠ 1 := by omega
  refine ⟨_,run_readN p s hj.ne hw.ne hr.ne hc.ne d hi,?_,?_⟩
  · exact Nat.add_le_add_left ht _
  rw [he,hs.N _ _ a.live a.lt]
  exact ((hs.scratch _).set hd _).time _

lemma Step.readR (hd : d < 256) (hj : Reg j) (hw : Reg w)
    (hr : Reg r) (hc : Reg c') (a : Access L h j w r c' x) :
    Step p L (RAM.readR d j w r c') h L.charge
      (h.real d (h.R j x)) := by
  intro s hs
  obtain ⟨he,ht⟩ := a.address hj hw hr hc hs
  refine ⟨_,run_readR p s hj.ne hw.ne hr.ne hc.ne d,?_,?_⟩
  · exact Nat.add_le_add_left ht _
  rw [he,hs.R _ _ a.live a.lt]
  exact ((hs.scratch _).real hd _).time _

lemma Step.writeN (hd : Reg d) (hj : Reg j) (hw : Reg w)
    (hr : Reg r) (hc : Reg c') (a : Access L h j w r c' x) :
    Step p L (RAM.writeN d j w r c') h L.charge
      (h.put j x (h.n d)) := by
  intro s hs
  obtain ⟨he,ht⟩ := a.address hj hw hr hc hs
  refine ⟨_,run_writeN p s hj.ne hw.ne hr.ne hc.ne d hd.ne,?_,?_⟩
  · exact Nat.add_le_add_left ht _
  rw [he,hs.n _ hd.lt hd.ne]
  exact ((hs.scratch _).put a.live a.lt _).time _

lemma Step.writeR (hd : d < 256) (hj : Reg j) (hw : Reg w)
    (hr : Reg r) (hc : Reg c') (a : Access L h j w r c' x) :
    Step p L (RAM.writeR d j w r c') h L.charge
      (h.store j x (h.r d)) := by
  intro s hs
  obtain ⟨he,ht⟩ := a.address hj hw hr hc hs
  refine ⟨_,run_writeR p s hj.ne hw.ne hr.ne hc.ne d,?_,?_⟩
  · exact Nat.add_le_add_left ht _
  rw [he,hs.r _ hd]
  exact ((hs.scratch _).store a.live a.lt _).time _

lemma Step.zero (hd : d < 256) :
    Step p L (.op (.zero d)) h 1 (h.set d 0) := by
  intro s hs
  refine ⟨_,rfl,le_rfl,?_⟩
  exact hs.tick.set hd _

lemma Step.copyN (hd : d < 256) (hj : Reg j) :
    Step p L (.op (.copyN d j)) h 1 (h.set d (h.n j)) := by
  intro s hs
  refine ⟨_,rfl,le_rfl,?_⟩
  rw [← hs.n j hj.lt hj.ne]
  exact hs.tick.set hd _

lemma Step.succ (hd : d < 256) (hj : Reg j) :
    Step p L (.op (.succ d j)) h 1 (h.set d (h.n j + 1)) := by
  intro s hs
  refine ⟨_,rfl,le_rfl,?_⟩
  rw [← hs.n j hj.lt hj.ne]
  exact hs.tick.set hd _

lemma Step.cast (hd : d < 256) (hj : Reg j) :
    Step p L (.op (.cast d j)) h 1 (h.real d (h.n j)) := by
  intro s hs
  refine ⟨_,rfl,le_rfl,?_⟩
  rw [← hs.n j hj.lt hj.ne]
  exact hs.tick.real hd _

lemma Step.copyR (hd : d < 256) (hj : j < 256) :
    Step p L (.op (.copyR d j)) h 1 (h.real d (h.r j)) := by
  intro s hs
  refine ⟨_,rfl,le_rfl,?_⟩
  rw [← hs.r j hj]
  exact hs.tick.real hd _

lemma Step.add (hd : d < 256) (hj : j < 256) (hw : w < 256) :
    Step p L (.op (.add d j w)) h 1 (h.real d (h.r j + h.r w)) := by
  intro s hs
  refine ⟨_,rfl,le_rfl,?_⟩
  rw [← hs.r j hj,← hs.r w hw]
  exact hs.tick.real hd _

lemma Step.sub (hd : d < 256) (hj : j < 256) (hw : w < 256) :
    Step p L (.op (.sub d j w)) h 1 (h.real d (h.r j - h.r w)) := by
  intro s hs
  refine ⟨_,rfl,le_rfl,?_⟩
  rw [← hs.r j hj,← hs.r w hw]
  exact hs.tick.real hd _

lemma Step.mul (hd : d < 256) (hj : j < 256) (hw : w < 256) :
    Step p L (.op (.mul d j w)) h 1 (h.real d (h.r j * h.r w)) := by
  intro s hs
  refine ⟨_,rfl,le_rfl,?_⟩
  rw [← hs.r j hj,← hs.r w hw]
  exact hs.tick.real hd _

lemma Step.div (hd : d < 256) (hj : j < 256) (hw : w < 256) (hne : h.r w ≠ 0) :
    Step p L (.op (.div d j w)) h 1 (h.real d (h.r j / h.r w)) := by
  intro s hs
  unfold Exec
  rw [Cmd.run,Op.apply,hs.tick.r j hj,hs.tick.r w hw,ite_eq_right hne]
  exact ⟨_,rfl,le_rfl,hs.tick.real hd _⟩

end OnlineMetricMatching.RunningTime.RAM
