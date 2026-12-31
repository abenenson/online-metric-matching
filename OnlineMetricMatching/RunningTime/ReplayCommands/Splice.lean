module

public import OnlineMetricMatching.RunningTime.ReplayCommands.Response
public import OnlineMetricMatching.RunningTime.Commands.Footprint

/-!
# Alternating swaps in memory

Four loads find the two endpoints and their partners. Four stores
update both arrays, including when the endpoints already correspond.
Each access fits its slot and is charged for its actual addressing.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.Doubling
open Finset Function

open RAM Cmd Paths.Code
variable {k n T : ℕ} {p : Ports k T} {L : Layout} {h g : Heap}

structure Vecs (L : Layout) (k : ℕ) (h : Heap) : Prop where
  size : h.n 2 = k
  zero : h.n 4 = 0
  space : k ≤ L.width
  active : ∀ j, uses j → L.active j
  base : ∀ j, uses j → h.n j = L.base j

def loopReg (j : ℕ) := 89 ≤ j ∧ j ≤ 95
def pairSlot (j : ℕ) := j = 76 ∨ j = 77

lemma Vecs.move {v : ℕ → Prop} (a : Vecs L k h) (f : Frame h g loopReg v) : Vecs L k g :=
  ⟨(f.n 2 (by unfold loopReg; omega)).trans a.size,
    (f.n 4 (by unfold loopReg; omega)).trans a.zero,a.space,a.active,fun j hj ↦
      (f.n j (by unfold loopReg; unfold uses at hj; omega)).trans (a.base j hj)⟩

structure Pair (h : Heap) (e : Equiv.Perm (Fin k)) : Prop where
  fwd : ∀ i : Fin k, h.N 76 i.val = (e i).val
  inv : ∀ i : Fin k, h.N 77 i.val = (e.symm i).val

def exchange (e : Equiv.Perm (Fin k)) (i j : Fin k) :=
  (Equiv.swap i (e.symm j)).trans e

lemma pair_update {e : Equiv.Perm (Fin k)} (a : Pair h e) (i j : Fin k)
    (hf : g.N 76 = update (update (h.N 76) i.val j.val) (e.symm j).val (e i).val)
    (hb : g.N 77 = update (update (h.N 77) j.val i.val) (e i).val (e.symm j).val) :
    Pair g (exchange e i j) := by
  constructor
  · intro l
    rw [hf,exchange,Equiv.trans_apply]
    by_cases ht : l = e.symm j
    · rw [ht,update_self,Equiv.swap_apply_right]
    rw [update_of_ne (mt Fin.ext ht)]
    by_cases hi : l = i
    · rw [hi,update_self,Equiv.swap_apply_left,Equiv.apply_symm_apply]
    rw [update_of_ne (mt Fin.ext hi),a.fwd,Equiv.swap_apply_of_ne_of_ne hi ht]
  intro l
  rw [hb,exchange,Equiv.symm_trans_apply,Equiv.symm_swap]
  by_cases ht : l = e i
  · rw [ht,update_self,Equiv.symm_apply_apply,Equiv.swap_apply_left]
  rw [update_of_ne (mt Fin.ext ht)]
  by_cases hj : l = j
  · rw [hj,update_self,Equiv.swap_apply_right]
  rw [update_of_ne (mt Fin.ext hj),a.inv,Equiv.swap_apply_of_ne_of_ne
    (fun he ↦ ht (e.symm_apply_eq.mp he)) (e.symm.injective.ne hj)]

def fuseTime (L : Layout) := 7 + 8*L.charge

attribute [local simp] Heap.set Heap.put

lemma fuse_spec (a : Vecs L k h) {e : Equiv.Perm (Fin k)} (b : Pair h e)
    (l i j : Fin k) (hl : h.n 89 = l.val) (hi : h.N 73 l.val = i.val)
    (hj : h.N 72 l.val = j.val) :
    Runs p L Code.fuse h (fuseTime L) (fun t ↦ Frame h t (fun r ↦ 90 ≤ r ∧ r ≤ 93) pairSlot ∧
      Pair t (exchange e i j)) := by
  unfold Code.fuse
  refine Runs.weaken (
    Step.seq (Step.get (by decide) ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
    (x := l.val) (y := i.val)
    ⟨a.active _ (by unfold uses; omega),by simpa using a.base 73 (by unfold uses; omega),
      by simp [a.zero],by simp [hl],
      l.isLt.trans_le a.space⟩ (by simp [hi])) <|
    Step.seq (Step.get (by decide) ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
    (x := l.val) (y := j.val)
    ⟨a.active _ (by unfold uses; omega),by simpa using a.base 72 (by unfold uses; omega),
      by simp [a.zero],by simp [hl],
      l.isLt.trans_le a.space⟩ (by simp [hj])) <|
    Step.seq (Step.get (by decide) ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
    (x := j.val) (y := (e.symm j).val)
    ⟨a.active _ (by unfold uses; omega),by simpa using a.base 77 (by unfold uses; omega),
      by simp [a.zero],by simp,
      j.isLt.trans_le a.space⟩ (by simp [b.inv])) <|
    Step.seq (Step.get (by decide) ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
    (x := i.val) (y := (e i).val)
    ⟨a.active _ (by unfold uses; omega),by simpa using a.base 76 (by unfold uses; omega),
      by simp [a.zero],by simp,
      i.isLt.trans_le a.space⟩ (by simp [b.fwd])) <|
    Step.seq (Step.put ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
    (x := i.val) (y := j.val)
    ⟨a.active _ (by unfold uses; omega),by simpa using a.base 76 (by unfold uses; omega),
      by simp [a.zero],by simp,
      i.isLt.trans_le a.space⟩ (by simp)) <|
    Step.seq (Step.put ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
    (x := (e.symm j).val) (y := (e i).val)
    ⟨a.active _ (by unfold uses; omega),by simpa using a.base 76 (by unfold uses; omega),
      by simp [a.zero],by simp,
      (e.symm j).isLt.trans_le a.space⟩ (by simp)) <|
    Step.seq (Step.put ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
    (x := j.val) (y := i.val)
    ⟨a.active _ (by unfold uses; omega),by simpa using a.base 77 (by unfold uses; omega),
      by simp [a.zero],by simp,
      j.isLt.trans_le a.space⟩ (by simp)) <|
    Step.done (Step.put ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
    (x := (e i).val) (y := (e.symm j).val)
    ⟨a.active _ (by unfold uses; omega),by simpa using a.base 77 (by unfold uses; omega),
      by simp [a.zero],by simp,
      (e i).isLt.trans_le a.space⟩ (by simp)) ?_) ?_
  · constructor
    · refine ⟨?_,fun _ _ ↦ rfl,?_,fun _ _ ↦ rfl⟩
      · intro r hr
        simp [show r ≠ 90 by omega,show r ≠ 91 by omega,
          show r ≠ 92 by omega,show r ≠ 93 by omega]
      intro r hr
      unfold pairSlot at hr
      simp [show r ≠ 76 by omega,show r ≠ 77 by omega]
    exact pair_update b i j (by simp) (by simp)
  unfold fuseTime
  omega

end OnlineMetricMatching.RunningTime.Doubling
