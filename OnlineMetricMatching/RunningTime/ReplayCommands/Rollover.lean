module

public import OnlineMetricMatching.RunningTime.ReplayCommands.ComponentTables.Gather

/-!
# Emitting and preserving the current replay

The reset bit decides whether the initialized identity is already
the desired translation. After composing the live map, indirect
lookup emits one label. Both new vectors then replace the old ones.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.Doubling
open Finset Function

open RAM Cmd Paths.Code
variable {k n T : ℕ} {p : Ports k T} {L : Layout} {h g : Heap}
open Code
attribute [local simp] Heap.set Heap.put Heap.real Heap.store

def reconcileTime (L : Layout) (k : ℕ) := 1+eachTime k (1+L.charge+L.charge)+
  (1+eachTime k (fuseTime L))

lemma reconcileCmd_spec (a : Vecs L k h) (hn : n ≤ k) (hc : h.n 71 = n)
    (x y : Fin n → Fin k) (hx : Holds h 73 x) (hy : Holds h 72 y) :
    Runs p L reconcile h (reconcileTime L k)
      (fun t ↦ Frame h t loopReg pairSlot ∧
        Pair t (if h.n 64 = 0 then Equiv.refl (Fin k) else translate x y)) := by
  unfold reconcileTime reconcile
  apply (initPair_spec a).seq
  rintro r ⟨f,b⟩
  have e := f.n 64 (by unfold loopReg; omega)
  have d := a.move f
  apply Runs.ifN (by decide) (by decide) (by decide) (by decide)
  · intro hz
    rw [d.zero,e,Nat.le_zero] at hz
    apply Runs.weaken (Step.nop.done ⟨f,by simpa [hz] using b⟩)
    unfold eachTime
    omega
  intro hz
  rw [d.zero,e,Nat.le_zero] at hz
  have hx' : Holds r 73 x := fun i ↦ by rw [f.N 73 (by unfold pairSlot; omega),hx]
  have hy' : Holds r 72 y := fun i ↦ by rw [f.N 72 (by unfold pairSlot; omega),hy]
  apply (fuse_all d b hn ((f.n 71 (by unfold loopReg; omega)).trans hc) x y hx' hy').mono
    (eachTime_mono hn le_rfl)
  exact fun _ ht ↦ ⟨f.trans ht.1,by simpa [hz] using ht.2⟩

def switchReg (j : ℕ) := loopReg j ∨ j = 0 ∨ j = 71
def switchSlot (j : ℕ) := j = 72 ∨ 74 ≤ j ∧ j ≤ 77

lemma emit_spec (a : Vecs L k h) (hn : n < k) (hc : h.n 71 = n)
    (x : Fin (n+1) → Fin k) (hx : Holds h 73 x)
    (q : Equiv.Perm (Fin k)) (hq : VectorIs h 75 (fun i ↦ (q i).val)) :
    Step p L emit h (1+L.charge+L.charge) ((h.set 90 (x 0).val).set 0 (q (x 0)).val) := by
  have e : h.N 73 n = (x 0).val := by simpa using hx 0
  refine Step.more (Step.get (by decide) ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
    ⟨a.active _ (by unfold uses; omega),a.base _ (by unfold uses; omega),a.zero,hc,
      hn.trans_le a.space⟩ e) (Step.get (by decide) ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
      ⟨a.active _ (by unfold uses; omega),by simpa using a.base 75 (by unfold uses; omega),
        by simp [a.zero],by simp,(x 0).isLt.trans_le a.space⟩ (by simpa using hq (x 0)))

def rollTime (L : Layout) (k : ℕ) := 1+eachTime k (1+L.charge+L.charge)+
  (1+eachTime k (1+L.charge+L.charge)+1)

lemma roll_spec (a : Vecs L k h) (hn : n ≤ k) (hc : h.n 68 = n)
    (x : Fin n → Fin k) (hx : Holds h 73 x)
    (q : Equiv.Perm (Fin k)) (hq : VectorIs h 75 (fun i ↦ (q i).val)) :
    Runs p L roll h (rollTime L k)
      (fun t ↦ Frame h t switchReg switchSlot ∧ t.n 71 = n ∧ t.n 0 = h.n 0 ∧
        Holds t 72 x ∧ VectorIs t 74 (fun i ↦ (q i).val)) := by
  have hx' : VectorIs h 73 (fun i : Fin n ↦ (x i.rev).val) :=
    fun i ↦ by simpa using hx i.rev
  unfold roll rollTime
  apply ((copy_spec (p := p) (dst := 72) a ⟨by decide,by decide⟩ (by decide) hc hn
    (by unfold uses; omega) (by unfold uses; omega) (by decide) _ hx').weaken
      (eachTime_mono hn le_rfl)).seq
  rintro r ⟨fr,hr⟩
  have b := a.move fr
  have hq' : VectorIs r 75 (fun i ↦ (q i).val) :=
    fun i ↦ by rw [fr.N 75 (by unfold Single; decide),hq]
  apply (copy_spec (dst := 74) b ⟨by decide,by decide⟩ (by decide) b.size le_rfl
    (by unfold uses; omega) (by unfold uses; omega) (by decide) _ hq').seq
  rintro t ⟨ft,ht⟩
  refine Step.done (Step.copyN (by decide) ⟨by decide,by decide⟩) ?_
  have fn (i : ℕ) (hi : i < 89) : t.n i = h.n i :=
    (ft.n i (by unfold loopReg; omega)).trans (fr.n i (by unfold loopReg; omega))
  refine ⟨?_,by simp [fn 68 (by decide),hc],by simp [fn 0 (by decide)],?_,ht⟩
  · refine Frame.set ?_ (by unfold switchReg; omega) _
    exact (fr.widen (fun _ e ↦ Or.inl e) (fun _ e ↦ Or.inl e)).trans
      (ft.widen (fun _ e ↦ Or.inl e) (by unfold Single; intros; omega))
  intro i
  simpa [ft.N 72 (by unfold Single; decide)] using hr i.rev

def switchTime (L : Layout) (k : ℕ) :=
  1+reconcileTime L k+(1+eachTime k (1+L.charge+(1+L.charge+L.charge))+
    (1+(1+L.charge+L.charge)+rollTime L k))

theorem switch_spec {X : Type} [MetricSpace X] {v : Fin k → X} (s : Simulation v)
    (x : Fin n → X) (y : X) (hn : n + 1 ≤ Fintype.card (Fin k))
    (a : Vecs L k h) (hc : h.n 71 = n) (hd : h.n 68 = n+1)
    (hz : h.n 64 = 0 ↔ budget v x = budget v (push y x))
    (hx : Holds h 73 (s.play (push y x) hn))
    (hy : Holds h 72 (s.play x (Nat.le_of_succ_le hn)))
    (hq : VectorIs h 74 (fun i ↦ (s.live x (Nat.le_of_succ_le hn) i).val)) :
    Runs p L switchCmd h (switchTime L k) (fun t ↦
      Frame h t switchReg switchSlot ∧ t.n 71 = n+1 ∧
      t.n 0 = (s.rule.run (push y x) hn 0).val ∧ Holds t 72 (s.play (push y x) hn) ∧
      VectorIs t 74 (fun i ↦ (s.live (push y x) hn i).val)) := by
  have hk : n < k := by simpa using hn
  have hx' : Holds h 73 (Fin.tail (s.play (push y x) hn)) := by
    intro i
    simpa [Fin.rev_succ,Fin.tail] using hx i.succ
  unfold switchCmd switchTime
  apply (reconcileCmd_spec a hk.le hc _ _ hx' hy).seq
  rintro r ⟨fr,hr⟩
  have he : Pair r (s.bridge x y hn) := by simpa [Simulation.bridge,hz] using hr
  apply (compose_spec (a.move fr) he (s.live x (Nat.le_of_succ_le hn))
    (fun i ↦ by rw [fr.N 74 (by unfold pairSlot; omega),hq])).seq
  rintro t ⟨ft,ht⟩
  have hq' : VectorIs t 75 (fun i ↦ (s.live (push y x) hn i).val) := by
    rw [Simulation.live_push]
    exact ht
  have fn (i : ℕ) (hi : i < 89) : t.n i = h.n i :=
    (ft.n i (by unfold loopReg; omega)).trans (fr.n i (by unfold loopReg; omega))
  have hx'' : Holds t 73 (s.play (push y x) hn) := by
    intro i
    rw [ft.N 73 (by unfold Single; decide),fr.N 73 (by unfold pairSlot; omega),hx]
  have b := (a.move fr).move ft
  apply (emit_spec b hk ((fn _ (by decide)).trans hc) _ hx'' _ hq').seq
  have hb : Vecs L k ((t.set 90 (s.play (push y x) hn 0).val).set 0
      (s.live (push y x) hn (s.play (push y x) hn 0)).val) := by
    refine ⟨by simp [b.size],by simp [b.zero],b.space,b.active,?_⟩
    intro j hj
    unfold uses at hj
    simp [show j ≠ 90 by omega,show j ≠ 0 by omega,b.base j hj]
  apply (roll_spec hb hk (by simp [fn 68 (by decide),hd]) _ hx'' _ hq').post
  rintro u ⟨fu,hu,ho,hw,hv⟩
  refine ⟨Frame.trans ?_ fu,hu,?_,hw,hv⟩
  · refine Frame.set (Frame.set ?_ (by unfold switchReg loopReg; omega) _)
      (by unfold switchReg; omega) _
    apply Frame.trans (fr.widen (fun _ hh ↦ Or.inl hh)
      (by unfold pairSlot switchSlot; intros; omega))
    exact ft.widen (fun _ hh ↦ Or.inl hh) (by unfold Single switchSlot; intros; omega)
  rw [ho]
  simp [Simulation.rule]

end OnlineMetricMatching.RunningTime.Doubling
