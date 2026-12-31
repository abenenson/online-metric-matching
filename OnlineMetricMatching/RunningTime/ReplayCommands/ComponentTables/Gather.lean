module

public import OnlineMetricMatching.RunningTime.ReplayCommands.Reconcile

/-!
# Chronological vector maps

A single output invariant covers vector copies, indirect composition
and the zero-budget identity map. Each iteration may use temporary
registers above its counter and changes exactly one output entry.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.Doubling
open Finset Function

open RAM Cmd Paths.Code
variable {k n T : ℕ} {p : Ports k T} {L : Layout} {h g : Heap}
open Code
attribute [local simp] Heap.set Heap.put Heap.real Heap.store

def Single (j : ℕ) (z : ℕ) := z = j

structure Writes (h : Heap) (d i v : ℕ) (g : Heap) : Prop where
  frame : Frame h g loopReg (Single d)
  counter : g.n 89 = h.n 89
  value : g.N d = update (h.N d) i v

def VectorIs (h : Heap) (d : ℕ) (v : Fin n → ℕ) := ∀ i, h.N d i.val = v i

lemma fill {m B d : ℕ} {body : Cmd} (hm : Reg m) (hne : m ≠ 89) (hn : h.n m = n)
    (v : Fin n → ℕ) (step : ∀ (i : Fin n) r, Frame h r loopReg (Single d) → r.n 89 = i.val →
      Runs p L body r B (Writes r d i.val (v i))) :
    Runs p L (each 89 m body) h (eachTime n B)
      (fun t ↦ Frame h t loopReg (Single d) ∧ VectorIs t d v) := by
  let I := fun j t ↦ Frame h t loopReg (Single d) ∧ t.n 89 = j ∧
    ∀ i : Fin n, i.val < j → t.N d i.val = v i
  apply Runs.eachBound I _ ⟨by decide,by decide⟩ hm hne hn
  · exact ⟨(Frame.refl _).set (by unfold loopReg; omega) _,by simp,by simp⟩
  · rintro j hj r ⟨f,hr,he⟩
    apply (step ⟨j,hj⟩ r f hr).post
    intro t w
    refine ⟨(f.trans w.frame).set (by unfold loopReg; omega) _,by simp [w.counter,hr],?_⟩
    intro i hi
    change t.N d i.val = _
    rw [w.value]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with hu|hu
    · have hh : i = ⟨j,hj⟩ := Fin.ext hu
      rw [hh,update_self]
    exact (update_of_ne hu.ne _ _).trans (he i hu)
  rintro t ⟨f,_,ht⟩
  exact ⟨f,fun i ↦ ht i i.isLt⟩

lemma Vecs.at89 (a : Vecs L k h) {j i : ℕ} (hj : uses j)
    (hi : h.n 89 = i) (hlt : i < k) : VectorAt L h j 89 i :=
  ⟨a.active _ hj,a.base _ hj,a.zero,hi,hlt.trans_le a.space⟩

def copyVec (m src dst : ℕ) := each 89 m (seq (Paths.Code.get 90 src 89) (put 90 dst 89))

lemma uses_reg {j : ℕ} (hj : uses j) : Reg j := by
  unfold uses at hj
  constructor <;> omega

lemma copy_spec {m src dst : ℕ} (a : Vecs L k h) (hm : Reg m) (hne : m ≠ 89)
    (hn : h.n m = n) (hk : n ≤ k) (hs : uses src) (hd : uses dst) (hsd : src ≠ dst)
    (v : Fin n → ℕ) (hv : VectorIs h src v) :
    Runs p L (copyVec m src dst) h (eachTime n (1+L.charge+L.charge))
      (fun t ↦ Frame h t loopReg (Single dst) ∧ VectorIs t dst v) := by
  apply fill hm hne hn v
  intro i r f hr
  have b := a.move f
  have hi := i.isLt.trans_le hk
  have e : r.N src i.val = v i := by rw [f.N src hsd,hv]
  have ft : Frame r (r.set 90 (v i)) loopReg (Single dst) :=
    (Frame.refl _).set (by unfold loopReg; omega) _
  refine Step.seq (Step.get (by decide) (uses_reg hs) ⟨by decide,by decide⟩ (b.at89 hs hr hi) e) <|
    Step.done (Step.put ⟨by decide,by decide⟩ (uses_reg hd) ⟨by decide,by decide⟩
      ((b.move ft).at89 hd (by simp [hr]) hi) (y := v i) (by simp)) ?_
  exact ⟨ft.put rfl _ _,by simp,by simp⟩

lemma compose_spec (a : Vecs L k h) {e : Equiv.Perm (Fin k)} (b : Pair h e)
    (q : Equiv.Perm (Fin k)) (hq : VectorIs h 74 (fun i ↦ (q i).val)) :
    Runs p L composeLive h (eachTime k (1+L.charge+(1+L.charge+L.charge)))
      (fun t ↦ Frame h t loopReg (Single 75) ∧ VectorIs t 75 (fun i ↦ (q (e i)).val)) := by
  apply fill ⟨by decide,by decide⟩ (by decide) a.size
  intro i r f hr
  have c := a.move f
  have he : r.N 76 i.val = (e i).val := by rw [f.N 76 (by unfold Single; decide),b.fwd]
  have hq' : r.N 74 (e i).val = (q (e i)).val := by rw [f.N 74 (by unfold Single; decide),hq]
  refine Step.seq (Step.get (by decide) ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
    (c.at89 (by unfold uses; omega) hr i.isLt) he) <|
    Step.seq (Step.get (by decide) ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
      (x := (e i).val) (y := (q (e i)).val)
      ⟨c.active _ (by unfold uses; omega),by simpa using c.base 74 (by unfold uses; omega),
        by simp [c.zero],by simp,(e i).isLt.trans_le c.space⟩ (by simpa using hq')) <|
    Step.done (Step.put ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
      (x := i.val) (y := (q (e i)).val)
      ⟨c.active _ (by unfold uses; omega),by simpa using c.base 75 (by unfold uses; omega),
        by simp [c.zero],by simp [hr],i.isLt.trans_le c.space⟩ (by simp)) ?_
  refine ⟨?_,by simp,by simp⟩
  refine Frame.put ?_ (by rfl) _ _
  refine Frame.set ?_ (by unfold loopReg; omega) _
  refine Frame.set ?_ (by unfold loopReg; omega) _
  exact Frame.refl _

end OnlineMetricMatching.RunningTime.Doubling
