module

public import OnlineMetricMatching.RunningTime.ReplayCommands.Splice

/-!
# Chronological construction of the replay bijection

The two translation arrays start at the identity. Iteration j uses
row j from the oldest end of each assignment. At termination their
contents are the recursively defined translation and its inverse.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.Doubling
open Finset Function

open RAM Cmd Paths.Code
variable {k n T : ℕ} {p : Ports k T} {L : Layout} {h g : Heap}

open Code
attribute [local simp] Heap.set Heap.put

def portion (a b : Fin n → Fin k) : ℕ → Equiv.Perm (Fin k)
  | 0 => Equiv.refl _
  | m+1 => if h : m < n then exchange (portion a b m) (a (Fin.rev ⟨m,h⟩))
      (b (Fin.rev ⟨m,h⟩)) else portion a b m

lemma portion_tail (a b : Fin (n+1) → Fin k) (m : ℕ) (hm : m ≤ n) :
    portion a b m = portion (Fin.tail a) (Fin.tail b) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [portion,dite_eq_left (by omega),ih (by omega)]
    conv_rhs => rw [portion,dite_eq_left (show m < n from hm)]
    have he : (⟨m,by omega⟩ : Fin (n+1)).rev = (⟨m,hm⟩ : Fin n).rev.succ := by
      apply Fin.ext
      simp [Fin.rev]
      omega
    rw [he]
    rfl

lemma portion_full (a b : Fin n → Fin k) : portion a b n = translate a b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [portion,dite_eq_left (by omega),portion_tail _ _ _ le_rfl,ih,translate]
    have he : (⟨n,by omega⟩ : Fin (n+1)).rev = 0 := by ext; simp [Fin.rev]
    rw [he]
    rfl

def Holds (h : Heap) (j : ℕ) (a : Fin n → Fin k) :=
  ∀ i, h.N j i.rev.val = (a i).val

lemma fuse_all (a : Vecs L k h) (b : Pair h (Equiv.refl (Fin k))) (hn : n ≤ k)
    (hc : h.n 71 = n) (x y : Fin n → Fin k) (hx : Holds h 73 x) (hy : Holds h 72 y) :
    Runs p L (each 89 71 fuse) h (eachTime n (fuseTime L))
      (fun t ↦ Frame h t loopReg pairSlot ∧ Pair t (translate x y)) := by
  let I := fun j t ↦ Frame h t loopReg pairSlot ∧ t.n 89 = j ∧ Pair t (portion x y j)
  apply Runs.eachBound I _ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ (by decide) hc
  · exact ⟨(Frame.refl _).set (by unfold loopReg; omega) _,by simp,⟨b.fwd,b.inv⟩⟩
  · rintro j hj r ⟨f,hr,he⟩
    let i : Fin n := ⟨j,hj⟩
    apply (fuse_spec (a.move f) he ⟨j,hj.trans_le hn⟩ (x i.rev) (y i.rev) hr
      (by rw [f.N 73 (by unfold pairSlot; omega)]; simpa [i] using hx i.rev)
      (by rw [f.N 72 (by unfold pairSlot; omega)]; simpa [i] using hy i.rev)).post
    rintro t ⟨ft,ht⟩
    refine ⟨(f.trans (ft.widen (by unfold loopReg; intros; omega)
      (fun _ he ↦ he))).set (by unfold loopReg; omega) _,?_,?_⟩
    · simp [ft.n 89 (by omega),hr]
    rw [portion,dite_eq_left hj]
    exact ⟨ht.fwd,ht.inv⟩
  rintro t ⟨f,_,ht⟩
  exact ⟨f,by rwa [← portion_full]⟩

def initPair := each 89 2 (seq (put 89 76 89) (put 89 77 89))

lemma initPair_spec (a : Vecs L k h) :
    Runs p L initPair h (eachTime k (1+L.charge+L.charge))
      (fun t ↦ Frame h t loopReg pairSlot ∧ Pair t (Equiv.refl (Fin k))) := by
  let I := fun j t ↦ Frame h t loopReg pairSlot ∧ t.n 89 = j ∧
    ∀ i < j, t.N 76 i = i ∧ t.N 77 i = i
  apply Runs.eachBound I _ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ (by decide) a.size
  · exact ⟨(Frame.refl _).set (by unfold loopReg; omega) _,by simp,by simp⟩
  · rintro j hj r ⟨f,hr,he⟩
    have b := a.move f
    refine Step.seq (Step.put (j := 76) ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
      ⟨b.active _ (by unfold uses; omega),b.base _ (by unfold uses; omega),b.zero,hr,
        hj.trans_le b.space⟩ hr) <|
      Step.done (Step.put (j := 77) (h := r.put 76 j j) ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
      ⟨b.active _ (by unfold uses; omega),b.base _ (by unfold uses; omega),b.zero,hr,
        hj.trans_le b.space⟩ hr) ?_
    refine ⟨((f.put (by left; rfl) _ _).put (by right; rfl) _ _).set
      (by unfold loopReg; omega) _,by simp [hr],?_⟩
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hl
    · simp
    simp [hl.ne,he i hl]
  rintro t ⟨f,_,ht⟩
  exact ⟨f,fun i ↦ (ht i i.isLt).1,fun i ↦ (ht i i.isLt).2⟩

end OnlineMetricMatching.RunningTime.Doubling
