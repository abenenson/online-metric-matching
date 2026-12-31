module

public import OnlineMetricMatching.RunningTime.PathCommands.Matrix

/-!
# Indexing the occupied copies

The sentinel is the number of copies. Scattering chronological row
numbers along the old injection never overwrites an earlier row and
sets exactly the entries selected by the residual graph owner test.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.Paths
open Finset Function

open RAM Cmd Code
variable {k T b n : ℕ} {p : Ports k T} {L : Layout} {h g t : Heap}
attribute [local simp] Heap.set Heap.put Heap.real Heap.store

def onlySlot (d i : ℕ) := i = d

structure Owners (h : Heap) (a : Fin n → Fin b) : Prop where
  free : ∀ s, owner a s = none → h.N 45 s.val = b
  busy : ∀ i, h.N 45 (a i).val = i.rev.val

def ownersTime (L : Layout) (b : ℕ) :=
  1+eachTime b L.charge+eachTime b (1+L.charge+L.charge)

lemma sentinel_spec (e : Env L b n h) :
    Runs p L (each 49 32 (put 32 45 49)) h (eachTime b L.charge)
      (fun t ↦ Frame h t temp (onlySlot 45) ∧ ∀ i < b, t.N 45 i = b) := by
  let I := fun j r ↦ Frame h r temp (onlySlot 45) ∧ r.n 49 = j ∧ ∀ i < j, r.N 45 i = b
  apply Runs.eachBound I _ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ (by decide) e.copies
  · exact ⟨(Frame.refl _).set (by unfold temp; omega) _,by simp,by simp⟩
  · rintro j hj r ⟨f,hr,hw⟩
    have d := e.move f (fun _ hx ↦ hx)
    refine Step.done (Step.put ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
      (d.vec (by unfold buffer; omega) hr hj) d.copies) ?_
    refine ⟨(f.put rfl _ _).set (by unfold temp; omega) _,by simp [hr],?_⟩
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hl
    · simp
    simp [hl.ne,hw i hl]
  exact fun _ ht ↦ ⟨ht.1,ht.2.2⟩

lemma owners_spec {a : Fin n → Fin b} (e : Env L b n h) (ha : Injective a)
    (hs : Stored h 35 a) :
    Runs p L owners h (ownersTime L b)
      (fun t ↦ Frame h t temp (onlySlot 45) ∧ Owners t a) := by
  unfold owners ownersTime
  apply (sentinel_spec e).seq
  rintro g ⟨fg,hg⟩
  let I := fun j r ↦ Frame h r temp (onlySlot 45) ∧ r.n 51 = j ∧
    (∀ s, owner a s = none → r.N 45 s.val = b) ∧
    ∀ i, i.rev.val < j → r.N 45 (a i).val = i.rev.val
  apply Runs.weaken _ (eachTime_mono e.count.le le_rfl)
  apply Runs.eachBound I _ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ (by decide)
    ((fg.n 33 (by unfold temp; omega)).trans e.rows)
  · exact ⟨fg.set (by unfold temp; omega) _,by simp,fun s _ ↦ hg _ s.isLt,by simp⟩
  · rintro j hj r ⟨f,hr,hf,hw⟩
    let l : Fin n := (⟨j,hj⟩ : Fin n).rev
    have eq : l.rev.val = j := by dsimp only [l]; rw [Fin.rev_rev]
    have d := e.move f (fun _ hx ↦ hx)
    have he : r.N 35 j = (a l).val := by rw [f.N 35 (by unfold onlySlot; decide),← eq,hs]
    have f' := f.set (d := 56) (by unfold temp; omega) (a l).val
    have d' := e.move f' (fun _ hx ↦ hx)
    refine Step.seq (Step.get (by decide) ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
      (d.vec (by unfold buffer; omega) hr (hj.trans e.count)) he) <|
      Step.done (Step.put ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
      (d'.vec (by unfold buffer; omega) (by simp) (a l).isLt) (y := j) (by simp [hr])) ?_
    refine ⟨(f'.put rfl _ _).set (by unfold temp; omega) _,by simp [hr],?_,?_⟩
    · intro s hu
      have hn : s.val ≠ (a l).val := fun he ↦ owner_none hu (mem_used.mpr ⟨l,(Fin.ext he).symm⟩)
      simp [hn,hf s hu]
    intro i hi
    simp only [Heap.set,Heap.put,update_self]
    by_cases hl : i = l
    · rw [hl,update_self,eq]
    have hn := mt Fin.ext (ha.ne hl)
    rw [update_of_ne hn]
    have : i.rev.val ≠ j := by rw [← eq]; exact mt Fin.ext (Fin.rev_injective.ne hl)
    exact hw i (by omega)
  rintro t ⟨f,_,hf,hw⟩
  exact ⟨f,hf,fun i ↦ hw i i.rev.isLt⟩

end OnlineMetricMatching.RunningTime.Paths
