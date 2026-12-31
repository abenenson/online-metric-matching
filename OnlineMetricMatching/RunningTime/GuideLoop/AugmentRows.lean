module

public import OnlineMetricMatching.RunningTime.PathCommands.Publish

/-!
# One augmentation per chronological row

The loop stores the new recommendation immediately after each augmentation.
The invariant applies to every matrix matching the rows read so far. This
allows the last step to use the entire given matrix without an index cast.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM.GuideLoop

open Paths Cmd Function
variable {k T b n r m : ℕ} {p : Ports k T} {L : Layout} {h g : Heap}

def rows := Code.each 33 82 (seq augmentCmd (writeN 37 47 32 230 33))

def rowsTime (L : Layout) (b n : ℕ) := eachTime n (1 + augmentTime L b + L.charge)

def loopReg (i : ℕ) := i = 33 ∨ pathReg i
def loopSlot (i : ℕ) := i = 47 ∨ pathSlot i

structure Setup (L : Layout) (b n r : ℕ) (h : Heap) : Prop where
  one : h.n 3 = 1
  zero : h.n 4 = 0
  copies : h.n 32 = b
  count : h.n 82 = n
  guide : h.n 230 = r
  amount : h.r 32 = 0
  active : ∀ d, buffer d → L.active d
  ptr : ∀ d, buffer d → h.n d = L.base d
  dest : L.active 47
  out : h.n 47 = L.base 47
  fits : b*b ≤ L.width
  row : r ≤ L.width
  room : r*b+n ≤ L.width

structure Written (h : Heap) (r : ℕ) (C : Fin n → Fin b → ℝ) (hn : n ≤ b) (g : Heap) : Prop where
  frame : Frame h g loopReg loopSlot
  real : g.R 47 = h.R 47
  other : ∀ i, (i < r*b ∨ r*b+n ≤ i) → g.N 47 i = h.N 47 i
  advice : Assigned g 47 (r*b) (optimize C hn).run

private def Prefix (h : Heap) (b r m : ℕ) (g : Heap) :=
  Frame h g loopReg loopSlot ∧ g.n 32 = b ∧ g.n 33 = m ∧ g.R 47 = h.R 47 ∧
  (∀ i, (i < r*b ∨ r*b+m ≤ i) → g.N 47 i = h.N 47 i) ∧
  ∀ (D : Fin m → Fin b → ℝ) (hm : m ≤ b),
    (∀ i j, h.R 34 (i.rev.val*b+j.val) = D i j) →
    SnapshotAt g (Work.snapshot D hm) ∧ Assigned g 47 (r*b) (optimize D hm).run

private lemma beginRows (e : Setup L b n r h) : Prefix h b r 0 (h.set 33 0) := by
  refine ⟨(Frame.refl _).set (Or.inl rfl) _,by simp [Heap.set,e.copies],
    by simp [Heap.set],rfl,fun _ _ ↦ rfl,?_⟩
  intro D hm _
  refine ⟨⟨fun i ↦ Fin.elim0 i,fun i ↦ Fin.elim0 i,?_⟩,fun i ↦ Fin.elim0 i⟩
  simp [Heap.set,e.amount,Work.snapshot,score]

private lemma nextRow (e : Setup L b n r h) (hn : n ≤ b) (hm : m < n)
    (q : Prefix h b r m g) :
    Runs p L (seq augmentCmd (writeN 37 47 32 230 33)) g (1 + augmentTime L b + L.charge)
      (fun t ↦ Prefix h b r (m+1) (t.set 33 (t.n 33 + 1))) := by
  obtain ⟨f,cb,cnt,re,other,prev⟩ := q
  have stable (i : ℕ) (hi : ¬loopReg i) := f.n i hi
  have env : Env L b m g := by
    refine ⟨(stable 3 ?_).trans e.one,(stable 4 ?_).trans e.zero,cb,cnt,hm.trans_le hn,
      e.fits,e.active,fun d hd ↦ (stable d ?_).trans (e.ptr d hd)⟩
    all_goals simp only [buffer,loopReg,pathReg,queryReg,temp] at *; omega
  let C (i : Fin m) (j : Fin b) := h.R 34 (i.rev.val*b+j.val)
  let w (j : Fin b) := h.R 34 (m*b+j.val)
  have costs : Costs g C w := by
    have eq := f.R 34 (by unfold loopSlot pathSlot scratch; omega)
    exact ⟨fun i j ↦ congrFun eq _,fun j ↦ congrFun eq _⟩
  have hl : m+1 ≤ b := hm.trans_le hn
  obtain ⟨snap,ad⟩ := prev C (Nat.le_of_succ_le hl) (fun _ _ ↦ rfl)
  apply (augmentCmd_spec env costs hl snap).seq
  rintro t ⟨ft,tb,fresh,st⟩
  have ff := f.trans (ft.widen (fun _ a ↦ Or.inr a) (fun _ a ↦ Or.inr a))
  have tc : t.n 33 = m := (ft.n _ (by unfold pathReg queryReg temp; omega)).trans cnt
  have access : Access L t 47 32 230 33 (r*b+m) := by
    have tr := (ff.n 230 (by unfold loopReg pathReg queryReg temp; omega)).trans e.guide
    refine ⟨e.dest,(ff.n 47 ?_).trans e.out,by rw [tr,tb,tc],tr ▸ ?_,?_⟩
    · unfold loopReg pathReg queryReg temp; omega
    · exact e.row
    exact lt_of_lt_of_le (Nat.add_lt_add_left hm _) e.room
  refine Step.done (Step.writeN ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
    ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ access) ?_
  have ha : ¬pathSlot 47 := by unfold pathSlot scratch; omega
  refine ⟨(ff.put (Or.inl rfl) _ _).set (Or.inl rfl) _,by simp [Heap.set,Heap.put,tb],
    by simp [Heap.set,Heap.put,tc],(ft.R _ ha).trans re,?_,?_⟩
  · intro i hi
    simp [Heap.set,Heap.put,show i ≠ r*b+m by omega,ft.N _ ha,other i (by omega)]
  intro D hd eq
  have he : D = push w C := by
    funext i j
    rw [← eq]
    cases i using Fin.cases <;> simp [push,C,w,Fin.rev_succ]
  subst D
  refine ⟨⟨?_,?_,st.amount⟩,?_⟩
  · intro i
    simpa only [Heap.set,Heap.put,update_of_ne (by decide : 35 ≠ 47)] using st.best i
  · intro i
    simpa only [Heap.set,Heap.put,update_of_ne (by decide : 36 ≠ 47)] using st.run i
  intro i
  cases i using Fin.cases with
  | zero => simp [Heap.set,Heap.put,fresh]
  | succ i =>
    have ne : r*b+i.rev.val ≠ r*b+m := by have := i.rev.isLt; omega
    simp only [Heap.set,Heap.put,update_self,Fin.rev_succ,Fin.val_castSucc]
    rw [update_of_ne ne,ft.N _ ha,ad i,optimize_push]
    simp [Paths.extend,push]

theorem rows_spec (e : Setup L b n r h) (C : Fin n → Fin b → ℝ) (hn : n ≤ b)
    (hc : ∀ i j, h.R 34 (i.rev.val*b+j.val) = C i j) :
    Runs p L rows h (rowsTime L b n) (Written h r C hn) := by
  apply Runs.eachBound (Prefix h b r) _ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
    (by decide) e.count (beginRows e) (fun _ hm _ q ↦ nextRow e hn hm q)
  rintro t ⟨f,_,_,re,other,ans⟩
  exact ⟨f,re,other,(ans C hn hc).2⟩

end OnlineMetricMatching.RunningTime.RAM.GuideLoop
