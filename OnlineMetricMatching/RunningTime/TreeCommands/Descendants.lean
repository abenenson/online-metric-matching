module

public import OnlineMetricMatching.RunningTime.TreeCommands.TreeCells

/-!
# Computing the number of distinct descendants

Surjectivity here concerns the local copy placement *after* projection.
A label contributes exactly when it lies in the parent and is the first
copy in its descendant. This includes duplicate sites and unary splits.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM.TreeCommands
open Finset Function OnlineMetricMatching.Tree PrivateTree
open scoped Classical

variable {X S : Type} [Fintype X] [Fintype S] {b T n : ℕ} (D : Data X S b T)
variable {k M : ℕ} {s t u : State} (p : Ports k T)
variable {D} {A : Table D}

namespace Table
variable (A) (l z : ℕ) (i : Fin b)

/-- The first label of a descendant of the given node. -/
def contributes (a : Fin b) :=
  D.H.cell l (D.site a) = D.H.cell l (D.site i) ∧ a.val ≤ (A.rep z a).val

/-- Contributing labels in the first r positions. -/
def seen (r : ℕ) : Finset (Fin b) := {a : Fin b | a.val < r ∧ A.contributes l z i a}

lemma next (r : ℕ) (hr : r < b) :
    (A.seen l z i (r+1)).card = (A.seen l z i r).card +
      if A.contributes l z i ⟨r,hr⟩ then 1 else 0 := by
  split
  next h =>
    have he : A.seen l z i (r+1) = insert ⟨r,hr⟩ (A.seen l z i r) := by
      ext a
      by_cases e : a = ⟨r,hr⟩
      · simp [seen,e,h]
      have hn : a.val ≠ r := fun eq ↦ e (Fin.ext eq)
      simp [seen,e,show a.val ≤ r ↔ a.val < r by omega]
    rw [he,card_insert_of_notMem (by simp [seen])]
  next h =>
    simp only [Nat.add_zero]
    apply congrArg Finset.card
    ext a
    by_cases e : a = ⟨r,hr⟩
    · simp [seen,e,h]
    have hn : a.val ≠ r := fun eq ↦ e (Fin.ext eq)
    simp [seen,show a.val ≤ r ↔ a.val < r by omega]

lemma total (hl : l ≤ D.H.J+1) (hz : z ≤ l) :
    (A.seen l z i b).card = (D.H.below z (D.H.cell l (D.site i))).card := by
  have hz' := hz.trans hl
  apply card_bij (fun a _ ↦ D.H.cell z (D.site a))
  · intro a ha
    have he := (mem_filter.mp ha).2.2.1
    exact mem_image_of_mem _ (he ▸ D.H.mem l (D.site a))
  · intro a ha c hc e
    have h₁ := (mem_filter.mp ha).2.2.2.trans (A.least z hz' a c e.symm)
    have h₂ := (mem_filter.mp hc).2.2.2.trans (A.least z hz' c a e)
    exact Fin.ext (le_antisymm h₁ h₂)
  intro w hw
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
  obtain ⟨s,rfl⟩ := D.onto x
  let a := D.f s
  have ea : D.site a = D.v s := by simp [a,Data.site]
  let c := A.rep z a
  have ec : D.H.cell z (D.site c) = D.H.cell z (D.site a) := A.inside _ hz' _
  refine ⟨c,mem_filter.mpr ⟨mem_univ _,c.isLt,?_,?_⟩,ec.trans (congrArg _ ea)⟩
  · have e := (A.same l hl c a).mpr fun r hr h ↦ (A.same z hz' c a).mp ec r hr (hz.trans h)
    rw [e,ea,D.H.same l _ _ hx]
  exact A.least z hz' a _ ((A.inside _ hz' c).trans ec)

end Table

/-- Count descendants at the height in 209 for the node specified by 202 and 204. -/
def countCmd : Cmd :=
  .seq (.op (.zero 211)) (scan 81 212 <|
    .seq (repCmd 209 212) <|
    .seq (sameCmd 202 212 204) <|
    .branch (.natLE 225 4) (.op (.copyN 211 211))
      (.branch (.natLE 212 223) (.op (.succ 211 211)) (.op (.copyN 211 211))))

/-- Cost of checking all labels for the representative property. -/
def countCost (M : ℕ) := 1+1+scanCost M (1+repCost M+(1+sameCost M+3))

lemma count_spec (h : Inputs A M s) {l z : ℕ} (i : Fin b)
    (hl : s.nat 202 = l) (hz : s.nat 209 = z) (hi : s.nat 204 = i.val)
    (bl : l ≤ D.H.J+1) (bz : z ≤ l) :
    Exec p countCmd s (countCost M) (fun t ↦ Keep 211 s t ∧
      t.nat 211 = (D.H.below z (D.H.cell l (D.site i))).card) := by
  let I := fun (r : ℕ) (t : State) ↦ t.nat 211 = (A.seen l z i r).card
  let u := s.tick.tick.putN 211 0
  have fu : Keep 211 s u := ((Keep.tick s _).trans (Keep.tick _ _)).trans
    (Keep.put _ 211 _ le_rfl (by decide))
  refine Exec.seq (I := fun t ↦ t = u) (Exec.op rfl rfl rfl) ?_
  rintro _ rfl
  refine (scan_spec (d := 211) p I ((fu.get 81).trans h.size)
    h.bound (by decide) (by decide) (by decide) ?_ ?_).post ?_
  · simp [I,u,State.tick,State.putN,Table.seen]
  · intro r hr t f e w
    let a : Fin b := ⟨r,hr⟩
    have ft := fu.trans f
    refine Exec.seq (rep_spec p (h.keep (ft.trans (Keep.three t _))) a
      ((ft.get 209).trans hz) (bz.trans bl) e (by decide) (by decide) (by decide) (by decide)) ?_
    rintro v ⟨g,hv⟩
    have gv := (Keep.three t _).trans g
    have fv := ft.trans (gv.lower (by decide))
    refine Exec.seq (same_spec p (h.keep (fv.trans (Keep.tick _ _))) a i
      ((fv.get 202).trans hl) bl ((gv.get 212).trans e) ((fv.get 204).trans hi)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ?_
    rintro t' ⟨g',he⟩
    have g₁ := (Keep.tick _ _).trans g'
    have gt := gv.trans (g₁.lower (by decide))
    have h₁ := ((gt.get 4).trans (ft.get 4)).trans h.zero
    have hw := (gt.get 211).trans w
    have er := (gt.get 212).trans e
    have eq : A.contributes l z i a ↔ 0 < t'.nat 225 ∧ t'.nat 212 ≤ t'.nat 223 := by
      rw [Table.contributes,he,er,g₁.get 223,hv]
    unfold Exec
    simp only [Cmd.run,Op.apply]
    repeat' split
    all_goals
      simp only [Test.holds,State.tick] at *
      simp only [Option.some.injEq,exists_eq_left']
      refine ⟨by simp [State.putN],(gt.lower (by decide)).trans ?_,by simp [State.putN,er],?_⟩
      · exact ⟨fun a _ _ ↦ Function.update_of_ne (by omega : a ≠ 211) _ _,
          fun _ _ _ ↦ rfl,rfl,rfl⟩
      simp only [I,State.putN,Function.update_of_ne (by decide : (211:ℕ) ≠ 212),
        Function.update_self,hw,A.next l z i r hr]
      rw [eq]
      split_ifs <;> omega
  rintro t ⟨g,_,w⟩
  exact ⟨fu.trans g,w.trans (A.total l z i bl bz)⟩

end OnlineMetricMatching.RunningTime.RAM.TreeCommands
