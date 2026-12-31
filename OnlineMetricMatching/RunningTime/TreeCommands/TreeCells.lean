module

public import OnlineMetricMatching.RunningTime.TreeCommands.Memory

/-!
# Constructing cells from winning identifiers

The suffix test compares the winning identifiers down through the
requested split. A scan then gives the smallest local copy in the
cell. Neither test looks at the magnitudes of identifiers.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM.TreeCommands
open Finset Function OnlineMetricMatching.Tree PrivateTree
open scoped Classical

variable {X S : Type} [Fintype X] [Fintype S] {b T n : ℕ} (D : Data X S b T)
variable {k M : ℕ} {s t u : State} (p : Ports k T)
variable {D} {A : Table D}

/-- Test cell equality at height in l for the two labels in a and c. -/
def sameCmd (l a c : ℕ) : Cmd :=
  .seq (.op (.copyN 225 3)) (scan 23 226 <|
    .seq (readN 227 24 81 226 a) <|
    .seq (readN 228 24 81 226 c) <|
    .branch (.natLE l 226)
      (.branch (.natLE 227 228)
        (.branch (.natLE 228 227) (.op (.copyN 225 225)) (.op (.zero 225)))
        (.op (.zero 225)))
      (.op (.copyN 225 225)))

/-- Cost of comparing all winning identifiers in a suffix. -/
def sameCost (M : ℕ) := 1+1+scanCost M (1+access M+(1+access M+4))

lemma winRead (h : Inputs A M s) {d a r : ℕ} (i : Fin b)
    (hr : r < D.H.J+1) (he : s.nat 226 = r) (hi : s.nat a = i.val)
    (hd : d ≤ 229) (ha : a ≠ 1) :
    Exec p (readN d 24 81 226 a) s (access M) (fun t ↦ Keep d s t ∧ t.nat d = A.win r i) := by
  apply (read p h.base h.top (h.size.le.trans h.bound)
    (he.le.trans (hr.le.trans (Nat.le_of_succ_le h.high)))
    (hi.le.trans (i.isLt.le.trans h.bound)) hd (by decide) (by decide) (by decide) ha).post
  rintro t ⟨f,e⟩
  exact ⟨f,by rw [e,index,he,hi,h.size,h.wins _ hr]⟩

private def cmp (l : ℕ) :=
    Cmd.branch (.natLE l 226)
      (.branch (.natLE 227 228)
        (.branch (.natLE 228 227) (.op (.copyN 225 225)) (.op (.zero 225)))
        (.op (.zero 225)))
      (.op (.copyN 225 225))

private lemma cmp_spec (s : State) (l : ℕ) :
    Exec p (cmp l) s 4 (fun t ↦ Keep 225 s t ∧ t.nat 226 = s.nat 226 ∧
      (0 < t.nat 225 ↔ 0 < s.nat 225 ∧ (s.nat l ≤ s.nat 226 → s.nat 227 = s.nat 228))) := by
  unfold cmp Exec
  simp only [Cmd.run,Op.apply]
  repeat' split
  all_goals simp only [Test.holds,State.tick] at *
  all_goals
    simp only [Option.some.injEq,exists_eq_left']
    refine ⟨by simp [State.putN],⟨?_,fun _ _ _ ↦ rfl,rfl,rfl⟩,
      by simp [State.putN],?_⟩
  all_goals first
    | exact fun i _ _ ↦ Function.update_of_ne (by omega : i ≠ 225) _ _
    | simp [State.putN]; omega

lemma same_spec (h : Inputs A M s) {l a c z : ℕ} (i j : Fin b)
    (hl : s.nat l = z) (hz : z ≤ D.H.J+1) (hi : s.nat a = i.val) (hj : s.nat c = j.val)
    (el : l ≠ 1) (ea : a ≠ 1) (ec : c ≠ 1) (bl : l < 225) (ba : a < 225) (bc : c < 225) :
    Exec p (sameCmd l a c) s (sameCost M) (fun t ↦ Keep 225 s t ∧
      (0 < t.nat 225 ↔ D.H.cell z (D.site i) = D.H.cell z (D.site j))) := by
  let I := fun (r : ℕ) (t : State) ↦
    (0 < t.nat 225 ↔ ∀ q < r, z ≤ q → A.win q i = A.win q j)
  let u := s.tick.tick.putN 225 (s.nat 3)
  have fu : Keep 225 s u := ((Keep.tick s _).trans (Keep.tick _ _)).trans
    (Keep.put _ 225 _ le_rfl (by decide))
  refine Exec.seq (I := fun t ↦ t = u) (Exec.op rfl rfl rfl) ?_
  rintro _ rfl
  refine (scan_spec (d := 225) p I ((fu.get 23).trans h.height)
    (Nat.le_of_succ_le h.high) (by decide) (by decide) (by decide) ?_ ?_).post ?_
  · simp [I,u,State.tick,State.putN,h.one]
  · intro r hr t f e w
    have ft := fu.trans f
    refine Exec.seq (winRead p (h.keep (ft.trans (Keep.three _ _))) i hr e
      ((ft.get a ea ba).trans hi) (by decide) ea) ?_
    rintro v ⟨g,x⟩
    have gt : Keep 227 t v := (Keep.three t _).trans g
    have fv := ft.trans (gt.lower (by decide))
    refine Exec.seq (winRead p (h.keep (fv.trans (Keep.tick _ _))) j hr ((g.get 226).trans e)
      ((fv.get c ec bc).trans hj) (by decide) ec) ?_
    rintro b' ⟨g',y⟩
    refine (cmp_spec p b' l).post ?_
    rintro t' ⟨f',e',w'⟩
    have gb : Keep 227 t b' := gt.trans ((Keep.tick _ _).trans (g'.lower (by decide)))
    have er := (gb.get 226).trans e
    refine ⟨(gb.lower (by decide)).trans f',e'.trans er,?_⟩
    change 0 < t.nat 225 ↔ _ at w
    simp only [I,State.putN,State.tick,Function.update_of_ne (by decide : 225 ≠ (226:ℕ)),w',
      gb.get 225,gb.get l el (by omega),ft.get l el bl,
      hl,er,g'.get 227,x,y,w]
    constructor
    · rintro ⟨h₁,h₂⟩ q hq hq'
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hq) with hq|rfl
      · exact h₁ _ hq hq'
      exact h₂ hq'
    intro hn
    exact ⟨fun q hq ↦ hn q (by omega),hn r (by omega)⟩
  rintro t ⟨g,_,w⟩
  exact ⟨fu.trans g,w.trans (A.same _ hz i j).symm⟩

/-- Return the first label sharing the indicated cell with a. -/
def repCmd (l a : ℕ) : Cmd :=
  .seq (.op (.copyN 223 81)) (scan 81 224 <|
    .seq (sameCmd l 224 a) <|
    .branch (.natLE 223 224) (.op (.copyN 223 223))
      (.branch (.natLE 225 4) (.op (.copyN 223 223)) (.op (.copyN 223 224))))

/-- Tick bound for one representative scan. -/
def repCost (M : ℕ) := 1+1+scanCost M (1+sameCost M+3)

lemma rep_spec (h : Inputs A M s) {l a z : ℕ} (i : Fin b)
    (hl : s.nat l = z) (hz : z ≤ D.H.J+1) (hi : s.nat a = i.val)
    (el : l ≠ 1) (ea : a ≠ 1) (bl : l < 223) (ba : a < 223) :
    Exec p (repCmd l a) s (repCost M) (fun t ↦ Keep 223 s t ∧
      t.nat 223 = (A.rep z i).val) := by
  let v := (A.rep z i).val
  let I := fun (r : ℕ) (t : State) ↦ t.nat 223 = if v < r then v else b
  let u := s.tick.tick.putN 223 (s.nat 81)
  have fu : Keep 223 s u := ((Keep.tick s _).trans (Keep.tick _ _)).trans
    (Keep.put _ 223 _ le_rfl (by decide))
  refine Exec.seq (I := fun t ↦ t = u) (Exec.op rfl rfl rfl) ?_
  rintro _ rfl
  refine (scan_spec (d := 223) p I ((fu.get 81).trans h.size)
    h.bound (by decide) (by decide) (by decide) ?_ ?_).post ?_
  · simp [I,u,State.tick,State.putN,h.size]
  · intro r hr t f e w
    have ft := fu.trans f
    have g := ft.trans (Keep.three _ _)
    refine Exec.seq (same_spec p (h.keep g) ⟨r,hr⟩ i
      ((ft.get l el bl).trans hl) hz e ((ft.get a ea ba).trans hi)
      el (by decide) ea (by omega) (by decide) (by omega)) ?_
    rintro t' ⟨g',he⟩
    have gt := (Keep.three t _).trans g'
    have h₁ := ((gt.get 4).trans (ft.get 4)).trans h.zero
    have hw := (gt.get 223).trans w
    have er := (gt.get 224).trans e
    have force : 0 < t'.nat 225 → v ≤ r := fun m ↦ A.least _ hz i ⟨r,hr⟩ (he.mp m)
    have eq : v = r → 0 < t'.nat 225 := by
      intro hv
      apply he.mpr
      rw [show (⟨r,hr⟩ : Fin b) = A.rep z i from Fin.ext hv.symm]
      exact A.inside _ hz _
    unfold Exec
    simp only [Cmd.run,Op.apply]
    repeat' split
    all_goals
      simp only [Test.holds,State.tick] at *
      simp only [Option.some.injEq,exists_eq_left']
      refine ⟨by simp [State.putN],(gt.lower (by decide)).trans ?_,by simp [State.putN,er],?_⟩
      · exact ⟨fun a _ _ ↦ Function.update_of_ne (by omega : a ≠ 223) _ _,
          fun _ _ _ ↦ rfl,rfl,rfl⟩
      simp [I,State.putN]
      split_ifs at * <;> omega
  rintro t ⟨g,_,w⟩
  exact ⟨fu.trans g,by simpa [I,v] using w⟩

end OnlineMetricMatching.RunningTime.RAM.TreeCommands
