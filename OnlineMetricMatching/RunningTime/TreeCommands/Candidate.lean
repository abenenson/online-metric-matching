module

public import OnlineMetricMatching.RunningTime.TreeCommands.Price

/-!
# Testing one label during service

Rows below the current height have already been updated. Their bits
therefore describe the forced copies of the new completion. A forced
copy receives score −2, strictly below every ordinary price.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM.TreeCommands
open Finset Function OnlineMetricMatching.Tree PrivateTree
open scoped Classical

variable {X S : Type} [Fintype X] [Fintype S] {b T n : ℕ} (D : Data X S b T)
variable {k M : ℕ} {s t u : State} (p : Ports k T)
variable {D} {A : Table D}

/-- Lower rows describe the extended history, higher rows the old history. -/
structure Rows (D : Data X S b T) (M : ℕ) (x : Fin n → X) (y : X) (l : ℕ)
    (s : State) : Prop where
  base : 230 ≤ s.nat 200
  top : s.nat 200 ≤ M
  bits : ∀ r ≤ D.H.J+1, ∀ i : Fin b, 0 < s.nat (s.nat 200 + r*b + i.val) ↔
    if r < l then D.bit (push y x) r i else D.bit x r i

variable {x : Fin n → X} {y : X} {l : ℕ}

lemma Rows.keep {d : ℕ} (w : Rows D M x y l s) (f : Keep d s t) (hd : 201 ≤ d := by decide) :
    Rows D M x y l t := by
  have g := f.lower hd
  refine ⟨by rw [g.get 200]; exact w.base,by rw [g.get 200]; exact w.top,?_⟩
  intro r hr i
  rw [g.get 200,g.nat _ (by have := w.base; omega) (.inr (by have := w.base; omega))]
  exact w.bits _ hr i

/-- Mark a free copy in the request cell by a positive value in cell 205. -/
def testCmd : Cmd :=
  .seq (sameCmd 202 204 20) <|
  .seq (readN 226 200 81 202 204) <|
  .branch (.natLE 226 4) (.op (.copyN 205 225)) (.op (.zero 205))

/-- Time to test membership and read the old occupancy bit. -/
def testCost (M : ℕ) := 1+sameCost M+(1+access M+2)

lemma test_spec (h : Inputs A M s) (w : Rows D M x y l s) (i r : Fin b)
    (hl : s.nat 202 = l) (hi : s.nat 204 = i.val) (bl : l ≤ D.H.J+1)
    (hr : s.nat 20 = r.val) (hy : D.site r = y) :
    Exec p testCmd s (testCost M) (fun t ↦ Keep 205 s t ∧
      (0 < t.nat 205 ↔ D.eligible x l y i)) := by
  refine Exec.seq (same_spec p (h.keep (Keep.tick s 225)) i r hl bl hi hr
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ?_
  rintro v ⟨fv,ev⟩
  rw [hy] at ev
  have g := ((Keep.tick _ _).trans fv).trans (Keep.tick _ _)
  have a := h.keep g
  have z := w.keep g
  refine Exec.seq (read p z.base z.top (a.size.le.trans h.bound)
    (((g.get 202).trans hl).le.trans (bl.trans (Nat.le_of_succ_le h.high)))
    (((g.get 204).trans hi).le.trans (i.isLt.le.trans h.bound))
    (by decide) (by decide) (by decide) (by decide) (by decide)) ?_
  rintro q ⟨fq,eq⟩
  have hh : 0 < q.nat 226 ↔ D.bit x l i := by
    rw [eq,index,g.get 202,hl,a.size,g.get 204,hi,z.bits _ bl,ite_eq_right (lt_irrefl _)]
  have e : 0 < q.nat 225 ↔ D.H.cell l (D.site i) = D.H.cell l y := by
    rw [fq.get 225]
    exact ev
  have f := g.trans (fq.lower (by decide))
  have h₀ := (f.get 4).trans h.zero
  unfold Exec
  simp only [Cmd.run,Op.apply]
  split <;> simp only [Test.holds,State.tick] at *
  all_goals
    simp only [Option.some.injEq,exists_eq_left']
    refine ⟨le_rfl,(f.lower (by decide)).trans ?_,?_⟩
    · exact ⟨fun a _ _ ↦ Function.update_of_ne (by omega : a ≠ 205) _ _,
        fun _ _ _ ↦ rfl,rfl,rfl⟩
    simp [Data.eligible,State.putN,← hh,← e]
    omega

/-- Give a forced candidate score −2. -/
def forceCmd : Cmd :=
  .seq (.op (.cast 206 4)) <|
  .seq (.op (.cast 207 3)) <|
  .seq (.op (.sub 206 206 207)) (.op (.sub 206 206 207))

lemma force_spec (h : Inputs A M s) :
    Exec p forceCmd s 7 (fun t ↦ Keep 206 s t ∧ t.real 206 = -2) := by
  unfold Exec
  simp [forceCmd,Cmd.run,Op.apply,State.tick,State.putR,h.one,h.zero]
  refine ⟨⟨fun _ _ _ ↦ rfl,?_,rfl,rfl⟩,by norm_num⟩
  intro i _ hi
  simp [show i ≠ 206 by omega,show i ≠ 207 by omega]

/-- Use the updated child bit to select the priority or ordinary score. -/
def scoreCmd : Cmd :=
  .seq (.op (.pred 207 202)) <|
  .seq (readN 208 200 81 207 204) <|
  .branch (.natLE 202 4) priceCmd
    (.branch (.natLE 208 4) priceCmd forceCmd)

/-- Worst-case ticks including the ordinary price loop. -/
def scoreCost (M : ℕ) := 1+1+(1+access M+(1+(1+(priceCost M+7))))

lemma score_spec (h : Inputs A M s) (w : Rows D M x y l s) (i : Fin b)
    (hl : s.nat 202 = l) (hi : s.nat 204 = i.val) (bl : l ≤ D.H.J+1)
    (he : D.eligible x l y i) :
    Exec p scoreCmd s (scoreCost M) (fun t ↦ Keep 206 s t ∧
      t.real 206 = D.score (push y x) l y i) := by
  let v := s.tick.tick.putN 207 (s.nat 202-1)
  have g : Keep 207 s v.tick := ((Keep.tick s _).trans (Keep.tick _ _)).trans
    ((Keep.put _ 207 _ le_rfl (by decide)).trans (Keep.tick _ _))
  have a := h.keep g
  have z := w.keep g
  have e : v.tick.nat 207 = l-1 := by simp [v,State.tick,State.putN,hl]
  refine Exec.seq (I := fun t ↦ t = v) (Exec.op rfl rfl rfl) ?_
  rintro _ rfl
  refine Exec.seq (read p z.base z.top (a.size.le.trans h.bound)
    (e.le.trans ((Nat.sub_le _ _).trans (bl.trans (Nat.le_of_succ_le h.high))))
    (((g.get 204).trans hi).le.trans (i.isLt.le.trans h.bound))
    (by decide) (by decide) (by decide) (by decide) (by decide)) ?_
  rintro q ⟨fq,eq⟩
  have hh (hp : 0 < l) : 0 < q.nat 208 ↔ D.bit (push y x) (l-1) i := by
    rw [eq,index,e,a.size,g.get 204,hi,z.bits _ (by omega),ite_eq_left (by omega)]
  have f := g.trans (fq.lower (by decide))
  have h₀ := (f.get 4).trans h.zero
  have h₂ := (f.get 202).trans hl
  have pr (t : State) (ft : Keep 207 s t) (hn : ¬ D.forced (push y x) l i) :
      Exec p priceCmd t (priceCost M) (fun u ↦ Keep 206 s u ∧
        u.real 206 = D.score (push y x) l y i) := by
    refine (price_spec p (h.keep ft) i ((ft.get 202).trans hl) ((ft.get 204).trans hi)
      bl y he.1).post ?_
    rintro u ⟨fu,eu⟩
    exact ⟨(ft.lower (by decide)).trans fu,by rw [Data.score,ite_eq_right hn,eu]⟩
  apply Exec.branch
  · intro hle
    change q.nat 202 ≤ q.nat 4 at hle
    exact (pr _ (f.trans (Keep.tick _ _)) (fun m ↦ by have := m.1; omega)).weaken (by omega)
  intro hgt
  change ¬ q.nat 202 ≤ q.nat 4 at hgt
  have hp : 0 < l := by omega
  have fg := f.trans ((Keep.tick _ _).trans (Keep.tick _ _))
  apply Exec.branch
  · intro hle
    change q.nat 208 ≤ q.nat 4 at hle
    exact (pr _ fg (fun m ↦ by have := (hh hp).mpr m.2; omega)).weaken (by omega)
  intro hne
  change ¬ q.nat 208 ≤ q.nat 4 at hne
  have hf : D.forced (push y x) l i := ⟨hp,(hh hp).mp (by omega)⟩
  refine (force_spec p (h.keep fg)).mono (by omega) ?_
  rintro u ⟨fu,eu⟩
  exact ⟨(fg.lower (by decide)).trans fu,by rw [Data.score,ite_eq_left hf,eu]⟩

end OnlineMetricMatching.RunningTime.RAM.TreeCommands
