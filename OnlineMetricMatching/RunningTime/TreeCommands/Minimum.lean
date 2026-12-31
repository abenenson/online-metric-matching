module

public import OnlineMetricMatching.RunningTime.TreeCommands.Candidate

/-!
# Selecting the new occupied copy

The scan starts with label b and price one. Every genuine candidate
costs at most zero. A strict improvement changes the incumbent, so a
price tie keeps the smaller label even on exceptional tapes.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM.TreeCommands
open Finset Function OnlineMetricMatching.Tree PrivateTree
open scoped Classical

variable {X S : Type} [Fintype X] [Fintype S] {b T n : ℕ} (D : Data X S b T)
variable {k M : ℕ} {s t u : State} (p : Ports k T)
variable {D} {A : Table D}
variable {x : Fin n → X} {y : X} {l : ℕ}

/-- Incumbent and minimality certificate after the first r labels. -/
structure Best (D : Data X S b T) (x : Fin n → X) (l : ℕ) (y : X)
    (r a : ℕ) (v : ℝ) : Prop where
  valid : (a = b ∧ v = 1) ∨ ∃ i : Fin b, i.val < r ∧ D.eligible x l y i ∧
    a = i.val ∧ v = D.score (push y x) l y i
  least : ∀ i : Fin b, i.val < r → D.eligible x l y i →
    toLex (v,a) ≤ toLex (D.score (push y x) l y i,i.val)

lemma Data.nonpos (D : Data X S b T) (x : Fin n → X) (l : ℕ) (y : X) (i : Fin b) :
    D.score x l y i ≤ 0 := by
  unfold Data.score
  split
  · norm_num
  cases l with
  | zero => exact le_rfl
  | succ j =>
    rw [Data.price]
    split
    · exact (Plan.price_range _ _ _).2
    exact le_rfl

namespace Best
variable {a : ℕ} {v : ℝ} {i : Fin b}

lemma retain (w : Best D x l y i.val a v)
    (he : D.eligible x l y i → v ≤ D.score (push y x) l y i) :
    Best D x l y (i.val+1) a v := by
  constructor
  · rcases w.valid with z|⟨j,hj,hj'⟩
    · exact .inl z
    exact .inr ⟨j,by omega,hj'⟩
  intro j hj h
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with e|e
  · exact w.least _ e h
  have eq := Fin.ext e
  subst j
  apply Prod.Lex.toLex_le_toLex'.mpr
  refine ⟨he h,fun _ ↦ ?_⟩
  rcases w.valid with ⟨_,hv⟩|⟨j,hj,_,ha,_⟩
  · have := (he h).trans (D.nonpos _ _ _ _)
    linarith
  exact ha.le.trans hj.le

lemma replace (w : Best D x l y i.val a v)
    (hi : D.eligible x l y i) (he : D.score (push y x) l y i < v) :
    Best D x l y (i.val+1) i.val (D.score (push y x) l y i) := by
  refine ⟨.inr ⟨i,by omega,hi,rfl,rfl⟩,?_⟩
  intro j hj h
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with e|e
  · exact le_trans (Prod.Lex.toLex_le_toLex.mpr (.inl he)) (w.least _ e h)
  rw [Fin.ext e]

lemma result (w : Best D x l y b a v) (hl : l ≤ D.H.J+1) :
    a ≤ b ∧ ∀ i : Fin b, D.bit (push y x) l i ↔ a = i.val ∨ D.bit x l i := by
  rcases w.valid with ⟨rfl,rfl⟩|⟨j,_,hj,rfl,rfl⟩
  · refine ⟨le_rfl,fun i ↦ ?_⟩
    rw [or_iff_right (by omega : a ≠ i.val)]
    by_cases he : D.H.cell l (D.site i) = D.H.cell l y
    · have ho : D.bit x l i := by
        by_contra hn
        have ht := (Prod.Lex.toLex_le_toLex'.mp (w.least i i.isLt ⟨he,hn⟩)).1
        exact not_lt_of_ge (ht.trans (D.nonpos _ _ _ _)) zero_lt_one
      have hbit := (D.bit_at _ _ _ hl _ he).mp ho
      exact iff_of_true ((D.bit_at _ _ _ hl _ he).mpr
        ((D.node _ _ hl).property.mono x y hbit)) ho
    exact D.stable x l y i he
  refine ⟨j.isLt.le,fun i ↦ ?_⟩
  have hs : ∀ a, D.eligible x l y a → a ≠ j →
      toLex (D.score (push y x) l y j,j.val) < toLex (D.score (push y x) l y a,a.val) := by
    intro a ha hn
    exact lt_of_le_of_ne (w.least a a.isLt ha) fun e ↦
      hn (Fin.ext (congrArg (fun p : ℝ ×ₗ ℕ ↦ (ofLex p).2) e.symm))
  rw [D.select x l y hl j hj hs i,Fin.val_inj,eq_comm (a := j)]

end Best

/-- Replace the incumbent and its score. -/
def adopt : Cmd := .seq (.op (.copyN 203 204)) (.op (.copyR 203 206))
/-- Retain the incumbent without changing either bank. -/
def skip : Cmd := .op (.copyN 203 203)
/-- Test one label and replace only on strict improvement. -/
def examine : Cmd :=
  .seq testCmd <|
  .branch (.natLE 205 4) skip <|
    .seq scoreCmd (.branch (.realLE 203 206) skip adopt)

/-- Cost bound even when the price is evaluated and the incumbent changes. -/
def examineCost (M : ℕ) := 1+testCost M+(1+(1+scoreCost M+(1+3)))

/-- Effect of considering the next label on the incumbent. -/
def Updated (D : Data X S b T) (x : Fin n → X) (l : ℕ) (y : X) (i : Fin b)
    (s t : State) : Prop :=
  Keep 203 s t ∧ t.nat 204 = i.val ∧ Best D x l y (i.val+1) (t.nat 203) (t.real 203)

lemma skip_spec {B : ℕ} (hb : 1 ≤ B) {i : Fin b} (g : Keep 205 s t)
    (e : s.nat 204 = i.val) (w : Best D x l y (i.val+1) (s.nat 203) (s.real 203)) :
    Exec p skip t B (Updated D x l y i s) := by
  refine ⟨_,rfl,Nat.add_le_add_left hb _,?_,?_,?_⟩
  · exact (g.lower (by decide)).trans ((Keep.tick _ _).trans (Keep.put _ 203 _ le_rfl (by decide)))
  · simp [State.putN,State.tick,g.get 204,e]
  simp [State.putN,State.tick,g.get 203,g.getR 203,w]

lemma examine_spec (h : Inputs A M s) (w : Rows D M x y l s) (i r : Fin b)
    (hl : s.nat 202 = l) (hi : s.nat 204 = i.val) (bl : l ≤ D.H.J+1)
    (hr : s.nat 20 = r.val) (hy : D.site r = y)
    (best : Best D x l y i.val (s.nat 203) (s.real 203)) :
    Exec p examine s (examineCost M) (Updated D x l y i s) := by
  refine Exec.seq (test_spec p (h.keep (Keep.tick s 205)) (w.keep (Keep.tick s 205))
    i r hl hi bl hr hy) ?_
  rintro v ⟨fv,ev⟩
  have g := (Keep.tick _ _).trans fv
  have h₀ := (g.get 4).trans h.zero
  apply Exec.branch
  · intro hn
    change v.nat 205 ≤ v.nat 4 at hn
    exact skip_spec p (by omega) (g.trans (Keep.tick _ _)) hi
      (best.retain fun he ↦ by have := ev.mpr he; omega)
  intro hp
  change ¬ v.nat 205 ≤ v.nat 4 at hp
  have he := ev.mp (by omega)
  have g' := g.trans ((Keep.tick _ _).trans (Keep.tick _ _))
  refine Exec.seq (score_spec p (h.keep g') (w.keep g') i
    ((g.get 202).trans hl) ((g.get 204).trans hi) bl he) ?_
  rintro u ⟨fu,eu⟩
  have f := g'.trans (fu.lower (by decide))
  apply Exec.branch
  · intro hn
    change u.real 203 ≤ u.real 206 at hn
    rw [eu,f.getR 203] at hn
    exact skip_spec p (by decide) (f.trans (Keep.tick _ _)) hi (best.retain fun _ ↦ hn)
  intro hgt
  change ¬ u.real 203 ≤ u.real 206 at hgt
  rw [eu,f.getR 203] at hgt
  have hw := best.replace he (lt_of_not_ge hgt)
  unfold adopt Exec Updated
  simp only [Cmd.run,Op.apply,Option.bind_some,Option.some.injEq,exists_eq_left']
  refine ⟨le_rfl,(f.lower (by decide)).trans ?_,?_,?_⟩
  · exact ⟨fun a _ _ ↦ Function.update_of_ne (by omega : a ≠ 203) _ _,
      fun a _ _ ↦ Function.update_of_ne (by omega : a ≠ 203) _ _,rfl,rfl⟩
  · simp [State.putN,State.putR,State.tick,f.get 204,hi]
  simp [State.putN,State.putR,State.tick,f.get 204,hi,eu,hw]

/-- Compute the new copy or return b when no free copy remains. -/
def minimum : Cmd :=
  .seq (.op (.copyN 203 81)) <|
  .seq (.op (.cast 203 3)) (scan 81 204 examine)

/-- Cost of selecting the gain at one level. -/
def minimumCost (M : ℕ) := 1+1+(1+1+scanCost M (examineCost M))

lemma minimum_spec (h : Inputs A M s) (w : Rows D M x y l s) (r : Fin b)
    (hl : s.nat 202 = l) (bl : l ≤ D.H.J+1) (hr : s.nat 20 = r.val) (hy : D.site r = y) :
    Exec p minimum s (minimumCost M) (fun t ↦ Keep 203 s t ∧ t.nat 203 ≤ b ∧
      ∀ i : Fin b, D.bit (push y x) l i ↔ t.nat 203 = i.val ∨ D.bit x l i) := by
  let I := fun j (t : State) ↦ Best D x l y j (t.nat 203) (t.real 203)
  let u := s.tick.tick.putN 203 (s.nat 81)
  let v := u.tick.tick.putR 203 ↑(s.nat 3)
  have fv : Keep 203 s v := ⟨fun a _ _ ↦ Function.update_of_ne (by omega : a ≠ 203) _ _,
    fun a _ _ ↦ Function.update_of_ne (by omega : a ≠ 203) _ _,rfl,rfl⟩
  refine Exec.seq (I := fun t ↦ t = u) (Exec.op rfl rfl rfl) ?_
  rintro _ rfl
  refine Exec.seq (I := fun t ↦ t = v) (Exec.op rfl rfl rfl) ?_
  rintro _ rfl
  refine (scan_spec (d := 203) p I ((fv.get 81).trans h.size)
    h.bound (by decide) (by decide) (by decide) ?_ ?_).post ?_
  · exact ⟨.inl (by simp [v,u,State.putN,State.putR,State.tick,h.size,h.one]),by simp⟩
  · intro j hj t f e b'
    have gt := fv.trans (f.trans ((Keep.tick _ _).trans (Keep.tick _ _)))
    refine (examine_spec p (h.keep gt) (w.keep gt) ⟨j,hj⟩ r ((gt.get 202).trans hl)
      e bl ((gt.get 20).trans hr) hy b').post ?_
    rintro q ⟨g,eq,hw⟩
    exact ⟨((Keep.tick _ _).trans (Keep.tick _ _)).trans g,eq,
      by simpa [I,State.tick,State.putN] using hw⟩
  rintro t ⟨f,_,g⟩
  exact ⟨fv.trans f,Best.result g bl⟩

end OnlineMetricMatching.RunningTime.RAM.TreeCommands
