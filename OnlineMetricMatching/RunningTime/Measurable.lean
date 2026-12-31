module

public import OnlineMetricMatching.RunningTime.Guarantee
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Measurability of the real RAM

`Cmd.measurable_run` allows the initial memory to depend measurably on the tape.
Indirect addresses, draw cursors and loop lengths select from countably many
measurable maps. The output records failure separately from all successful states.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime

open scoped Classical

/-- Observe each register and each counter. -/
instance : MeasurableSpace State :=
  MeasurableSpace.comap (fun s ↦ (s.nat, s.real, s.ticks, s.draws, s.remaining)) inferInstance

/-- A failed run has a false flag and a fixed dummy state. -/
instance : MeasurableSpace (Option State) :=
  MeasurableSpace.comap (fun t ↦ (t.isSome, t.getD (initial 0))) inferInstance

variable {Ω α : Type} [MeasurableSpace Ω] [MeasurableSpace α] {s : Ω → State}

/-- Coordinate criterion for a measurable initial state. -/
theorem State.measurable_iff : Measurable s ↔
    Measurable (fun ω ↦ (s ω).nat) ∧ Measurable (fun ω ↦ (s ω).real) ∧
    Measurable (fun ω ↦ (s ω).ticks) ∧ Measurable (fun ω ↦ (s ω).draws) ∧
    Measurable (fun ω ↦ (s ω).remaining) := by
  rw [measurable_comap_iff]
  exact ⟨fun h ↦ ⟨h.fst, h.snd.fst, h.snd.snd.fst, h.snd.snd.snd.fst, h.snd.snd.snd.snd⟩,
    fun ⟨a,b,c,d,e⟩ ↦ a.prodMk (b.prodMk (c.prodMk (d.prodMk e)))⟩

/-- Recover the output state of a measurable computation, with a default on failure. -/
theorem State.measurable_result {t : Ω → Option State} (ht : Measurable t) :
    Measurable fun ω ↦ (t ω).getD (initial 0) :=
  (measurable_comap_iff.mp ht).snd

private lemma success (hs : Measurable s) : Measurable fun ω ↦ some (s ω) :=
  measurable_comap_iff.mpr ((measurable_const (a := true)).prodMk hs)

private lemma bind {t : Ω → Option State} {g : Ω → State → Option State}
    (ht : Measurable t) (hg : ∀ u : Ω → State, Measurable u → Measurable fun ω ↦ g ω (u ω)) :
    Measurable fun ω ↦ (t ω).bind (g ω) := by
  have flag : Measurable fun ω ↦ (t ω).isSome := (measurable_comap_iff.mp ht).fst
  have eq : (fun ω ↦ (t ω).bind (g ω)) =
      fun ω ↦ if (t ω).isSome then g ω ((t ω).getD (initial 0)) else none := by
    funext ω
    cases t ω <;> rfl
  rw [eq]
  exact Measurable.ite (measurableSet_eq_fun flag measurable_const)
    (hg _ (State.measurable_result ht)) measurable_const

private lemma select {i : Ω → ℕ} (hi : Measurable i) (f : ℕ → Ω → α)
    (hf : ∀ j, Measurable (f j)) : Measurable fun ω ↦ f (i ω) ω := by
  have h : Measurable fun p : Ω × ℕ ↦ f p.2 p.1 :=
    measurable_from_prod_countable_left hf
  exact h.comp (measurable_id.prodMk hi)

private lemma tick (hs : Measurable s) : Measurable fun ω ↦ (s ω).tick := by
  obtain ⟨n,r,t,d,q⟩ := State.measurable_iff.mp hs
  exact State.measurable_iff.mpr ⟨n,r,t.add_const 1,d,q⟩

private lemma putN (hs : Measurable s) (i : ℕ) {x : Ω → ℕ} (hx : Measurable x) :
    Measurable fun ω ↦ (s ω).putN i (x ω) := by
  obtain ⟨n,r,t,d,q⟩ := State.measurable_iff.mp hs
  exact State.measurable_iff.mpr
    ⟨measurable_update' (a := i) |>.comp (n.prodMk hx),r,t,d,q⟩

private lemma putR (hs : Measurable s) (i : ℕ) {x : Ω → ℝ} (hx : Measurable x) :
    Measurable fun ω ↦ (s ω).putR i (x ω) := by
  obtain ⟨n,r,t,d,q⟩ := State.measurable_iff.mp hs
  exact State.measurable_iff.mpr
    ⟨n,measurable_update' (a := i) |>.comp (r.prodMk hx),t,d,q⟩

variable {k T : ℕ} (sites : Fin k → Fin k → ℝ) (current : Option (Fin k → ℝ))

private lemma measurable_op (o : Op) {s : Tape T → State} (hs : Measurable s) :
    Measurable fun ω ↦ o.apply ⟨sites, current, ω⟩ (s ω) := by
  obtain ⟨hn,hr,_,hd,hq⟩ := State.measurable_iff.mp hs
  have n (i : ℕ) : Measurable fun ω ↦ (s ω).nat i := hn.eval
  have r (i : ℕ) : Measurable fun ω ↦ (s ω).real i := hr.eval
  cases o <;> simp only [Op.apply]
  case zero d => exact success (putN hs d measurable_const)
  case succ d a => exact success (putN hs d ((n a).add_const 1))
  case pred d a => exact success (putN hs d ((n a).sub_const 1))
  case copyN d a => exact success (putN hs d (n a))
  case copyR d a => exact success (putR hs d (r a))
  case cast d a => exact success (putR hs d ((measurable_of_countable Nat.cast).comp (n a)))
  case log d a =>
    exact Measurable.ite (measurableSet_lt measurable_const (r a))
      (success (putR hs d (Real.measurable_log.comp (r a)))) measurable_const
  case exp d a => exact success (putR hs d (Real.measurable_exp.comp (r a)))
  case loadN d a =>
    exact success (putN hs d (select (n a) (fun j ω ↦ (s ω).nat j) n))
  case loadR d a =>
    exact success (putR hs d (select (n a) (fun j ω ↦ (s ω).real j) r))
  case storeN d a =>
    exact select (n d) (fun j ω ↦ some ((s ω).putN j ((s ω).nat a)))
      fun j ↦ success (putN hs j (n a))
  case storeR d a =>
    exact select (n d) (fun j ω ↦ some ((s ω).putR j ((s ω).real a)))
      fun j ↦ success (putR hs j (r a))
  case add d a b => exact success (putR hs d ((r a).add (r b)))
  case sub d a b => exact success (putR hs d ((r a).sub (r b)))
  case mul d a b => exact success (putR hs d ((r a).mul (r b)))
  case div d a b =>
    exact Measurable.ite (measurableSet_eq_fun (r b) measurable_const) measurable_const
      (success (putR hs d ((r a).div (r b))))
  case sites d a b =>
    refine select (n a) (fun i ω ↦ if hi : i < k then
      if hj : (s ω).nat b < k then
        some ((s ω).putR d (sites ⟨i,hi⟩ ⟨_,hj⟩)) else none else none) ?_
    intro i
    split
    · rename_i hi
      refine select (n b) (fun j ω ↦ if hj : j < k then
        some ((s ω).putR d (sites ⟨i,hi⟩ ⟨j,hj⟩)) else none) ?_
      intro j
      split
      · exact success (putR hs d measurable_const)
      · exact measurable_const
    · exact measurable_const
  case request d a =>
    cases current with
    | none => exact measurable_const
    | some q =>
      refine select (n a) (fun i ω ↦ if hi : i < k then
        if 0 < (s ω).remaining then
          some { (s ω).putR d (q ⟨i,hi⟩) with remaining := (s ω).remaining - 1 }
        else none else none) ?_
      intro i
      split
      · rename_i hi
        obtain ⟨u,v,w,y,_⟩ := State.measurable_iff.mp
          (putR hs d (measurable_const (a := q ⟨i,hi⟩)))
        exact Measurable.ite (measurableSet_lt measurable_const hq)
          (success (State.measurable_iff.mpr ⟨u,v,w,y,hq.sub_const 1⟩)) measurable_const
      · exact measurable_const
  case draw d =>
    refine select hd (fun i ω ↦ if hi : i < T then
      some { (s ω).putR d (max 0 (min 1 (ω ⟨i,hi⟩))) with draws := (s ω).draws + 1 }
      else none) ?_
    intro i
    split
    · rename_i hi
      have h : Measurable fun ω : Tape T ↦ max 0 (min 1 (ω ⟨i,hi⟩)) := by fun_prop
      obtain ⟨u,v,w,_,z⟩ := State.measurable_iff.mp (putR hs d h)
      exact success (State.measurable_iff.mpr ⟨u,v,w,hd.add_const 1,z⟩)
    · exact measurable_const

/-- With fixed distance ports, execution is measurable in the tape, including failure. -/
theorem Cmd.measurable_run (cmd : Cmd) (sites : Fin k → Fin k → ℝ)
    (current : Option (Fin k → ℝ)) {s : Tape T → State} (hs : Measurable s) :
    Measurable fun ω ↦ cmd.run ⟨sites, current, ω⟩ (s ω) := by
  induction cmd generalizing s with
  | op o => exact measurable_op sites current o (tick hs)
  | seq a b ha hb =>
    simp only [Cmd.run]
    exact bind (ha (tick hs)) (fun _ h ↦ hb h)
  | branch test a b ha hb =>
    simp only [Cmd.run]
    refine Measurable.ite ?_ (ha (tick hs)) (hb (tick hs))
    obtain ⟨n,r,_⟩ := State.measurable_iff.mp hs
    cases test with
    | natLE i j => exact measurableSet_le (n.eval (a := i)) (n.eval (a := j))
    | realLE i j => exact measurableSet_le (r.eval (a := i)) (r.eval (a := j))
  | loop i body ih =>
    simp only [Cmd.run]
    refine select ((State.measurable_iff.mp hs).1.eval (a := i))
      (fun j ω ↦ iterations (body.run ⟨sites, current, ω⟩) j (s ω).tick) ?_
    suffices h : ∀ j (u : Tape T → State), Measurable u →
        Measurable fun ω ↦ iterations (body.run ⟨sites, current, ω⟩) j (u ω) from
      fun j ↦ h j _ (tick hs)
    intro j
    induction j with
    | zero => exact fun _ hm ↦ success hm
    | succ j hj =>
      intro u hm
      simp only [iterations]
      exact bind (ih (tick hm)) hj

end OnlineMetricMatching.RunningTime
