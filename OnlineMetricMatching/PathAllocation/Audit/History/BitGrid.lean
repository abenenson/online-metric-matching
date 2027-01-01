module

public import OnlineMetricMatching.PathAllocation.Audit.Scalars.InputGrid
public import OnlineMetricMatching.PathAllocation.Audit.History.BitAudit

/-!
# A fixed grid for the outer machine

`Grid.spec` checks both real banks at each executed instruction. A dispatch tick
pays for one extra numerator bit, enough for addition and subtraction. The heap
rules `Grid.mul` and `Grid.div` require a grid certificate for the particular
result written. `restore` recovers the invariant after scratch cells are cleared.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.BitGrid

open RunningTime RunningTime.RAM BitTrace

variable {k T q L M W : ℕ} {p : Ports k T} {s t : State}

/-- The input grid covers all values returned by the ports in this invocation. -/
structure Grid (p : Ports k T) (q L M W : ℕ) : Prop where
  pos : 1 ≤ q
  le : q ≤ 2 ^ L
  width : L + k + M + 1 ≤ W
  sites : ∀ i j, OnGrid q L (p.sites i j)
  current : ∀ f, p.current = some f → ∀ i, OnGrid q L (f i)
  tape : ∀ i, OnGrid q L (max 0 (min 1 (p.tape i)))

/-- The extra k bits accommodate casts even at the start of execution. -/
def I (k q L : ℕ) (s : State) : Prop :=
  NatBound k s ∧ ∀ i, OnGrid q (L + k + s.ticks) (s.real i)

/-- Returning from a local computation may clear real cells or leave them intact. -/
theorem restore (hs : I k q L s) (ht : s.ticks ≤ t.ticks) (hn : NatBound k t)
    (hr : ∀ i, t.real i = s.real i ∨ t.real i = 0) : I k q L t := by
  refine ⟨hn, fun i ↦ ?_⟩
  rcases hr i with he | he <;> rw [he]
  · exact (hs.2 i).mono (Nat.add_le_add_left ht _)
  exact OnGrid.zero

/-- Loading k into cell zero leaves the real bank empty. -/
theorem initial (k q L : ℕ) : I k q L (RunningTime.initial k) := by
  refine ⟨fun i ↦ ?_, fun _ ↦ OnGrid.zero⟩
  by_cases hi : i = 0 <;> simp [RunningTime.initial, hi]

/-- Dispatch or output consumes one tick without changing memory. -/
theorem tick (hs : I k q L s) : I k q L s.tick :=
  restore hs (Nat.le_succ _) (fun i ↦ (hs.1 i).trans (Nat.le_succ _)) fun _ ↦ .inl rfl

/-- Receipt additionally resets the request quota. -/
theorem receipt (hs : I k q L s) : I k q L { s.tick with remaining := k } :=
  tick hs

private theorem write (hs : I k q L s) (d : ℕ) {x : ℝ}
    (hx : OnGrid q (L + k + s.ticks + 1) x) :
    ∀ i, OnGrid q (L + k + s.ticks + 1) (Function.update s.real d x i) := by
  intro i
  by_cases hi : i = d
  · simpa [hi] using hx
  rw [Function.update_of_ne hi]
  exact (hs.2 i).mono (Nat.le_succ _)

namespace Grid

variable (G : Grid p q L M W)

include G in
/-- The absolute clock cap converts the growing numerator bound to a fixed width. -/
theorem real_bound (hs : I k q L s) (ht : s.ticks ≤ M) : RealBound W s := by
  have hw := G.width
  exact fun i ↦ ((hs.2 i).fits G.pos (G.le.trans
    (Nat.pow_le_pow_right (by decide) (by omega)))).mono (by omega)

include G in
private theorem check {o : Op} (hf : BitTrace.Field o) (he : o.apply p s.tick = some t)
    (ht : t.ticks ≤ M) (hs : I k q L s)
    (hr : ∀ i, OnGrid q (L + k + s.ticks + 1) (t.real i)) :
    Bounded W o s t ∧ I k q L t := by
  obtain ⟨heq, hn⟩ := op_bounds he
  have hi : I k q L t := ⟨hn k hs.1, by rw [heq, ← Nat.add_assoc]; exact hr⟩
  exact ⟨⟨hf, G.real_bound hs (by omega), G.real_bound hi ht⟩, hi⟩

include G in
/-- Each plain instruction spends at most one extra bit of numerator width. -/
theorem plain (o : Op) (hp : BitAudit.Plain o) (he : o.apply p s.tick = some t)
    (ht : t.ticks ≤ M) (hs : I k q L s) : Bounded W o s t ∧ I k q L t := by
  refine G.check (by cases o <;> trivial) he ht hs ?_
  have keep (i) := (hs.2 i).mono (Nat.le_succ _)
  have input {x : ℝ} (hx : OnGrid q L x) : OnGrid q (L + k + s.ticks + 1) x :=
    hx.mono (by omega)
  cases o <;> try contradiction
  all_goals simp only [Op.apply, Option.some.injEq] at he
  case request d a =>
    cases hq : p.current <;> simp [hq] at he
    obtain ⟨_, _, rfl⟩ := he
    exact write hs d (input (G.current _ hq _))
  all_goals
    repeat' first | split at he | contradiction
    cases he
    first
    | exact keep
    | exact write hs _ (keep _)
    | exact write hs _ ((hs.2 _).add (hs.2 _))
    | exact write hs _ ((hs.2 _).sub (hs.2 _))
    | exact write hs _ (input (G.sites _ _))
    | exact write hs _ (input (G.tape _))
    | exact write hs _ ((OnGrid.natCast G.le ((hs.1 _).trans Nat.lt_two_pow_self.le)).mono
        (by omega))

/-- Outer execution checks all registers on both sides of each instruction. -/
def spec : BitAudit.Spec p where
  M := M
  I := I k q L
  P := Bounded W
  tick := fun _ ↦ tick
  plain := fun o _ _ ↦ G.plain o

variable {A : Layout} {h : Heap} {d j w : ℕ}

private theorem special {o : Op} {x : ℝ} (hf : BitTrace.Field o)
    (step : RAM.Step p A (.op o) h 1 (h.real d x)) (hx : OnGrid q L x)
    (op : ∀ s, Rep A h s → o.apply p s.tick = some (s.tick.putR d x)) :
    G.spec.Step A (.op o) h 1 (h.real d x) := by
  intro s hr
  refine ⟨step s hr, BitAudit.Spec.Audit.op ?_⟩
  intro t he ht hs
  refine G.check hf he ht hs ?_
  rw [op s hr] at he
  cases Option.some.inj he
  exact write hs d (hx.mono (by omega))

/-- Charge a multiplication using the certificate for its actual product. -/
theorem mul (hd : d < 256) (hj : j < 256) (hw : w < 256)
    (hx : OnGrid q L (h.r j * h.r w)) :
    G.spec.Step A (.op (.mul d j w)) h 1 (h.real d (h.r j * h.r w)) := by
  refine G.special trivial (RAM.Step.mul hd hj hw) hx ?_
  intro s hr
  rw [Op.apply, hr.tick.r j hj, hr.tick.r w hw]

/-- Charge a legal division using the certificate for its actual quotient. -/
theorem div (hd : d < 256) (hj : j < 256) (hw : w < 256) (hne : h.r w ≠ 0)
    (hx : OnGrid q L (h.r j / h.r w)) :
    G.spec.Step A (.op (.div d j w)) h 1 (h.real d (h.r j / h.r w)) := by
  refine G.special trivial (RAM.Step.div hd hj hw hne) hx ?_
  intro s hr
  rw [Op.apply, hr.tick.r j hj, hr.tick.r w hw, ite_eq_right hne]

end Grid

end OnlineMetricMatching.PathAllocation.BitGrid
