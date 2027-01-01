module

public import OnlineMetricMatching.PathAllocation.Audit.Scalars.LogSeriesBits
public import OnlineMetricMatching.RunningTime.Machine

/-!
# Instruction traces on the real RAM

`Trace` records the checks on the executed path of a successful command.
`Iter` follows the successive states of a loop, keeping its entry count fixed.
`Bounded` checks the entire real bank on both sides of every instruction.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.BitTrace

open RunningTime

/-- The first state precedes dispatch. The second includes the dispatch tick. -/
abbrev Check := Op → State → State → Prop

variable {k T : ℕ}

mutual
  /-- A checked execution with the same control decisions and ticks as `Cmd.run`. -/
  inductive Trace (P : Check) (p : Ports k T) : Cmd → State → State → Prop where
    | op {o : Op} {s t : State} : o.apply p s.tick = some t → P o s t → Trace P p (.op o) s t
    | seq {a b} {s r t : State} :
        Trace P p a s.tick r → Trace P p b r t → Trace P p (.seq a b) s t
    | yes {test : Test} {a b s t} :
        test.holds s → Trace P p a s.tick t → Trace P p (.branch test a b) s t
    | no {test : Test} {a b s t} :
        ¬test.holds s → Trace P p b s.tick t → Trace P p (.branch test a b) s t
    | loop {i a} {s t : State} :
        Iter P p a (s.nat i) s.tick t → Trace P p (.loop i a) s t

  /-- Checked executions after loop entry, including the tick for each iteration. -/
  inductive Iter (P : Check) (p : Ports k T) : Cmd → ℕ → State → State → Prop where
    | zero {a s} : Iter P p a 0 s s
    | succ {a n} {s r t : State} :
        Trace P p a s.tick r → Iter P p a n r t → Iter P p a (n + 1) s t
end

/-- A syntactic test on every instruction, including both arms of a branch. -/
def AllOps (R : Op → Prop) : Cmd → Prop
  | .op o => R o
  | .seq a b | .branch _ a b => AllOps R a ∧ AllOps R b
  | .loop _ a => AllOps R a

/-- The step obligation for a fixed set of ports. -/
def Checks (P : Check) (p : Ports k T) (o : Op) : Prop :=
  ∀ ⦃s t : State⦄, o.apply p s.tick = some t → P o s t

/-- Every real register admits a rational representation within the given bound. -/
def RealBound (L : ℕ) (s : State) : Prop := ∀ i, Fits L (s.real i)

/-- Exclude exactly the two transcendental instructions. -/
def Field : Op → Prop
  | .log .. | .exp .. => False
  | _ => True

/-- A field instruction whose input and output banks fit the same bound. -/
def Bounded (L : ℕ) : Check := fun o s t ↦ Field o ∧ RealBound L s ∧ RealBound L t

/-- Natural cells are bounded by the initial allowance plus elapsed ticks. -/
def NatBound (k : ℕ) (s : State) : Prop := ∀ i, s.nat i ≤ k + s.ticks

variable {P Q : Check} {p : Ports k T} {c : Cmd} {s t : State} {n L : ℕ}

/-- A successful instruction charges one tick. Only successor can raise the maximum
of the natural bank, and the extra tick pays for that increment. -/
theorem op_bounds {o : Op} (h : o.apply p s.tick = some t) :
    t.ticks = s.ticks + 1 ∧ ∀ b, NatBound b s → NatBound b t := by
  have write (d x : ℕ) (hx : ∀ b, NatBound b s → x ≤ b + s.ticks + 1) :
      ∀ b, NatBound b s → NatBound b (s.tick.putN d x) := by
    intro b hb i
    by_cases he : i = d
    · simpa [State.putN, State.tick, he, Nat.add_assoc] using hx b hb
    simpa [State.putN, State.tick, he, Nat.add_assoc] using (hb i).trans (Nat.le_succ _)
  have keep (b) (hb : NatBound b s) : NatBound b s.tick :=
    fun i ↦ (hb i).trans (Nat.le_succ _)
  cases o <;> simp only [Op.apply, Option.some.injEq] at h
  case request =>
    cases hq : p.current <;> simp [hq] at h
    obtain ⟨_, _, rfl⟩ := h
    exact ⟨rfl, keep⟩
  all_goals
    repeat' first | split at h | contradiction
    cases h
    refine ⟨rfl, ?_⟩
    first
    | exact keep
    | apply write
      intro b hb
      first
      | exact Nat.zero_le _
      | exact Nat.succ_le_succ (hb _)
      | exact (Nat.sub_le _ _).trans (keep b hb _)
      | exact keep b hb _

/-- Lift local proofs for a loop body to the exact states in a successful iteration. -/
theorem Iter.of_run (h : iterations (c.run p) n s = some t)
    (step : ∀ ⦃u v⦄, c.run p u = some v → Trace P p c u v) : Iter P p c n s t := by
  induction n generalizing s with
  | zero => cases Option.some.inj h; exact .zero
  | succ n ih =>
    rw [iterations, Option.bind_eq_some_iff] at h
    obtain ⟨r, hr, ht⟩ := h
    exact .succ (step hr) (ih ht)

/-- Certify an arbitrary successful command by checking its instructions structurally. -/
theorem Trace.of_run (h : c.run p s = some t) (hall : AllOps (Checks P p) c) :
    Trace P p c s t := by
  induction c generalizing s t with
  | op o => exact .op h (hall h)
  | seq a b ia ib =>
    rw [Cmd.run, Option.bind_eq_some_iff] at h
    obtain ⟨r, hr, ht⟩ := h
    exact .seq (ia hr hall.1) (ib ht hall.2)
  | branch test a b ia ib =>
    rw [Cmd.run] at h
    split at h
    · exact .yes ‹_› (ia h hall.1)
    · exact .no ‹_› (ib h hall.2)
  | loop i a ih => exact .loop (Iter.of_run h fun _ _ hr ↦ ih hr hall)

/-- Every successful run has a trace before imposing any instruction checks. -/
theorem Trace.trivial (h : c.run p s = some t) : Trace (fun _ _ _ ↦ True) p c s t := by
  apply of_run h
  clear h
  induction c with
  | op => exact fun _ _ _ ↦ True.intro
  | seq _ _ ia ib | branch _ _ _ ia ib => exact ⟨ia, ib⟩
  | loop _ _ ih => exact ih

private theorem Trace.execution (h : Trace P p c s t) :
    c.run p s = some t ∧ s.ticks ≤ t.ticks := by
  induction h using Trace.rec
      (motive_2 := fun a n u v _ ↦ iterations (a.run p) n u = some v ∧ u.ticks ≤ v.ticks) with
  | op he _ => exact ⟨he, (Nat.le_succ _).trans (op_bounds he).1.ge⟩
  | seq _ _ ia ib =>
    exact ⟨by rw [Cmd.run, ia.1]; exact ib.1, (Nat.le_succ _).trans (ia.2.trans ib.2)⟩
  | yes ht _ ih => exact ⟨by rw [Cmd.run, ite_eq_left ht]; exact ih.1, (Nat.le_succ _).trans ih.2⟩
  | no ht _ ih => exact ⟨by rw [Cmd.run, ite_eq_right ht]; exact ih.1, (Nat.le_succ _).trans ih.2⟩
  | loop _ ih => exact ⟨ih.1, (Nat.le_succ _).trans ih.2⟩
  | zero => exact ⟨rfl, le_rfl⟩
  | succ _ _ ia ib =>
    exact ⟨by rw [iterations, ia.1]; exact ib.1, (Nat.le_succ _).trans (ia.2.trans ib.2)⟩

/-- Erasing the checks returns the same endpoint under the interpreter. -/
theorem Trace.run (h : Trace P p c s t) : c.run p s = some t := h.execution.1

/-- The clock never goes backwards on a checked execution. -/
theorem Trace.tick_mono (h : Trace P p c s t) : s.ticks ≤ t.ticks := h.execution.2

/-- Erase checks on an iteration, retaining the captured count. -/
theorem Iter.run (h : Iter P p c n s t) : iterations (c.run p) n s = some t := by
  induction n generalizing s with
  | zero => cases h; rfl
  | succ n ih =>
    cases h with
    | succ ha hb => rw [iterations, ha.run]; exact ih hb

/-- A suffix of a loop never decreases the clock. -/
theorem Iter.tick_mono (h : Iter P p c n s t) : s.ticks ≤ t.ticks := by
  induction n generalizing s with
  | zero => cases h; exact le_rfl
  | succ n ih =>
    cases h with
    | succ ha hb => exact (Nat.le_succ _).trans (ha.tick_mono.trans (ih hb))

/-- Strengthen the check by propagating an invariant. Each local proof may use the
upper clock bound on its own output, even deep inside nested loops. -/
theorem Trace.transfer_le {I : State → Prop} {N : ℕ} (h : Trace P p c s t)
    (hs : I s) (ht : t.ticks ≤ N) (tick : ∀ ⦃u : State⦄, I u → I u.tick)
    (step : ∀ ⦃o : Op⦄ ⦃u v : State⦄, o.apply p u.tick = some v →
      P o u v → I u → v.ticks ≤ N → Q o u v ∧ I v) :
    Trace Q p c s t ∧ I t := by
  revert hs ht
  induction h using Trace.rec
      (motive_2 := fun a n u v _ ↦ I u → v.ticks ≤ N → Iter Q p a n u v ∧ I v) with
  | op he hp =>
    intro hi hn
    obtain ⟨hq, hv⟩ := step he hp hi hn
    exact ⟨.op he hq, hv⟩
  | seq _ hb ia ib =>
    intro hi hn
    obtain ⟨ha, hr⟩ := ia (tick hi) (hb.tick_mono.trans hn)
    obtain ⟨hb', hv⟩ := ib hr hn
    exact ⟨.seq ha hb', hv⟩
  | yes he _ ih =>
    intro hi hn
    obtain ⟨ha, hv⟩ := ih (tick hi) hn
    exact ⟨.yes he ha, hv⟩
  | no he _ ih =>
    intro hi hn
    obtain ⟨hb, hv⟩ := ih (tick hi) hn
    exact ⟨.no he hb, hv⟩
  | loop _ ih =>
    intro hi hn
    obtain ⟨ha, hv⟩ := ih (tick hi) hn
    exact ⟨.loop ha, hv⟩
  | zero hi _ => exact ⟨.zero, hi⟩
  | succ _ hb ia ib hi hn =>
    obtain ⟨ha, hr⟩ := ia (tick hi) (hb.tick_mono.trans hn)
    obtain ⟨hb', hv⟩ := ib hr hn
    exact ⟨.succ ha hb', hv⟩

/-- Transfer along the executed path, using the actual final clock as the bound. -/
theorem Trace.transfer {I : State → Prop} (h : Trace P p c s t)
    (hs : I s) (tick : ∀ ⦃u : State⦄, I u → I u.tick)
    (step : ∀ ⦃o : Op⦄ ⦃u v : State⦄, o.apply p u.tick = some v →
      P o u v → I u → v.ticks ≤ t.ticks → Q o u v ∧ I v) :
    Trace Q p c s t ∧ I t :=
  h.transfer_le hs le_rfl tick step

/-- Pointwise implication suffices to weaken a trace, preserving its endpoint. -/
theorem Trace.weaken (h : Trace P p c s t)
    (f : ∀ ⦃o u v⦄, P o u v → Q o u v) : Trace Q p c s t :=
  (h.transfer (I := fun _ ↦ True) (Q := Q) True.intro (fun _ _ ↦ True.intro)
    fun _ _ _ _ hp _ _ ↦ ⟨f hp, True.intro⟩).1

/-- Natural bounds before and after each primitive, as well as at command exit. -/
theorem Trace.nat_bound {b : ℕ} (h : Trace P p c s t) (hs : NatBound b s) :
    Trace (fun o u v ↦ P o u v ∧ NatBound b u ∧ NatBound b v) p c s t ∧ NatBound b t := by
  refine h.transfer hs (fun _ hu i ↦ (hu i).trans (Nat.le_succ _)) ?_
  intro o u v he hp hu _
  have hv := (op_bounds he).2 b hu
  exact ⟨⟨hp, hu, hv⟩, hv⟩

/-- No restriction on the other state fields is needed for the natural bank. -/
theorem nat_bound_of_run {b : ℕ} (h : c.run p s = some t) (hs : NatBound b s) :
    Trace (fun _ u v ↦ NatBound b u ∧ NatBound b v) p c s t ∧ NatBound b t := by
  obtain ⟨ht, hb⟩ := (Trace.trivial h).nat_bound hs
  exact ⟨ht.weaken fun _ _ _ hp ↦ hp.2, hb⟩

/-- Lift a preservation proof for the real bank along a field trace. The local
obligation has access to the input bank, the successful instruction and its clock. -/
theorem Trace.bounded (h : Trace P p c s t) (hs : RealBound L s)
    (step : ∀ ⦃o : Op⦄ ⦃u v : State⦄, o.apply p u.tick = some v → P o u v →
      RealBound L u → v.ticks ≤ t.ticks → Field o ∧ RealBound L v) :
    Trace (Bounded L) p c s t ∧ RealBound L t := by
  refine h.transfer hs (fun _ hu ↦ hu) ?_
  intro o u v he hp hu hn
  obtain ⟨hf, hv⟩ := step he hp hu hn
  exact ⟨⟨hf, hu, hv⟩, hv⟩

/-- Increase the bit allowance uniformly, including at intermediate states. -/
theorem Trace.mono {M : ℕ} (h : Trace (Bounded L) p c s t) (hle : L ≤ M) :
    Trace (Bounded M) p c s t :=
  h.weaken fun _ _ _ hp ↦ ⟨hp.1, fun i ↦ (hp.2.1 i).mono hle, fun i ↦ (hp.2.2 i).mono hle⟩

/-- Append one executed body to a checked prefix. -/
theorem Iter.snoc {r : State} (h : Iter P p c n s r) (last : Trace P p c r.tick t) :
    Iter P p c (n + 1) s t := by
  induction n generalizing s with
  | zero => cases h; exact .succ last .zero
  | succ n ih =>
    cases h with
    | succ ha hb => exact .succ ha (ih hb)

/-- Induction along actual prefix states. The step sees both the checked prefix
and the next body execution. The original length stays fixed throughout. -/
theorem Iter.transfer (h : Iter P p c n s t) (I : ℕ → State → Prop) (init : I 0 s)
    (step : ∀ i < n, ∀ u v, Iter P p c i s u → I i u → Trace P p c u.tick v →
      v.ticks ≤ t.ticks → Trace Q p c u.tick v ∧ I (i + 1) v) :
    Iter Q p c n s t ∧ I n t := by
  have go (m i : ℕ) (e : i + m = n) (u : State) (pre : Iter P p c i s u)
      (hu : I i u) (rest : Iter P p c m u t) : Iter Q p c m u t ∧ I n t := by
    induction m generalizing i u with
    | zero =>
      cases rest
      exact ⟨.zero, (show i = n from e) ▸ hu⟩
    | succ m ih =>
      cases rest with
      | @succ _ _ _ r _ ha hb =>
        obtain ⟨ha', hr⟩ := step i (by omega) u r pre hu ha hb.tick_mono
        obtain ⟨hb', ht⟩ := ih (i + 1) (by omega) r (pre.snoc ha) hr hb
        exact ⟨.succ ha' hb', ht⟩
  exact go n 0 (Nat.zero_add _) s .zero init h

/-- Certify a loop from its successful run. At index `i` the premise identifies the
actual state after `i` iterations, before charging the next body's dispatch.
The final assertion and the trace refer to the original interpreter endpoint. -/
theorem Trace.loop_of_run {j : ℕ} (h : (Cmd.loop j c).run p s = some t)
    (I : ℕ → State → Prop) (init : I 0 s.tick)
    (step : ∀ i < s.nat j, ∀ u v, iterations (c.run p) i s.tick = some u →
      I i u → c.run p u.tick = some v → v.ticks ≤ t.ticks →
      Trace P p c u.tick v ∧ I (i + 1) v) :
    Trace P p (.loop j c) s t ∧ I (s.nat j) t := by
  rw [Cmd.run] at h
  have it := Iter.of_run h fun _ _ hr ↦ Trace.trivial hr
  obtain ⟨hit, ht⟩ := it.transfer (Q := P) I init fun i hi u v pre hu ha hv ↦
    step i hi u v pre.run hu ha.run hv
  exact ⟨.loop hit, ht⟩

/-- A structural instruction property holds on the path actually executed. -/
theorem Trace.of_allOps {R : Op → Prop} (h : c.run p s = some t) (hall : AllOps R c) :
    Trace (fun o _ _ ↦ R o) p c s t := by
  apply of_run h
  clear h
  induction c with
  | op => exact fun _ _ _ ↦ hall
  | seq _ _ ia ib | branch _ _ _ ia ib => exact ⟨ia hall.1, ib hall.2⟩
  | loop _ _ ih => exact ih hall

/-- Recover the endpoint bound even for a zero-trip loop, which executes no primitive. -/
theorem Trace.real_bound (h : Trace (Bounded L) p c s t) (hs : RealBound L s) :
    RealBound L t :=
  (h.bounded hs fun _ _ _ _ hp _ _ ↦ ⟨hp.1, hp.2.2⟩).2

end OnlineMetricMatching.PathAllocation.BitTrace
