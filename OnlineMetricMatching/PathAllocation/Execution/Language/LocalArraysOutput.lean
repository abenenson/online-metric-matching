module

public import OnlineMetricMatching.PathAllocation.Execution.Language.LocalArraysCompiler
public import OnlineMetricMatching.RunningTime.Assembly.ComponentKernel

/-!
# Returning an array to the replay driver

`Stmt.plays` turns a proof about a logical result slice, for every admissible
input and arbitrary initial memory, into execution on every tape.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.LocalArrays

open RunningTime RunningTime.RAM RunningTime.Doubling

open Function

variable {k T n start i : ℕ} {s t : State} {a : Mem}

/-- Copy a single answer, advancing the source and destination pointers. -/
def emitOne : Cmd :=
  .seq (.op (.loadN 1 96)) (.seq (.op (.storeN 97 1))
    (.seq (.op (.succ 96 96)) (.op (.succ 97 97))))

private structure Cursor (s : State) (a : Mem) (start i : ℕ) (t : State) : Prop where
  frame : PolicyFrame s t
  src : t.nat 96 = s.nat 31 + (start + i)
  dst : t.nat 97 = s.nat 88 + i
  data : ∀ j, t.nat (s.nat 31 + j) = a.nat j
  done : ∀ j < i, t.nat (s.nat 88 + j) = a.nat (start + j)

private theorem emitOne_spec (p : Ports k T) (hl : Layout s) (hi : i < s.nat 82)
    (h : Cursor s a start i t) :
    Exec p emitOne t.tick 7 (Cursor s a start (i + 1)) := by
  obtain ⟨lo, high⟩ := hl.output
  have nd : 96 ≠ s.nat 88 + i := by omega
  have nd' : 97 ≠ s.nat 88 + i := by omega
  simp only [Exec, emitOne, Cmd.run, Op.apply, Option.bind_some, Option.some.injEq,
    exists_eq_left']
  refine ⟨le_rfl, ⟨?_, h.frame.real, h.frame.draws, h.frame.remaining⟩, ?_, ?_, ?_, ?_⟩
  · intro j hj l u z v
    have h₁ : j ≠ 96 := by omega
    have h₂ : j ≠ 97 := by omega
    have h₃ : j ≠ s.nat 88 + i := by omega
    simpa [State.tick, State.putN, h.dst, hj, h₁, h₂, h₃] using h.frame.nat j hj l u z v
  · simp [State.putN, State.tick, h.src, h.dst, nd, Nat.add_assoc]
  · simp [State.putN, State.tick, h.dst, nd', Nat.add_assoc]
  · intro j
    have h₁ : s.nat 31 + j ≠ 96 := by omega
    have h₂ : s.nat 31 + j ≠ 97 := by omega
    have h₃ : s.nat 31 + j ≠ s.nat 88 + i := by omega
    have h₄ : s.nat 31 + j ≠ 1 := by omega
    simpa [State.tick, State.putN, h.dst, h₁, h₂, h₃, h₄] using h.data j
  intro j hj
  have h₁ : s.nat 88 + j ≠ 96 := by omega
  have h₂ : s.nat 88 + j ≠ 97 := by omega
  have h₃ : s.nat 88 + j ≠ 1 := by omega
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | lt
  · simp [State.tick, State.putN, h.dst, h.src, h₁, h₂, h.data]
  have ne : s.nat 88 + j ≠ s.nat 88 + i := by omega
  simpa [State.tick, State.putN, h.dst, h₁, h₂, h₃, update_of_ne ne] using h.done j lt

/-- Copy the first `n` entries starting at a fixed scratch offset, in order. -/
def emit (start : ℕ) : Cmd :=
  .seq (point 31 (.direct start)) (.seq (.op (.copyN 96 1))
    (.seq (.op (.copyN 97 88)) (.loop 82 emitOne)))

def emitTime (L start k : ℕ) :=
  1 + span L start + (1 + 1 + (1 + 1 + (1 + k + k * 7)))

theorem emit_spec (p : Ports k T) (h : Rep s a t) (hn : s.nat 82 ≤ k) (start : ℕ) :
    Exec p (emit start) t (emitTime (s.nat 31) start k) (fun r ↦ PolicyFrame s r ∧
      ∀ j < s.nat 82, r.nat (s.nat 88 + j) = a.nat (start + j)) := by
  refine Exec.seq (point_spec p h.tick (base := 31) (d := .direct start)
    (b := start) (by decide) le_rfl le_rfl) ?_
  rintro r ⟨hr, val, _⟩
  let u := r.tick.tick.putN 96 (r.nat 1)
  have hu : Rep s a u := hr.tick.tick.tempN (by decide) _
  let v := u.tick.tick.putN 97 (u.nat 88)
  have hv : Rep s a v := hu.tick.tick.tempN (by decide) _
  refine Exec.seq (I := fun w ↦ w = u) (Exec.op (t := u) rfl rfl rfl) ?_
  rintro _ rfl
  refine Exec.seq (I := fun w ↦ w = v) (Exec.op (t := v) rfl rfl rfl) ?_
  rintro _ rfl
  have init : Cursor s a start 0 v.tick := by
    refine ⟨hv.tick.frame, ?_, ?_, hv.tick.nat, fun _ hj ↦ (Nat.not_lt_zero _ hj).elim⟩
    · simp [v, u, State.tick, State.putN, val, Addr.get]
    · simp [v, State.tick, State.putN, hu.reg 88 (by decide)]
  exact (Exec.loop_const (Cursor s a start) 7 (hv.reg 82 (by decide)) init
    (fun _ hi _ hw ↦ emitOne_spec p h.layout hi hw)).mono
      (Nat.add_le_add (Nat.add_le_add_left hn 1) (Nat.mul_le_mul_right 7 hn))
      fun _ g ↦ ⟨g.frame, g.done⟩

/-- The physical policy is fixed before any component or tape is supplied. -/
def Stmt.policy (c : Stmt) (start : ℕ) : Cmd := .seq c.compile (emit start)

def Stmt.policyClock (c : Stmt) (start : ℕ) (b : ℕ → ℕ) (k : ℕ) :=
  1 + c.clock b k + emitTime (slot k 29 40 96) start k

theorem Stmt.policyClock_poly (c : Stmt) (start : ℕ) {b : ℕ → ℕ} (hb : Poly b) :
    Poly (c.policyClock start b) := by
  have h := Poly.input.add (Poly.const 1)
  have hl : Poly (fun k ↦ slot k 29 40 96) :=
    ((Poly.const 256).add (h.pow 29)).add ((Poly.const 96).mul (h.pow 40))
  refine ((Poly.const 1).add (c.clock_poly hb)).add (g := fun k ↦
    emitTime (slot k 29 40 96) start k) ?_
  have hspan := (Poly.const (10 + 4 * start)).add ((Poly.const 4).mul hl)
  have hloop := ((Poly.const 1).add Poly.input).add (Poly.input.mul (Poly.const 7))
  exact ((Poly.const 1).add hspan).add
    ((Poly.const (1 + 1)).add ((Poly.const (1 + 1)).add hloop))

theorem Stmt.policy_exec (p : Ports k T) {b : ℕ → ℕ} {c : Stmt}
    (hl : Layout s) (hs : s.nat 31 = slot k 29 40 96) (hn : s.nat 82 ≤ k)
    (hc : c.Safe (input s) (b k) (scratch s)) (start : ℕ) :
    Exec p (c.policy start) s (c.policyClock start b k) (fun r ↦ PolicyFrame s r ∧
      ∀ j < s.nat 82, r.nat (s.nat 88 + j) =
        (c.run (input s) (scratch s)).nat (start + j)) := by
  unfold policyClock clock
  rw [← hs]
  exact Exec.seq (c.simulate p (Rep.initial hl).tick hc) fun _ f ↦ emit_spec p f hn start

variable {X S : Type} [MetricSpace X] [Fintype S] {v : S → X}
  {f : S ≃ Fin (Fintype.card S)} {ω : Tape T} {x : Fin n → X}

/-- The logical facts available from the caller. A request can be represented
by any copy at its site. Both request and output positions use reverse indices
because the library stores the newest arrival first. -/
structure Input.Describes (u : Input) (v : S → X) (f : S ≃ Fin (Fintype.card S))
    (k : ℕ) (ω : Tape T) (x : Fin n → X) : Prop where
  size : u.k = k
  copies : u.m = Fintype.card S
  rows : u.n = n
  requests : ∀ r, ∃ i, v i = x r ∧ u.request r.rev.val = (f i).val
  metric : ∀ i j, u.metric ((f i).val * u.m + (f j).val) = dist (v i) (v j)
  cache : ∀ j : Fin T, j.val < (k + 1) ^ 29 → u.cache j.val = max 0 (min 1 (ω j))

theorem describes (h : LocalInput v f k ω x s) : (input s).Describes v f k ω x := by
  refine ⟨h.size, h.copies, h.rows, h.requests, ?_, ?_⟩
  · intro i j
    simpa only [input, h.copies, Nat.add_assoc] using h.metric i j
  intro j hj
  simpa only [input, h.base] using h.cache j hj

theorem layout (h : LocalInput v f k ω x s) (hn : n ≤ Fintype.card S)
    (hk : Fintype.card S ≤ k) : Layout s := by
  have hp : (k + 1)^2 ≤ (k + 1)^40 := Nat.pow_le_pow_right (by omega) (by decide)
  have hr : n ≤ (k + 1)^40 := (hn.trans hk).trans (le_trans (by nlinarith) hp)
  have hm : Fintype.card S * Fintype.card S ≤ (k + 1)^40 :=
    (Nat.mul_le_mul hk hk).trans (le_trans (by nlinarith) hp)
  constructor <;>
    simp only [h.scratch, h.rows, h.copies, h.base, h.size, h.pointers 85 (by decide),
      h.pointers 87 (by decide), h.pointers 88 (by decide), slot] <;> omega

/-- A mathematical invariant on the logical banks is enough for replay.
The caller need not track registers, clocks, framing or the copy-out loop. -/
theorem Stmt.plays (c : Stmt) (start : ℕ) (b : ℕ → ℕ) {G : Tape T → Rule X S}
    (hk : Fintype.card S ≤ k)
    (correct : ∀ (ω : Tape T) {n : ℕ} (x : Fin n → X) (hn : n ≤ Fintype.card S)
      (u : Input), u.Describes v f k ω x → ∀ a : Mem,
      c.Safe u (b k) a ∧ ∀ r : Fin n, (c.run u a).nat (start + r.rev.val) =
        (f ((G ω).run x hn r)).val) :
    Plays v f k (c.policy start) (c.policyClock start b k) G := by
  intro p n x hn s h
  obtain ⟨safe, ans⟩ := correct p.tape x hn _ (describes h) (scratch s)
  have hlen : s.nat 82 ≤ k := h.rows.le.trans (hn.trans hk)
  refine (policy_exec p (layout h hn hk) h.scratch hlen (b := b) safe start).post ?_
  intro t ht
  exact ⟨ht.1, fun r ↦ (ht.2 r.rev.val (r.rev.isLt.trans_eq h.rows.symm)).trans (ans r)⟩

end OnlineMetricMatching.PathAllocation.LocalArrays
