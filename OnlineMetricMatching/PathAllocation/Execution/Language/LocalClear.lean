module

public import OnlineMetricMatching.PathAllocation.Execution.Language.LocalArraysOutput

/-!
# Clearing the real workspace after a local call

`clean_spec` describes both banks after a sweep. The depth of the loop nest is
fixed in the code. `exists_clean_depth` chooses it once for all positive sizes.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.LocalArrays

open RunningTime RunningTime.RAM

/-- Zero both real temporaries before reusing their natural counterparts. -/
def cleanInit : Cmd :=
  .seq (.op (.zero 96)) (.seq (.op (.cast 96 96)) (.seq (.op (.cast 97 96))
    (.seq (.op (.succ 96 2)) (.op (.copyN 97 31)))))

/-- Each leaf writes one zero, then advances the pointer. -/
def cleanLoop : ℕ → Cmd
  | 0 => .seq (.op (.storeR 97 96)) (.op (.succ 97 97))
  | d + 1 => .loop 96 (cleanLoop d)

/-- Clear real temporaries and a consecutive block starting at scratch. -/
def clean (d : ℕ) : Cmd := .seq cleanInit (cleanLoop d)

/-- Include loop entry and the dispatch of each iteration. -/
def cleanLoopTime : ℕ → ℕ → ℕ
  | 0, _ => 3
  | d + 1, k => 1 + (k + 1) + (k + 1) * cleanLoopTime d k

/-- Five setup instructions, five sequence nodes and the sweep. -/
def cleanTime (d k : ℕ) := 1 + 9 + cleanLoopTime d k

/-- Return the answers before discarding the real workspace. -/
def Stmt.cleaned (c : Stmt) (start d : ℕ) : Cmd := .seq (c.policy start) (clean d)

/-- Bound for a complete call, including dispatch to the policy. -/
def Stmt.cleanedClock (c : Stmt) (start d : ℕ) (b : ℕ → ℕ) (k : ℕ) :=
  1 + c.policyClock start b k + cleanTime d k

/-- The loop count and pointer occupy only natural cells 96 and 97.
The real bank is zero on the two temporaries and the swept half-open interval. -/
structure Cleared (s : State) (k n : ℕ) (t : State) : Prop where
  count : t.nat 96 = k + 1
  ptr : t.nat 97 = s.nat 31 + n
  nat : ∀ i, i ≠ 96 → i ≠ 97 → t.nat i = s.nat i
  real : ∀ i, t.real i = if i = 96 ∨ i = 97 ∨ s.nat 31 ≤ i ∧ i < s.nat 31 + n
    then 0 else s.real i
  draws : t.draws = s.draws
  remaining : t.remaining = s.remaining

/-- Absorb the constant coefficient into a fixed number of extra loops. -/
theorem exists_clean_depth {b : ℕ → ℕ} (hb : Poly b) :
    ∃ d : ℕ, ∀ k : ℕ, 1 ≤ k → b k < (k + 1)^d := by
  obtain ⟨A, e, h⟩ := hb
  refine ⟨A + e, fun k hk ↦ ?_⟩
  rw [pow_add]
  have lt := A.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by omega : 2 ≤ k + 1) A)
  exact (h k).trans_lt (Nat.mul_lt_mul_of_pos_right lt (Nat.pow_pos (by omega)))

/-- Fixed nesting depth gives a polynomial sweep time. -/
theorem cleanTime_poly (d : ℕ) : Poly (cleanTime d) := by
  have h : Poly (cleanLoopTime d) := by
    induction d with
    | zero => exact Poly.const 3
    | succ d ih =>
      have h := Poly.input.add (Poly.const 1)
      exact ((Poly.const 1).add h).add (h.mul ih)
  exact (Poly.const (1 + 9)).add h

/-- The cost of cleanup preserves a polynomial policy bound. -/
theorem Stmt.cleanedClock_poly (c : Stmt) (start d : ℕ) {b : ℕ → ℕ} (hb : Poly b) :
    Poly (c.cleanedClock start d b) :=
  ((Poly.const 1).add (c.policyClock_poly start hb)).add (cleanTime_poly d)

variable {k T n : ℕ} {s t : State}

private theorem Cleared.tick (h : Cleared s k n t) : Cleared s k n t.tick :=
  ⟨h.count, h.ptr, h.nat, h.real, h.draws, h.remaining⟩

private theorem cleanInit_spec (p : Ports k T) (hk : s.nat 2 = k) :
    Exec p cleanInit s.tick 9 (Cleared s k 0) := by
  simp only [Exec, cleanInit, Cmd.run, Op.apply, Option.bind_some, Option.some.injEq,
    exists_eq_left']
  refine ⟨le_rfl, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · simp [State.tick, State.putN, State.putR, hk]
  · simp [State.tick, State.putN, State.putR]
  · intro i hi hj
    simp [State.tick, State.putN, State.putR, hi, hj]
  intro i
  simp only [State.tick, State.putN, State.putR, Function.update_self, Nat.cast_zero,
    Function.update_apply]
  split_ifs <;> first | rfl | omega

private theorem cleanLoop_spec (p : Ports k T) (d : ℕ) (h : Cleared s k n t) :
    Exec p (cleanLoop d) t (cleanLoopTime d k) (Cleared s k (n + (k + 1)^d)) := by
  induction d generalizing n t with
  | zero =>
    simp only [Exec, cleanLoop, cleanLoopTime, Cmd.run, Op.apply, Option.bind_some,
      Option.some.injEq, exists_eq_left', pow_zero]
    refine ⟨le_rfl, ?_, ?_, ?_, ?_, h.draws, h.remaining⟩
    · simp [State.putN, State.putR, State.tick, h.count]
    · simp [State.putN, State.putR, State.tick, h.ptr, Nat.add_assoc]
    · intro i hi hj
      simp [State.putN, State.putR, State.tick, hj, h.nat i hi hj]
    intro i
    have hz : t.real 96 = 0 := by simp [h.real]
    simp only [State.putN, State.putR, State.tick, Function.update_apply, h.ptr, hz, h.real]
    split_ifs <;> first | rfl | omega
  | succ d ih =>
    rw [cleanLoop, cleanLoopTime, pow_succ]
    refine Exec.loop_const (fun i ↦ Cleared s k (n + (k + 1)^d * i))
      (cleanLoopTime d k) h.count (by simpa using h.tick) ?_
    intro i _ r hr
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact ih hr.tick

/-- Execution from an arbitrary state needs only the size register. -/
theorem clean_spec (p : Ports k T) (d : ℕ) (hk : s.nat 2 = k) :
    Exec p (clean d) s (cleanTime d k) (Cleared s k ((k + 1)^d)) := by
  refine Exec.seq (cleanInit_spec p hk) ?_
  intro t ht
  simpa using cleanLoop_spec p d ht

end OnlineMetricMatching.PathAllocation.LocalArrays
