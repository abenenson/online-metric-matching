module

public import OnlineMetricMatching.PathAllocation.Solver.Updates.LogSeries
public import OnlineMetricMatching.RunningTime.Commands.Execution

/-!
# Logarithm endpoints on the real RAM

`logCmd` uses only arithmetic, comparisons and counted loops. It returns two
endpoints in adjacent scratch cells. `logCmd_spec` covers every tape, including
the separate zero-charge branch, and `logCmd_bounds` gives the precision.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation
open RunningTime RunningTime.RAM RunningTime.Cmd

variable {k T n : ℕ} {s t r : State} {x : ℝ}

/-- Arithmetic registers 12 through 21 are volatile. All other cells and both
port counters are preserved up to the final indirect stores. -/
def Registers (s t : State) : Prop :=
  (∀ i, i < 12 ∨ 21 < i → t.nat i = s.nat i ∧ t.real i = s.real i) ∧
  t.draws = s.draws ∧ t.remaining = s.remaining

lemma Registers.trans (h : Registers s t) (g : Registers t r) : Registers s r :=
  ⟨fun i hi ↦ ⟨(g.1 i hi).1.trans (h.1 i hi).1, (g.1 i hi).2.trans (h.1 i hi).2⟩,
    g.2.1.trans h.2.1, g.2.2.trans h.2.2⟩

/-- Only the specified block at the pointer in natural register 31 and the
arithmetic registers may change. -/
def ArithmeticFrame (s t : State) (len : ℕ) : Prop :=
  (∀ i, i < 12 ∨ 21 < i → i < s.nat 31 ∨ s.nat 31 + len ≤ i →
    t.nat i = s.nat i ∧ t.real i = s.real i) ∧
  t.draws = s.draws ∧ t.remaining = s.remaining

lemma Registers.frame (h : Registers s t) {len : ℕ} (g : ArithmeticFrame t r len) :
    ArithmeticFrame s r len := by
  refine ⟨fun i hi hj ↦ ?_, g.2.1.trans h.2.1, g.2.2.trans h.2.2⟩
  rw [← (h.1 31 (by decide)).1] at hj
  exact ⟨(g.1 i hi hj).1.trans (h.1 i hi).1, (g.1 i hi hj).2.trans (h.1 i hi).2⟩

namespace LogSeries

def constants :=
  seq (op (.zero 12)) <| seq (op (.succ 13 12)) <|
  seq (op (.cast 12 12)) (op (.cast 13 13))

def normalize :=
  branch (.realLE 10 13) (op (.copyR 14 10)) (op (.div 14 13 10))

def seed :=
  seq (op (.sub 16 13 14)) <| seq (op (.copyR 17 13)) (op (.copyR 18 12))

def step :=
  seq (op (.succ 12 12)) <| seq (op (.cast 15 12)) <|
  seq (op (.mul 17 17 16)) <| seq (op (.div 19 17 15)) (op (.add 18 18 19))

def widen :=
  seq (op (.succ 12 12)) <| seq (op (.cast 15 12)) <|
  seq (op (.mul 15 15 14)) <| seq (op (.div 19 13 15)) (op (.add 19 18 19))

def endpoints :=
  branch (.realLE 10 13)
    (seq (op (.sub 20 12 19)) (op (.sub 21 12 18)))
    (seq (op (.copyR 20 18)) (op (.copyR 21 19)))

def positive :=
  seq normalize <| seq seed <| seq (loop 10 step) (seq widen endpoints)

def compute :=
  seq constants (branch (.realLE 10 12)
    (seq (op (.copyR 20 12)) (op (.copyR 21 12))) positive)

def publish :=
  seq (op (.storeR 31 20)) <| seq (op (.succ 12 31)) (op (.storeR 12 21))

/-- R10 is the argument, N10 the term count. Zero denotes an absent charge.
R[N31] and R[N31+1] receive the lower and upper endpoints for log. -/
def logCmd : Cmd := seq compute publish

private def Init (s t : State) : Prop :=
  Registers s t ∧ t.nat 12 = 0 ∧ t.real 12 = 0 ∧ t.real 13 = 1

private def LoopInv (s : State) (x : ℝ) (i : ℕ) (t : State) : Prop :=
  Registers s t ∧ t.nat 12 = i ∧ t.real 12 = 0 ∧ t.real 13 = 1 ∧
  t.real 14 = argument x ∧ t.real 16 = 1 - argument x ∧
  t.real 17 = (1 - argument x) ^ i ∧ t.real 18 = partialSum (argument x) i

private lemma constants_spec (p : Ports k T) (s : State) :
    Exec p constants s 7 (Init s) := by
  simp [Exec, constants, Cmd.run, Op.apply, State.tick, State.putN, State.putR, Init, Registers]
  intro i hi
  simp (disch := omega) only [Function.update_of_ne, and_self]

private lemma normalize_spec (p : Ports k T) (h : Init s t) (hx : s.real 10 = x)
    (hp : 0 < x) :
    Exec p normalize t 2 (fun r ↦ Init s r ∧ r.real 14 = argument x) := by
  have he := (h.1.1 10 (by decide)).2.trans hx
  have hf (a : ℝ) : Init s (t.tick.tick.putR 14 a) := by
    refine ⟨h.1.trans ?_, h.2.1, ?_, ?_⟩
    · refine ⟨fun i hi ↦ ⟨rfl, Function.update_of_ne (by omega : i ≠ 14) _ _⟩, rfl, rfl⟩
    · simpa [State.putR, State.tick] using h.2.2.1
    · simpa [State.putR, State.tick] using h.2.2.2
  unfold normalize
  apply Exec.branch (A := 1)
  · intro ht
    rw [Test.holds, he, h.2.2.2] at ht
    exact ⟨_, rfl, le_rfl, hf _, by simp [State.putR, State.tick, he, argument, ht]⟩
  · intro ht
    rw [Test.holds, he, h.2.2.2] at ht
    refine ⟨_, ?_, le_rfl, hf (t.real 13 / t.real 10), ?_⟩
    · simp [Cmd.run, Op.apply, State.tick, he, hp.ne']
    · simp [State.putR, he, h.2.2.2, argument, ht]

private lemma seed_spec (p : Ports k T) (h : Init s t) (ha : t.real 14 = argument x) :
    Exec p seed t 5 (LoopInv s x 0) := by
  simp [Exec, seed, Cmd.run, Op.apply, State.tick, State.putR, LoopInv, h.2.1, h.2.2.1,
    h.2.2.2, ha, partialSum]
  apply h.1.trans
  refine ⟨fun i hi ↦ ⟨rfl, ?_⟩, rfl, rfl⟩
  simp (disch := omega) [Function.update_of_ne]

private lemma step_spec (p : Ports k T) (h : LoopInv s x n t) :
    Exec p step t 9 (LoopInv s x (n + 1)) := by
  rcases h with ⟨hf, hn, hz, ho, ha, hb, hc, hd⟩
  simp [Exec, step, Cmd.run, Op.apply, State.tick, State.putN, State.putR, LoopInv,
    hn, hz, ho, ha, hb, hc, hd, partialSum_succ, pow_succ]
  apply hf.trans
  refine ⟨fun i hi ↦ ?_, rfl, rfl⟩
  simp (disch := omega) [Function.update_of_ne]

private def Wide (s : State) (x : ℝ) (n : ℕ) (t : State) : Prop :=
  Registers s t ∧ t.real 12 = 0 ∧ t.real 13 = 1 ∧ t.real 18 = partialSum (argument x) n ∧
    t.real 19 = partialSum (argument x) n + width x n

private lemma widen_spec (p : Ports k T) (h : LoopInv s x n t) (hp : 0 < x) :
    Exec p widen t 9 (Wide s x n) := by
  rcases h with ⟨hf, hn, hz, ho, ha, _, _, hd⟩
  have hu : 0 < argument x := by unfold argument; split <;> positivity
  simp [Exec, widen, Cmd.run, Op.apply, State.tick, State.putN, State.putR, Wide,
    hn, hz, ho, ha, hd, hu.ne', width]
  apply hf.trans
  refine ⟨fun i hi ↦ ?_, rfl, rfl⟩
  simp (disch := omega) [Function.update_of_ne]

private lemma endpoints_spec (p : Ports k T) (h : Wide s x n t) (hx : s.real 10 = x) :
    Exec p endpoints t 4 (fun r ↦ Registers s r ∧ r.real 20 = lower x n ∧
      r.real 21 = upper x n) := by
  obtain ⟨hf, hz, ho, hs, hw⟩ := h
  have he := (hf.1 10 (by decide)).2.trans hx
  unfold endpoints
  apply Exec.branch (A := 3)
  · intro ha
    rw [Test.holds, he, ho] at ha
    simp [Exec, Cmd.run, Op.apply, State.tick, State.putR, lower, upper, hz, hs, hw, ha]
    apply hf.trans
    refine ⟨fun i hi ↦ ⟨rfl, ?_⟩, rfl, rfl⟩
    simp (disch := omega) [Function.update_of_ne]
  · intro ha
    rw [Test.holds, he, ho] at ha
    simp [Exec, Cmd.run, Op.apply, State.tick, State.putR, lower, upper, hs, hw, ha]
    apply hf.trans
    refine ⟨fun i hi ↦ ⟨rfl, ?_⟩, rfl, rfl⟩
    simp (disch := omega) [Function.update_of_ne]

private lemma positive_spec (p : Ports k T) (h : Init s t) (hx : s.real 10 = x)
    (hp : 0 < x) (hn : s.nat 10 = n) :
    Exec p positive t (25 + 10 * n) (fun r ↦ Registers s r ∧ r.real 20 = lower x n ∧
      r.real 21 = upper x n) := by
  unfold positive
  rw [show 25 + 10 * n = 1 + 2 + (1 + 5 + (1 + (1+n+n*9) + (1+9+4))) by omega]
  apply Exec.seq (normalize_spec (t := t.tick) p h hx hp)
  rintro a ⟨ha, he⟩
  apply Exec.seq (seed_spec (t := a.tick) p ha he)
  intro b hb
  apply Exec.seq (Exec.loop_const (LoopInv s x) 9 ((hb.1.1 10 (by decide)).1.trans hn) hb
    (fun _ _ r hr ↦ step_spec (t := r.tick) p hr))
  intro c hc
  apply Exec.seq (widen_spec (t := c.tick) p hc hp)
  exact fun _ hd ↦ endpoints_spec p hd hx

private lemma compute_spec (p : Ports k T) (s : State) (hx : s.real 10 = x)
    (hp : 0 ≤ x) (hn : s.nat 10 = n) :
    Exec p compute s (34 + 10 * n) (fun r ↦ Registers s r ∧
      r.real 20 = (if x = 0 then 0 else lower x n) ∧
      r.real 21 = (if x = 0 then 0 else upper x n)) := by
  unfold compute
  rw [show 34 + 10 * n = 1 + 7 + (1 + (25 + 10 * n)) by omega]
  apply Exec.seq (constants_spec p s.tick)
  intro t ht
  have he := (ht.1.1 10 (by decide)).2.trans hx
  apply Exec.branch
  · intro h
    rw [Test.holds, he, ht.2.2.1] at h
    have hz := le_antisymm h hp
    apply Exec.weaken (A := 3) _ (by omega)
    simp [Exec, Cmd.run, Op.apply, State.tick, State.putR, hz, ht.2.2.1]
    apply Registers.trans (s := s) (t := t) ht.1
    refine ⟨fun i hi ↦ ⟨rfl, ?_⟩, rfl, rfl⟩
    simp (disch := omega) [Function.update_of_ne]
  · intro h
    rw [Test.holds, he, ht.2.2.1] at h
    have hpos := lt_of_not_ge h
    simp only [ite_eq_right hpos.ne']
    exact positive_spec (s := s) (t := t.tick) p ht hx hpos hn

private lemma publish_spec (p : Ports k T) (s : State) (hs : 31 < s.nat 31) :
    Exec p publish s 5 (fun t ↦ ArithmeticFrame s t 2 ∧
      t.real (s.nat 31) = s.real 20 ∧ t.real (s.nat 31 + 1) = s.real 21) := by
  simp [Exec, publish, Cmd.run, Op.apply, State.tick, State.putN, State.putR, ArithmeticFrame]
  refine ⟨fun i hi hj ↦ ?_, Function.update_of_ne (by omega : 21 ≠ s.nat 31) _ _⟩
  simp (disch := omega) [Function.update_of_ne]

/-- Run the actual program, including the zero sentinel, in at most `40 + 10*n` ticks. -/
theorem logCmd_spec (p : Ports k T) (s : State) (hx : s.real 10 = x)
    (hp : 0 ≤ x) (hn : s.nat 10 = n) (hs : 31 < s.nat 31) :
    Exec p logCmd s (40 + 10 * n) (fun t ↦ ArithmeticFrame s t 2 ∧
      t.real (s.nat 31) = (if x = 0 then 0 else lower x n) ∧
      t.real (s.nat 31 + 1) = (if x = 0 then 0 else upper x n)) := by
  unfold logCmd
  rw [show 40 + 10 * n = 1 + (34 + 10 * n) + 5 by omega]
  apply Exec.seq (compute_spec p s.tick hx hp hn)
  rintro t ⟨hf, hl, hu⟩
  have e : t.nat 31 = s.nat 31 := (hf.1 31 (by decide)).1
  apply (publish_spec p t (e.symm ▸ hs)).post
  rintro r ⟨hr, ha, hb⟩
  rw [e] at ha hb
  exact ⟨hf.frame hr, ha.trans hl, hb.trans hu⟩

/-- For the positive arguments of charge terms, either sign can be read
from these same two cells. The interval width is at most `1/D`. -/
theorem logCmd_bounds (p : Ports k T) (s : State) (hx : s.real 10 = x)
    (hn : s.nat 10 = n) (hs : 31 < s.nat 31) {B D : ℕ} (hB : 0 < B) (hD : 0 < D)
    (hl : 1 / (B : ℝ) ≤ x) (hu : x ≤ B) (hcount : B * D ≤ n) :
    Exec p logCmd s (40 + 10 * n) (fun t ↦
      let a := t.real (s.nat 31)
      let b := t.real (s.nat 31 + 1)
      ArithmeticFrame s t 2 ∧ a ≤ Real.log x ∧ Real.log x ≤ b ∧
        -b ≤ -Real.log x ∧ -Real.log x ≤ -a ∧ b - a ≤ 1 / D) := by
  have hp := lt_of_lt_of_le (by positivity : 0 < 1 / (B : ℝ)) hl
  apply (logCmd_spec p s hx hp.le hn hs).post
  rintro t ⟨hf, ha, hb⟩
  obtain ⟨h₁, h₂, h₃, h₄, he⟩ := bounds (by positivity) hl hu n
  simp only [ha, hb, ite_eq_right hp.ne']
  exact ⟨hf, h₁, h₂, h₃, h₄, he.trans (precision hD hcount)⟩

end LogSeries
end OnlineMetricMatching.PathAllocation
