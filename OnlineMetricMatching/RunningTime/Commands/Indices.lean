module

public import OnlineMetricMatching.RunningTime.Commands.Execution

/-!
# Natural index arithmetic

An increment loop adds a cell to an accumulator. A nested loop does
row-stride multiplication. The exact state after each loop records the
clock and gives a frame for all other registers.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM

open Finset

variable {k T : ℕ} {p : Ports k T} {s t : State}

def advance (s : State) (n : ℕ) : State := { s with ticks := s.ticks + n }

def incBy (d b : ℕ) := Cmd.loop b (.op (.succ d d))
def add (d a b : ℕ) := Cmd.seq (.op (.copyN d a)) (incBy d b)
def mul (d a b : ℕ) := Cmd.seq (.op (.zero d)) (.loop a (incBy d b))

lemma advance_add (s : State) (m n : ℕ) :
    advance (advance s m) n = advance s (m+n) := by simp [advance,Nat.add_assoc]

lemma tick_advance (s : State) : s.tick = advance s 1 := rfl

lemma iters_add (p : Ports k T) (s : State) (d n : ℕ) :
    iterations ((Cmd.op (.succ d d)).run p) n s =
      some (advance (s.putN d (s.nat d + n)) (2*n)) := by
  induction n generalizing s with
  | zero => simp [iterations,State.putN,advance]
  | succ n ih =>
    rw [iterations,Cmd.run,Op.apply,Option.bind_some,ih]
    simp [State.putN, State.tick, advance, Nat.mul_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

lemma run_incBy (p : Ports k T) (s : State) (d b : ℕ) :
    (incBy d b).run p s = some (advance (s.putN d (s.nat d + s.nat b)) (1+2*s.nat b)) := by
  rw [incBy, Cmd.run, iters_add]
  simp [advance, State.putN, State.tick, Nat.add_assoc]

lemma run_add (p : Ports k T) (s : State) (d a b : ℕ) (hb : b ≠ d) :
    (add d a b).run p s = some (advance (s.putN d (s.nat a + s.nat b)) (3+2*s.nat b)) := by
  rw [add, Cmd.run, Cmd.run, Op.apply, Option.bind_some, run_incBy]
  simp [advance, State.putN, State.tick, hb, Nat.add_assoc]
  omega

lemma iters_mul (p : Ports k T) (s : State) (d b n : ℕ) (hb : b ≠ d) :
    iterations ((incBy d b).run p) n s =
      some (advance (s.putN d (s.nat d + n*s.nat b)) (n*(2+2*s.nat b))) := by
  induction n generalizing s with
  | zero => simp [iterations,State.putN,advance]
  | succ n ih =>
    rw [iterations,run_incBy,Option.bind_some,ih]
    simp [advance,State.putN,State.tick,hb,Nat.succ_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    omega

lemma run_mul (p : Ports k T) (s : State) (d a b : ℕ) (ha : a ≠ d) (hb : b ≠ d) :
    (mul d a b).run p s =
      some (advance (s.putN d (s.nat a * s.nat b)) (3+s.nat a*(2+2*s.nat b))) := by
  rw [mul, Cmd.run, Cmd.run, Op.apply, Option.bind_some, Cmd.run, iters_mul _ _ _ _ _ hb]
  simp [advance,State.putN,State.tick,ha,hb,Nat.add_assoc]

end OnlineMetricMatching.RunningTime.RAM
