module

public import OnlineMetricMatching.RunningTime.Commands.Indices

/-!
# Row-major access through a single scratch cell

All operands are register numbers. Natural cell 1 is scratch. The effective
address is the base plus the row times the width plus the column. Each rule
gives the whole final state so clients can frame their live regions.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM

open Finset

variable {k T : ℕ} {p : Ports k T} {s t : State}

def address (base width row col : ℕ) :=
  Cmd.seq (mul 1 row width) (.seq (incBy 1 base) (incBy 1 col))

def index (s : State) (base width row col : ℕ) :=
  s.nat base + s.nat row * s.nat width + s.nat col

def addressTicks (s : State) (base width row col : ℕ) :=
  7 + s.nat row * (2+2*s.nat width) + 2*s.nat base + 2*s.nat col

variable (p : Ports k T) (s : State) {base width row col : ℕ}
  (hb : base ≠ 1) (hw : width ≠ 1) (hr : row ≠ 1) (hc : col ≠ 1)

include hb hw hr hc

lemma run_address :
    (address base width row col).run p s =
    some (advance (s.putN 1 (index s base width row col)) (addressTicks s base width row col)) := by
  rw [address, Cmd.run, run_mul _ _ _ _ _ hr hw, Option.bind_some, Cmd.run, run_incBy,
    Option.bind_some, run_incBy]
  simp [advance,State.tick,State.putN,index,addressTicks,hb,hc,Nat.add_comm (s.nat row * s.nat width) (s.nat base)]
  omega

def readN (d base width row col : ℕ) :=
  Cmd.seq (address base width row col) (.op (.loadN d 1))

lemma run_readN (d : ℕ) (hi : index s base width row col ≠ 1) :
    let i := index s base width row col
    (readN d base width row col).run p s =
      some (advance ((s.putN 1 i).putN d (s.nat i)) (addressTicks s base width row col + 2)) := by
  dsimp only
  rw [readN, Cmd.run, run_address _ _ hb hw hr hc, Option.bind_some, Cmd.run, Op.apply]
  unfold index at hi
  simp [advance, State.putN, State.tick, index, addressTicks,hi]
  omega

def readR (d base width row col : ℕ) :=
  Cmd.seq (address base width row col) (.op (.loadR d 1))

lemma run_readR (d : ℕ) :
    let i := index s base width row col
    (readR d base width row col).run p s =
      some (advance ((s.putN 1 i).putR d (s.real i)) (addressTicks s base width row col + 2)) := by
  dsimp only
  rw [readR, Cmd.run, run_address _ _ hb hw hr hc, Option.bind_some, Cmd.run, Op.apply]
  simp [advance, State.putN, State.putR, State.tick, index, addressTicks]
  omega

def writeN (d base width row col : ℕ) :=
  Cmd.seq (address base width row col) (.op (.storeN 1 d))

lemma run_writeN (d : ℕ) (hd : d ≠ 1) :
    let i := index s base width row col
    (writeN d base width row col).run p s =
      some (advance ((s.putN 1 i).putN i (s.nat d)) (addressTicks s base width row col + 2)) := by
  dsimp only
  rw [writeN, Cmd.run, run_address _ _ hb hw hr hc, Option.bind_some, Cmd.run, Op.apply]
  simp [advance, State.putN, State.tick, index, addressTicks, hd]
  omega

def writeR (d base width row col : ℕ) :=
  Cmd.seq (address base width row col) (.op (.storeR 1 d))

lemma run_writeR (d : ℕ) :
    let i := index s base width row col
    (writeR d base width row col).run p s =
      some (advance ((s.putN 1 i).putR i (s.real d)) (addressTicks s base width row col + 2)) := by
  dsimp only
  rw [writeR, Cmd.run, run_address _ _ hb hw hr hc, Option.bind_some, Cmd.run, Op.apply]
  simp [advance, State.putN, State.putR, State.tick, index, addressTicks]
  omega

end OnlineMetricMatching.RunningTime.RAM
