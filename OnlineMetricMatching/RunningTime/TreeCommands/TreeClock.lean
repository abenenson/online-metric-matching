module

public import OnlineMetricMatching.RunningTime.TreeCommands.Cached
public import OnlineMetricMatching.RunningTime.Commands.Polynomial

/-!
# Uniform polynomial clocks

Bounds on the scratch base, height, local size and input pointers
enter through one polynomial majorant. The assembly takes (k+1)^50.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM.TreeCommands
open Finset Function OnlineMetricMatching.Tree PrivateTree
open scoped Classical

variable {m : ℕ → ℕ}

/-- Clearing the occupied matrix has a polynomial clock. -/
theorem init_poly (hm : Poly m) : Poly (fun k ↦ initCost (m k)) := by
  unfold initCost
  repeat' first | exact hm | apply Poly.const | apply Poly.add | apply Poly.mul

/-- The nested scans and private price arithmetic have a polynomial clock. -/
theorem serve_poly (hm : Poly m) : Poly (fun k ↦ serveCost (m k)) := by
  have scan {f : ℕ → ℕ} (h : Poly f) : Poly (fun k ↦ scanCost (m k) (f k)) :=
    ((Poly.const 3).add hm).add (hm.mul (((Poly.const 1).add h).add (Poly.const 1)))
  have acc {f : ℕ → ℕ} (h : Poly f) : Poly (fun k ↦ access (f k)) := by
    unfold access
    repeat' first | exact h | apply Poly.const | apply Poly.add | apply Poly.mul
  have add {f : ℕ → ℕ} (n : ℕ) (h : Poly f) := (Poly.const n).add h
  have a := acc hm
  have same := add 2 (scan ((add 1 a).add ((add 1 a).add (Poly.const 4))))
  have rep := add 2 (scan ((add 1 same).add (Poly.const 3)))
  have cnt := add 2 (scan ((add 1 rep).add ((add 1 same).add (Poly.const 3))))
  have pack := (add 1 a).add (add 2 (acc (hm.add (hm.mul hm))))
  have term := (add 1 cnt).add ((add 1 rep).add ((add 1 pack).add (Poly.const (1+7+(1+19+15)))))
  have price := add 2 (add 2 (add 2 (scan (add 2 term))))
  have score := add 2 ((add 1 a).add (add 1 (add 1 (price.add (Poly.const 7)))))
  have test := (add 1 same).add ((add 1 a).add (Poly.const 2))
  have exam := (add 1 test).add (add 1 ((add 1 score).add (Poly.const 4)))
  have min := add 2 (add 2 (scan exam))
  have upd := (add 1 min).add (add 1 a)
  have sw := add 2 (add 2 (((Poly.const 1).add hm).add (hm.mul ((add 1 upd).add (Poly.const 1)))))
  exact (add 1 sw).add (Poly.const 1)

/-- Polynomial total for initialization and at most k arrivals. -/
theorem private_clock : Poly (fun k ↦ initCost ((k+1)^50) + k*serveCost ((k+1)^50)) := by
  have hm := Poly.pow 50 (Poly.input.add (Poly.const 1))
  exact (init_poly hm).add (Poly.input.mul (serve_poly hm))

end OnlineMetricMatching.RunningTime.RAM.TreeCommands
