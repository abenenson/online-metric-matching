module

public import OnlineMetricMatching.PathAllocation.Audit.Driver.BitDriverPrefix

/-!
# Bounded histories from one response audit

`BitTrace.History.transport` uses only the two distance tables visible to
the machine. `BitDriver.driverHistory` therefore needs the component family
and response audit only on finite spaces.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation

open RunningTime RunningTime.RAM BitTrace

variable {k n T W : ℕ} {X Y : Type} [MetricSpace X] [MetricSpace Y]
  {P : Program} {ω : RunningTime.Tape T} {v : Fin k → X} {x : Fin n → X}
  {s : State} {a : Fin n → ℕ}

/-- Equality of site distances and request rows suffices. Neither the ambient
space nor the distances between requests appear in a command trace. -/
theorem BitTrace.History.transport (h : History W P v ω x s a)
    {u : Fin k → Y} {z : Fin n → Y}
    (hv : ∀ i j, dist (v i) (v j) = dist (u i) (u j))
    (hx : ∀ i j, dist (x i) (v j) = dist (z i) (u j)) :
    History W P u ω z s a := by
  have sitesEq : (fun i j ↦ dist (v i) (v j)) = (fun i j ↦ dist (u i) (u j)) :=
    funext fun i ↦ funext (hv i)
  induction h with
  | setup tr =>
    rw [sitesEq] at tr
    exact .setup tr
  | @arrive n x r t ans _ tr ih =>
    have rowEq : (fun i ↦ dist (x 0) (v i)) = (fun i ↦ dist (z 0) (u i)) :=
      funext (hx 0)
    rw [sitesEq, rowEq] at tr
    exact .arrive (ih (z := Fin.tail z) (fun i ↦ hx i.succ)) tr

namespace BitDriver

private theorem run_subspace {S : Set X} (u : Fin k → S) (z : Fin n → S) :
    P.run u ω z = P.run (fun i ↦ (u i : X)) ω (fun i ↦ (z i : X)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Program.run, Program.run, ih (Fin.tail z)]
    rfl

/-- Choose one denominator for the full input in the finite subspace spanned
by the labels and requests. All prefixes use that same grid. -/
theorem driverHistory {policy : Cmd} {clock height : ℕ → ℕ}
    (width : ∀ k b T, inputBits (k + b) + k + T + 1 ≤ height (k + b + T))
    (family : Family policy clock) (step : Step policy clock height) :
    DriverHistory policy height := by
  intro X _ k T hk ht v n x hn b fits w s a P run cap
  let S := Set.range v ∪ Set.range x
  let : Finite S := ((Set.finite_range v).union (Set.finite_range x)).to_subtype
  let u : Fin k → S := fun i ↦ ⟨v i, Or.inl ⟨i, rfl⟩⟩
  let z : Fin n → S := fun i ↦ ⟨x i, Or.inr ⟨i, rfl⟩⟩
  have subrun : P.run u (FairTape.embed w) z = some (s, a) :=
    (run_subspace u z).trans run
  obtain ⟨f, hf⟩ := family S k T u hk ht w
  obtain ⟨q, grid⟩ := inputGrid (b := b) u hk z (by simpa using hn) fits.1 fits.2
  have h := prefix_invariant step ht (width k b T) f hf hn grid subrun cap
  exact h.1.transport (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

end BitDriver

end OnlineMetricMatching.PathAllocation
