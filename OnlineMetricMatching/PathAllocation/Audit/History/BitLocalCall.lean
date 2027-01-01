module

public import OnlineMetricMatching.PathAllocation.Audit.History.BitGrid
public import OnlineMetricMatching.PathAllocation.Audit.History.BitLocalCallTrace
public import OnlineMetricMatching.PathAllocation.Audit.Tables.ArrayTableHeights

/-!
# One polynomial height per local call

`Regular.cleaned_audit` chooses its polynomial before the input, grid, clock,
table bound and sweep depth. On return the original grid is available again,
so the next call can use the same polynomial at the same input size.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.LocalArrays

open RunningTime BitTrace

variable {c : Stmt} {k T L M W q : ℕ} {p : Ports k T} {s t : State}

/-- All initial reals, including the scratch suffix, use the outer denominator.
The absolute clock bounds their numerators without any local height estimate. -/
private theorem entry_fits (g : BitGrid.Grid p q L M W) (hs : BitGrid.I k q L s)
    (time : s.ticks ≤ M) : RealBound (L + k + M) s := by
  intro i
  have h := (hs.2 i).mono (Nat.add_le_add_left time (L + k))
  exact h.fits g.pos (g.le.trans (Nat.pow_le_pow_right (by decide) (by omega)))

/-- The clock and natural bank follow the actual trace. The cleanup frame
identifies each surviving real with its value at the same address on entry. -/
private theorem return_grid {B : ℕ → ℕ} {d start : ℕ}
    (hl : Layout s) (base : s.nat 31 = Doubling.slot k 29 40 96)
    (size : s.nat 2 = k) (rows : s.nat 82 ≤ k) (depth : B k < (k+1)^d)
    (safe : c.Safe (input s) (B k) (scratch s)) (hs : BitGrid.I k q L s)
    (tr : Trace (Bounded W) p (c.cleaned start d) s t) : BitGrid.I k q L t := by
  obtain ⟨r, run, _, _, _, cells⟩ :=
    c.cleaned_exec p hl base size rows (b := B) safe start d depth
  have eq : r = t := Option.some.inj (run.symm.trans tr.run)
  subst r
  exact BitGrid.restore hs tr.tick_mono (tr.nat_bound hs.1).2 fun i ↦ (cells i).symm

/-- For a fixed regular program, a single polynomial suffices at every call.
Only real writes to odd logical addresses need a separate height certificate.
The audit is conditional on the actual final clock, with no spare ticks required. -/
theorem Regular.cleaned_audit (hc : Regular c) :
    ∃ f, RAM.Poly f ∧ ∀ (k T : ℕ) (p : Ports k T) (q L M W : ℕ)
      (g : BitGrid.Grid p q L M W) (s : State) (B : ℕ → ℕ) (d A start : ℕ),
      Layout s → s.nat 31 = Doubling.slot k 29 40 96 → s.nat 2 = k → s.nat 82 ≤ k →
      1 ≤ k → B k < (k+1)^d → c.Safe (input s) (B k) (scratch s) →
      c.checks (Heights.tables A) (input s) (scratch s) →
      f (L + k + M + 1 + B k + A) ≤ W → g.spec.Audit (c.cleaned start d) s := by
  obtain ⟨f, poly, writes⟩ := hc.writes_of_inputs
  refine ⟨fun z ↦ z + f z, RAM.Poly.input.add poly, ?_⟩
  intro k T p q L M W g s B d A start hl base size rows _ depth safe table width t run time hs
  have clock : s.ticks ≤ M := (Trace.trivial run).tick_mono.trans time
  let Z := L + k + M + 1 + B k + A
  have hn (j : ℕ) : s.nat j ≤ Z :=
    (hs.1 j).trans (by dsimp [Z]; omega)
  have hr (j : ℕ) : Fits Z (s.real j) :=
    (entry_fits g hs clock j).mono (by dsimp [Z]; omega)
  have hu : (input s).NatBound Z :=
    ⟨hn 2, hn 81, hn 82, fun j _ ↦ hn (s.nat 85 + j)⟩
  have ha : (scratch s).NatBound Z := fun j ↦ hn (s.nat 31 + j)
  have orig : Heights.Original Z 0 (scratch s) := ⟨fun i ↦ hr (s.nat 31 + (2*i+1))⟩
  have hw := writes (L := Z) (by dsimp [Z]; omega) (safe.mono (by dsimp [Z]; omega))
    orig hu ha (fun j _ ↦ hr (s.nat 87 + j)) (fun j _ ↦ hr (s.nat 5 + j))
    (Heights.tables_mono table (by dsimp [Z]; omega))
  rw [← Heights.writes_eq] at hw
  have fit : f Z ≤ W := (Nat.le_add_left _ Z).trans width
  have tr := c.cleaned_trace hl (g.real_bound hs clock) safe (Heights.writes_mono hw fit) run
  exact ⟨tr, return_grid (B := B) hl base size rows depth safe hs tr⟩

end OnlineMetricMatching.PathAllocation.LocalArrays
