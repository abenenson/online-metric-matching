module

public import OnlineMetricMatching.PathAllocation.Execution.Ensemble.ArrayEnsembleFrameMove

/-!
# Entering the transfer workspace

Initialize slots 4 through 7 in increasing order. Each assignment
preserves the preceding ones. The request in slot 3 is left opaque.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayEnsembleFrame

open LocalArrays ArrayLayout
open ArrayRows (Named)
open ScanOrder (size)

variable {u : Input} {a m : Mem} {X : Type} [ScanOrder X] {n b c : ℕ}
  {run : Fin 2} {N R : Finset ℕ}

open ArraySites (Reads siteCount)

def lengthE : ArrayRows.NatExpr := (ArrayRows.reg 0).succ

def setup : Stmt :=
  .seq ((baseE 7).assign 24 4) (.seq ((baseE 8).assign 24 5)
    (.seq (siteCount.assign 24 6) (lengthE.assign 24 7)))

/-- These static scratch sizes fit in the literal allowance of the layout. -/
theorem setup_room (hb : budget u.k ≤ b) :
    2*(24+(baseE (Γ := Scope.empty) 7).extra) ≤ b ∧
    2*(24+(baseE (Γ := Scope.empty) 8).extra) ≤ b ∧
    2*(24+(siteCount (Γ := Scope.empty)).extra) ≤ b ∧ 2*(24+lengthE.extra) ≤ b := by
  have h : 100 ≤ b := (Nat.le_add_left _ _).trans hb
  exact ⟨le_trans (by decide +kernel) h, le_trans (by decide +kernel) h,
    le_trans (by decide +kernel) h, le_trans (by decide +kernel) h⟩

private theorem init_spec {r : Fin (D u.k)} {x y z : ArrayRows.NatExpr}
    (hn : n+1 ≤ u.k) (pos : 1 ≤ size (α := X)) (hs : size (α := X) ≤ u.k)
    (time : Named 24 a 0 n) (pass : Named 24 a 1 run.val) (sel : Named 24 a 2 r.val)
    (rows : ∀ m, Reads u m () 24 b x (base u.k 7))
    (tokens : ∀ m, Reads u m () 24 b y (base u.k 8))
    (count : ∀ m, Reads u m () 24 b z (size (α := X)))
    (room : 2*(24+x.extra) ≤ b ∧ 2*(24+y.extra) ≤ b ∧
      2*(24+z.extra) ≤ b ∧ 2*(24+lengthE.extra) ≤ b) :
    let cmd := Stmt.seq (x.assign 24 4) (.seq (y.assign 24 5)
      (.seq (z.assign 24 6) (lengthE.assign 24 7)))
    Runs u b 4 ∅ ∅ a cmd ∧ Params u (cmd.run u a) X n run r := by
  obtain ⟨h₄, h₅, h₆, h₇⟩ := room
  obtain ⟨w₄, v₄⟩ := Runs.assign (j := 4) le_rfl (by decide) (rows a) h₄
  obtain ⟨w₅, v₅⟩ := Runs.assign (j := 5) le_rfl (by decide)
    (tokens ((x.assign 24 4).run u a)) h₅
  let a₅ := (y.assign 24 5).run u ((x.assign 24 4).run u a)
  obtain ⟨w₆, v₆⟩ := Runs.assign (j := 6) le_rfl (by decide) (count a₅) h₆
  have t₄ := named_through time w₄.effect (by decide)
  have t₅ := named_through t₄ w₅.effect (by decide)
  have t₆ := named_through t₅ w₆.effect (by decide)
  have len : Reads u ((z.assign 24 6).run u a₅) () 24 b lengthE (n+1) :=
    ⟨⟨t₆.1, trivial⟩, congrArg Nat.succ t₆.2⟩
  obtain ⟨w₇, v₇⟩ := Runs.assign (j := 7) le_rfl (by decide) len h₇
  have last := w₆.trans (w₇.weaken (by decide : 6 ≤ 7) le_rfl le_rfl)
  have tail := w₅.trans (last.weaken (by decide : 5 ≤ 6) le_rfl le_rfl)
  have all := w₄.trans (tail.weaken (by decide : 4 ≤ 5) le_rfl le_rfl)
  exact ⟨all, named_through time all.effect (by decide), named_through pass all.effect (by decide),
    named_through sel all.effect (by decide),
    named_through ⟨by decide, v₄⟩ tail.effect (by decide),
    named_through ⟨by decide, v₅⟩ last.effect (by decide),
    named_through ⟨by decide, v₆⟩ w₇.effect (by decide),
    ⟨by decide, v₇⟩, hn, pos, hs⟩

/-- The site count can be supplied by the uniform read in ArrayRaw.Context. -/
theorem setup_spec {r : Fin (D u.k)} (hb : budget u.k ≤ b)
    (hn : n+1 ≤ u.k) (pos : 1 ≤ size (α := X)) (hs : size (α := X) ≤ u.k)
    (count : ∀ m, Reads u m (Γ := Scope.empty) () 24 b siteCount (size (α := X)))
    (time : Named 24 a 0 n) (pass : Named 24 a 1 run.val) (sel : Named 24 a 2 r.val) :
    Runs u b 4 ∅ ∅ a setup ∧ Params u (setup.run u a) X n run r := by
  have hk := pos.trans hs
  exact init_spec (x := baseE 7) (y := baseE 8) hn pos hs time pass sel
    (fun _ ↦ baseE_spec hk hb (by decide)) (fun _ ↦ baseE_spec hk hb (by decide))
    count (setup_room hb)

end OnlineMetricMatching.PathAllocation.ArrayEnsembleFrame
