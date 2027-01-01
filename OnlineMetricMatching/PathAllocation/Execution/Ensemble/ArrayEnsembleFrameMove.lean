module

public import OnlineMetricMatching.PathAllocation.Execution.Ensemble.ArrayEnsembleFrameParams
public import OnlineMetricMatching.PathAllocation.Execution.Memory.ArrayRows

/-!
# A move in the transfer workspace

The two live prefixes lie inside different natural slices. The command
leaves the chronological records and all 24 named slots untouched.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayEnsembleFrame

open LocalArrays ArrayLayout
open ArrayRows (Named)
open ScanOrder (size)

variable {u : Input} {a m : Mem} {X : Type} [ScanOrder X] {n b c : ℕ}
  {run : Fin 2} {N R : Finset ℕ}

variable {r : Fin (D u.k)} {st : EnsembleScript.State (D u.k) X (n+1)}

theorem move_effect (p : Params u a X n run r)
    (h : ArrayRows.Keeps 24 (ArrayRows.Outside (base u.k 7) (base u.k 8)
      (2*(D u.k * size (α := X))) (n+1)) a m) :
    Effect u.k 24 {7,8} ∅ a m := by
  refine ⟨h.namedN, h.namedR, ?_, fun j _ ↦ h.reals _, ?_, fun i _ _ j _ ↦ h.reals _⟩
  · intro j hj
    apply h.outside
    exact ⟨.inl ((Nat.add_lt_add_left hj 8).trans_le (pass_before 7 le_rfl)),
      .inl ((Nat.add_lt_add_left hj 8).trans_le (pass_before 8 le_rfl))⟩
  · intro i _ hi j hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    have := disjoint hi.1 (le_refl (W u.k)) p.width
    have := disjoint hi.2 (le_refl (W u.k)) (vector_le p.len_le)
    apply h.outside
    unfold ArrayRows.Outside
    omega

/-- Only the instruction's three register numbers vary between calls. -/
abbrev move (i src dst : ℕ) : Stmt :=
  ArrayRows.move 24 ⟨4,5,6,i,src,dst,2,7⟩

theorem move_spec {i src dst : ℕ} {t : EnsembleScript.Move (D u.k) X}
    (p : Params u a X n run r) (h : Rep u a st) (hb : budget u.k ≤ b)
    (hi : Named 24 a i t.row.val) (hx : Named 24 a src (ArrayRows.site t.src))
    (hy : Named 24 a dst (ArrayRows.site t.dst)) :
    Runs u b 24 {7,8} ∅ a (move i src dst) ∧
      Rep u ((move i src dst).run u a) (EnsembleScript.exec r st t) := by
  have args : ArrayRows.Inputs 24 (base u.k 7) (base u.k 8) (n+1) a
      ⟨4,5,6,i,src,dst,2,7⟩ r t :=
    ⟨p.rows, p.tokens, p.count, hi, hx, hy, p.selected, p.len⟩
  have space : 2*(24+10) ≤ b := by unfold budget at hb; omega
  obtain ⟨safe, post, frame⟩ :=
    ArrayRows.move_spec (u := u) (p.fits hb) h args (.of_bound _ space)
  exact ⟨⟨safe, move_effect p frame⟩, post⟩

end OnlineMetricMatching.PathAllocation.ArrayEnsembleFrame
