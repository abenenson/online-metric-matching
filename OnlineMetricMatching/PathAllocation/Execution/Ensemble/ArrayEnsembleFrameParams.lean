module

public import OnlineMetricMatching.PathAllocation.Execution.Memory.ArrayEffects
public import OnlineMetricMatching.PathAllocation.Execution.Memory.ArrayRowsFrame

/-!
# Fixed transfer registers and the sampled ensemble tables

The chronological index counts predecessors. During transfers there is
one more token than that index. Slot 3 belongs to the request interface.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayEnsembleFrame

open LocalArrays ArrayLayout
open ArrayRows (Named)
open ScanOrder (size)

variable {u : Input} {a m : Mem} {X : Type} [ScanOrder X] {n b c : ℕ}
  {run : Fin 2} {N R : Finset ℕ}

abbrev D (k : ℕ) := k ^ 24 * k ^ 8

structure Params (u : Input) (a : Mem) (X : Type) [ScanOrder X] (n : ℕ)
    (run : Fin 2) (r : Fin (D u.k)) : Prop where
  time : Named 24 a 0 n
  pass : Named 24 a 1 run.val
  selected : Named 24 a 2 r.val
  rows : Named 24 a 4 (base u.k 7)
  tokens : Named 24 a 5 (base u.k 8)
  count : Named 24 a 6 (size (α := X))
  len : Named 24 a 7 (n+1)
  len_le : n+1 ≤ u.k
  pos : 1 ≤ size (α := X)
  sites_le : size (α := X) ≤ u.k

abbrev Rep (u : Input) (a : Mem) {X : Type} [ScanOrder X] {l : ℕ}
    (st : EnsembleScript.State (D u.k) X l) :=
  ArrayRows.Rep (base u.k 7) (base u.k 8) a st

variable {r : Fin (D u.k)}

/-- A natural scalar surviving any smaller workspace. -/
theorem named_through {i v : ℕ} (h : Named 24 a i v) (e : Effect u.k c N R a m)
    (hi : i < c) : Named 24 m i v :=
  ⟨h.1, (e.namedN i hi).trans h.2⟩

theorem Params.through (p : Params u a X n run r) (e : Effect u.k c N R a m)
    (hc : 8 ≤ c) : Params u m X n run r :=
  ⟨named_through p.time e (by omega), named_through p.pass e (by omega),
    named_through p.selected e (by omega), named_through p.rows e (by omega),
    named_through p.tokens e (by omega), named_through p.count e (by omega),
    named_through p.len e (by omega), p.len_le, p.pos, p.sites_le⟩

theorem width_le {k t : ℕ} (hk : 1 ≤ k) (ht : t ≤ k) : 2*(D k*t) ≤ W k := by
  calc
    _ ≤ (k+1)*((k+1)^32*(k+1)) := by
      unfold D
      rw [← pow_add]
      exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul
        (Nat.pow_le_pow_left (Nat.le_succ k) _) (by omega))
    _ = (k+1)^34 := by rw [← pow_succ, Nat.mul_comm, ← pow_succ]
    _ ≤ W k := Nat.pow_le_pow_right (Nat.succ_pos k) (by decide : 34 ≤ 100)

theorem Params.width (p : Params u a X n run r) :
    2*(D u.k * size (α := X)) ≤ W u.k :=
  width_le (p.pos.trans p.sites_le) p.sites_le

theorem Params.fits (p : Params u a X n run r) (hb : budget u.k ≤ b) :
    ArrayRows.Fits X (D u.k) (n+1) (base u.k 7) (base u.k 8) b := by
  have w := p.width
  have l := vector_le p.len_le
  have s := vector_le p.sites_le
  have d : D u.k ≤ W u.k := by
    unfold D
    rw [← pow_add]
    exact pow_le_W (by decide)
  have t := before (k := u.k) (show 7 < 8 by decide)
  have h := before (k := u.k) (show 8 < 16 by decide)
  unfold budget at hb
  exact ⟨.inl (by omega), by omega, by omega, by omega, by omega, by omega⟩

/-- Preserving natural slices 7 and 8 suffices even with arbitrary real writes. -/
theorem Rep.through {l : ℕ} {st : EnsembleScript.State (D u.k) X l}
    (p : Rep u a st) (e : Effect u.k c N R a m) (hr : 7 ∉ N) (ht : 8 ∉ N)
    (hl : l ≤ u.k) (hs : size (α := X) ≤ u.k) : Rep u m st := by
  constructor
  · intro i x
    have hk : 1 ≤ u.k := by
      have : (ScanOrder.index x).val < size (α := X) := (ScanOrder.index x).isLt
      omega
    have := width_le hk hs
    have := ArrayRows.offset_lt i x
    have eq := e.tableN 7 (by decide) hr
    rw [← p.rows]
    unfold ArrayRows.value ArrayRows.cell
    rw [Nat.add_assoc, eq _ (by omega), eq _ (by omega)]
  · intro j
    exact (e.tableN 8 (by decide) ht j.val (j.isLt.trans_le (vector_le hl))).trans (p.tokens j)

end OnlineMetricMatching.PathAllocation.ArrayEnsembleFrame
