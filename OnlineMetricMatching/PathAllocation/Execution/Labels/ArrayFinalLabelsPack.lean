module

public import OnlineMetricMatching.PathAllocation.Execution.Language.LocalArraysOutput
public import OnlineMetricMatching.PathAllocation.Execution.Policy.TapePolicyLocal

/-!
# Packing physical answers in chronological order

The destination may overlap the input table. After each copy every unread
source lies strictly beyond the last destination.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayFinalLabels

open LocalArrays RunningTime RunningTime.RAM RunningTime.Doubling

/-- The consumer's contract, with arbitrary initial contents off the transcript. -/
def Correct (c : Stmt) (limit : ℕ → ℕ) : Prop :=
  ∀ {S X : Type} [Fintype S] [MetricSpace X] {v : S → X}
    {f : S ≃ Fin (Fintype.card S)} {k T n : ℕ} {ω : Tape T} {x : Fin n → X}
    {u : Input} {a : Mem} {b : ℕ} (p : Rule X S),
    u.Describes v f k ω x → ∀ (hn : n ≤ Fintype.card S), Fintype.card S ≤ k →
    limit k ≤ b → (∀ i : Fin n, a.nat (2*(8+i.rev.val)+1) = (f (p.run x hn i)).val) →
    c.Safe u b a ∧ ∀ i : Fin n, (c.run u a).nat (8+i.rev.val) =
      (f ((TapePolicy.repair v f p).run x hn i)).val

def packOne : Stmt :=
  .seq (.setN (.indirect 4) (.read (.indirect 2)))
    (.seq (.setN (.direct 2) (.succ 2))
      (.seq (.setN (.direct 2) (.succ 2)) (.setN (.direct 4) (.succ 4))))

/-- Compact the odd table in place using two moving pointers. -/
def pack : Stmt :=
  .seq (.setN (.direct 0) .rows)
    (.seq (.setN (.direct 2) (.lit 17))
      (.seq (.setN (.direct 4) (.lit 8)) (.loop 0 packOne)))

private structure Cursor (a : Mem) (j : ℕ) (m : Mem) : Prop where
  src : m.nat 2 = 2*(8+j)+1
  dst : m.nat 4 = 8+j
  done : ∀ i < j, m.nat (8+i) = a.nat (2*(8+i)+1)
  rest : ∀ i ≥ j, m.nat (2*(8+i)+1) = a.nat (2*(8+i)+1)

variable {u : Input} {a m : Mem} {b j : ℕ}

private theorem packOne_spec (hb : 2*(8+u.n)+1 ≤ b) (hj : j < u.n) (h : Cursor a j m) :
    packOne.Safe u b m ∧ Cursor a (j+1) (packOne.run u m) := by
  have h₂ : 2 ≠ 8+j := by omega
  have h₄ : 4 ≠ 8+j := by omega
  simp only [packOne, Stmt.Safe, Stmt.run, Addr.Valid, Addr.get, N.Valid, N.eval]
  constructor
  · have hs := h.src
    have hd := h.dst
    split_ands <;> omega
  constructor
  · simp [Mem.putN, h.dst, h₂, h.src]
    omega
  · simp [Mem.putN, h.dst, h₄]
    omega
  · intro i hi
    have l : 8+i ≠ 2 := by omega
    have r : 8+i ≠ 4 := by omega
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | lt
    · simp [Mem.putN, l, r, h.dst, h.src, h.rest i le_rfl]
    have ne : 8+i ≠ 8+j := by omega
    simp [Mem.putN, l, r, h.dst, Function.update_of_ne ne, h.done i lt]
  intro i hi
  have l : 2*(8+i)+1 ≠ 2 := by omega
  have r : 2*(8+i)+1 ≠ 4 := by omega
  have ne : 2*(8+i)+1 ≠ 8+j := by omega
  simp [Mem.putN, l, r, h.dst, Function.update_of_ne ne, h.rest i (by omega)]

theorem pack_spec (a : Mem) (hb : 2*(8+u.n)+1 ≤ b) :
    pack.Safe u b a ∧ ∀ i < u.n, (pack.run u a).nat (8+i) = a.nat (2*(8+i)+1) := by
  let z := ((a.putN 0 u.n).putN 2 17).putN 4 8
  have len : z.nat 0 = u.n := by simp [z, Mem.putN]
  have init : Cursor a 0 z := by
    refine ⟨by simp [z, Mem.putN], by simp [z, Mem.putN], by simp, ?_⟩
    intro i _
    simp [z, Mem.putN, show 2*(8+i)+1 ≠ 4 by omega, show 2*(8+i)+1 ≠ 2 by omega]
  obtain ⟨safe, done⟩ := loop_invariant (u := u) (c := packOne) (Cursor a)
    (i := 0) (b := b) (by omega) (by omega) init
    (fun _ hj _ h ↦ packOne_spec hb (hj.trans_eq len) h)
  rw [len] at done
  unfold pack
  simp only [Stmt.Safe, Stmt.run, Addr.get, N.eval] at safe ⊢
  exact ⟨⟨⟨Nat.zero_le _, trivial⟩, ⟨show 2 ≤ b by omega, show 17 ≤ b by omega⟩,
    ⟨show 4 ≤ b by omega, show 8 ≤ b by omega⟩, safe⟩, done.done⟩

end OnlineMetricMatching.PathAllocation.ArrayFinalLabels
