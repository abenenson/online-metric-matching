module

public import OnlineMetricMatching.PathAllocation.Execution.Expressions.ArrayExpr

/-!
# Table slices and preservation

`FillPost` describes the state after any prefix of a fill. Its `written` field
specifies the new slice exactly, and its remaining fields track the loop
index, the other named scalars and all unaffected table cells. `AgreeOn.trans`
and `Slice.through_fill` carry facts across subsequent writes.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.LocalArrays

/-- The locality law for table writes complements the even-slot law in Bank. -/
class TableBank (α : Type) [Bank α] extends Writable α where
  away : ∀ (m : Mem) (k : ℕ) (x : α) (p : ℕ), p ≠ 2*k+1 →
    (Bank.put m (2*k+1) x).nat p = m.nat p ∧ (Bank.put m (2*k+1) x).real p = m.real p

instance : TableBank ℕ where
  away _ _ _ _ h := ⟨Function.update_of_ne h _ _, rfl⟩

instance : TableBank ℝ where
  away _ _ _ _ h := ⟨rfl, Function.update_of_ne h _ _⟩

/-- A write to the first bank preserves every read from the second. -/
class Separate (α β : Type) [Bank α] [Bank β] : Prop where
  keep : ∀ (m : Mem) (p : ℕ) (x : α) (q : ℕ),
    Bank.get (α := β) (Bank.put m p x) q = Bank.get m q

instance : Separate ℕ ℝ := ⟨fun _ _ _ _ ↦ rfl⟩
instance : Separate ℝ ℕ := ⟨fun _ _ _ _ ↦ rfl⟩

/-- Read a logical table index. -/
def entry (α : Type) [Bank α] (m : Mem) (q : ℕ) : α := Bank.get m (2*q+1)

variable {α β : Type} [Bank α] [Bank β] {a m z : Mem} {s i lo n start len : ℕ}
  {F : ℕ → α} {G : ℕ → β}

/-- Exact contents of a contiguous slice. -/
def Slice (m : Mem) (lo n : ℕ) (F : ℕ → α) : Prop :=
  ∀ j < n, entry α m (lo+j) = F j

/-- The second memory retains every entry of the first in this region. -/
def AgreeOn (α : Type) [Bank α] (lo n : ℕ) (a m : Mem) : Prop :=
  ∀ j < n, entry α m (lo+j) = entry α a (lo+j)

theorem AgreeOn.trans (h : AgreeOn α lo n a m) (g : AgreeOn α lo n m z) :
    AgreeOn α lo n a z := by
  exact fun j hj ↦ (g j hj).trans (h j hj)

/-- Equality of slices transports an exact specification. -/
theorem Slice.through (h : Slice a lo n F) (g : AgreeOn α lo n a m) :
    Slice m lo n F :=
  fun j hj ↦ (g j hj).trans (h j hj)

/-- Every scratch frame preserves both tables, including at arbitrarily high indices. -/
theorem Frame.entry_eq {l h : ℕ} (f : Frame l h a m) (α : Type) [Bank α] (q : ℕ) :
    entry α m q = entry α a q := by
  obtain ⟨hn, hr⟩ := f (2*q+1) (by intros; omega)
  exact Bank.congr hn hr

/-- Pointwise contract after writing the first n entries, including the final
index value. The scratch region is unconstrained. -/
structure FillPost (s i lo n : ℕ) (F : ℕ → α) (a m : Mem) : Prop where
  index : m.nat (2*i) = n
  namedN : ∀ k < s, k ≠ i → m.nat (2*k) = a.nat (2*k)
  namedR : ∀ k < s, m.real (2*k) = a.real (2*k)
  written : Slice m lo n F
  outside : ∀ q, q < lo ∨ lo+n ≤ q →
    entry ℕ m q = entry ℕ a q ∧ entry ℝ m q = entry ℝ a q
  other : ∀ (β : Type) [Bank β] [Separate α β] (q : ℕ), entry β m q = entry β a q

namespace FillPost

/-- Read either bank anywhere outside the written interval. -/
theorem keep (h : FillPost s i lo n F a m) (β : Type) [Bank β] {q : ℕ}
    (hq : q < lo ∨ lo+n ≤ q) : entry β m q = entry β a q :=
  Bank.congr (h.outside q hq).1 (h.outside q hq).2

/-- In particular, the unread suffix is still in its original state. -/
theorem suffix (h : FillPost s i lo n F a m) (β : Type) [Bank β] {j : ℕ}
    (hj : n ≤ j) : entry β m (lo+j) = entry β a (lo+j) :=
  h.keep β (.inr (Nat.add_le_add_left hj lo))

/-- A region wholly before or after the write is unchanged in either bank. -/
theorem disjoint (h : FillPost s i lo n F a m) (β : Type) [Bank β]
    (sep : start+len ≤ lo ∨ lo+n ≤ start) : AgreeOn β start len a m :=
  fun _ _ ↦ h.keep β (by omega)

/-- Start a traversal after the count calculation and index initialization. -/
theorem init {h : ℕ} (f : Frame s h a m) :
    FillPost s i lo 0 F a (m.putN (2*i) 0) := by
  have g := Frame.putN m i 0
  constructor
  · exact Function.update_self ..
  · intro k hk ne
    exact (Function.update_of_ne (show 2*k ≠ 2*i by omega) _ _).trans (f.keep ℕ hk)
  · intro k hk
    exact f.keep ℝ hk
  · intro j hj
    omega
  · intro q _
    exact ⟨(g.entry_eq ℕ q).trans (f.entry_eq ℕ q),
      (g.entry_eq ℝ q).trans (f.entry_eq ℝ q)⟩
  intro β _ _ q
  exact (g.entry_eq β q).trans (f.entry_eq β q)

/-- One store at the current frontier preserves the index. The following
index increment extends the exact prefix and leaves the rest untouched. -/
theorem advance [TableBank α] {h : ℕ} (p : FillPost s i lo n F a m) (hi : i < s)
    (f : Frame s h (Bank.put m (2*(lo+n)+1) (F n)) z) :
    z.nat (2*i) = n ∧ FillPost s i lo (n+1) F a (z.putN (2*i) (n+1)) := by
  have old (k : ℕ) (hk : k < s) : z.nat (2*k) = m.nat (2*k) ∧
      z.real (2*k) = m.real (2*k) := by
    have e := TableBank.away m (lo+n) (F n) (2*k) (by omega)
    exact ⟨(f.keep ℕ hk).trans e.1, (f.keep ℝ hk).trans e.2⟩
  have g := Frame.putN z i (n+1)
  have same (β : Type) [Bank β] (q : ℕ) :
      entry β (z.putN (2*i) (n+1)) q =
        entry β (Bank.put m (2*(lo+n)+1) (F n)) q :=
    (g.entry_eq β q).trans (f.entry_eq β q)
  have away (β : Type) [Bank β] (q : ℕ) (hq : q ≠ lo+n) :
      entry β (z.putN (2*i) (n+1)) q = entry β m q := by
    obtain ⟨hn, hr⟩ := TableBank.away m (lo+n) (F n) (2*q+1) (by omega)
    exact (same β q).trans (Bank.congr hn hr)
  refine ⟨(old i hi).1.trans p.index, Function.update_self .., ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk ne
    exact (Function.update_of_ne (show 2*k ≠ 2*i by omega) _ _).trans
      ((old k hk).1.trans (p.namedN k hk ne))
  · intro k hk
    exact (old k hk).2.trans (p.namedR k hk)
  · intro j hj
    by_cases e : j = n
    · subst j
      exact (same α (lo+n)).trans (Bank.same ..)
    exact (away α (lo+j) (by omega)).trans (p.written j (by omega))
  · intro q hq
    have keep := p.outside q (by omega)
    exact ⟨(away ℕ q (by omega)).trans keep.1, (away ℝ q (by omega)).trans keep.2⟩
  intro β _ _ q
  exact (same β q).trans ((Separate.keep m _ (F n) _).trans (p.other β q))

end FillPost

/-- A later disjoint fill preserves the exact contents of an earlier slice. -/
theorem Slice.through_fill (h : Slice a lo n F) (p : FillPost s i start len G a m)
    (sep : lo+n ≤ start ∨ start+len ≤ lo) : Slice m lo n F :=
  h.through (p.disjoint α sep)

/-- Overlap is allowed when the second fill writes to the other bank. -/
theorem Slice.through_other [Separate β α] (h : Slice a lo n F)
    (p : FillPost s i start len G a m) : Slice m lo n F :=
  h.through fun _ _ ↦ p.other α _

/-- A single rewrite rule for the updated bank. Use `simp [p.lookup, ...]`
with interval facts, or `p.at_offset` when the index is already an offset. -/
theorem FillPost.lookup (p : FillPost s i lo n F a m) (q : ℕ) :
    entry α m q = if lo ≤ q ∧ q < lo+n then F (q-lo) else entry α a q := by
  split
  · have e := p.written (q-lo) (by omega)
    rwa [show lo+(q-lo) = q by omega] at e
  exact p.keep α (by omega)

theorem FillPost.at_offset (p : FillPost s i lo n F a m) {j : ℕ} (hj : j < n) :
    entry α m (lo+j) = F j :=
  p.written j hj

/-- Compose independent fills, allowing different index registers and scratch
frontiers. Both exact answers and any region disjoint from both writes survive. -/
theorem FillPost.trans {s' i' : ℕ} (p : FillPost s i lo n F a m)
    (r : FillPost s' i' start len G m z) (sep : lo+n ≤ start ∨ start+len ≤ lo) :
    Slice z lo n F ∧ Slice z start len G ∧
    ∀ (γ : Type) [Bank γ] (k d : ℕ), (k+d ≤ lo ∨ lo+n ≤ k) →
      (k+d ≤ start ∨ start+len ≤ k) → AgreeOn γ k d a z := by
  refine ⟨p.written.through_fill r sep, r.written, ?_⟩
  intro γ _ k d h g
  exact (p.disjoint γ h).trans (r.disjoint γ g)

end OnlineMetricMatching.PathAllocation.LocalArrays
