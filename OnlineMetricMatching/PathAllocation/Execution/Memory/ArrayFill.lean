module

public import OnlineMetricMatching.PathAllocation.Execution.Memory.ArrayFillFrame

/-!
# Independent table updates and slice copies

`Expr.fill_spec` turns two pointwise expression proofs into a safe traversal
with a precise memory contract. Only the count is evaluated before the
traversal. The base and value may use the current named index. Their hypotheses
are checked against the exact prefix already written. `Expr.copySlice_spec`
specializes this rule to any pair of disjoint slices.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.LocalArrays

namespace Expr

variable {α : Type} [Bank α] {u : Input} {a : Mem} {s i b lo n : ℕ} {F : ℕ → α}

/-- The logical index of the current entry in the slice. -/
def offset (base : Expr Scope.empty ℕ) (i : ℕ) : Expr Scope.empty ℕ :=
  base + scalar ℕ i

/-- Fill a slice from a pointwise expression, in ascending index order. -/
def fill (base count : Expr Scope.empty ℕ) (value : Expr Scope.empty α) (s i : ℕ) :
    Stmt :=
  count.traverse s i (value.store s (base.offset i))

/-- Count evaluation and stores can share the same scratch interval. -/
def fillExtra (base count : Expr Scope.empty ℕ) (value : Expr Scope.empty α) (i : ℕ) :
    ℕ :=
  max count.extra ((base.offset i).address.space value)

/-- The expression computes the desired value safely at this memory. -/
def Computes (x : Expr Scope.empty α) (u : Input) (m : Mem) (s b : ℕ) (v : α) : Prop :=
  x.eval u m () = v ∧ x.ok u m () s b

/-- The offset requires only the base precondition and a bounded named index. -/
theorem offset_spec {base : Expr Scope.empty ℕ} {j : ℕ}
    (hb : base.Computes u a s b lo) (hi : i < s) (idx : a.nat (2*i) = j) (hj : j ≤ b) :
    (base.offset i).Computes u a s b (lo+j) := by
  exact ⟨congrArg₂ Nat.add hb.1 idx, hb.2, hi, idx.trans_le hj⟩

/-- A single program for all inputs. Each step only needs expression facts
in a memory with the specified prefix and the original remaining entries. -/
theorem fill_spec [TableBank α] (base count : Expr Scope.empty ℕ)
    (value : Expr Scope.empty α) (hi : i < s)
    (hc : count.Computes u a s b n) (len : n ≤ b)
    (room : 2*(s+fillExtra base count value i) ≤ b)
    (addr : ∀ j < n, 2*(lo+j)+1 ≤ b)
    (step : ∀ j < n, ∀ m, FillPost s i lo j F a m →
      base.Computes u m s b lo ∧ value.Computes u m s b (F j)) :
    (fill base count value s i).Safe u b a ∧
      FillPost s i lo n F a ((fill base count value s i).run u a) := by
  unfold fillExtra at room
  let body := value.store s (base.offset i)
  have advance : ∀ j < count.eval u a (), ∀ m, m.nat (2*i) = j →
      FillPost s i lo j F a m → body.Safe u b m ∧ (body.run u m).nat (2*i) = j ∧
      FillPost s i lo (j+1) F a ((body.run u m).putN (2*i) (j+1)) := by
    intro j hj m idx p
    have lt := hj.trans_eq hc.1
    obtain ⟨hb, hv⟩ := step j lt m p
    have off := offset_spec hb hi idx (lt.le.trans len)
    obtain ⟨safe, f⟩ := value.store_spec (base.offset i) hv.2 off.2
      (by rw [off.1]; exact addr j lt) (by omega)
    rw [off.1, hv.1] at f
    exact ⟨safe, p.advance hi f⟩
  obtain ⟨safe, post, _⟩ := count.traverse_spec hi hc.2 (hc.1.trans_le len)
    (by omega) (fun j m ↦ FillPost s i lo j F a m) (fun _ h ↦ FillPost.init h) advance
  rw [hc.1] at post
  exact ⟨safe, post⟩

/-- Read the entry at the current offset from a source slice. -/
def source (α : Type) [Bank α] (src : Expr Scope.empty ℕ) (i : ℕ) : Expr Scope.empty α :=
  table α (src.offset i)

/-- Copy the source into the destination using the same traversal. -/
def copySlice (α : Type) [Bank α] (dst src count : Expr Scope.empty ℕ) (s i : ℕ) :
    Stmt :=
  fill dst count (source α src i) s i

/-- Read the original source even after a prefix of a disjoint destination
has been written. Both expressions use the current memory. -/
theorem source_spec {src : Expr Scope.empty ℕ} {j start : ℕ} {m : Mem}
    (p : FillPost s i lo j F a m) (hi : i < s) (hj : j ≤ b)
    (hs : src.Computes u m s b start) (addr : 2*(start+j)+1 ≤ b)
    (away : start+j < lo ∨ lo+j ≤ start+j) :
    (source α src i).Computes u m s b (entry α a (start+j)) := by
  have off := offset_spec hs hi p.index hj
  constructor
  · change entry α m ((src.offset i).eval u m ()) = _
    rw [off.1]
    exact p.keep α away
  exact ⟨off.2, by rw [off.1]; exact addr⟩

/-- Copy any disjoint slice. The source entries in the result come from the
initial memory. In particular no hypothesis on their contents is needed. -/
theorem copySlice_spec (α : Type) [Bank α] [TableBank α]
    (dst src count : Expr Scope.empty ℕ) {start : ℕ} (hi : i < s)
    (hc : count.Computes u a s b n) (len : n ≤ b)
    (room : 2*(s+fillExtra dst count (source α src i) i) ≤ b)
    (sep : start+n ≤ lo ∨ lo+n ≤ start)
    (addr : ∀ j < n, 2*(lo+j)+1 ≤ b ∧ 2*(start+j)+1 ≤ b)
    (step : ∀ j < n, ∀ m, FillPost s i lo j (fun k ↦ entry α a (start+k)) a m →
      dst.Computes u m s b lo ∧ src.Computes u m s b start) :
    (copySlice α dst src count s i).Safe u b a ∧
      FillPost s i lo n (fun k ↦ entry α a (start+k)) a
        ((copySlice α dst src count s i).run u a) := by
  apply fill_spec dst count (source α src i) hi hc len room (fun j hj ↦ (addr j hj).1)
  intro j hj m p
  obtain ⟨hd, hs⟩ := step j hj m p
  exact ⟨hd, source_spec p hi (hj.le.trans len) hs (addr j hj).2 (by omega)⟩

/-- Fixed offsets require no stability proofs. The two address bounds also
cover the literals whenever a store executes. A zero-length copy evaluates
neither literal. -/
theorem copySlice_lit_spec (α : Type) [Bank α] [TableBank α]
    (lo start : ℕ) (count : Expr Scope.empty ℕ) (hi : i < s)
    (hc : count.Computes u a s b n) (len : n ≤ b)
    (room : 2*(s+fillExtra (lit lo) count (source α (lit start) i) i) ≤ b)
    (sep : start+n ≤ lo ∨ lo+n ≤ start)
    (addr : ∀ j < n, 2*(lo+j)+1 ≤ b ∧ 2*(start+j)+1 ≤ b) :
    (copySlice α (lit lo) (lit start) count s i).Safe u b a ∧
      FillPost s i lo n (fun k ↦ entry α a (start+k)) a
        ((copySlice α (lit lo) (lit start) count s i).run u a) := by
  apply copySlice_spec α _ _ _ hi hc len room sep addr
  intro j hj m _
  obtain ⟨hd, hs⟩ := addr j hj
  exact ⟨⟨rfl, show lo ≤ b by omega⟩, rfl, show start ≤ b by omega⟩

end Expr

end OnlineMetricMatching.PathAllocation.LocalArrays
