module

public import OnlineMetricMatching.PathAllocation.Execution.Memory.ArrayLayoutBounds

/-!
# Reading and filling service tables

`lookup_slice` and `lookup2D_slice` read exact values in any expression scope.
`fill_spec` reduces a complete traversal to the count and the value at each
prefix. The value may read other slices using `through_fill`, or read either
pass record using `pass_through_fill`. No bound on unused memory is required.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayLayout

open LocalArrays
open ArraySites (Reads)

variable {Γ : Scope} {α : Type} [Bank α] {u : Input} {a : Mem} {v : Γ.Val}
  {s b i j n r c d : ℕ} {x y z : Expr Γ ℕ} {F : ℕ → α}

/-- Logical start computed from the input size and a static slice number. -/
def baseE (i : ℕ) : Expr Γ ℕ :=
  (Expr.lit 8 + Expr.k) + Expr.lit i * ArrayControls.P

/-- Logical index of an entry with dynamic offset. -/
def offset (i : ℕ) (x : Expr Γ ℕ) : Expr Γ ℕ := baseE i + x

/-- Either bank at an offset within the specified table. -/
def lookup (α : Type) [Bank α] (i : ℕ) (x : Expr Γ ℕ) : Expr Γ α :=
  Expr.table α (offset i x)

/-- Zero-based row-major offset with a dynamic stride. -/
def rowMajor (row stride col : Expr Γ ℕ) : Expr Γ ℕ := row * stride + col

/-- Use the same indexing for plans and for ensemble counts. -/
def lookup2D (α : Type) [Bank α] (i : ℕ) (row stride col : Expr Γ ℕ) : Expr Γ α :=
  lookup α i (rowMajor row stride col)

/-- Logical address shared by the two banks of pass records. -/
def passE (x : Expr Γ ℕ) : Expr Γ ℕ := Expr.lit 8 + x

/-- The recorded mark in the second pass. -/
def mark (x : Expr Γ ℕ) : Expr Γ ℝ := Expr.table ℝ (passE x)

/-- The selected label before the final repair and output packing. -/
def answer (x : Expr Γ ℕ) : Expr Γ ℕ := Expr.table ℕ (passE x)

/-- Transfer a scoped read to the empty-scope command interface. -/
theorem computes {e : Expr Scope.empty α} {t : α} (h : Reads u a () s b e t) :
    e.Computes u a s b t := ⟨h.eval, h.ok⟩

/-- Reads of a named counter only need to be below the scratch frontier. -/
theorem scalar_spec (hi : i < s) (h : a.nat (2 * i) = j) :
    Reads u a v s b (Expr.scalar ℕ i) j := ⟨hi, h⟩

private theorem table_spec {q : ℕ} (α : Type) [Bank α] (h : Reads u a v s b x q)
    (hq : 2 * q + 1 ≤ b) : Reads u a v s b (Expr.table α x) (entry α a q) := by
  refine ⟨⟨h.ok, by rw [h.eval]; exact hq⟩, ?_⟩
  exact congrArg (entry α a) h.eval

variable (hk : 1 ≤ u.k) (hb : budget u.k ≤ b)

include hb in
theorem passE_spec (hx : Reads u a v s b x j) (hj : j < u.k) :
    Reads u a v s b (passE x) (passIndex j) := by
  have h := pass_address_le hb hj
  unfold passAddress passIndex at h
  exact ⟨⟨show 8 ≤ b by omega, hx.ok, hx.eval.trans_le (by omega)⟩,
    congrArg (8 + ·) hx.eval⟩

include hb in
theorem pass_spec (α : Type) [Bank α] (hx : Reads u a v s b x j) (hj : j < u.k) :
    Reads u a v s b (Expr.table α (passE x)) (entry α a (passIndex j)) :=
  table_spec α (passE_spec hb hx hj) (pass_address_le hb hj)

include hb in
theorem mark_spec (hx : Reads u a v s b x j) (hj : j < u.k) :
    Reads u a v s b (mark x) (a.real (passAddress j)) :=
  pass_spec hb ℝ hx hj

include hb in
theorem answer_spec (hx : Reads u a v s b x j) (hj : j < u.k) :
    Reads u a v s b (answer x) (a.nat (passAddress j)) :=
  pass_spec hb ℕ hx hj

include hb in
theorem pass_slice (hx : Reads u a v s b x j) (hj : j < n) (hn : n ≤ u.k)
    (h : Slice a 8 n F) : Reads u a v s b (Expr.table α (passE x)) (F j) := by
  have e := pass_spec hb α hx (hj.trans_le hn)
  exact ⟨e.ok, e.eval.trans (h j hj)⟩

include hk hb in
/-- Only the width expression needs powers. Use its own value to bound its loops. -/
theorem baseE_spec (hi : i < 16) : Reads u a v s b (baseE i) (base u.k i) := by
  have lit : 100 ≤ b := (Nat.le_add_left _ _).trans hb
  have small : i ≤ b := by omega
  have width := W_le hb
  have size := (vector_le (le_refl u.k)).trans width
  have input : ArrayControls.Fits Expr.k u a v s b := ⟨hk, fun _ ↦ trivial⟩
  have p : ArrayControls.Fits ArrayControls.P u a v s b :=
    (input.add (ArrayControls.Fits.lit (by decide))).pow (by decide) lit
  have prod : i * W u.k ≤ b := by
    have stop := before (k := u.k) hi
    unfold base at stop
    unfold budget base at hb
    omega
  exact ⟨⟨⟨show 8 ≤ b by omega, trivial, size⟩, ⟨small, p.safe width, small, width⟩, prod⟩, rfl⟩

include hk hb in
theorem offset_spec (hi : i < 16) (hx : Reads u a v s b x j) (hj : j < W u.k) :
    Reads u a v s b (offset i x) (base u.k i + j) := by
  have e : Reads u a v s b (baseE i) (base u.k i) := baseE_spec hk hb hi
  exact ⟨⟨e.ok, hx.ok, hx.eval.trans_le (hj.le.trans (W_le hb))⟩,
    congrArg₂ Nat.add e.eval hx.eval⟩

include hk hb in
theorem lookup_spec (α : Type) [Bank α] (hi : i < 16) (hx : Reads u a v s b x j)
    (hj : j < W u.k) :
    Reads u a v s b (lookup α i x) (entry α a (base u.k i + j)) :=
  table_spec α (offset_spec hk hb hi hx hj) (address_le hb hi hj)

include hk hb in
/-- No restriction on the contents of any other entry. -/
theorem lookup_slice (hi : i < 16) (hx : Reads u a v s b x j)
    (hj : j < n) (hn : n ≤ W u.k) (h : Slice a (base u.k i) n F) :
    Reads u a v s b (lookup α i x) (F j) := by
  have e := lookup_spec hk hb α hi hx (hj.trans_le hn)
  exact ⟨e.ok, e.eval.trans (h j hj)⟩

include hb in
/-- Valid row and column imply that both dimensions are positive, so each
operand is bounded by the size of the whole table. -/
theorem rowMajor_spec (hx : Reads u a v s b x r) (hy : Reads u a v s b y d)
    (hz : Reads u a v s b z c) (hr : r < n) (hc : c < d) (hn : n * d ≤ W u.k) :
    Reads u a v s b (rowMajor x y z) (r * d + c) := by
  have size := hn.trans (W_le hb)
  have rows := (Nat.le_mul_of_pos_right n (Nat.zero_lt_of_lt hc)).trans size
  have cols := (Nat.le_mul_of_pos_left d (Nat.zero_lt_of_lt hr)).trans size
  exact ⟨⟨⟨hx.ok, hy.ok, hx.eval.trans_le (hr.le.trans rows), hy.eval.trans_le cols⟩,
    hz.ok, hz.eval.trans_le (hc.le.trans cols)⟩,
    congrArg₂ Nat.add (congrArg₂ Nat.mul hx.eval hy.eval) hz.eval⟩

include hk hb in
theorem lookup2D_spec (α : Type) [Bank α] (hi : i < 16) (hx : Reads u a v s b x r)
    (hy : Reads u a v s b y d) (hz : Reads u a v s b z c) (hr : r < n) (hc : c < d)
    (hn : n * d ≤ W u.k) :
    Reads u a v s b (lookup2D α i x y z) (entry α a (base u.k i + (r * d + c))) :=
  lookup_spec hk hb α hi (rowMajor_spec hb hx hy hz hr hc hn) ((row_lt hr hc).trans_le hn)

include hk hb in
theorem lookup2D_slice (hi : i < 16) (hx : Reads u a v s b x r)
    (hy : Reads u a v s b y d) (hz : Reads u a v s b z c) (hr : r < n) (hc : c < d)
    (hn : n * d ≤ W u.k) (h : Slice a (base u.k i) (n * d) F) :
    Reads u a v s b (lookup2D α i x y z) (F (r * d + c)) :=
  lookup_slice hk hb hi (rowMajor_spec hb hx hy hz hr hc hn) (row_lt hr hc) hn h

include hk hb in
/-- Fill one service table. A prefix certificate supplies the current counter
and preserves all disjoint inputs, even across the last store. -/
theorem fill_spec [TableBank α] (i : ℕ) (count : Expr Scope.empty ℕ)
    (value : Expr Scope.empty α) (hi : i < 16) (hs : fillSlot < s)
    (hc : Reads u a () s b count n) (hn : n ≤ W u.k)
    (room : 2 * (s + Expr.fillExtra (baseE i) count value fillSlot) ≤ b)
    (step : ∀ j < n, ∀ m, FillPost s fillSlot (base u.k i) j F a m →
      Reads u m () s b value (F j)) :
    (Expr.fill (baseE i) count value s fillSlot).Safe u b a ∧
      FillPost s fillSlot (base u.k i) n F a
        ((Expr.fill (baseE i) count value s fillSlot).run u a) :=
  Expr.fill_spec _ _ _ hs (computes hc) (hn.trans (W_le hb)) room
    (fun _ hj ↦ address_le hb hi (hj.trans_le hn))
    fun j hj m p ↦ ⟨computes (baseE_spec hk hb hi), computes (step j hj m p)⟩

include hk hb in
/-- Read from the original slice while an arbitrary prefix of a distinct
table is being filled. The two banks and the two lengths can differ. -/
theorem lookup_during_fill {β : Type} [Bank β] {G : ℕ → β} {m : Mem} {l t : ℕ}
    (hi : i < 16) (hx : Reads u m v s b x j) (hj : j < n) (hn : n ≤ W u.k)
    (h : Slice a (base u.k i) n F) (p : FillPost s fillSlot (base u.k l) t G a m)
    (ne : i ≠ l) (ht : t ≤ W u.k) :
    Reads u m v s b (lookup α i x) (F j) :=
  lookup_slice hk hb hi hx hj hn (through_fill h p ne hn ht)

include hk hb in
/-- Copy the replacement plan or the updated weights into the current table.
Only the length, scratch space and source contents need a caller proof. -/
theorem copy_spec [TableBank α] {dst src : ℕ} (count : Expr Scope.empty ℕ)
    (hd : dst < 16) (hi : src < 16) (ne : src ≠ dst) (hs : fillSlot < s)
    (hc : Reads u a () s b count n) (hn : n ≤ W u.k) (h : Slice a (base u.k src) n F)
    (room : 2 * (s + Expr.fillExtra (baseE dst) count
      (Expr.source α (baseE src) fillSlot) fillSlot) ≤ b) :
    (Expr.copySlice α (baseE dst) (baseE src) count s fillSlot).Safe u b a ∧
      FillPost s fillSlot (base u.k dst) n F a
        ((Expr.copySlice α (baseE dst) (baseE src) count s fillSlot).run u a) := by
  apply fill_spec hk hb dst count (Expr.source α (baseE src) fillSlot) hd hs hc hn room
  intro j hj m p
  exact lookup_during_fill hk hb hi (scalar_spec hs p.index) hj hn h p ne (hj.le.trans hn)

end OnlineMetricMatching.PathAllocation.ArrayLayout
