module

public import OnlineMetricMatching.PathAllocation.Execution.Game.ArrayPointTotals
public import OnlineMetricMatching.PathAllocation.Solver.Updates.ProbabilityUpdatesRegret

/-!
# Weights in a padded row-major table

`weight_spec` reads one typed entry. `weightTotal_spec` scans just the
chosen row, testing its slots before reading any weight. The resulting
positive denominator makes division safe in `normalized_spec`.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayPoint

open LocalArrays
open ArraySites (Reads)
open Updates (Point normalize)

variable {B : Type} {I : B → Type} {Γ : Scope}

/-- Only typed entries have prescribed contents. The offset is in logical cells. -/
structure Weights (P : Slots B) (F : ∀ j, Slots (I j)) (w : Point I)
    (a : Mem) (start W b : ℕ) : Prop where
  width : ∀ j, (F j).size ≤ W
  stride : W ≤ b
  room : 2 * (start + P.size * W) + 1 ≤ b
  pos : ∀ j i, 0 < w j i
  entry : ∀ j i, a.real (2 * (start + (P.key j * W + (F j).key i)) + 1) = w j i

/-- Read one weight, using the physical stride even for short rows. -/
def weight (base stride row col : Expr Γ ℕ) : Expr Γ ℝ :=
  Expr.table ℝ (base + (row * stride + col))

/-- Sum a row without touching its unused addresses. -/
def weightTotal (base stride row : Expr Γ ℕ) (C : SlotCode Γ) (C' : SlotCode Γ.indexed) :
    Expr Γ ℝ := C.total C' (weight base.outer stride.outer row.outer Expr.idx)

/-- Probability of one coordinate before uniform mixing. -/
def normalized (base stride row col : Expr Γ ℕ) (C : SlotCode Γ) (C' : SlotCode Γ.indexed) :
    Expr Γ ℝ := weight base stride row col / weightTotal base stride row C C'

variable {P : Slots B} {F : ∀ j, Slots (I j)} {w : Point I}
  {u : Input} {a : Mem} {z : Γ.Val} {s b start W : ℕ}
  {base stride row col : Expr Γ ℕ} {j : B} {i : I j}
  (hw : Weights P F w a start W b) (hb : Reads u a z s b base start)
  (hs : Reads u a z s b stride W) (hr : Reads u a z s b row (P.key j))

include hw hb hs hr

/-- The table bound also controls every intermediate loop count at a valid key. -/
theorem weight_spec (hc : Reads u a z s b col ((F j).key i)) :
    Reads u a z s b (weight base stride row col) (w j i) := by
  have lt := ((F j).bounded i).trans_le (hw.width j)
  have rowle := (P.bounded j).trans_le (Nat.le_mul_of_pos_right _ (Nat.zero_lt_of_lt lt))
  have addr := Slots.row_lt (P.bounded j) lt
  have room := hw.room
  have offset : Reads u a z s b (row * stride + col) (P.key j * W + (F j).key i) :=
    ⟨⟨⟨hr.ok, hs.ok, hr.eval.trans_le (by omega), hs.eval.trans_le hw.stride⟩,
      hc.ok, hc.eval.trans_le (lt.le.trans hw.stride)⟩,
      congrArg₂ Nat.add (congrArg₂ Nat.mul hr.eval hs.eval) hc.eval⟩
  have index : Reads u a z s b (base + (row * stride + col))
      (start + (P.key j * W + (F j).key i)) :=
    ⟨⟨hb.ok, offset.ok, offset.eval.trans_le (by omega)⟩, congrArg₂ Nat.add hb.eval offset.eval⟩
  refine ⟨⟨index.ok, ?_⟩, ?_⟩
  · rw [index.eval]
    omega
  · change a.real (2 * (base + (row * stride + col)).eval u a z + 1) = _
    rw [index.eval, hw.entry]

variable [∀ j, Fintype (I j)] {C : SlotCode Γ} {C' : SlotCode Γ.indexed}
  (h : C.Spec (F j) u a z s b) (hidx : ∀ k < (F j).size, C'.Spec (F j) u a (z, k) s b)

include h hidx

/-- The denominator is the sum over the logical fiber. -/
theorem weightTotal_spec :
    Reads u a z s b (weightTotal base stride row C C') (∑ k, w j k) :=
  h.total hidx (w j) fun k ↦
    weight_spec hw (hb.outer _) (hs.outer _) (hr.outer _) (i := k) ⟨trivial, rfl⟩

/-- A supplied coordinate witnesses that its row is nonempty. -/
theorem normalized_spec (hc : Reads u a z s b col ((F j).key i)) :
    Reads u a z s b (normalized base stride row col C C') (normalize (w j) i) := by
  have num := weight_spec hw hb hs hr hc
  have den := weightTotal_spec hw hb hs hr h hidx
  have pos : 0 < ∑ k, w j k :=
    Finset.sum_pos (fun k _ ↦ hw.pos j k) ⟨i, Finset.mem_univ i⟩
  exact ⟨⟨num.ok, den.ok, fun _ ↦ den.eval.symm ▸ pos.ne'⟩, congrArg₂ (· / ·) num.eval den.eval⟩

end OnlineMetricMatching.PathAllocation.ArrayPoint
