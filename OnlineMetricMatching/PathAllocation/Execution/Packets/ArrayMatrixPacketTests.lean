module

public import OnlineMetricMatching.PathAllocation.Execution.Packets.ArrayMatrixPacketForms
public import OnlineMetricMatching.PathAllocation.Execution.Packets.ArrayAtomCenter
import OnlineMetricMatching.PathAllocation.Solver.GameProductSize

/-!
# Matrix packet fields

`gapPacket_spec` includes the prefix length in the discrepancy multiplier.
`testPacket_spec` distinguishes the row equality from the two types of
upper bound using the offsets of the physical test layout.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayMatrixPacket

open LocalArrays
open LocalArrays.Expr (lit idx ifLE)
open ArraySites (Reads siteCount)
open ArrayGamePoint (Env)
open ArrayAtom (Packet)
open Fintype (card)
open scoped Classical

variable {Γ : Scope}

/-- Extra room for physical lengths, already covered by the game input. -/
def budget (k : ℕ) := (k+1)^100

theorem budget_poly : RunningTime.RAM.Poly budget := .pow 100 (.add .input (.const 1))

/-- Coefficient and absolute-value argument of a marginal comparison. -/
def gapPacket (E : Env Γ) (v r x : Expr Γ ℕ) : Packet Γ :=
  .negAbs (E.rows.cast * ArrayControls.B₁.cast) (gap E v r x)

/-- One branch has a row range, a site range and two group bits. -/
def testPacket (E : Env Γ) (v i key : Expr Γ ℕ) : Packet Γ :=
  let afterRows := key.sub E.rows
  let c := ArrayControls.B₂.cast
  .ifLE E.rows key
    (.ifLE siteCount afterRows
      (.negPos c (group E v i (afterRows.sub siteCount)))
      (.negPos c (site E v i afterRows)))
    (.negAbs c (row E v i key))

/-- Remove the left summand's physical width from a right-hand address. -/
theorem offsetRead {u : Input} {a : Mem} {z : Γ.Val} {s b w j : ℕ}
    {width key : Expr Γ ℕ} (hw : Reads u a z s b width w)
    (hk : Reads u a z s b key (w+j)) (len : w ≤ b) :
    Reads u a z s b (key.sub width) j :=
  ⟨⟨hk.ok, hw.ok, hw.eval.trans_le len⟩,
    (congrArg₂ Nat.sub hk.eval hw.eval).trans (Nat.add_sub_cancel_left ..)⟩

variable {X : Type} [Fintype X] [Nonempty X] [MetricSpace X] {t : ℕ}
  {u : Input} {a : Mem} {z : Γ.Val} {s b : ℕ} {e : Fin (card X) ≃ X}
  {run : Fin 2} {G : SampleGame.Data X (Fin (t+1)) (topLevel u.k) u.k}
  {E : Env Γ} {p : Updates.Point G.I} (hE : E.Spec u a z s b e run G p)

local notation "V" => VertexSlots.slots G.H e

variable {ev er ex ei key : Expr Γ ℕ}
include hE

/-- The available capacity fills the prefix, so all the simplex blocks
needed to evaluate canonical forms are inhabited. -/
private theorem inhabitedBlocks : ∀ j, Nonempty (G.I j) :=
  GameProduct.nonempty G.cap G.H.cell (Fin (t+1)) _ (by simpa using hE.h.hcap)

private theorem four : 4 ≤ b :=
  (by decide : 4 ≤ 400).trans (hE.h.controls (v := z)).literal_le

private theorem firstWeight : Reads u a z s b ArrayControls.B₁.cast G.B₁ := by
  have hc := hE.h.controls (v := z)
  refine ⟨⟨hc.B₁_ok, trivial⟩, ?_⟩
  change ((ArrayControls.base u.k ^ 14 : ℕ) : ℝ) = G.B₁
  rw [hE.h.B₁, ArrayControls.base, Nat.cast_pow, Nat.cast_pow, Nat.cast_add, Nat.cast_one, pow_mul]

private theorem secondWeight : Reads u a z s b ArrayControls.B₂.cast G.B₂ := by
  have hc := hE.h.controls (v := z)
  refine ⟨⟨hc.B₂_ok, trivial⟩, ?_⟩
  change ((ArrayControls.base u.k ^ 30 : ℕ) : ℝ) = G.B₂
  rw [hE.h.B₂, ArrayControls.base, Nat.cast_pow, Nat.cast_pow, Nat.cast_add, Nat.cast_one, pow_mul]

theorem gapPacket_spec {v : MatrixAtoms.Edge G} {r : Fin (t+1)} {x : X}
    (hv : Reads u a z s b ev ((V).key v.val)) (hr : Reads u a z s b er r.val)
    (hx : Reads u a z s b ex (e.symm x).val) :
    ArrayAtom.Reads u a z s b (gapPacket E ev er ex) (MatrixAtoms.c G (.inl (v, r, x)))
      (MatrixAtoms.a G (.inl (v, r, x))) p := by
  let _ := inhabitedBlocks hE
  have coeff : Reads u a z s b (E.rows.cast * ArrayControls.B₁.cast)
      ((card (Fin (t+1)) : ℝ) * G.B₁) := by
    rw [Fintype.card_fin]
    exact mulRead (castRead hE.hrows) (firstWeight hE)
  exact ArrayAtom.Reads.negAbs (four hE) hE.hp (ArrayAtom.gap_affine G v.val r x)
    coeff (gap_spec hE hv hr hx)

theorem testPacket_spec {v : MatrixAtoms.Edge G} {i : MatrixAtoms.Count G v.val}
    {j : Fin (t+1) ⊕ X ⊕ Bool} (hv : Reads u a z s b ev ((V).key v.val))
    (hi : Reads u a z s b ei i.val.val) (hj : Reads u a z s b key ((GameSlots.tests t e).key j)) :
    ArrayAtom.Reads u a z s b (testPacket E ev ei key) G.B₂
      (MatrixAtoms.branchAtom G v.val i j) p := by
  let _ := inhabitedBlocks hE
  have len := (ArrayCounts.bounds hE.h).tests.trans ((ArrayGameInput.base_le _).trans hE.h.budget)
  rw [GameSlots.tests_size] at len
  have hs : Reads u a z s b siteCount (card X) := hE.h.raw.count
  have coeff := secondWeight hE
  unfold testPacket
  rcases j with r | x | d
  · rw [GameSlots.tests_key_row] at hj
    exact ArrayAtom.Reads.ifLE_of_not_le hE.hrows hj r.isLt.not_ge
      (ArrayAtom.Reads.negAbs (four hE) hE.hp (ArrayAtom.row_affine G v.val i r)
        coeff (row_spec hE hv hi hj))
  · rw [GameSlots.tests_key_site] at hj
    have hx := offsetRead hE.hrows hj (by omega)
    exact ArrayAtom.Reads.ifLE_of_le hE.hrows hj (Nat.le_add_right ..)
      (ArrayAtom.Reads.ifLE_of_not_le hs hx (e.symm x).isLt.not_ge
        (ArrayAtom.Reads.negPos (four hE) hE.hp (ArrayAtom.site_affine G v.val i x)
          coeff (site_spec hE hv hi hx)))
  · rw [GameSlots.tests_key_group] at hj
    have hd := offsetRead hE.hrows hj (by omega)
    exact ArrayAtom.Reads.ifLE_of_le hE.hrows hj (Nat.le_add_right ..)
      (ArrayAtom.Reads.ifLE_of_le hs hd (Nat.le_add_right ..)
        (ArrayAtom.Reads.negPos (four hE) hE.hp (ArrayAtom.group_affine G v.val i d)
          coeff (group_spec hE hv hi (offsetRead hs hd (by omega)))))

end OnlineMetricMatching.PathAllocation.ArrayMatrixPacket
