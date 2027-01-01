module

public import OnlineMetricMatching.PathAllocation.Execution.Slots.ArraySlotCode
public import OnlineMetricMatching.PathAllocation.Execution.Slots.GameSlotsBounds

/-!
# Reading the sampled block layout

`blocks_spec` tests the five consecutive ranges in constructor order.
`entryWidth_spec` computes the common stride from the total capacity. The
same physical budget covers the intermediate lengths and both decoders.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayEntries

open LocalArrays
open LocalArrays.Expr (ifLE lit)
open ArraySites (Reads)
open Fintype (card)

variable {Γ : Scope} {u : Input} {a : Mem} {z : Γ.Val} {s b : ℕ}

section Arithmetic
variable {x y : Expr Γ ℕ} {i j w : ℕ}

theorem readAdd (hx : Reads u a z s b x i) (hy : Reads u a z s b y j) (hj : j ≤ b) :
    Reads u a z s b (x.add y) (i + j) :=
  ⟨⟨hx.ok, hy.ok, hy.eval.trans_le hj⟩, congrArg₂ Nat.add hx.eval hy.eval⟩

theorem readMul (hx : Reads u a z s b x i) (hy : Reads u a z s b y j)
    (hi : i ≤ b) (hj : j ≤ b) : Reads u a z s b (x.mul y) (i * j) :=
  ⟨⟨hx.ok, hy.ok, hx.eval.trans_le hi, hy.eval.trans_le hj⟩,
    congrArg₂ Nat.mul hx.eval hy.eval⟩

theorem readSucc (hx : Reads u a z s b x i) : Reads u a z s b x.succ (i + 1) :=
  ⟨⟨hx.ok, trivial⟩, congrArg Nat.succ hx.eval⟩

/-- Decode a valid row-major address, allowing arbitrary holes in the row. -/
theorem readPair (hx : Reads u a z s b x (i * w + j)) (hy : Reads u a z s b y w)
    (len : i * w + j ≤ b) (col : j < w) (hw : w ≤ b) :
    Reads u a z s b (x.head y) i ∧ Reads u a z s b (x.tail y) j := by
  have pos := (Nat.zero_lt_of_lt col).trans_eq hy.eval.symm
  have h := hx.eval.trans_le len
  have k := hy.eval.trans_le hw
  exact ⟨⟨Expr.head_ok hx.ok hy.ok h pos k, Expr.head_eval hx.eval hy.eval col⟩,
    ⟨Expr.tail_ok hx.ok hy.ok h pos k, Expr.tail_eval hx.eval hy.eval col⟩⟩

end Arithmetic

/-- The common argument list lets the same six inputs serve all three tables.
Only the vertex, offer and row layouts enter the block test. -/
def blocks (verts offers : SlotCode Γ) (_counts : Expr Γ ℕ → SlotCode Γ)
    (rows _sites _m : Expr Γ ℕ) : SlotCode Γ :=
  let R := SlotCode.dense rows
  verts.sum (R.sum (verts.sum ((verts.prod R).sum (verts.prod offers))))

/-- Compute the physical stride without enumerating the blocks. -/
def entryWidth (verts : SlotCode Γ) (sites m : Expr Γ ℕ) : Expr Γ ℕ :=
  ((m.succ.mul sites.succ).add (verts.size.succ.mul verts.size.succ)).succ.succ

variable {X : Type} [Fintype X] [Nonempty X] [MetricSpace X] {t k : ℕ}
  (G : SampleGame.Data X (Fin (t+1)) (topLevel k) k)
  (e : Fin (card X) ≃ X) (V : Slots G.H.Vertex)
  {verts offers : SlotCode Γ} {counts : Expr Γ ℕ → SlotCode Γ}
  {rows sites m : Expr Γ ℕ}

variable (h : GameSlots.Bounds G e V) (hb : GameExpansion.P k ≤ b)

include h hb in
theorem rows_le : t + 1 ≤ b := by
  have H := h.rows.trans hb
  rw [GameSlots.blocks_size] at H
  omega

include h hb in
theorem sites_le : card X ≤ b := by
  have H := (h.columns (.common ⟨0, Nat.zero_lt_succ _⟩)).trans hb
  rwa [GameSlots.common_size] at H

include h hb in
theorem two_le : 2 ≤ b := h.signs.trans hb

include h hb in
theorem one_le : 1 ≤ b := h.unit.trans hb

include h hb in
/-- The disjoint sum layout reindexed along the block constructors. -/
theorem blocks_spec (hv : verts.Spec V u a z s b)
    (ho : offers.Spec (GameSlots.offer t k) u a z s b)
    (hr : Reads u a z s b rows (t+1)) :
    (blocks verts offers counts rows sites m).Spec (GameSlots.blocks G V) u a z s b := by
  have room := h.rows.trans hb
  rw [GameSlots.blocks_size] at room
  have R := SlotCode.Spec.fin hr (rows_le G e V h hb) (one_le G e V h hb)
  have B := hv.prod R (show V.size * (t+1) ≤ b by omega)
  have O := hv.prod ho (by omega)
  have P := B.sum O (show V.size * (t+1) + V.size * (GameSlots.offer t k).size ≤ b by omega)
  have C := hv.sum P (show V.size + (V.size * (t+1) + V.size * (GameSlots.offer t k).size) ≤ b
    by omega)
  have D := R.sum C (show t+1 + (V.size +
    (V.size * (t+1) + V.size * (GameSlots.offer t k).size)) ≤ b by omega)
  refine (hv.sum D room).transport rfl ?_
  intro j
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨GameProduct.blockEquiv.symm x, ?_⟩
    change (V.sum _).key (GameProduct.blockEquiv (GameProduct.blockEquiv.symm x)) = j
    rwa [Equiv.apply_symm_apply]
  · rintro ⟨x, hx⟩
    exact ⟨GameProduct.blockEquiv x, hx⟩

include h hb in
/-- The padded table bounds both factors of the count-by-site rectangle and
the vertex square, including the extra row and column in the stride. -/
theorem entryWidth_spec (hv : verts.Spec V u a z s b)
    (hs : Reads u a z s b sites (card X)) (hm : Reads u a z s b m G.m)
    (hc : ∑ x, G.cap x ≤ G.m) :
    Reads u a z s b (entryWidth verts sites m) (GameSlots.entryWidth G V) := by
  have room := h.stride.trans hb
  rw [GameSlots.entryWidth, GameSlots.limit_eq G hc, sq] at room ⊢
  have vs : (V.size + 1) * (V.size + 1) ≤ b := by omega
  have vs' : V.size + 1 ≤ b := by rw [Nat.mul_succ] at vs; omega
  have cs : (G.m + 1) * (card X + 1) ≤ b := by omega
  have ms : G.m + 1 ≤ b := by rw [Nat.mul_succ] at cs; omega
  have xs : card X + 1 ≤ b := by rw [Nat.succ_mul] at cs; omega
  have rect := readMul (readSucc hm) (readSucc hs) ms xs
  have square := readMul (readSucc hv.size) (readSucc hv.size) vs' vs'
  exact readSucc (readSucc (readAdd rect square vs))

end OnlineMetricMatching.PathAllocation.ArrayEntries
