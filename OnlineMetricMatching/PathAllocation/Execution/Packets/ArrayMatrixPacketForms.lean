module

public import OnlineMetricMatching.PathAllocation.Execution.Game.ArrayGamePoint
public import OnlineMetricMatching.PathAllocation.Execution.Packets.ArrayAtomPacket

/-!
# Matrix penalties at a sampled game point

`gap_spec`, `row_spec`, `site_spec` and `group_spec` read the scalar arguments
before applying the absolute or positive part. Each sum reads joint entries
directly, including those of a count with zero probability.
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

/-- Marginal discrepancy. Impossible counts are skipped by the active test. -/
def gap (E : Env Γ) (v r x : Expr Γ ℕ) : Expr Γ ℝ :=
  (ArrayCounts.counts E.run E.rows v).total
    (ArrayCounts.counts E.outer.run E.outer.rows v.outer)
    (E.outer.branch v.outer r.outer idx x.outer) - E.common r x

/-- Sum over the given site numbering. -/
def overSites (f : Expr Γ.indexed ℝ) : Expr Γ ℝ :=
  (SlotCode.dense siteCount).total (SlotCode.dense siteCount) f

/-- Deviation of one branch row from its count probability. -/
def row (E : Env Γ) (v i r : Expr Γ ℕ) : Expr Γ ℝ :=
  overSites (E.outer.branch v.outer r.outer i.outer idx) - E.count v i

/-- Total mass assigned to a site on a given branch. -/
def leaf (E : Env Γ) (v i x : Expr Γ ℕ) : Expr Γ ℝ :=
  (SlotCode.dense E.rows).total (SlotCode.dense E.outer.rows)
    (E.outer.branch v.outer idx i.outer x.outer)

/-- Excess over the branch share of a site capacity. -/
def site (E : Env Γ) (v i x : Expr Γ ℕ) : Expr Γ ℝ :=
  leaf E v i x - (ArrayGameInput.cap x).cast * E.count v i

/-- False selects the complement, true selects the cell itself. -/
def side (d : Expr Γ ℕ) (inside outside : Expr Γ ℝ) : Expr Γ ℝ :=
  ifLE d (lit 0) outside inside

/-- The indicator of the selected group. -/
def mask (E : Env Γ) (v d x : Expr Γ ℕ) : Expr Γ ℝ :=
  let c := (ArrayCells.cell E.run v x).cast
  side d c ((lit 1).cast - c)

/-- Group excess, using the same side for the site sum and its quota. -/
def group (E : Env Γ) (v i d : Expr Γ ℕ) : Expr Γ ℝ :=
  let used := (ArrayCounts.cellCap E.run v).cast - i.cast
  overSites (leaf E.outer v.outer i.outer idx * mask E.outer v.outer d.outer idx) -
    side d used (E.rows.cast - used) * E.count v i

section Arithmetic
variable {u : Input} {a : Mem} {z : Γ.Val} {s b : ℕ} {x y : Expr Γ ℝ} {m n : ℝ}

theorem castRead {i : Expr Γ ℕ} {j : ℕ} (h : Reads u a z s b i j) :
    Reads u a z s b i.cast (j : ℝ) :=
  ⟨⟨h.ok, trivial⟩, congrArg (fun k : ℕ ↦ (k : ℝ)) h.eval⟩

theorem mulRead (hx : Reads u a z s b x m) (hy : Reads u a z s b y n) :
    Reads u a z s b (x * y) (m * n) :=
  ⟨⟨hx.ok, hy.ok, by intro h; cases h⟩, congrArg₂ (· * ·) hx.eval hy.eval⟩

private theorem subRead (hx : Reads u a z s b x m) (hy : Reads u a z s b y n) :
    Reads u a z s b (x - y) (m - n) :=
  ⟨⟨hx.ok, hy.ok, by intro h; cases h⟩, congrArg₂ (· - ·) hx.eval hy.eval⟩

private theorem side_spec {d : Expr Γ ℕ} {bit : Bool} (hd : Reads u a z s b d bit.toNat)
    (hx : Reads u a z s b x m) (hy : Reads u a z s b y n) :
    Reads u a z s b (side d x y) (if bit then m else n) := by
  have hz : Reads u a z s b (lit 0) 0 := ⟨Nat.zero_le _, rfl⟩
  cases bit with
  | false => exact ArrayAtom.read_le hd hz (by decide) hy
  | true => exact ArrayAtom.read_not_le hd hz (by decide) hx

end Arithmetic

variable {X : Type} [Fintype X] [Nonempty X] [MetricSpace X] {t : ℕ}
  {u : Input} {a : Mem} {z : Γ.Val} {s b : ℕ} {e : Fin (card X) ≃ X}
  {run : Fin 2} {G : SampleGame.Data X (Fin (t+1)) (topLevel u.k) u.k}
  {E : Env Γ} {p : Updates.Point G.I} (hE : E.Spec u a z s b e run G p)

local notation "V" => VertexSlots.slots G.H e

variable {v : G.H.Vertex} {i : MatrixAtoms.Count G v} {r : Fin (t+1)} {x : X} {d : Bool}
  {ev ei er ex ed : Expr Γ ℕ}

include hE

private theorem overSites_spec {term : Expr Γ.indexed ℝ} (f : X → ℝ)
    (body : ∀ y, Reads u a (z, (e.symm y).val) s b term (f y)) :
    Reads u a z s b (overSites term) (∑ y, f y) := by
  have len := hE.h.raw.sites_le.trans (hE.h.controls (v := z)).size_le
  have one := hE.h.hk.trans (hE.h.controls (v := z)).size_le
  exact (SlotCode.Spec.sites e.symm hE.h.raw.count len one).total
    (fun _ _ ↦ SlotCode.Spec.sites e.symm hE.h.raw.count len one) f body

theorem gap_spec (hv : Reads u a z s b ev ((V).key v)) (hr : Reads u a z s b er r.val)
    (hx : Reads u a z s b ex (e.symm x).val) :
    Reads u a z s b (gap E ev er ex) (MatrixAtoms.gap G v r x p) := by
  have c := ArrayCounts.counts_spec hE.h ((ArrayGamePoint.counts_le _).trans hE.hb)
    (v := v) hE.hr hE.hrows hv
  refine subRead (c.total (fun n _ ↦ ArrayCounts.counts_spec hE.h
    ((ArrayGamePoint.counts_le _).trans hE.hb) (v := v) (hE.hr.outer n) (hE.hrows.outer n)
    (hv.outer n)) (fun j ↦ MatrixAtoms.entry G v j r x p) ?_) (Env.common_spec hE hr hx)
  exact fun j ↦ Env.branch_spec (hE.outer _) (i := j) (hv.outer _) (hr.outer _)
    ⟨trivial, rfl⟩ (hx.outer _)

theorem row_spec (hv : Reads u a z s b ev ((V).key v)) (hi : Reads u a z s b ei i.val.val)
    (hr : Reads u a z s b er r.val) :
    Reads u a z s b (row E ev ei er) (MatrixAtoms.row G v i r p) := by
  refine subRead (overSites_spec hE (fun y ↦ MatrixAtoms.entry G v i r y p) ?_)
    (Env.count_spec hE hv hi)
  exact fun y ↦ Env.branch_spec (hE.outer _) (x := y) (hv.outer _) (hr.outer _) (hi.outer _)
    ⟨trivial, rfl⟩

theorem leaf_spec (hv : Reads u a z s b ev ((V).key v)) (hi : Reads u a z s b ei i.val.val)
    (hx : Reads u a z s b ex (e.symm x).val) :
    Reads u a z s b (leaf E ev ei ex) (∑ j, MatrixAtoms.entry G v i j x p) := by
  have len := ArrayEntries.rows_le G e V (ArrayCounts.bounds hE.h)
    ((ArrayGameInput.base_le _).trans hE.h.budget)
  have one := hE.h.hk.trans (hE.h.controls (v := z)).size_le
  refine (SlotCode.Spec.fin hE.hrows len one).total
    (fun n _ ↦ SlotCode.Spec.fin (hE.hrows.outer n) len one)
    (fun j ↦ MatrixAtoms.entry G v i j x p) ?_
  exact fun j ↦ Env.branch_spec (hE.outer _) (r := j) (hv.outer _) ⟨trivial, rfl⟩
    (hi.outer _) (hx.outer _)

theorem site_spec (hv : Reads u a z s b ev ((V).key v)) (hi : Reads u a z s b ei i.val.val)
    (hx : Reads u a z s b ex (e.symm x).val) :
    Reads u a z s b (site E ev ei ex) (MatrixAtoms.site G v i x p) :=
  subRead (leaf_spec hE hv hi hx) (mulRead (castRead (hE.h.cap_read hx)) (Env.count_spec hE hv hi))

private theorem mask_spec (hv : Reads u a z s b ev ((V).key v))
    (hd : Reads u a z s b ed d.toNat) (hx : Reads u a z s b ex (e.symm x).val) :
    Reads u a z s b (mask E ev ed ex)
      (mark ((if d then G.H.cell v else fun y ↦ ¬ G.H.cell v y) x)) := by
  have member := ArrayCells.cell_spec hE.h.raw hE.h.hk
    ((ArrayCounts.cells_le _).trans ((ArrayGamePoint.counts_le _).trans hE.hb))
    (v := v) (l := e.symm x) hE.hr hv hx
  rw [Equiv.apply_symm_apply] at member
  have one : Reads u a z s b (lit 1).cast (1 : ℝ) :=
    ⟨⟨hE.h.hk.trans (hE.h.controls (v := z)).size_le, trivial⟩, Nat.cast_one⟩
  have test := side_spec hd (castRead member) (subRead one (castRead member))
  cases d <;> by_cases h : G.H.cell v x <;> simpa [mask, mark, h] using test

theorem group_spec (hv : Reads u a z s b ev ((V).key v)) (hi : Reads u a z s b ei i.val.val)
    (hd : Reads u a z s b ed d.toNat) :
    Reads u a z s b (group E ev ei ed) (MatrixAtoms.group G v i d p) := by
  have cap := ArrayCounts.cellCap_spec hE.h ((ArrayGamePoint.counts_le _).trans hE.hb)
    (v := v) hE.hr hv
  have used := subRead (castRead cap) (castRead hi)
  have rows : Reads u a z s b E.rows (card (Fin (t+1))) := by
    rw [Fintype.card_fin]
    exact hE.hrows
  have size := side_spec hd used (subRead (castRead rows) used)
  let sideSet := if d then G.H.cell v else fun y ↦ ¬ G.H.cell v y
  unfold MatrixAtoms.group
  refine subRead (overSites_spec hE (fun y ↦
    (∑ j, MatrixAtoms.entry G v i j y p) * mark (sideSet y)) ?_)
    (mulRead size (Env.count_spec hE hv hi))
  intro y
  exact mulRead (leaf_spec (hE.outer _) (x := y) (hv.outer _) (hi.outer _) ⟨trivial, rfl⟩)
    (mask_spec (hE.outer _) (x := y) (hv.outer _) (hd.outer _) ⟨trivial, rfl⟩)

end OnlineMetricMatching.PathAllocation.ArrayMatrixPacket
