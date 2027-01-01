module

public import OnlineMetricMatching.PathAllocation.Execution.Hierarchy.ArrayCells
public import OnlineMetricMatching.PathAllocation.Execution.Game.ArrayGameInput
public import OnlineMetricMatching.PathAllocation.Execution.Offers.ArrayMenu
public import OnlineMetricMatching.PathAllocation.Execution.Offers.ArrayOfferIndex

/-!
# Reading offers from full addresses

`weight_spec`, `budgetAt_spec` and `event_spec` identify the three fields of
`SampleMenu.offers` at a nonroot cell. `site_spec` and `tag_spec` read the row's
request and the optional witness scale independently of the cell. Only the
noncrossing branch inspects the bin, lower level or optional scale.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayOfferRead

open LocalArrays
open Expr (lit ifLE)
open ArraySites (Reads)
open ArrayOfferIndex (Offer crossing bin level)
open scoped Classical

variable {Γ : Scope}

/-- One bound covers cell addresses, full offer keys and the menu calculations. -/
def budget (k : ℕ) := ArrayCells.budget k + ArrayOfferIndex.budget k

theorem budget_poly : RunningTime.RAM.Poly budget :=
  .add ArrayCells.budget_poly ArrayOfferIndex.budget_poly

/-- The request site comes from the full row, including for crossings. -/
def site (o : Expr Γ ℕ) := ArrayGameInput.xs (ArrayOfferIndex.row o)

/-- Crossings and near offers both leave the witness scale unrestricted. -/
def acceptedBin {n k : ℕ} : SampleMenu.Local n k → Option (SampleMenu.B k)
  | .inl _ => none
  | .inr (_, _, h) => h

/-- The optional bin encodes exactly the radius constraint on a witness. -/
theorem accepts_iff {n k : ℕ} (p : SampleMenu.Local n k) (r : ℝ) :
    SampleMenu.accepts p r ↔
      match acceptedBin p with
      | none => True
      | some h => r = SampleMenu.lo h := by
  rcases p with _ | ⟨_, _, _ | h⟩ <;> rfl

/-- The tag is zero for an unrestricted witness and one plus the bin otherwise. -/
def tag (o : Expr Γ ℕ) := ifLE (crossing o) (lit 0) (ArrayOfferIndex.tag o) (lit 0)

/-- The crossing has unit weight. -/
def weight (run v o : Expr Γ ℕ) :=
  ifLE (crossing o) (lit 0)
    (ArrayMenu.weight run (site o) (ArrayCells.height v) (bin o) (level o)
      (ArrayOfferIndex.tag o)) (lit 1).cast

/-- The crossing uses the incoming scale of the cell. -/
def budgetAt (run v o : Expr Γ ℕ) :=
  let i := ArrayCells.height v
  ifLE (crossing o) (lit 0)
    (ArrayMenu.budget run (site o) i (bin o) (level o) (ArrayOfferIndex.tag o))
    (Expr.level i)

/-- A crossing separates the two endpoints. A binned offer needs a matching
distance and at least one endpoint in the cell. -/
def event (run v o y : Expr Γ ℕ) :=
  let x := site o
  let p := ArrayCells.cell run v x
  let q := ArrayCells.cell run v y
  ifLE (crossing o) (lit 0)
    (ifLE (ArrayMenu.inBin x y (bin o)) (lit 0) (lit 0) (ifLE p (lit 0) q (lit 1)))
    (ifLE p (lit 0) q (ifLE q (lit 0) (lit 1) (lit 0)))

variable {u : Input} {a : Mem} {z : Γ.Val} {s b t : ℕ}
  {O : Expr Γ ℕ} {α : Type} [Bank α] {menu cross : Expr Γ α} {value : α}

private theorem readCross (hf : Reads u a z s b (crossing O) 1)
    (hc : Reads u a z s b cross value) :
    Reads u a z s b (ifLE (crossing O) (lit 0) menu cross) value := by
  have hn : ¬ (crossing O).eval u a z ≤ 0 := by rw [hf.eval]; decide
  exact ⟨⟨hf.ok, Nat.zero_le _, fun h ↦ (hn h).elim, fun _ ↦ hc.ok⟩,
    (ite_eq_right hn).trans hc.eval⟩

private theorem readMenu (hf : Reads u a z s b (crossing O) 0)
    (hm : Reads u a z s b menu value) :
    Reads u a z s b (ifLE (crossing O) (lit 0) menu cross) value :=
  ⟨⟨hf.ok, Nat.zero_le _, fun _ ↦ hm.ok, fun h ↦ (h hf.eval.le).elim⟩,
    (ite_eq_left hf.eval.le).trans hm.eval⟩

variable {X : Type} [Fintype X] [Nonempty X] [MetricSpace X]
  {e : Fin (Fintype.card X) ≃ X} {run : Fin 2}
  {G : SampleGame.Data X (Fin (t+1)) (topLevel u.k) u.k}
  (ctx : ArrayGameInput.Context u a s b e run G) (hb : budget u.k ≤ b)
  {o : Offer t u.k} {R A Y : Expr Γ ℕ}

private theorem index_le (k : ℕ) : ArrayOfferIndex.budget k ≤ budget k := Nat.le_add_left ..
private theorem cells_le (k : ℕ) : ArrayCells.budget k ≤ budget k := Nat.le_add_right ..

include ctx

private theorem rows_le : t+1 ≤ u.k^10 := ctx.hcap.trans (ctx.total.le.trans ctx.small)

include hb

/-- Read the request site of the decoded unit row. -/
theorem site_spec (ho : Reads u a z s b O ((GameSlots.offer t u.k).key o)) :
    Reads u a z s b (site O) (e.symm (G.xs o.1)).val :=
  ctx.xs_read (ArrayOfferIndex.row_spec ((index_le _).trans hb) (rows_le ctx) o ho)

/-- Read the optional bin key characterized by `accepts_iff`. -/
theorem tag_spec (ho : Reads u a z s b O ((GameSlots.offer t u.k).key o)) :
    Reads u a z s b (tag O) ((GameSlots.bin u.k).option.key (acceptedBin o.2)) := by
  have hi := (index_le _).trans hb
  have ht := rows_le ctx
  have hf := ArrayOfferIndex.crossing_spec hi ht o ho
  rcases o with ⟨r, _ | ⟨d, l, h⟩⟩
  · exact readCross hf ⟨Nat.zero_le _, rfl⟩
  · exact readMenu hf (ArrayOfferIndex.tag_spec hi ht r d l h ho)

variable {v : G.H.Vertex} (hv : G.H.ht v < topLevel u.k + 1)
  (hr : Reads u a z s b R run.val)
  (ha : Reads u a z s b A ((VertexSlots.slots G.H e).key v))
  (ho : Reads u a z s b O ((GameSlots.offer t u.k).key o))

local notation "F" => SampleMenu.offers G.D G.ω u.k (SampleTree.depth u.k) G.xs v hv

include hr ha ho

private theorem quote_spec :
    Reads u a z s b (weight R A O) ((F).weight o) ∧
    Reads u a z s b (budgetAt R A O) ((F).budget o) := by
  have hi := (index_le _).trans hb
  have ht := rows_le ctx
  have hm := (ArrayOfferIndex.search_bound _).trans hi
  have hf := ArrayOfferIndex.crossing_spec hi ht o ho
  have hx := site_spec ctx hb ho
  let i : Fin (topLevel u.k + 1) := ⟨_, hv⟩
  have height : Reads u a z s b (ArrayCells.height A) i.val :=
    ArrayCells.height_spec ctx.raw ctx.hk ((cells_le _).trans hb) ha
  rcases o with ⟨r, _ | ⟨d, l, h⟩⟩
  · have one : Reads u a z s b (lit 1).cast 1 :=
      ⟨⟨(ArrayOfferIndex.one_le _).trans hi, trivial⟩, Nat.cast_one⟩
    exact ⟨readCross hf one, readCross hf (ArrayMenu.level_spec ctx.raw hm height)⟩
  · have hd := ArrayOfferIndex.bin_spec hi ht r d l h ho
    have hl := ArrayOfferIndex.level_spec hi ht r d l h ho
    have hh := ArrayOfferIndex.tag_spec hi ht r d l h ho
    exact ⟨readMenu hf (ArrayMenu.weight_spec ctx.raw ctx.hd hm hr hx height hd hl hh),
      readMenu hf (ArrayMenu.budget_spec ctx.raw ctx.hd hm hr hx height hd hl hh)⟩

/-- The actual weight, including the zero weight of a rejected quote. -/
theorem weight_spec : Reads u a z s b (weight R A O) ((F).weight o) :=
  (quote_spec ctx hb hv hr ha ho).1

/-- The actual budget, including the fallback at a rejected quote. -/
theorem budgetAt_spec : Reads u a z s b (budgetAt R A O) ((F).budget o) :=
  (quote_spec ctx hb hv hr ha ho).2

/-- The event bit is exact for any destination, including the request itself. -/
theorem event_spec {y : X} (hy : Reads u a z s b Y (e.symm y).val) :
    Reads u a z s b (event R A O Y) (if (F).event o y then 1 else 0) := by
  have hi := (index_le _).trans hb
  have ht := rows_le ctx
  have hf := ArrayOfferIndex.crossing_spec hi ht o ho
  have hx := site_spec ctx hb ho
  have cell {x : X} {I : Expr Γ ℕ} (h : Reads u a z s b I (e.symm x).val) :
      Reads u a z s b (ArrayCells.cell R A I) (if G.H.cell v x then 1 else 0) := by
    simpa only [Equiv.apply_symm_apply] using
      ArrayCells.cell_spec ctx.raw ctx.hk ((cells_le _).trans hb) (v := v) hr ha h
  have p := cell hx
  have q := cell hy
  have zero : Reads u a z s b (lit 0) 0 := ⟨Nat.zero_le _, rfl⟩
  have one : Reads u a z s b (lit 1) 1 := ⟨(ArrayOfferIndex.one_le _).trans hi, rfl⟩
  rcases o with ⟨r, _ | ⟨d, l, h⟩⟩
  · have test := ArrayCells.branch p zero q (ArrayCells.branch q zero one zero)
    apply readCross hf
    refine ⟨test.ok, test.eval.trans ?_⟩
    by_cases hp : G.H.cell v (G.xs r) <;> by_cases hq : G.H.cell v y <;>
      simp [SampleMenu.offers, SampleMenu.event, hp, hq]
  · have hd := ArrayOfferIndex.bin_spec hi ht r d l h ho
    have hit := ArrayMenu.inBin_spec ctx.raw ctx.hd ((ArrayOfferIndex.search_bound _).trans hi)
      hx hy hd
    have test := ArrayCells.branch hit zero zero (ArrayCells.branch p zero q one)
    apply readMenu hf
    refine ⟨test.ok, test.eval.trans ?_⟩
    by_cases hd' : SampleMenu.bins u.k (G.xs r) y = some d <;>
      by_cases hp : G.H.cell v (G.xs r) <;> simp [SampleMenu.offers, SampleMenu.event, hd', hp]

end OnlineMetricMatching.PathAllocation.ArrayOfferRead
