module

public import OnlineMetricMatching.PathAllocation.Execution.Hierarchy.ArrayRawDraw
public import OnlineMetricMatching.PathAllocation.Execution.Expressions.ArrayScanSums
public import OnlineMetricMatching.PathAllocation.Execution.Slots.VertexSlotsSample

/-!
# Array expressions for occupied cells

The layout reserves one row per scale and one more for the root. A physical
column is active when looking up its node returns its own address. The
membership and ancestry tests use the column directly, without a search.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayCells

open LocalArrays
open LocalArrays.Expr (lit ifLE index acc idx)
open ArraySites (Reads siteCount)
open ArrayRaw (sameRefined)
open scoped Classical

variable {Γ : Scope}

/-- Padded capacity, including the root row. -/
def size : Expr Γ ℕ := ArrayRaw.levels.succ.mul siteCount

/-- Row and column decoding also work at holes. -/
def height (key : Expr Γ ℕ) := key.head siteCount

/-- A site number, with no lookup in the tree. -/
def representative (key : Expr Γ ℕ) := key.tail siteCount

/-- Keep the smaller matching column. -/
def update (run h x j best : Expr Γ ℕ) : Expr Γ ℕ :=
  ifLE (lit 1) (sameRefined run h j x) (j.smaller best) best

/-- The given site is already a match, even at the root. -/
def first (run h x : Expr Γ ℕ) : Expr Γ ℕ :=
  siteCount.fold x (update (run.lift ℕ) (h.lift ℕ) (x.lift ℕ) (index ℕ) (acc ℕ))

/-- Full address of the occupied node. -/
def node (run h x : Expr Γ ℕ) : Expr Γ ℕ := h.mul siteCount + first run h x

/-- A physical address survives exactly when it is canonical. -/
def active (run key : Expr Γ ℕ) : Expr Γ ℕ :=
  let canonical := node run (height key) (representative key)
  ifLE key canonical (Expr.indicator canonical key) (lit 0)

/-- Suppress the root row as well as holes. -/
def nonroot (run key : Expr Γ ℕ) : Expr Γ ℕ :=
  ifLE ArrayRaw.levels (height key) (lit 0) (active run key)

/-- Saturate at the root before looking up the parent. -/
def parent (run key : Expr Γ ℕ) : Expr Γ ℕ :=
  node run ((height key).succ.smaller ArrayRaw.levels) (representative key)

/-- Membership in the occupied cell, including the root. -/
def cell (run key x : Expr Γ ℕ) : Expr Γ ℕ :=
  sameRefined run (height key) x (representative key)

/-- Inclusive ancestry. -/
def above (run ancestor descendant : Expr Γ ℕ) : Expr Γ ℕ :=
  ifLE (height descendant) (height ancestor)
    (cell run ancestor (representative descendant)) (lit 0)

/-- Incoming length, with the tree's positive convention at the root. -/
def len (key : Expr Γ ℕ) : Expr Γ ℝ := (lit 4).cast.powR (height key)

/-- Count unshared edges using the two presence tests and one name comparison. -/
def edges (run v w j : Expr Γ ℕ) : Expr Γ ℕ :=
  ifLE (height v) j
    (ifLE (height w) j
      (ifLE (lit 1) (sameRefined run j (representative v) (representative w)) (lit 0) (lit 2))
      (lit 1))
    (ifLE (height w) j (lit 1) (lit 0))

/-- Sum the lengths of unshared edges over precisely the nonroot levels. -/
def distance (run v w : Expr Γ ℕ) : Expr Γ ℝ :=
  Expr.sum ArrayRaw.levels ((lit 4).cast.powR idx * (edges run.outer v.outer w.outer idx).cast)

/-- Covers all addresses, loop counts and literals, including the inner name scans. -/
def budget (k : ℕ) := ArrayRaw.budget k + (k + 1)^5 + k + 4

theorem budget_poly : RunningTime.RAM.Poly budget := by
  exact .add (.add (.add ArrayRaw.budget_poly (.pow 5 (.add .input (.const 1)))) .input) (.const 4)

variable {u : Input} {a : Mem} {z : Γ.Val} {s b : ℕ}

/-- Compose two verified branches of a natural comparison. -/
theorem branch {x y yes no : Expr Γ ℕ} {p q t f : ℕ}
    (hx : Reads u a z s b x p) (hy : Reads u a z s b y q)
    (ht : Reads u a z s b yes t) (hf : Reads u a z s b no f) :
    Reads u a z s b (ifLE x y yes no) (if p ≤ q then t else f) := by
  refine ⟨⟨hx.ok, hy.ok, fun _ ↦ ht.ok, fun _ ↦ hf.ok⟩, ?_⟩
  change (if x.eval u a z ≤ y.eval u a z then yes.eval u a z else no.eval u a z) = _
  rw [hx.eval, hy.eval, ht.eval, hf.eval]

variable {X : Type} [Fintype X] {e : Fin (Fintype.card X) ≃ X} {D : SiteMetric X}
  {run : Fin 2} {Ω : Tape X (topLevel u.k + 1)}
  (c : ArrayRaw.Context u b e D run Ω) (hk : 1 ≤ u.k) (hb : budget u.k ≤ b)
  {r i x y : Expr Γ ℕ} {l t : Fin (Fintype.card X)}

local notation "T" => SampleTree.H (n := topLevel u.k) D Ω
local notation "V" => VertexSlots.slots T e

include c hb

theorem count_le : Fintype.card X ≤ b := by
  exact c.sites_le.trans (by unfold budget at hb; omega)

theorem size_spec : Reads u a z s b size (V).size := by
  have hn := ArrayRaw.levels_spec (a := a) (z := z) (s := s) c.budget
  have hc := c.count (a := a) (z := z) (s := s)
  have h := ArrayRaw.levels_le u.k
  have row : topLevel u.k + 1 + 1 ≤ b := by unfold budget at hb; omega
  refine ⟨⟨⟨hn.ok, trivial⟩, hc.ok, (congrArg Nat.succ hn.eval).trans_le row,
    hc.eval.trans_le (count_le c hb)⟩, ?_⟩
  change (ArrayRaw.levels.eval u a z + 1) * siteCount.eval u a z = _
  rw [hn.eval, hc.eval]
  rfl

omit hb in
/-- The final row has an empty suffix, so all columns agree there. -/
theorem same_spec {h : ℕ} (hr : Reads u a z s b r run.val) (hi : Reads u a z s b i h)
    (hh : h ≤ topLevel u.k + 1) (hx : Reads u a z s b x l.val)
    (hy : Reads u a z s b y t.val) :
    Reads u a z s b (sameRefined r i x y)
      (if (T).node h (e l) = (T).node h (e t) then 1 else 0) := by
  rcases hh.lt_or_eq with hlt | rfl
  · simpa only [VertexSlots.sample_node_eq_iff D Ω ⟨h, hlt⟩] using
      c.sameRefined (j := ⟨h, hlt⟩) hr hi hx hy
  · simpa only [VertexSlots.node_eq_iff, VertexSlots.sample_root, ↓reduceIte] using
      c.sameRefined_root hr hi hx hy

include hk

theorem size_le : (V).size ≤ b :=
  (VertexSlots.sample_size_le D e hk c.sites_le Ω).trans (by unfold budget at hb; omega)

variable [Nonempty X]

/-- Quotient and remainder are available at every address in the allocation. -/
theorem coordinates {p : ℕ} (hx : Reads u a z s b x p) (hp : p < (V).size) :
    Reads u a z s b (height x) (p / Fintype.card X) ∧
      Reads u a z s b (representative x) (p % Fintype.card X) := by
  have hc := c.count (a := a) (z := z) (s := s)
  have len := hx.eval.trans_le (hp.le.trans (size_le c hk hb))
  have pos := Fintype.card_pos (α := X) |>.trans_eq hc.eval.symm
  have bound := hc.eval.trans_le (count_le c hb)
  refine ⟨⟨Expr.head_ok hx.ok hc.ok len pos bound, ?_⟩,
    ⟨Expr.tail_ok hx.ok hc.ok len pos bound, ?_⟩⟩
  · rw [height, Expr.head, Expr.divN_eval, hx.eval, hc.eval]
  · rw [representative, Expr.tail, Expr.modN_eval, hx.eval, hc.eval]

theorem height_spec {v : (T).Vertex} (hx : Reads u a z s b x ((V).key v)) :
    Reads u a z s b (height x) ((T).ht v) := by
  simpa only [VertexSlots.key_div] using (coordinates c hk hb hx ((V).bounded v)).1

theorem representative_spec {v : (T).Vertex} (hx : Reads u a z s b x ((V).key v)) :
    Reads u a z s b (representative x) (VertexSlots.first T e v).val := by
  simpa only [VertexSlots.key_mod] using (coordinates c hk hb hx ((V).bounded v)).2

theorem cell_spec {v : (T).Vertex} (hr : Reads u a z s b r run.val)
    (hx : Reads u a z s b x ((V).key v)) (hy : Reads u a z s b y l.val) :
    Reads u a z s b (cell r x y) (if (T).cell v (e l) then 1 else 0) := by
  rw [RouteTree.cell, RouteTree.above_leaf]
  have he := same_spec c hr (height_spec c hk hb hx) ((T).present v).1 hy
    (representative_spec c hk hb hx)
  by_cases h : (T).node ((T).ht v) (e l) = v <;>
    simpa only [cell, VertexSlots.node_first, h, ↓reduceIte] using he

theorem above_spec {v w : (T).Vertex} (hr : Reads u a z s b r run.val)
    (hx : Reads u a z s b x ((V).key w)) (hy : Reads u a z s b y ((V).key v)) :
    Reads u a z s b (above r x y) (if (T).Above w v then 1 else 0) := by
  have hz : Reads u a z s b (lit 0) 0 := ⟨Nat.zero_le _, rfl⟩
  have he := branch (height_spec c hk hb hy) (height_spec c hk hb hx)
    (cell_spec c hk hb hr hx (representative_spec c hk hb hy)) hz
  simpa only [above, ← ite_and, VertexSlots.above_of_key T e (VertexSlots.key T e w)
    (VertexSlots.key T e v), VertexSlots.cell_of_key T e (VertexSlots.key T e w)] using he

end OnlineMetricMatching.PathAllocation.ArrayCells
