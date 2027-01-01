module

public import OnlineMetricMatching.PathAllocation.Execution.Hierarchy.ArrayCellsDistance
public import OnlineMetricMatching.PathAllocation.Execution.Game.ArrayGameInput
public import OnlineMetricMatching.PathAllocation.Solver.Payoff.FlowAtomsValue

/-!
# Reading the steps of a sampled route

A step number indexes either the incoming edge of a vertex or a direct
extension to a site. Only the selected branch needs a valid key. The
geometry is defined even for steps carrying no flow, including the root.
`step_spec` computes the paid length and `path_spec` tests incidence before
filtering for eligibility.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayRouteSteps

open LocalArrays
open LocalArrays.Expr (lit ifLE)
open ArraySites (Reads)
open ArrayCells (height node)
open scoped Classical

variable {Γ : Scope}

/-- Allow one further level for the extension after a tree segment. -/
def budget (k : ℕ) := ArrayCells.budget k + Expr.budgetBound k + 1

open RunningTime.RAM (Poly) in
/-- The same polynomial covers all six lookups. -/
theorem budget_poly : Poly budget := by
  have scale : Poly Expr.scaleBudget :=
    .add (.mul (.const 52) (.add .input (.const 1))) (.mul (.const 2) (.pow 2 .input))
  have ten := (Poly.const 10).add Poly.input
  have bound : Poly Expr.budgetBound :=
    .add (.add (.add (.add (.add (.const 512) scale) ten) (.pow 3 ten))
      (.mul (.const 16) (.pow 12 (.add .input (.const 1))))) (.const 2)
  exact .add (.add ArrayCells.budget_poly bound) (.const 1)

/-- The offset is the entire padded vertex range, including its holes. -/
def decode {α : Type} [Bank α] (i : Expr Γ ℕ) (base : Expr Γ α)
    (jump : Expr Γ ℕ → Expr Γ α) : Expr Γ α :=
  ifLE ArrayCells.size i (jump (i - ArrayCells.size)) base

/-- The node on the path of site x at the truncated height. -/
def terminal (run v x : Expr Γ ℕ) :=
  node run (height v - Expr.depth) x

/-- A tree edge starts at its parent, a jump at its truncated ancestor. -/
def src (run v i : Expr Γ ℕ) : Expr Γ ℕ :=
  decode i (ArrayCells.parent run i) (terminal run v)

/-- A tree edge ends at its own vertex, a jump at the leaf of its site. -/
def dst (run _v i : Expr Γ ℕ) : Expr Γ ℕ :=
  decode i i (node run (lit 0))

/-- Charge the terminal's incoming length for a direct extension. -/
def len (run v i : Expr Γ ℕ) : Expr Γ ℝ :=
  decode i (ArrayCells.len i) fun x ↦ ArrayCells.len (terminal run v x)

/-- Zero-based position, counting the extension just after the terminal. -/
def level (run v i : Expr Γ ℕ) : Expr Γ ℕ :=
  decode i (height v - height i) fun x ↦ (height v - height (terminal run v x)).succ

/-- Common ratio of the successive lift coefficients. -/
def ratio : Expr Γ ℝ :=
  ((lit 1).cast + Expr.delta) / ((lit 1).cast - Expr.delta)

/-- The multiplier and length used in the routed reward. -/
def step (run v i : Expr Γ ℕ) : Expr Γ ℝ :=
  ratio.powR (level run v i) * len run v i

/-- Branch on equality of two vertex keys. -/
def ifEq (x y yes no : Expr Γ ℕ) : Expr Γ ℕ :=
  ifLE x y (ifLE y x yes no) no

/-- Segment membership ignores the endpoint. An extension requires both
exact endpoints and excludes a jump from a leaf to itself. -/
def path (run v i t d : Expr Γ ℕ) : Expr Γ ℕ :=
  decode i (ifLE (height i) (height v) (ArrayCells.above run i t) (lit 0)) fun x ↦
    ifEq t (terminal run v x)
      (ifEq d (node run (lit 0) x) (ifEq d t (lit 0) (lit 1)) (lit 0)) (lit 0)

variable {u : Input} {a : Mem} {z : Γ.Val} {s b : ℕ}
  {X : Type} [Fintype X] [Nonempty X] [MetricSpace X] {n : ℕ}
  {e : Fin (Fintype.card X) ≃ X} {run : Fin 2}
  {G : SampleGame.Data X (Fin (n+1)) (topLevel u.k) u.k}
  (h : ArrayGameInput.Context u a s b e run G) (hb : budget u.k ≤ b)
  {r p j y q : Expr Γ ℕ} {v t d : G.H.Vertex} {i : G.H.Vertex ⊕ X}

local notation "V" => VertexSlots.slots G.H e
local notation "I" => Slots.sum V (Slots.sites e.symm)
local notation "R" => LiftState.routes (FlowAtoms.fixed G) v

include hb in
private theorem cells_le : ArrayCells.budget u.k ≤ b :=
  (Nat.le_add_right _ _).trans ((Nat.le_succ _).trans hb)

include hb in
private theorem bound_le : Expr.budgetBound u.k ≤ b :=
  (Nat.le_add_left _ _).trans ((Nat.le_succ _).trans hb)

include h hb

private theorem decode_spec {α : Type} [Bank α] (f : G.H.Vertex ⊕ X → α)
    {base : Expr Γ α} {jump : Expr Γ ℕ → Expr Γ α}
    (hj : Reads u a z s b j ((I).key i))
    (hl : ∀ w, Reads u a z s b j ((V).key w) → Reads u a z s b base (f (.inl w)))
    (hr : ∀ x, Reads u a z s b (j - ArrayCells.size) (e.symm x).val →
      Reads u a z s b (jump (j - ArrayCells.size)) (f (.inr x))) :
    Reads u a z s b (decode j base jump) (f i) := by
  have hs : Reads u a z s b ArrayCells.size (V).size :=
    ArrayCells.size_spec h.raw (cells_le hb)
  let x := ArrayCells.size.eval u a z
  let y := j.eval u a z
  cases i with
  | inl w =>
    have hn : ¬ x ≤ y := not_le.mpr (hj.eval.trans_lt (((V).bounded w).trans_eq hs.eval.symm))
    have g := hl w hj
    exact ⟨⟨hs.ok, hj.ok, fun l ↦ (hn l).elim, fun _ ↦ g.ok⟩, (ite_eq_right hn).trans g.eval⟩
  | inr w =>
    have he : y = (V).size + (e.symm w).val := hj.eval
    have hy : x ≤ y := hs.eval.trans_le ((Nat.le_add_right ..).trans_eq he.symm)
    have sub : Reads u a z s b (j - ArrayCells.size) (e.symm w).val := by
      refine ⟨⟨hj.ok, hs.ok, hs.eval.trans_le (ArrayCells.size_le h.raw h.hk (cells_le hb))⟩, ?_⟩
      change y - x = _
      rw [he, show x = (V).size from hs.eval, Nat.add_sub_cancel_left]
    have g := hr w sub
    exact ⟨⟨hs.ok, hj.ok, fun _ ↦ g.ok, fun l ↦ (l hy).elim⟩, (ite_eq_left hy).trans g.eval⟩

private theorem terminal_spec {x : X} (hr : Reads u a z s b r run.val)
    (hp : Reads u a z s b p ((V).key v)) (hy : Reads u a z s b y (e.symm x).val) :
    Reads u a z s b (terminal r p y) ((V).key (G.H.terminal (SampleTree.depth u.k) v x)) := by
  have ht := ArrayCells.height_spec h.raw h.hk (cells_le hb) hp
  have sub : Reads u a z s b (height p - Expr.depth) (G.H.ht v - SampleTree.depth u.k) := by
    refine ⟨⟨ht.ok, Expr.depth_ok (bound_le hb), Expr.depth_le.trans (bound_le hb)⟩, ?_⟩
    change (height p).eval u a z - Expr.depth.eval u a z = _
    rw [ht.eval, Expr.depth_eval]
  simpa only [terminal, RouteTree.terminal, Equiv.apply_symm_apply] using
    ArrayCells.node_spec h.raw (cells_le hb) hr sub
      ((Nat.sub_le _ _).trans (G.H.present v).1) hy

private theorem leaf_spec {x : X} (hr : Reads u a z s b r run.val)
    (hy : Reads u a z s b y (e.symm x).val) :
    Reads u a z s b (node r (lit 0) y) ((V).key (G.H.leaf x)) := by
  have zero : Reads u a z s b (lit 0) 0 := ⟨Nat.zero_le _, rfl⟩
  simpa only [RouteTree.leaf, Equiv.apply_symm_apply] using
    ArrayCells.node_spec h.raw (cells_le hb) hr zero (Nat.zero_le _) hy

/-- The exact source key, including the root's self-parent. -/
theorem src_spec (hr : Reads u a z s b r run.val) (hp : Reads u a z s b p ((V).key v))
    (hj : Reads u a z s b j ((I).key i)) :
    Reads u a z s b (src r p j) ((V).key ((R).src i)) := by
  unfold src
  refine decode_spec h hb (fun l ↦ (V).key ((R).src l)) hj ?_ ?_
  · exact fun _ hw ↦ ArrayCells.parent_spec h.raw h.hk (cells_le hb) hr hw
  · exact fun _ hx ↦ terminal_spec h hb hr hp hx

/-- The destination key is independent of the starting vertex. -/
theorem dst_spec (hr : Reads u a z s b r run.val) (_hp : Reads u a z s b p ((V).key v))
    (hj : Reads u a z s b j ((I).key i)) :
    Reads u a z s b (dst r p j) ((V).key ((R).dst i)) := by
  unfold dst
  exact decode_spec h hb (fun l ↦ (V).key ((R).dst l)) hj (fun _ hw ↦ hw)
    (fun _ hx ↦ leaf_spec h hb hr hx)

/-- Exact real length of either type of step. -/
theorem len_spec (hr : Reads u a z s b r run.val) (hp : Reads u a z s b p ((V).key v))
    (hj : Reads u a z s b j ((I).key i)) :
    Reads u a z s b (len r p j) ((R).len i) := by
  unfold len
  refine decode_spec h hb (R).len hj ?_ ?_
  · exact fun _ hw ↦ ArrayCells.len_spec h.raw h.hk (cells_le hb) hw
  · exact fun _ hx ↦ ArrayCells.len_spec h.raw h.hk (cells_le hb) (terminal_spec h hb hr hp hx)

private theorem offset_spec {w : G.H.Vertex} (hp : Reads u a z s b p ((V).key v))
    (hy : Reads u a z s b y ((V).key w)) :
    Reads u a z s b (height p - height y) (G.H.ht v - G.H.ht w) := by
  have hv := ArrayCells.height_spec h.raw h.hk (cells_le hb) hp
  have hw := ArrayCells.height_spec h.raw h.hk (cells_le hb) hy
  have le := (G.H.present w).1.trans ((ArrayRaw.levels_le _).trans h.raw.budget)
  exact ⟨⟨hv.ok, hw.ok, hw.eval.trans_le le⟩, congrArg₂ Nat.sub hv.eval hw.eval⟩

/-- Exact natural exponent even when the step lies outside the segment. -/
theorem level_spec (hr : Reads u a z s b r run.val) (hp : Reads u a z s b p ((V).key v))
    (hj : Reads u a z s b j ((I).key i)) :
    Reads u a z s b (level r p j) ((R).level i) := by
  unfold level
  refine decode_spec h hb (R).level hj (fun _ hw ↦ offset_spec h hb hp hw) ?_
  intro x hx
  have g := offset_spec h hb hp (terminal_spec h hb hr hp hx)
  exact ⟨⟨g.ok, trivial⟩, congrArg Nat.succ g.eval⟩

private theorem ratio_spec :
    Reads u a z s b ratio
      ((1 + SampleParameters.delta u.k) / (1 - SampleParameters.delta u.k)) := by
  have one : ((lit 1).cast).ok u a z s b := ⟨(ArrayRaw.one_le _).trans h.raw.budget, trivial⟩
  have hd : Reads u a z s b Expr.delta (SampleParameters.delta u.k) :=
    ⟨Expr.delta_ok (bound_le hb), Expr.delta_eval⟩
  refine ⟨⟨⟨one, hd.ok, by intro g; cases g⟩, ⟨one, hd.ok, by intro g; cases g⟩, fun _ ↦ ?_⟩, ?_⟩
  · change (↑(1 : ℕ) : ℝ) - Expr.delta.eval u a z ≠ 0
    rw [Nat.cast_one, hd.eval]
    exact (sub_pos.mpr h.bounds.lift.lt_one).ne'
  · change (↑(1 : ℕ) + Expr.delta.eval u a z) / (↑(1 : ℕ) - Expr.delta.eval u a z) = _
    rw [Nat.cast_one, hd.eval]

/-- For unused steps the position can exceed the truncation depth. Bound
the exponent instead by the height of the starting cell plus one. -/
theorem step_spec (hr : Reads u a z s b r run.val) (hp : Reads u a z s b p ((V).key v))
    (hj : Reads u a z s b j ((I).key i)) :
    Reads u a z s b (step r p j) (FlowAtoms.step G v i) := by
  have hl := level_spec h hb hr hp hj
  have hn := len_spec h hb hr hp hj
  have hc := ratio_spec (z := z) h hb
  have bound : (R).level i ≤ G.H.ht v + 1 := by
    cases i with
    | inl w => exact (Nat.sub_le _ (G.H.ht w)).trans (Nat.le_succ _)
    | inr x => exact Nat.succ_le_succ (Nat.sub_le _ _)
  have ht := (G.H.present v).1.trans (ArrayRaw.levels_le _)
  have room : G.H.ht v + 1 ≤ b := by unfold budget ArrayCells.budget at hb; omega
  refine ⟨⟨⟨(ArrayRaw.one_le _).trans h.raw.budget, hc.ok, hl.ok,
    hl.eval.trans_le (bound.trans room)⟩, hn.ok, by intro g; cases g⟩, ?_⟩
  change ratio.eval u a z ^ (level r p j).eval u a z * (len r p j).eval u a z = _
  rw [hc.eval, hl.eval, hn.eval]
  rfl

omit h hb in
private theorem ifEq_spec {w w' : G.H.Vertex} {yes no : Expr Γ ℕ} {l m : ℕ}
    (hy : Reads u a z s b y ((V).key w)) (hq : Reads u a z s b q ((V).key w'))
    (hl : Reads u a z s b yes l) (hm : Reads u a z s b no m) :
    Reads u a z s b (ifEq y q yes no) (if w = w' then l else m) := by
  have g := ArrayCells.branch hy hq (ArrayCells.branch hq hy hl hm) hm
  simpa only [ifEq, ← ite_and, ← le_antisymm_iff, (V).injective.eq_iff] using g

/-- Exact incidence for arbitrary terminal and endpoint keys, independently
of the eligibility of that pair. -/
theorem path_spec (hr : Reads u a z s b r run.val) (hp : Reads u a z s b p ((V).key v))
    (hj : Reads u a z s b j ((I).key i)) (hy : Reads u a z s b y ((V).key t))
    (hq : Reads u a z s b q ((V).key d)) :
    Reads u a z s b (path r p j y q) (if (t,d) ∈ (R).path i then 1 else 0) := by
  have zero : Reads u a z s b (lit 0) 0 := ⟨Nat.zero_le _, rfl⟩
  have one : Reads u a z s b (lit 1) 1 := ⟨(ArrayRaw.one_le _).trans h.raw.budget, rfl⟩
  unfold path
  refine decode_spec h hb (fun l ↦ if (t,d) ∈ (R).path l then 1 else 0) hj ?_ ?_
  · intro w hw
    have g := ArrayCells.branch (ArrayCells.height_spec h.raw h.hk (cells_le hb) hw)
      (ArrayCells.height_spec h.raw h.hk (cells_le hb) hp)
      (ArrayCells.above_spec h.raw h.hk (cells_le hb) hr hw hy) zero
    simpa only [FlowAtoms.fixed, FlowAtoms.state, RouteTree.state, RouteTree.path_base,
      ← ite_and, and_comm] using g
  · intro x hx
    have g := ifEq_spec hy (terminal_spec h hb hr hp hx)
      (ifEq_spec hq (leaf_spec h hb hr hx) (ifEq_spec hq hy zero one) zero) zero
    simpa only [FlowAtoms.fixed, FlowAtoms.state, RouteTree.state, RouteTree.path_jump,
      ite_and, ne_eq, ite_not] using g

end OnlineMetricMatching.PathAllocation.ArrayRouteSteps
