module

public import OnlineMetricMatching.PathAllocation.Execution.Game.ArrayGamePoint
public import OnlineMetricMatching.PathAllocation.Execution.Offers.ArrayOfferEdge
public import OnlineMetricMatching.PathAllocation.Execution.Slots.ArrayRouteSteps

/-!
# Flow projections of the sampled product point

`pathMass_spec` sums the eligible routes using a given step. `through_spec`
sums the same decoded entries at a fixed terminal. Both scans use only
occupied vertex keys and skip the dummy route. `supply_spec` reads a common
row, `demand_spec` reads the terminal count law or the deterministic root
count, and `margin_spec` subtracts these capacities from the corresponding totals.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayFlowMass

open LocalArrays
open Expr (lit idx ifLE)
open ArraySites (Reads)
open ArrayGamePoint (Env)
open scoped Classical

variable {Γ : Scope}

/-- Additional room for eligibility and step membership. -/
def budget (k : ℕ) := ArrayOfferEdge.budget k + ArrayRouteSteps.budget k

theorem budget_poly : RunningTime.RAM.Poly budget :=
  .add ArrayOfferEdge.budget_poly ArrayRouteSteps.budget_poly

/-- Mask a real summand by a natural bit. -/
def keep (bit : Expr Γ ℕ) (x : Expr Γ ℝ) :=
  ifLE bit (lit 0) (lit 0).cast x

/-- Sum a real field over occupied vertex keys. -/
def vertices (E : Env Γ) (body : Expr Γ.indexed ℝ) :=
  (ArraySupport.verts E.run).total (ArraySupport.verts E.outer.run) body

/-- Mass at a real route after applying its eligibility bit. -/
def decoded (E : Env Γ) (v o w d : Expr Γ ℕ) : Expr Γ ℝ :=
  keep (ArrayOfferEdge.eligible E.run v o w d)
    ((lit 2).cast * ArrayOfferEdge.weight E.run v o * E.route v o w d)

/-- Flow through a tree step or a direct extension. -/
def pathMass (E : Env Γ) (v o i : Expr Γ ℕ) : Expr Γ ℝ :=
  vertices E (vertices E.outer
    (keep (ArrayRouteSteps.path E.outer.outer.run v.outer.outer i.outer.outer idx.outer idx)
      (decoded E.outer.outer v.outer.outer o.outer.outer idx.outer idx)))

/-- All flow to one terminal, including any extensions from it. -/
def through (E : Env Γ) (v o w : Expr Γ ℕ) : Expr Γ ℝ :=
  vertices E (decoded E.outer v.outer o.outer w.outer idx)

/-- Twice the offer weight times its event probability in the common row. -/
def supply (E : Env Γ) (o v : Expr Γ ℕ) : Expr Γ ℝ :=
  (lit 2).cast * ArrayOfferRead.weight E.run v o *
    (SlotCode.dense ArraySites.siteCount).total (SlotCode.dense ArraySites.siteCount)
      (E.outer.common (ArrayOfferIndex.row o.outer) idx *
        (ArrayOfferRead.event E.outer.run v.outer o.outer idx).cast)

/-- Probability of a count strictly above the threshold. -/
def tail (E : Env Γ) (w j : Expr Γ ℕ) : Expr Γ ℝ :=
  (ArrayCounts.counts E.run E.rows w).total
    (ArrayCounts.counts E.outer.run E.outer.rows w.outer)
    (E.outer.count w.outer idx * (ifLE idx j.outer (lit 0) (lit 1)).cast)

/-- The root has a deterministic remaining capacity. Other vertices use count tails. -/
def demand (E : Env Γ) (w : Expr Γ ℕ) : Expr Γ ℝ :=
  ifLE ArrayRaw.levels (ArrayCells.height w) (ArrayGameInput.m.cast - E.rows.cast)
    ((SlotCode.dense ArrayGameInput.m).total (SlotCode.dense ArrayGameInput.m)
      (tail E.outer w.outer idx))

/-- The offer slots come first, followed by the padded terminal slots. -/
def margin (E : Env Γ) (v j : Expr Γ ℕ) : Expr Γ ℝ :=
  let offers := ArrayOfferIndex.code E.rows
  let w := j - offers.size
  ifLE offers.size j
    (offers.total (ArrayOfferIndex.code E.outer.rows)
      (through E.outer v.outer idx w.outer) - demand E w)
    (vertices E (through E.outer v.outer j.outer idx) - supply E j v)

variable {u : Input} {a : Mem} {z : Γ.Val} {s b : ℕ}

private theorem keep_spec {P : Prop} [Decidable P] {bit : Expr Γ ℕ} {x : Expr Γ ℝ} {r : ℝ}
    (test : Reads u a z s b bit (if P then 1 else 0)) (body : Reads u a z s b x r) :
    Reads u a z s b (keep bit x) (if P then r else 0) := by
  refine ⟨⟨test.ok, Nat.zero_le _, fun _ ↦ ⟨Nat.zero_le _, trivial⟩, fun _ ↦ body.ok⟩, ?_⟩
  change (if bit.eval u a z ≤ 0 then (↑(0 : ℕ) : ℝ) else x.eval u a z) = _
  rw [test.eval, body.eval]
  by_cases h : P <;> simp [h]

private theorem mul_spec {x y : Expr Γ ℝ} {r q : ℝ}
    (hx : Reads u a z s b x r) (hy : Reads u a z s b y q) :
    Reads u a z s b (x * y) (r * q) :=
  ⟨⟨hx.ok, hy.ok, by intro h; cases h⟩, congrArg₂ (· * ·) hx.eval hy.eval⟩

private theorem sub_spec {x y : Expr Γ ℝ} {r q : ℝ}
    (hx : Reads u a z s b x r) (hy : Reads u a z s b y q) :
    Reads u a z s b (x - y) (r - q) :=
  ⟨⟨hx.ok, hy.ok, by intro h; cases h⟩, congrArg₂ (· - ·) hx.eval hy.eval⟩

private theorem cast_spec {x : Expr Γ ℕ} {n : ℕ} (hx : Reads u a z s b x n) :
    Reads u a z s b x.cast (n : ℝ) :=
  ⟨⟨hx.ok, trivial⟩, congrArg Nat.cast hx.eval⟩

private theorem mark_spec {x : Expr Γ ℕ} {P : Prop} [Decidable P]
    (hx : Reads u a z s b x (if P then 1 else 0)) :
    Reads u a z s b x.cast (mark P) := by
  by_cases h : P <;> simpa [mark, h] using cast_spec hx

private theorem branch {x y : Expr Γ ℕ} {m n : ℕ} {yes no : Expr Γ ℝ} {r : ℝ}
    (hx : Reads u a z s b x m) (hy : Reads u a z s b y n)
    (left : m ≤ n → Reads u a z s b yes r) (right : ¬ m ≤ n → Reads u a z s b no r) :
    Reads u a z s b (ifLE x y yes no) r := by
  have test : x.eval u a z ≤ y.eval u a z ↔ m ≤ n := by rw [hx.eval, hy.eval]
  refine ⟨⟨hx.ok, hy.ok, fun h ↦ (left (test.mp h)).ok, fun h ↦ (right (mt test.mpr h)).ok⟩, ?_⟩
  by_cases h : m ≤ n
  · exact (ite_eq_left (test.mpr h)).trans (left h).eval
  exact (ite_eq_right (mt test.mp h)).trans (right h).eval

variable {X : Type} [Fintype X] [Nonempty X] [MetricSpace X] {t : ℕ}
  {e : Fin (Fintype.card X) ≃ X} {run : Fin 2}
  {G : SampleGame.Data X (Fin (t+1)) (topLevel u.k) u.k}
  {E : Env Γ} {p : Updates.Point G.I} (hE : E.Spec u a z s b e run G p)
  (hb : budget u.k ≤ b) {v w d : G.H.Vertex} {o : ArrayOfferIndex.Offer t u.k}
  {i : G.H.Vertex ⊕ X} {ev ew ed eo ei : Expr Γ ℕ}

local notation "V" => VertexSlots.slots G.H e
local notation "O" => GameSlots.offer t u.k

include hE

private theorem vertices_spec {body : Expr Γ.indexed ℝ} (f : G.H.Vertex → ℝ)
    (term : ∀ x, Reads u a (z, (V).key x) s b body (f x)) :
    Reads u a z s b (vertices E body) (∑ x, f x) :=
  (E.verts_spec hE.h hE.hb hE.hr).total
    (fun j _ ↦ E.outer.verts_spec hE.h hE.hb (hE.hr.outer j)) f term

private theorem two : Reads u a z s b (lit 2).cast 2 :=
  ⟨⟨(ArrayCounts.bounds hE.h).signs.trans ((ArrayGameInput.base_le _).trans hE.h.budget),
    trivial⟩, Nat.cast_ofNat⟩

include hb

/-- The route coordinate is scaled only on eligible pairs. -/
theorem decoded_spec (hv : Reads u a z s b ev ((V).key v))
    (ho : Reads u a z s b eo ((O).key o)) (hw : Reads u a z s b ew ((V).key w))
    (hd : Reads u a z s b ed ((V).key d)) :
    Reads u a z s b (decoded E ev eo ew ed)
      (FlowCoordinates.decode (FlowAtoms.fixed G) (GameProduct.flow p) v o w d) := by
  have room : ArrayOfferEdge.budget u.k ≤ b := (Nat.le_add_right ..).trans hb
  exact keep_spec (ArrayOfferEdge.eligible_spec hE.h room hE.hr hv ho hw hd)
    (mul_spec (mul_spec (two hE) (ArrayOfferEdge.weight_spec hE.h room hE.hr hv ho))
      (ArrayGamePoint.Env.route_spec hE hv ho hw hd))

/-- Exact path mass for every step, including unused steps. -/
theorem pathMass_spec (hv : Reads u a z s b ev ((V).key v))
    (ho : Reads u a z s b eo ((O).key o))
    (hi : Reads u a z s b ei (((V).sum (Slots.sites e.symm)).key i)) :
    Reads u a z s b (pathMass E ev eo ei) (FlowAtoms.pathMass G v o i p) := by
  rw [FlowAtoms.pathMass_eq G v o i (GameProduct.counts p hE.hp).μ, FlowAtoms.decode_fixed]
  let L := ((FlowAtoms.fixed G).routes v).path i
  let f := fun j : G.H.Vertex × G.H.Vertex ↦
    FlowCoordinates.decode (FlowAtoms.fixed G) (GameProduct.flow p) v o j.1 j.2
  change Reads u a z s b _ (∑ j ∈ L, f j)
  rw [← Fintype.sum_ite_mem, Fintype.sum_prod_type]
  unfold pathMass
  refine vertices_spec hE _ fun w ↦ vertices_spec (hE.outer _) _ fun d ↦ ?_
  let H := (hE.outer ((V).key w)).outer ((V).key d)
  have hw : Reads u a (Γ := Γ.indexed) (z, (V).key w) s b idx ((V).key w) := ⟨trivial, rfl⟩
  have room : ArrayRouteSteps.budget u.k ≤ b := (Nat.le_add_left ..).trans hb
  exact keep_spec (ArrayRouteSteps.path_spec hE.h room H.hr ((hv.outer _).outer _)
    ((hi.outer _).outer _) (hw.outer _) (d := d) ⟨trivial, rfl⟩)
    (decoded_spec H hb ((hv.outer _).outer _) ((ho.outer _).outer _) (hw.outer _)
      (d := d) ⟨trivial, rfl⟩)

/-- Exact terminal total for a fixed source and offer. -/
theorem through_spec (hv : Reads u a z s b ev ((V).key v))
    (ho : Reads u a z s b eo ((O).key o)) (hw : Reads u a z s b ew ((V).key w)) :
    Reads u a z s b (through E ev eo ew) (FlowAtoms.through G v o w p) :=
  vertices_spec hE (FlowCoordinates.decode (FlowAtoms.fixed G) (GameProduct.flow p) v o w)
    fun d ↦ decoded_spec (hE.outer _) hb (hv.outer _) (ho.outer _) (hw.outer _)
      (d := d) ⟨trivial, rfl⟩

variable {edge : FlowAtoms.Edge G} {j : ArrayOfferIndex.Offer t u.k ⊕ G.H.Vertex}
  {ej : Expr Γ ℕ}

/-- Offer capacity at a nonroot source, using the common law of the offer's row. -/
theorem supply_spec (ho : Reads u a z s b eo ((O).key o))
    (hv : Reads u a z s b ev ((V).key edge.val)) :
    Reads u a z s b (supply E eo ev) (FlowAtoms.supply G o edge p) := by
  have room : ArrayOfferEdge.budget u.k ≤ b := (Nat.le_add_right ..).trans hb
  have menu : ArrayOfferRead.budget u.k ≤ b := (Nat.le_add_right ..).trans room
  have hi := (ArrayGamePoint.offers_le _).trans hE.hb
  have rows := hE.h.hcap.trans (hE.h.total.le.trans hE.h.small)
  have width := hE.h.raw.sites_le.trans (hE.h.controls (v := z)).size_le
  have one := (ArrayOfferIndex.one_le _).trans hi
  have height := FlowAtoms.height G edge
  let F := SampleMenu.offers G.D G.ω u.k (SampleTree.depth u.k) G.xs edge.val height
  refine mul_spec (mul_spec (two hE) (ArrayOfferRead.weight_spec hE.h menu height hE.hr hv ho))
    (SlotCode.Spec.total (SlotCode.Spec.sites e.symm hE.h.raw.count width one)
      (fun _ _ ↦ SlotCode.Spec.sites e.symm hE.h.raw.count width one)
      (fun x ↦ GameProduct.common p o.1 x * mark (F.event o x)) ?_)
  intro x
  let H := hE.outer (e.symm x).val
  have hx : Reads u a (Γ := Γ.indexed) (z, (e.symm x).val) s b idx (e.symm x).val :=
    ⟨trivial, rfl⟩
  exact mul_spec
    (ArrayGamePoint.Env.common_spec H (ArrayOfferIndex.row_spec hi rows o (ho.outer _)) hx)
    (mark_spec (ArrayOfferRead.event_spec hE.h menu height H.hr (hv.outer _) (ho.outer _) hx))

omit hb in
private theorem tail_spec {l : Fin G.m} (hw : Reads u a z s b ew ((V).key w))
    (hl : Reads u a z s b ej l.val) :
    Reads u a z s b (tail E ew ej)
      (∑ c, GameProduct.count p w c * mark (l.val < c.val.val)) := by
  have room := (ArrayGamePoint.counts_le _).trans hE.hb
  have one := (ArrayRaw.one_le _).trans hE.h.raw.budget
  refine (ArrayCounts.counts_spec hE.h room hE.hr hE.hrows hw).total
    (fun n _ ↦ ArrayCounts.counts_spec hE.h room (hE.hr.outer n) (hE.hrows.outer n)
      (hw.outer n)) (fun c ↦ GameProduct.count p w c * mark (l.val < c.val.val)) ?_
  intro c
  have hc : Reads u a (Γ := Γ.indexed) (z, c.val.val) s b idx c.val.val := ⟨trivial, rfl⟩
  refine mul_spec (ArrayGamePoint.Env.count_spec (hE.outer _) (hw.outer _) (i := c) hc)
    (mark_spec ?_)
  have test := ArrayCells.branch hc (hl.outer _)
    (yes := lit 0) (no := lit 1) (t := 0) (f := 1) ⟨Nat.zero_le _, rfl⟩ ⟨one, rfl⟩
  simpa only [GameSlots.counts_key, ← not_le, ite_not] using test

/-- Sum all count thresholds below the root and subtract the prefix length at the root. -/
theorem demand_spec (hw : Reads u a z s b ew ((V).key w)) :
    Reads u a z s b (demand E ew) (FlowAtoms.demand G w p) := by
  have edgeRoom : ArrayOfferEdge.budget u.k ≤ b := (Nat.le_add_right ..).trans hb
  have menu : ArrayOfferRead.budget u.k ≤ b := (Nat.le_add_right ..).trans edgeRoom
  have cells : ArrayCells.budget u.k ≤ b := (Nat.le_add_right ..).trans menu
  have mRoom : G.m ≤ b := hE.h.small.trans ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans
    ((Nat.pow_le_pow_right (Nat.succ_pos _) (by decide : 10 ≤ 100)).trans
      ((ArrayGameInput.base_le _).trans hE.h.budget)))
  have one := (ArrayRaw.one_le _).trans hE.h.raw.budget
  unfold demand FlowAtoms.demand
  refine branch (ArrayRaw.levels_spec hE.h.raw.budget)
    (ArrayCells.height_spec hE.h.raw hE.h.hk cells hw) ?_ ?_
  · intro high
    have root : w = (FlowAtoms.base G).root :=
      Classical.byContradiction fun h ↦ high.not_gt ((G.H.ne_root w).mp h)
    rw [ite_eq_left root, hE.h.total, Fintype.card_fin]
    exact sub_spec (cast_spec hE.h.m_read) (cast_spec hE.hrows)
  intro low
  have below : w ≠ (FlowAtoms.base G).root := (G.H.ne_root w).mpr (lt_of_not_ge low)
  rw [ite_eq_right below]
  exact (SlotCode.Spec.fin hE.h.m_read mRoom one).total
    (fun _ _ ↦ SlotCode.Spec.fin hE.h.m_read mRoom one)
    (fun l ↦ ∑ c, GameProduct.count p w c * mark (l.val < c.val.val))
    (fun l ↦ tail_spec (hE.outer _) (hw.outer _) (l := l) ⟨trivial, rfl⟩)

/-- Signed excess over supply or demand according to the summand of the key. -/
theorem margin_spec (hv : Reads u a z s b ev ((V).key edge.val))
    (hj : Reads u a z s b ej (((O).sum V).key j)) :
    Reads u a z s b (margin E ev ej) (FlowAtoms.margin G edge j p) := by
  have offers := E.offers_spec hE.h hE.hb hE.hrows
  refine branch offers.size hj ?_ ?_
  · intro ge
    cases j with
    | inl o => exact (not_le.mpr ((O).bounded o) ge).elim
    | inr w =>
      have hw : Reads u a z s b (ej - (ArrayOfferIndex.code E.rows).size) ((V).key w) := by
        refine ⟨⟨hj.ok, offers.size.ok, offers.size.eval.trans_le offers.bound⟩, ?_⟩
        exact (congrArg₂ Nat.sub hj.eval offers.size.eval).trans
          (Nat.add_sub_cancel_left (O).size ((V).key w))
      exact sub_spec (offers.total
        (fun n _ ↦ E.outer.offers_spec hE.h hE.hb (hE.hrows.outer n))
        (fun o ↦ FlowAtoms.through G edge.val o w p)
        (fun o ↦ through_spec (hE.outer _) hb (hv.outer _) (o := o) ⟨trivial, rfl⟩
          (hw.outer _))) (demand_spec hE hb hw)
  intro lt
  cases j with
  | inr w => exact (lt (Nat.le_add_right (O).size ((V).key w))).elim
  | inl o =>
    have ho : Reads u a z s b ej ((O).key o) := hj
    exact sub_spec (vertices_spec hE (fun w ↦ FlowAtoms.through G edge.val o w p)
      (fun w ↦ through_spec (hE.outer _) hb (hv.outer _) (ho.outer _) (w := w) ⟨trivial, rfl⟩))
      (supply_spec hE hb ho (edge := edge) hv)

end OnlineMetricMatching.PathAllocation.ArrayFlowMass
