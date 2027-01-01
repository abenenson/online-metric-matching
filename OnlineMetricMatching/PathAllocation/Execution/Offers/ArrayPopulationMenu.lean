module

public import OnlineMetricMatching.PathAllocation.Execution.Hierarchy.ArrayPopulation
public import OnlineMetricMatching.PathAllocation.Execution.Offers.ArrayBudget

/-!
# Populations in the offer menu

`near_spec` and `far_spec` supply the population and raw counts needed by
the two budget formulas. `split_spec` uses the refined count at twice the
input radius. The raw alphabet in the budget tape encodes each center by
a constant vector, which preserves cardinality even for an empty ball.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayPopulation

open LocalArrays
open ArraySites (Reads)
open LocalArrays.Expr (lit)
open scoped Classical

variable {Γ : Scope} {u : Input} {m : Mem} {z : Γ.Val} {s b : ℕ}

open RunningTime.RAM (Poly)
open SampleTree (budgetTape)

/-- Polynomial allowance for the menu arithmetic in addition to the raw context. -/
theorem budget_poly : Poly Expr.budgetBound := by
  have p := Poly.input.add (Poly.const 1)
  have q := (Poly.const 10).add Poly.input
  have scale := ((Poly.const 52).mul p).add ((Poly.const 2).mul (Poly.pow 2 Poly.input))
  have base := (((Poly.const 512).add scale).add q).add (Poly.pow 3 q)
  exact (base.add ((Poly.const 16).mul (Poly.pow 12 p))).add (Poly.const 2)

/-- Near budget from a real lower endpoint and the level index. -/
def near (run i x : Expr Γ ℕ) (a : Expr Γ ℝ) : Expr Γ ℝ :=
  let q := Expr.level i
  Expr.nearBudget q a (sites x ((lit 512).cast * q)) (sites x (q / (lit 512).cast))
    (raw run i x (q / (lit 8).cast))

/-- Far budget from a real radius and the level index. -/
def far (run i x : Expr Γ ℕ) (radius : Expr Γ ℝ) : Expr Γ ℝ :=
  Expr.farBudget (Expr.level i) (raw run i x ((lit 8).cast * radius))

/-- Split iff at least two distinct refined names occur. -/
def split (run i x : Expr Γ ℕ) (radius : Expr Γ ℝ) : Expr Γ ℕ :=
  Expr.indicator (lit 2) (refined run i x ((lit 2).cast * radius))

variable {X : Type} [Fintype X] [MetricSpace X] {e : Fin (Fintype.card X) ≃ X}
    {D : SiteMetric X} {run : Fin 2} {Ω : Tape X (topLevel u.k + 1)}
    {i : Fin (topLevel u.k + 1)} {x : X} {r : ℝ}
    {R I A : Expr Γ ℕ} {rad : Expr Γ ℝ}
    (ctx : ArrayRaw.Context u b e D run Ω) (hd : ∀ p q, dist p q = (D.dist p q : ℝ))
    (hb : Expr.budgetBound u.k ≤ b)

private theorem times_read {d : ℕ} (h : d ≤ b) (hr : Reads u m z s b rad r) :
    Reads u m z s b ((lit d).cast * rad) ((d : ℝ) * r) :=
  ⟨⟨⟨h, trivial⟩, hr.ok, by intro e; cases e⟩, congrArg ((d : ℝ) * ·) hr.eval⟩

private theorem div_read {d : ℕ} (h : d ≤ b) (hp : 0 < d) (hr : Reads u m z s b rad r) :
    Reads u m z s b (rad / (lit d).cast) (r / (d : ℝ)) :=
  ⟨⟨hr.ok, ⟨h, trivial⟩, fun _ ↦ (Nat.cast_pos.mpr hp : (0 : ℝ) < d).ne'⟩,
    congrArg (· / (d : ℝ)) hr.eval⟩

omit [MetricSpace X] in
include ctx hb in
private theorem level_read (hI : Reads u m z s b I i.val) :
    Reads u m z s b (Expr.level I) (OfferBudget.level i) := by
  have len := i.isLt.le.trans ((ArrayRaw.levels_le u.k).trans ctx.budget)
  refine ⟨Expr.level_ok I hb hI.ok (hI.eval.trans_le len), ?_⟩
  rw [Expr.level_eval, hI.eval]
  rfl

include ctx hd

/-- Replicating each raw center in all coordinates preserves the number of names. -/
theorem raw_tape_cast (hR : Reads u m z s b R run.val) (hI : Reads u m z s b I i.val)
    (hx : Reads u m z s b A (e.symm x).val) (hr : Reads u m z s b rad r) :
    Reads u m z s b (raw R I A rad).cast
      (count ((budgetTape D (topLevel u.k + 1)).raw Ω i) x r) := by
  let rep : X ↪ (Fin (topLevel u.k + 1) → X) := ⟨fun w _ ↦ w, fun _ _ h ↦ congrFun h i⟩
  have h := raw_spec ctx hd hR hI hx hr
  refine ⟨⟨h.ok, trivial⟩, congrArg Nat.cast (h.eval.trans ?_)⟩
  change _ = (ReferenceCost.names (dist x) (fun w ↦ rep (D.raw Ω i w)) r).card
  rw [ReferenceCost.names_map rep (dist x) (D.raw Ω i), Finset.card_map]

/-- The refined count is already in the alphabet used by the budget tape. -/
theorem refined_tape_cast (hR : Reads u m z s b R run.val) (hI : Reads u m z s b I i.val)
    (hx : Reads u m z s b A (e.symm x).val) (hr : Reads u m z s b rad r) :
    Reads u m z s b (refined R I A rad).cast
      (count ((budgetTape D (topLevel u.k + 1)).refined Ω i) x r) :=
  refined_cast ctx hd hR hI hx hr

section Cell

variable (J : ℕ) (v : (SampleTree.H D Ω).Vertex)
    (hv : (SampleTree.H D Ω).ht v < topLevel u.k + 1)

/-- The raw count in the cell data at any sampled level. -/
theorem cell_raw_cast (hR : Reads u m z s b R run.val) (hI : Reads u m z s b I i.val)
    (hx : Reads u m z s b A (e.symm x).val) (hr : Reads u m z s b rad r) :
    Reads u m z s b (raw R I A rad).cast
      (count ((SampleTree.cellData D Ω u.k J v hv).raw (OfferBudget.level i)) x r) := by
  rw [SampleTree.cellData_raw]
  exact raw_tape_cast ctx hd hR hI hx hr

/-- The refined count at the incoming edge of a nonroot vertex. -/
theorem cell_refined_cast (hR : Reads u m z s b R run.val)
    (hI : Reads u m z s b I ((SampleTree.H D Ω).ht v))
    (hx : Reads u m z s b A (e.symm x).val) (hr : Reads u m z s b rad r) :
    Reads u m z s b (refined R I A rad).cast
      (count (SampleTree.cellData D Ω u.k J v hv).cell x r) :=
  refined_cast (i := ⟨_, hv⟩) ctx hd hR hI hx hr

end Cell

include hb

/-- The three closed-ball counts supply the exact near budget at the given bin. -/
theorem near_spec {a : Expr Γ ℝ} {bin : SampleMenu.B u.k}
    (hR : Reads u m z s b R run.val) (hI : Reads u m z s b I i.val)
    (hx : Reads u m z s b A (e.symm x).val) (ha : Reads u m z s b a (SampleMenu.lo bin)) :
    Reads u m z s b (near R I A a) (SampleMenu.near D Ω u.k x bin i) := by
  have hq := level_read ctx hb hI
  have big := Expr.budget_const hb
  have small : 8 ≤ b := by omega
  have ho := sites_cast ctx hd hx (times_read big hq)
  have hi := sites_cast ctx hd hx (div_read big (by decide) hq)
  have hc := raw_tape_cast ctx hd hR hI hx (div_read small (by decide) hq)
  obtain ⟨eq, ok⟩ := Expr.nearBudget_spec D Ω x i bin (Expr.level I) a
    (sites A ((lit 512).cast * Expr.level I)) (sites A (Expr.level I / (lit 512).cast))
    (raw R I A (Expr.level I / (lit 8).cast)) hb ctx.sites_le hq.ok ha.ok
    ho.ok.1 hi.ok.1 hc.ok.1 hq.eval ha.eval (by simpa only [Nat.cast_ofNat] using! ho.eval)
    (by simpa only [Nat.cast_ofNat] using! hi.eval) (by simpa only [Nat.cast_ofNat] using! hc.eval)
  exact ⟨ok, eq⟩

/-- A far offer counts raw names within eight times its radius. -/
theorem far_spec (hR : Reads u m z s b R run.val) (hI : Reads u m z s b I i.val)
    (hx : Reads u m z s b A (e.symm x).val) (hr : Reads u m z s b rad r) :
    Reads u m z s b (far R I A rad) (SampleMenu.far D Ω x i r) := by
  have hq := level_read ctx hb hI
  have small : 8 ≤ b := (by decide : 8 ≤ 512).trans (Expr.budget_const hb)
  have hc := raw_tape_cast ctx hd hR hI hx (times_read small hr)
  obtain ⟨eq, ok⟩ := Expr.farBudget_spec D Ω x i r (Expr.level I)
    (raw R I A ((lit 8).cast * rad)) hb ctx.sites_le hq.ok hc.ok.1 hq.eval
    (by simpa only [Nat.cast_ofNat] using! hc.eval)
  exact ⟨ok, eq⟩

/-- The strict real split condition agrees with the natural threshold two. -/
theorem split_spec (hR : Reads u m z s b R run.val) (hI : Reads u m z s b I i.val)
    (hx : Reads u m z s b A (e.symm x).val) (hr : Reads u m z s b rad r) :
    Reads u m z s b (split R I A rad) (if SampleMenu.split D Ω x i r then 1 else 0) := by
  have two : 2 ≤ b := (by decide : 2 ≤ 512).trans (Expr.budget_const hb)
  have hc := refined_tape_cast ctx hd hR hI hx (times_read two hr)
  refine ⟨⟨two, hc.ok.1, fun _ ↦ (by decide : 1 ≤ 2).trans two, fun _ ↦ Nat.zero_le _⟩, ?_⟩
  let c := refined R I A ((lit 2).cast * rad)
  have eq : (c.eval u m z : ℝ) =
      count ((budgetTape D (topLevel u.k + 1)).refined Ω i) x (2*r) := by
    simpa only [Nat.cast_ofNat] using! hc.eval
  change (if 2 ≤ c.eval u m z then 1 else 0) = _
  rw [SampleMenu.split, ← eq, Nat.one_lt_cast]
  split_ifs <;> omega

end OnlineMetricMatching.PathAllocation.ArrayPopulation
