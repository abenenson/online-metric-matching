module

public import OnlineMetricMatching.PathAllocation.Execution.Game.ArrayGameInput
public import OnlineMetricMatching.PathAllocation.Execution.Hierarchy.ArrayCellsDistance
public import OnlineMetricMatching.PathAllocation.Execution.Offers.ArrayPopulationMenu
import Mathlib.Tactic.Linarith

/-!
# The price of a witness at one sampled level

`price_spec` uses the populations about the candidate site itself. The near
branch rounds the log of their ratio and the log of the raw count separately.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayWitness

open LocalArrays
open ArraySites (Reads)
open LocalArrays.Expr (lit ifLE indicator idx)
open SampleTree (cellData depth)
open scoped Classical

variable {Γ : Scope} {u : Input} {a : Mem} {z : Γ.Val} {s b : ℕ}

/-- Bound for all cell lookups, level and bin scans, and count arithmetic. -/
def budget (k : ℕ) := ArrayCells.budget k + Expr.budgetBound k

theorem budget_poly : RunningTime.RAM.Poly budget :=
  ArrayCells.budget_poly.add ArrayPopulation.budget_poly

theorem scales_le (h : budget u.k ≤ b) : Expr.budgetBound u.k ≤ b :=
  (Nat.le_add_left ..).trans h

theorem cells_le (h : budget u.k ≤ b) : ArrayCells.budget u.k ≤ b :=
  (Nat.le_add_right ..).trans h

/-- Growth at the witness, including the unit term. -/
def growthAt (run i y : Expr Γ ℕ) (q : Expr Γ ℝ) : Expr Γ ℝ :=
  let outerPop := ArrayPopulation.sites y ((lit 256).cast * q)
  let innerPop := ArrayPopulation.sites y (q / (lit 64).cast)
  let names := ArrayPopulation.raw run i y (q / (lit 16).cast)
  (lit 1).cast + Expr.bitsRatio outerPop innerPop + (Expr.ceilLog 2 names).cast

/-- Charge the growth term up to and including the cutoff. -/
def price (run i y : Expr Γ ℕ) (radius : Expr Γ ℝ) : Expr Γ ℝ :=
  let q := Expr.level i
  ifLE q ((lit 64).cast * radius) (q * growthAt run i y q)
    (Expr.farBudget q (ArrayPopulation.raw run i y ((lit 4).cast * radius)))

private theorem times {d : ℕ} {A : Expr Γ ℝ} {r : ℝ} (h : d ≤ b)
    (hr : Reads u a z s b A r) :
    Reads u a z s b ((lit d).cast * A) ((d : ℝ) * r) :=
  ⟨⟨⟨h, trivial⟩, hr.ok, by intro e; cases e⟩, congrArg ((d : ℝ) * ·) hr.eval⟩

private theorem divide {d : ℕ} {A : Expr Γ ℝ} {r : ℝ} (h : d ≤ b) (p : 0 < d)
    (hr : Reads u a z s b A r) : Reads u a z s b (A / (lit d).cast) (r / (d : ℝ)) :=
  ⟨⟨hr.ok, ⟨h, trivial⟩, fun _ ↦ (Nat.cast_pos.mpr p : (0 : ℝ) < d).ne'⟩,
    congrArg (· / (d : ℝ)) hr.eval⟩

private theorem raw_le {X C : Type} [Fintype X] [MetricSpace X] {f : X → C} {y : X}
    {r : ℝ} {c : Expr Γ ℕ} (size : Fintype.card X ≤ u.k)
    (hc : Reads u a z s b c.cast (count f y r)) : c.eval u a z ≤ u.k := by
  rw [← Nat.cast_le (α := ℝ), show (c.eval u a z : ℝ) = _ from hc.eval, count, Nat.cast_le]
  exact Finset.card_image_le.trans ((Finset.card_le_univ _).trans size)

variable {X : Type} [Fintype X] [Nonempty X] [MetricSpace X] {t : ℕ}
    {e : Fin (Fintype.card X) ≃ X} {run : Fin 2}
    {G : SampleGame.Data X (Fin (t+1)) (topLevel u.k) u.k}
    (ctx : ArrayGameInput.Context u a s b e run G) (hb : budget u.k ≤ b)
    {v : G.H.Vertex} (hv : G.H.ht v < topLevel u.k + 1)
    {R I Z : Expr Γ ℕ} {A : Expr Γ ℝ} {y : X} {H : ℝ} {i : Fin (topLevel u.k + 1)}

local notation "D" => cellData G.D G.ω u.k (depth u.k) v hv

include ctx hb

private theorem growth_spec {q : Expr Γ ℝ} (hR : Reads u a z s b R run.val)
    (hi : Reads u a z s b I i.val) (hy : Reads u a z s b Z (e.symm y).val)
    (hq : Reads u a z s b q (OfferBudget.level i)) :
    Reads u a z s b (growthAt R I Z q)
      (growth ((D).raw (OfferBudget.level i)) y (OfferBudget.level i)) := by
  have h := scales_le hb
  have big := Expr.budget_const h
  have hp := OfferBudget.level_pos i
  have ho := ArrayPopulation.sites_cast ctx.raw ctx.hd hy (times (show 256 ≤ b by omega) hq)
  have hn := ArrayPopulation.sites_cast ctx.raw ctx.hd hy
    (divide (show 64 ≤ b by omega) (by decide) hq)
  have hc := ArrayPopulation.cell_raw_cast ctx.raw ctx.hd (depth u.k) v hv hR hi hy
    (divide (show 16 ≤ b by omega) (by decide) hq)
  let o := ArrayPopulation.sites Z ((lit 256).cast * q)
  let n := ArrayPopulation.sites Z (q / (lit 64).cast)
  let c := ArrayPopulation.raw R I Z (q / (lit 16).cast)
  have eo : (o.eval u a z : ℝ) = pop y (256 * OfferBudget.level i) := by
    simpa only [Nat.cast_ofNat] using! ho.eval
  have en : (n.eval u a z : ℝ) = pop y (OfferBudget.level i / 64) := by
    simpa only [Nat.cast_ofNat] using! hn.eval
  have ec : (c.eval u a z : ℝ) =
      count ((D).raw (OfferBudget.level i)) y (OfferBudget.level i / 16) := by
    simpa only [Nat.cast_ofNat] using! hc.eval
  have pos : 1 ≤ n.eval u a z := by
    rw [← Nat.one_le_cast (α := ℝ), en]
    exact pop_one _ (by positivity)
  have mono : n.eval u a z ≤ o.eval u a z := by
    rw [← Nat.cast_le (α := ℝ), en, eo]
    exact pop_le (by rw [dist_self]; linarith)
  have len : o.eval u a z ≤ u.k := by
    rw [← Nat.cast_le (α := ℝ), eo, pop, Nat.cast_le]
    exact (Finset.card_le_univ _).trans ctx.raw.sites_le
  have bound := (raw_le ctx.raw.sites_le hc).trans (Expr.budget_size h)
  refine ⟨⟨⟨⟨show 1 ≤ b by omega, trivial⟩, Expr.bitsRatio_ok o n h ho.ok.1 hn.ok.1 pos,
    by intro e; cases e⟩, ⟨Expr.ceilLog_ok 2 c hc.ok.1 bound (by decide) (by omega), trivial⟩,
    by intro e; cases e⟩, ?_⟩
  change (↑(1 : ℕ) + (Expr.bitsRatio o n).eval u a z +
    (Nat.clog 2 (c.eval u a z) : ℝ)) = _
  rw [Nat.cast_one, Expr.bitsRatio_eval _ _ pos mono len, eo, en, ← Expr.bits_nat, ec, growth]

/-- Exact price at every sampled level, even before restricting to finer levels.
The radius may be any real value. -/
theorem price_spec (hR : Reads u a z s b R run.val) (hi : Reads u a z s b I i.val)
    (hy : Reads u a z s b Z (e.symm y).val) (ha : Reads u a z s b A H) :
    Reads u a z s b (price R I Z A) ((D).price y H (OfferBudget.level i)) := by
  have h := scales_le hb
  have big := Expr.budget_const h
  have len := i.isLt.le.trans ((ArrayRaw.levels_le u.k).trans ctx.raw.budget)
  have hq : Reads u a z s b (Expr.level I) (OfferBudget.level i) := by
    refine ⟨Expr.level_ok I h hi.ok (hi.eval.trans_le len), ?_⟩
    rw [Expr.level_eval, hi.eval]
    rfl
  have hcut := times (show 64 ≤ b by omega) ha
  have hg := growth_spec ctx hb hv hR hi hy hq
  have hc := ArrayPopulation.cell_raw_cast ctx.raw ctx.hd (depth u.k) v hv hR hi hy
    (times (show 4 ≤ b by omega) ha)
  let c := ArrayPopulation.raw R I Z ((lit 4).cast * A)
  have ec : (c.eval u a z : ℝ) = count ((D).raw (OfferBudget.level i)) y (4 * H) := by
    simpa only [Nat.cast_ofNat] using! hc.eval
  refine ⟨⟨hq.ok, hcut.ok, fun _ ↦ ⟨hq.ok, hg.ok, by intro e; cases e⟩,
    fun _ ↦ Expr.farBudget_ok _ c h hq.ok hc.ok.1 (raw_le ctx.raw.sites_le hc)⟩, ?_⟩
  change (if (Expr.level I).eval u a z ≤ ((lit 64).cast * A).eval u a z then
    (Expr.level I).eval u a z * (growthAt R I Z (Expr.level I)).eval u a z
    else (Expr.farBudget (Expr.level I) c).eval u a z) = _
  rw [Expr.farBudget_eval, hq.eval, hcut.eval, Nat.cast_ofNat, hg.eval, ec, CellData.price]

end OnlineMetricMatching.PathAllocation.ArrayWitness
