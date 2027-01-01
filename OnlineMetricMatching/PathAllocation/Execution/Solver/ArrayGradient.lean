module

public import OnlineMetricMatching.PathAllocation.Execution.Packets.ArrayAtom
public import OnlineMetricMatching.PathAllocation.Execution.Packets.ArrayAtomSlots
public import OnlineMetricMatching.PathAllocation.Execution.Game.ArrayGamePointEnv
public import OnlineMetricMatching.PathAllocation.Execution.Solver.ArraySolverData

/-!
# A rounded gradient and the next raw weight

`PacketSpec` describes one atom at one point. The summand uses it at the mixed
point, a probe and the uniform point. `gradient_spec` sums over occupied slots
and identifies the rounded result. `nextWeight_spec` applies the update to
one supplied weight, without changing the table.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayGradient

open LocalArrays
open ArrayGamePoint (Env)
open ArraySites (Reads siteCount)
open ArraySolverData (oracle eta gamma)
open scoped Classical

/-- A packet reader usable under the atom sum in any surrounding scope. -/
abbrev PacketFn := ∀ {Γ : Scope}, Env Γ → Expr Γ ℕ → Expr Γ ℕ → ArrayAtom.Packet Γ

/-- The reader need only handle a legal reply and an occupied atom key. -/
def PacketSpec (F : PacketFn) {X : Type} [Fintype X] [Nonempty X] [MetricSpace X] {t : ℕ}
    (u : Input) (a : Mem) (s b : ℕ) (e : Fin (Fintype.card X) ≃ X) (run : Fin 2)
    (G : SampleGame.Data X (Fin (t+1)) (topLevel u.k) u.k) : Prop :=
  ∀ {Γ : Scope} {z : Γ.Val} {E : Env Γ} {p : Updates.Point G.I}
    {y d : Expr Γ ℕ} {x : ↥G.S} {q : GameExpansion.Ix G},
    E.Spec u a z s b e run G p → Reads u a z s b y (e.symm x.val).val →
    Reads u a z s b d ((GameSlots.atoms G e (VertexSlots.slots G.H e)).key q) →
    ArrayAtom.Reads u a z s b (F E y d) (GameExpansion.c G x q) (GameExpansion.a G x q) p

/-- The series length and signed grid span use the fixed controls. -/
def budget := ArrayControls.budget

/-- Polynomial bound independent of the game and round. -/
theorem budget_poly : RunningTime.RAM.Poly budget := ArrayControls.budget_poly

/-- The input context already pays for the fixed controls. -/
theorem budget_le (k : ℕ) : budget k ≤ ArrayGameInput.budget k := ArrayGameInput.controls_le k

variable {Γ : Scope}

/-- Slots of the tree, matrix and flow tables in that order. -/
def atoms (E : Env Γ) : SlotCode Γ :=
  ArrayAtomSlots.atoms (ArraySupport.verts E.run) (ArraySupport.edges E.run)
    (ArrayOfferIndex.code E.rows) (ArrayCounts.counts E.run E.rows)
    E.rows siteCount ArrayGameInput.m

open ArrayControls (U mag D n γ η)
open Expr (idx rewardLit)

/-- The coefficient of one coordinate comes from the probe minus uniform. -/
def summand (F : PacketFn) (E : Env Γ) (y l i d : Expr Γ ℕ) : Expr Γ ℝ :=
  ArrayAtom.weighted (n U) (F E y d) (F { E with mode := .probe l i } y d)
    (F { E with mode := .uniform } y d)

/-- Apply the chain rule for mixing to the sum over active atoms. -/
def gridInput (F : PacketFn) (E : Env Γ) (y l i : Expr Γ ℕ) : Expr Γ ℝ :=
  (rewardLit 1 - γ) * (atoms E).total (atoms E.outer)
    (summand F E.outer y.outer l.outer i.outer idx)

/-- One signed coordinate rounded upwards on the solver grid. -/
def gradient (F : PacketFn) (E : Env Γ) (y l i : Expr Γ ℕ) : Expr Γ ℝ :=
  Expr.roundUp (mag U) (D U) (gridInput F E y l i)

/-- Multiply a supplied weight by its update factor. -/
def nextWeight (F : PacketFn) (E : Env Γ) (y l i : Expr Γ ℕ) (w : Expr Γ ℝ) : Expr Γ ℝ :=
  w * (rewardLit 1 + η * gradient F E y l i)

variable {X : Type} [Fintype X] [Nonempty X] [MetricSpace X] {t : ℕ}
  {u : Input} {a : Mem} {z : Γ.Val} {s b : ℕ} {e : Fin (Fintype.card X) ≃ X}
  {run : Fin 2} {G : SampleGame.Data X (Fin (t+1)) (topLevel u.k) u.k}
  {E : Env Γ} {p : Updates.Point G.I} {F : PacketFn}

local notation "V" => VertexSlots.slots G.H e
local notation "M" => SolverCaps.U u.k

/-- All activation tests are safe, including those at unoccupied keys. -/
theorem atoms_spec (hE : E.Spec u a z s b e run G p) :
    (atoms E).Spec (GameSlots.atoms G e V) u a z s b := by
  have h := hE.h
  have hcounts := (ArrayGamePoint.counts_le _).trans hE.hb
  exact ArrayAtomSlots.atoms_spec G e V (E.verts_spec h hE.hb hE.hr)
    (ArraySupport.edges_spec h.raw h.hk ((ArrayCounts.cells_le _).trans hcounts) hE.hr)
    (E.offers_spec h hE.hb hE.hrows)
    (fun v _ ↦ ArrayCounts.counts_spec h hcounts (v := v) hE.hr hE.hrows)
    hE.hrows h.raw.count h.m_read h.hk h.raw.sites_le (ArrayCounts.vertex_size_le h)
    h.hcap h.total.le h.small ((ArrayGameInput.base_le _).trans h.budget)

variable {y l i d : Expr Γ ℕ} {r : GameSlots.Block G} {c : G.I r}
  (hF : PacketSpec F u a s b e run G) (hb : budget u.k ≤ b)

include hF hb

/-- All three calls use the same stored weights, run, rows and atom key. -/
theorem summand_spec {x : ↥G.S} {q : GameExpansion.Ix G}
    (hE : E.Spec u a z s b e run G p)
    (hy : Reads u a z s b y (e.symm x.val).val)
    (hl : Reads u a z s b l ((GameSlots.blocks G V).key r))
    (hi : Reads u a z s b i ((GameSlots.fiber G e V r).key c))
    (hd : Reads u a z s b d ((GameSlots.atoms G e V).key q)) :
    Reads u a z s b (summand F E y l i d)
      (GameExpansion.c G x q * Smooth.approxSlope (SolverSettings.n M)
        (GameExpansion.a G x q) p r c) := by
  let _ := ArraySolverData.nonempty hE.h
  obtain ⟨w, hw, _⟩ := hE.weights
  have hp : ({ E with mode := .probe l i } : Env Γ).Spec u a z s b e run G
      (AffineTests.probe r c) :=
    ⟨hE.h, hE.hb, hE.hr, hE.hrows, ArraySolverData.probe_valid hE.h r c,
      w, hw, .probe hl hi⟩
  have hu : ({ E with mode := .uniform } : Env Γ).Spec u a z s b e run G
      (Planes.uniform G.I) :=
    ⟨hE.h, hE.hb, hE.hr, hE.hrows, ArraySolverData.uniform_valid hE.h, w, hw, .uniform⟩
  have ctl : ArrayControls.Valid u a z s b := ArrayControls.valid hE.h.hk hb
  exact ArrayAtom.weighted_spec ((show 100 ≤ 400 by decide).trans ctl.literal_le)
    ctl.n_le ⟨ctl.n_ok, rfl⟩ (ArrayAtom.game_centered G x q)
    ((ArraySolverData.data hE.h x).valid q)
    (hF hE hy hd) (hF hp hy hd) (hF hu hy hd)

variable [ScanOrder X] (hS : G.S.Nonempty) (j : ℕ)

local notation "𝒪" => (oracle G hS)
local notation "rate" => (eta u.k)
local notation "inputAt" => OracleBits.gridInput G hS M (GameExpansion.c G) (GameExpansion.a G)

variable (hE : E.Spec u a z s b e run G
    (Planes.mix (gamma u.k) ((oracle G hS).point (eta u.k) j)))
  (hy : Reads u a z s b y (e.symm ((oracle G hS).action (eta u.k) j).val).val)
  (hl : Reads u a z s b l ((GameSlots.blocks G (VertexSlots.slots G.H e)).key r))
  (hi : Reads u a z s b i ((GameSlots.fiber G e (VertexSlots.slots G.H e) r).key c))

include hE hy hl hi

/-- Only occupied keys require a packet evaluation. -/
theorem gridInput_spec :
    Reads u a z s b (gridInput F E y l i) (inputAt j r c) := by
  let x := (𝒪).action rate j
  let p := Planes.mix (gamma u.k) ((𝒪).point rate j)
  have hs := (atoms_spec hE).total (C' := atoms E.outer)
    (fun k _ ↦ atoms_spec (hE.outer k))
    (term := summand F E.outer y.outer l.outer i.outer idx)
    (fun q ↦ GameExpansion.c G x q * Smooth.approxSlope (SolverSettings.n M)
      (GameExpansion.a G x q) p r c)
    (fun q ↦ summand_spec hF hb (x := x) (q := q) (hE.outer _) (hy.outer _)
      (hl.outer _) (hi.outer _) ⟨trivial, rfl⟩)
  have ctl := hE.h.controls (v := z)
  have h1 : Reads u a z s b (rewardLit 1) 1 :=
    ⟨⟨hE.h.hk.trans ctl.size_le, trivial⟩, Nat.cast_one⟩
  have hg : Reads u a z s b (rewardLit 1 - γ) (1 - gamma u.k) :=
    ⟨⟨h1.ok, ctl.γ_ok, by intro h; cases h⟩, congrArg₂ (· - ·) h1.eval ArrayControls.γ_eval⟩
  exact ⟨⟨hg.ok, hs.ok, by intro h; cases h⟩, congrArg₂ (· * ·) hg.eval hs.eval⟩

/-- Signed rounding returns the oracle's gradient at every round. -/
theorem gradient_spec :
    Reads u a z s b (gradient F E y l i) ((𝒪).gradient rate j r c) := by
  have hx := gridInput_spec hF hb hS j hE hy hl hi
  have ctl := hE.h.controls (v := z)
  have hd := (OracleBits.precision (ArraySolverData.cap_large hE.h)).grid_pos
  have bound := ArraySolverData.input_bound hE.h hS j r c
  have rounded := Smooth.roundUp_spec hd bound
  refine ⟨Expr.roundUp_ok _ _ _ ctl.mag_ok ctl.D_ok hx.ok hd ctl.D_le ctl.span_le, ?_⟩
  rw [gradient, Expr.roundUp_eval _ _ _ (by rw [hx.eval]; exact bound), hx.eval]
  exact (ArraySolverData.round_eq hE.h hS j r c rounded).2

/-- The new weight is computed from the old entry and the rounded gradient. -/
theorem nextWeight_spec {w : Expr Γ ℝ}
    (hw : Reads u a z s b w ((𝒪).weights rate j r c)) :
    Reads u a z s b (nextWeight F E y l i w) ((𝒪).weights rate (j+1) r c) := by
  have hg := gradient_spec hF hb hS j hE hy hl hi
  have ctl := hE.h.controls (v := z)
  have he : Reads u a z s b η rate := ⟨ctl.η_ok, ArrayControls.η_eval⟩
  have h1 : Reads u a z s b (rewardLit 1) 1 :=
    ⟨⟨hE.h.hk.trans ctl.size_le, trivial⟩, Nat.cast_one⟩
  refine ⟨⟨hw.ok, ⟨h1.ok, ⟨he.ok, hg.ok, by intro h; cases h⟩, by intro h; cases h⟩,
    by intro h; cases h⟩, ?_⟩
  rw [Updates.Oracle.step]
  exact congrArg₂ (· * ·) hw.eval
    (congrArg₂ (· + ·) h1.eval (congrArg₂ (· * ·) he.eval hg.eval))

end OnlineMetricMatching.PathAllocation.ArrayGradient
