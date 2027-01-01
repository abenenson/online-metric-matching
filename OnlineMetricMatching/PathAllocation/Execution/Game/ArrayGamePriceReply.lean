module

public import OnlineMetricMatching.PathAllocation.Execution.Game.ArrayGamePrice
public import OnlineMetricMatching.PathAllocation.Execution.Expressions.ArrayFirstMinimum

/-!
# The ordered service reply

`slope_spec` reads the price plus half the distance from the current request.
`reply_spec` selects the same live site as the sample game, including on ties.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayGamePrice

open LocalArrays
open LocalArrays.Expr (lit idx)
open ArraySites (Reads siteCount)
open ArrayGamePoint (Env)
open scoped Classical

variable {Γ : Scope} (E : Env Γ)

/-- The level-zero vertex of the given site. -/
def leaf (x : Expr Γ ℕ) : Expr Γ ℕ := ArrayCells.node E.run (lit 0) x

/-- The current request is the final row of the nonempty prefix. -/
def lastRow : Expr Γ ℕ := E.rows.pred

/-- Service cost for a live candidate at the represented point. -/
def slope (x : Expr Γ ℕ) : Expr Γ ℝ :=
  price E (leaf E x) +
    ArrayCells.distance E.run (leaf E (ArrayGameInput.xs (lastRow E))) (leaf E x) /
      (lit 2).cast

/-- Scan in site order, comparing only live candidates. -/
def reply : Expr Γ ℕ :=
  ArrayFirst.minimum siteCount (ArrayGameInput.live idx) (slope E.outer idx)

variable {X : Type} [Fintype X] [Nonempty X] [MetricSpace X] {t : ℕ}
  {u : Input} {a : Mem} {z : Γ.Val} {s b : ℕ} {e : Fin (Fintype.card X) ≃ X}
  {run : Fin 2} {G : SampleGame.Data X (Fin (t+1)) (topLevel u.k) u.k}

local notation "V" => VertexSlots.slots G.H e

variable {E : Env Γ} {p : Updates.Point G.I} (hE : E.Spec u a z s b e run G p)
  {ex : Expr Γ ℕ}

include hE

/-- The leaf key is determined by the input numbering alone. -/
theorem leaf_spec {x : X} (hx : Reads u a z s b ex (e.symm x).val) :
    Reads u a z s b (leaf E ex) ((V).key (G.H.leaf x)) := by
  have h := ArrayCells.node_spec hE.h.raw (cells_le hE) hE.hr (h := 0) (i := lit 0)
    ⟨Nat.zero_le _, rfl⟩ (Nat.zero_le _) (l := e.symm x) hx
  rw [e.apply_symm_apply] at h
  exact h

/-- The row key agrees with the distinguished row of the game. -/
theorem lastRow_spec : Reads u a z s b (lastRow E) G.r.val := by
  rw [hE.h.last]
  exact ⟨⟨hE.hrows.ok, trivial⟩, congrArg Nat.pred hE.hrows.eval⟩

/-- The price and both endpoints of the distance use the same sampled tree. -/
theorem slope_spec {x : ↥G.S} (hx : Reads u a z s b ex (e.symm x.val).val) :
    Reads u a z s b (slope E ex) (G.slope p x) := by
  have hx' := leaf_spec hE hx
  have hr := leaf_spec hE (hE.h.xs_read (lastRow_spec hE))
  have hp := price_spec hE hx'
  have hd := ArrayCells.distance_spec hE.h.raw hE.h.hk (cells_le hE) hE.hr hr hx'
  have hb := cells_le hE
  have h2 : 2 ≤ b := by unfold ArrayCells.budget at hb; omega
  have two : Reads u a z s b (lit 2).cast (2 : ℝ) :=
    ⟨⟨h2, trivial⟩, show ((2 : ℕ) : ℝ) = 2 from Nat.cast_ofNat⟩
  exact ⟨⟨hp.ok, ⟨hd.ok, two.ok, fun _ he ↦ two_ne_zero (two.eval.symm.trans he)⟩,
    by intro h; cases h⟩, congrArg₂ (· + ·) hp.eval (congrArg₂ (· / ·) hd.eval two.eval)⟩

omit hE in
/-- The first live minimum in the physical order is the actual ordered reply. -/
theorem reply_spec [ScanOrder X] (order : ∀ x : X, (ScanOrder.index x).val = (e.symm x).val)
    (hS : G.S.Nonempty) (γ : ℝ) (j : ℕ) (v : Updates.Point G.I)
    (h : E.Spec u a z s b e run G (Planes.mix γ v)) :
    Reads u a z s b (reply E) (e.symm (G.chooseReply hS γ j v).val).val := by
  rw [← order]
  refine ArrayFirst.chooseReply_spec G hS γ j v (count := siteCount)
    (live := ArrayGameInput.live idx) (score := slope E.outer idx) ?_ ?_ ?_ ?_
  · rw [ScanOrder.size_eq_card]
    exact h.h.raw.count
  · rw [ScanOrder.size_eq_card]
    exact ArrayCells.count_le h.h.raw (cells_le h)
  · intro x
    rw [order]
    exact h.h.live_read (x := x) ⟨trivial, rfl⟩
  · intro x
    rw [order]
    exact slope_spec (h.outer _) (x := x) ⟨trivial, rfl⟩

end OnlineMetricMatching.PathAllocation.ArrayGamePrice
