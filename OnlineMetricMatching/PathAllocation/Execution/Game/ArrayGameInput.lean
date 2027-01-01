module

public import OnlineMetricMatching.PathAllocation.Execution.Solver.ArrayControls
public import OnlineMetricMatching.PathAllocation.Execution.Hierarchy.ArrayRaw
public import OnlineMetricMatching.PathAllocation.Service.SampleEngineBatched

/-!
# Reading a sampled game

`Context` hides the original label type. Its immutable inputs specify site numbers
for copies and chronological requests. Only the pooled totals and second-pass
marks depend on the two memory banks.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayGameInput

open LocalArrays
open LocalArrays.Expr (idx lit ifLE indicator sumN table)
open ArraySites (Reads)
open scoped Classical

variable {Γ : Scope}

/-- Logical beginning of the pooled row totals in natural slice two. -/
def pooledBase (k : ℕ) := 8 + k + 2 * ArrayControls.base k

/-- Include the physical odd addresses as well as the fixed solver controls. -/
def budget (k : ℕ) := ArrayControls.budget k + (2 * (pooledBase k + k) + 1)

open RunningTime.RAM (Poly) in
theorem budget_poly : Poly budget :=
  ArrayControls.budget_poly.add (((Poly.const 2).mul ((((Poly.const 8).add
      Poly.input).add ((Poly.const 2).mul ArrayControls.base_poly)).add Poly.input)).add
        (Poly.const 1))

/-- Total capacity in unit rows. -/
def m : Expr Γ ℕ := Expr.m * ArrayControls.M

/-- Equality of a site number and the site number of a copy. -/
def atSite (x i : Expr Γ ℕ) : Expr Γ ℕ :=
  let y := ArraySites.siteIndex i
  ifLE x y (indicator y x) (lit 0)

/-- Count all copies at this site before rescaling. -/
def cap (x : Expr Γ ℕ) : Expr Γ ℕ :=
  ArrayControls.M * sumN Expr.m (atSite x.outer idx)

/-- Chronological row number of a unit. -/
def row (j : Expr Γ ℕ) : Expr Γ ℕ := j.divN ArrayControls.M

/-- Original request in site coordinates. -/
def xs (j : Expr Γ ℕ) : Expr Γ ℕ := ArraySites.siteIndex (row j).request

/-- The first pass needs no stored marks. -/
def mark (run j : Expr Γ ℕ) : Expr Γ ℝ :=
  ifLE run (lit 0) (ArrayControls.reciprocal Expr.k) (table ℝ (lit 8 + row j))

/-- Pooled ticks at the given site number. -/
def pooled (x : Expr Γ ℕ) : Expr Γ ℕ :=
  table ℕ (lit 8 + Expr.k + lit 2 * ArrayControls.P + x)

/-- Membership bit of the live set. -/
def live (x : Expr Γ ℕ) : Expr Γ ℕ := indicator (lit 1) (pooled x)

/-- Inventory in real units. -/
def z (x : Expr Γ ℕ) : Expr Γ ℝ := (pooled x).cast / ArrayControls.G.cast

/-- Mark associated with a chronological input row. -/
def markAt (u : Input) (a : Mem) (run : Fin 2) (i : ℕ) : ℝ :=
  if run.val = 0 then 1 / (u.k : ℝ) else a.real (2 * (8 + i) + 1)

/-- The vector of marks seen by the service, indexed by units. -/
def rowMark (u : Input) (a : Mem) (run : Fin 2) {t : ℕ} (j : Fin (t+1)) : ℝ :=
  markAt u a run (j.val / u.k^8)

variable {X : Type} [Fintype X]

/-- Pooled inventory in site coordinates. -/
def ticks (u : Input) (a : Mem) (e : Fin (Fintype.card X) ≃ X) (x : X) : ℕ :=
  a.nat (2 * (pooledBase u.k + (e.symm x).val) + 1)

variable [Nonempty X] [MetricSpace X] {t : ℕ}

/-- Fixed inputs of the game. The two immutable reads are uniform in memory
and scope, so they survive changes to working tables. -/
structure Context (u : Input) (a : Mem) (s b : ℕ) (e : Fin (Fintype.card X) ≃ X)
    (run : Fin 2) (G : SampleGame.Data X (Fin (t+1)) (topLevel u.k) u.k) : Prop where
  raw : ArrayRaw.Context u b e G.D run G.ω
  hd : ∀ x y, dist x y = (G.D.dist x y : ℝ)
  hk : 1 ≤ u.k
  bounds : SampleParameters.Bounds u.k
  budget : ArrayGameInput.budget u.k ≤ b
  copies : u.m ≤ u.k
  rows : u.n ≤ u.m
  time : t < u.n * u.k^8
  hcap : t+1 ≤ ∑ x, G.cap x
  total : (∑ x, G.cap x) = G.m
  size : G.m = u.m * u.k^8
  small : G.m ≤ u.k^10
  last : G.r = Fin.last t
  B₁ : G.B₁ = ((u.k : ℝ)+1)^(100*14)
  B₂ : G.B₂ = ((u.k : ℝ)+1)^(100*30)
  marks : ∀ j : Fin (t+1), 1 / (u.k : ℝ) ≤ rowMark u a run j ∧
    rowMark u a run j ≤ (u.k : ℝ)^4
  charge : ∀ j, G.charge j = ChargeGrid.charge G.D G.ω u.k (SampleTree.depth u.k)
    (G.xs j) (rowMark u a run j)
  nonempty : G.S.Nonempty
  tick_le : ∀ x, ticks u a e x ≤ u.k^33
  support : ∀ x, x ∈ G.S ↔ 0 < ticks u a e x
  inventory : G.z = Transport.fraction (u.k^24) (ticks u a e)
  capacity : ∀ {Γ : Scope} {a' : Mem} {v : Γ.Val} {i : Expr Γ ℕ} {x : X},
    Reads u a' v s b i (e.symm x).val → Reads u a' v s b (cap i) (G.cap x)
  request : ∀ {Γ : Scope} {a' : Mem} {v : Γ.Val} {i : Expr Γ ℕ} {j : Fin (t+1)},
    Reads u a' v s b i j.val → Reads u a' v s b (xs i) (e.symm (G.xs j)).val

variable {u : Input} {a : Mem} {v : Γ.Val} {s b : ℕ} {i r : Expr Γ ℕ}
  {e : Fin (Fintype.card X) ≃ X} {run : Fin 2}
  {G : SampleGame.Data X (Fin (t+1)) (topLevel u.k) u.k}

theorem controls_le (k : ℕ) : ArrayControls.budget k ≤ budget k := Nat.le_add_right ..

theorem base_le (k : ℕ) : (k+1)^100 ≤ budget k :=
  (ArrayControls.bounds (controls_le k)).P_le

theorem row_read {j : ℕ} (hk : 1 ≤ u.k) (hb : budget u.k ≤ b)
    (hi : Reads u a v s b i j) (hj : j ≤ b) :
    Reads u a v s b (row i) (j / u.k^8) := by
  have c : ArrayControls.Valid u a v s b := ArrayControls.valid hk ((controls_le _).trans hb)
  refine ⟨Expr.divN_ok _ _ hi.ok c.M_ok (hi.eval.trans_le hj) (Nat.pow_pos hk) c.M_le, ?_⟩
  rw [row, Expr.divN_eval, hi.eval, ArrayControls.M_eval]

namespace Context

variable (h : Context u a s b e run G)
include h

theorem controls : ArrayControls.Valid u a v s b :=
  ArrayControls.valid h.hk ((controls_le _).trans h.budget)

theorem m_read : Reads u a v s b m G.m :=
  let c := h.controls (v := v)
  ⟨⟨trivial, c.M_ok, h.copies.trans c.size_le, c.M_le⟩, h.size.symm⟩

theorem cap_read {x : X} (hi : Reads u a v s b i (e.symm x).val) :
    Reads u a v s b (cap i) (G.cap x) := h.capacity hi

theorem xs_read {j : Fin (t+1)} (hi : Reads u a v s b i j.val) :
    Reads u a v s b (xs i) (e.symm (G.xs j)).val := h.request hi

theorem row_lt (j : Fin (t+1)) : j.val / u.k^8 < u.n :=
  (Nat.div_lt_iff_lt_mul (Nat.pow_pos h.hk)).mpr
    ((Nat.le_of_lt_succ j.isLt).trans_lt h.time)

private theorem address_le : 2 * (pooledBase u.k + u.k) + 1 ≤ b :=
  (Nat.le_add_left _ _).trans h.budget

/-- Both the original row and its mark use the same quotient. -/
theorem mark_read {j : Fin (t+1)} (hr : Reads u a v s b r run.val)
    (hi : Reads u a v s b i j.val) :
    Reads u a v s b (mark r i) (rowMark u a run j) := by
  have c := h.controls (v := v)
  have hj : j.val ≤ b := by
    have ht := (h.hcap.trans_eq h.total).trans h.small
    exact j.isLt.le.trans (ht.trans ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans
      ((Nat.pow_le_pow_right (Nat.succ_pos _) (by decide : 10 ≤ 100)).trans c.P_le)))
  have q := row_read h.hk h.budget hi hj
  have hq := q.eval.trans_le ((h.row_lt j).le.trans (h.rows.trans h.copies))
  have one := h.hk.trans c.size_le
  have ok : (table ℝ (lit 8 + row i)).ok u a v s b := by
    refine ⟨⟨(by decide : 8 ≤ 400).trans c.literal_le, q.ok, hq.trans c.size_le⟩, ?_⟩
    change 2 * (8 + (row i).eval u a v) + 1 ≤ b
    have ha := h.address_le
    unfold pooledBase at ha
    omega
  refine ⟨⟨hr.ok, Nat.zero_le _, fun _ ↦ ⟨⟨one, trivial⟩, ⟨trivial, trivial⟩,
    fun _ ↦ Nat.cast_ne_zero.mpr (Nat.ne_of_gt h.hk)⟩, fun _ ↦ ok⟩, ?_⟩
  change (if r.eval u a v ≤ 0 then (↑(1 : ℕ) : ℝ) / ↑u.k
    else a.real (2 * (8 + (row i).eval u a v) + 1)) = _
  simp only [hr.eval, Nat.le_zero, Nat.cast_one, q.eval, rowMark, markAt]

theorem pooled_read {x : X} (hi : Reads u a v s b i (e.symm x).val) :
    Reads u a v s b (pooled i) (ticks u a e x) := by
  have c := h.controls (v := v)
  have hx := hi.eval.trans_le ((e.symm x).isLt.le.trans h.raw.sites_le)
  have two : 2 ≤ b := (by decide : 2 ≤ 400).trans c.literal_le
  have eight : 8 ≤ b := (by decide : 8 ≤ 400).trans c.literal_le
  have ha := h.address_le
  have room : 2 * ArrayControls.base u.k ≤ b := by unfold pooledBase at ha; omega
  refine ⟨⟨⟨⟨⟨eight, trivial, c.size_le⟩, ⟨two, c.P_ok, two, c.P_le⟩, room⟩,
    hi.ok, hx.trans c.size_le⟩, ?_⟩, ?_⟩
  · change 2 * (pooledBase u.k + i.eval u a v) + 1 ≤ b
    omega
  change a.nat (2 * (pooledBase u.k + i.eval u a v) + 1) = _
  rw [hi.eval]
  rfl

theorem live_read {x : X} (hi : Reads u a v s b i (e.symm x).val) :
    Reads u a v s b (live i) (if x ∈ G.S then 1 else 0) := by
  have q := h.pooled_read hi
  have one := h.hk.trans (h.controls (v := v)).size_le
  refine ⟨⟨one, q.ok, fun _ ↦ one, fun _ ↦ Nat.zero_le _⟩, ?_⟩
  change (if 1 ≤ (pooled i).eval u a v then 1 else 0) = _
  rw [q.eval]
  exact if_congr (h.support x).symm rfl rfl

theorem z_read {x : X} (hi : Reads u a v s b i (e.symm x).val) :
    Reads u a v s b (z i) (G.z x) := by
  have q := h.pooled_read hi
  have c := h.controls (v := v)
  refine ⟨⟨⟨q.ok, trivial⟩, ⟨c.G_ok, trivial⟩,
    fun _ ↦ Nat.cast_ne_zero.mpr (Nat.pow_pos h.hk).ne'⟩, ?_⟩
  change (↑((pooled i).eval u a v) : ℝ) / ↑(u.k^24 : ℕ) = _
  rw [q.eval, h.inventory]
  rfl

/-- Changing any other addresses preserves the game. Only the second pass
uses stored marks, and only rows up to the current unit need to agree. -/
theorem frame {a' : Mem}
    (hq : ∀ l < Fintype.card X, a'.nat (2 * (pooledBase u.k + l) + 1) =
      a.nat (2 * (pooledBase u.k + l) + 1))
    (hm : run = 1 → ∀ l ≤ t / u.k^8, a'.real (2 * (8 + l) + 1) = a.real (2 * (8 + l) + 1)) :
    Context u a' s b e run G := by
  have qt : ticks u a' e = ticks u a e := funext fun x ↦ hq _ (e.symm x).isLt
  have mt (j : Fin (t+1)) : rowMark u a' run j = rowMark u a run j := by
    unfold rowMark markAt
    split
    · rfl
    · exact hm (by omega) _ (Nat.div_le_div_right (Nat.le_of_lt_succ j.isLt))
  refine ⟨h.raw, h.hd, h.hk, h.bounds, h.budget, h.copies, h.rows, h.time, h.hcap,
    h.total, h.size, h.small, h.last, h.B₁, h.B₂, ?_, ?_, h.nonempty, ?_, ?_, ?_,
    h.capacity, h.request⟩
  · intro j; rw [mt]; exact h.marks j
  · intro j; rw [mt]; exact h.charge j
  · rw [qt]; exact h.tick_le
  · rw [qt]; exact h.support
  · rw [qt]; exact h.inventory

end Context

end OnlineMetricMatching.PathAllocation.ArrayGameInput
