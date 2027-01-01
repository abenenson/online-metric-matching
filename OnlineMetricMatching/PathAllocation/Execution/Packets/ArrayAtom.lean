module

public import OnlineMetricMatching.PathAllocation.Execution.Packets.ArrayAtomPacket
public import OnlineMetricMatching.PathAllocation.Execution.Packets.ArrayAtomCenter

/-!
# One weighted coordinate from three atom packets

`weighted_spec` recovers the coefficients of the active forms by subtracting
the uniform readings from the probe readings. The only counted sums needed
by the expression itself are those of the reward arithmetic.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayAtom

open LocalArrays Updates Planes AffineTests
open LocalArrays.Expr (lit rewardLit)

variable {Γ : Scope} {u : Input} {a : Mem} {v : Γ.Val} {s b : ℕ}

open LocalArrays.Expr (ifLE)
private theorem tagLit (k : ℕ) (h : k ≤ b) :
    ArraySites.Reads u a v s b (lit k) k := ⟨h, rfl⟩

variable {X Y : Expr Γ ℝ} {x y : ℝ} {N : Expr Γ ℕ} {n : ℕ}

private theorem plus (hx : ArraySites.Reads u a v s b X x)
    (hy : ArraySites.Reads u a v s b Y y) : ArraySites.Reads u a v s b (X + Y) (x + y) :=
  ⟨⟨hx.ok, hy.ok, by intro h; cases h⟩, congrArg₂ (· + ·) hx.eval hy.eval⟩

private theorem minus (hx : ArraySites.Reads u a v s b X x)
    (hy : ArraySites.Reads u a v s b Y y) : ArraySites.Reads u a v s b (X - Y) (x - y) :=
  ⟨⟨hx.ok, hy.ok, by intro h; cases h⟩, congrArg₂ (· - ·) hx.eval hy.eval⟩

private theorem times (hx : ArraySites.Reads u a v s b X x)
    (hy : ArraySites.Reads u a v s b Y y) : ArraySites.Reads u a v s b (X * Y) (x * y) :=
  ⟨⟨hx.ok, hy.ok, by intro h; cases h⟩, congrArg₂ (· * ·) hx.eval hy.eval⟩

private theorem one (hb : 1 ≤ b) : ArraySites.Reads u a v s b (rewardLit 1) 1 :=
  ⟨⟨hb, trivial⟩, Nat.cast_one⟩

private theorem negOne (hb : 1 ≤ b) :
    ArraySites.Reads u a v s b (rewardLit 0 - rewardLit 1) (-1) := by
  simpa only [zero_sub] using minus (zero_read (Γ := Γ)) (one (u := u) (a := a) (v := v)
    (s := s) hb)

private theorem half (hx : ArraySites.Reads u a v s b X x) (hb : 2 ≤ b) :
    ArraySites.Reads u a v s b (X / rewardLit 2) (x / 2) := by
  have h : ArraySites.Reads u a v s b (rewardLit 2) 2 :=
    ⟨⟨hb, trivial⟩, by change (↑(2 : ℕ) : ℝ) = 2; norm_num⟩
  exact ⟨⟨hx.ok, h.ok, fun _ ↦ by rw [h.eval]; norm_num⟩, congrArg₂ (· / ·) hx.eval h.eval⟩

/-- Negative absolute-value slope, choosing zero at equality. -/
def absSign (x : Expr Γ ℝ) :=
  ifLE x (rewardLit 0) (ifLE (rewardLit 0) x (rewardLit 0) (rewardLit 1))
    (rewardLit 0 - rewardLit 1)

/-- Negative positive-part slope with the same tie convention. -/
def posSign (x : Expr Γ ℝ) :=
  ifLE x (rewardLit 0) (rewardLit 0) (rewardLit 0 - rewardLit 1)

theorem absSign_spec (hx : ArraySites.Reads u a v s b X x) (hb : 1 ≤ b) :
    ArraySites.Reads u a v s b (absSign X) (absSlope x) := by
  unfold absSign
  rcases lt_trichotomy x 0 with h | h | h
  · rw [absSlope, ite_eq_left h]
    exact read_le hx zero_read h.le (read_not_le zero_read hx (not_le.mpr h) (one hb))
  · subst x
    simp only [absSlope, lt_self_iff_false, ite_false]
    exact read_le hx zero_read le_rfl (read_le zero_read hx le_rfl zero_read)
  · rw [absSlope, ite_eq_right (not_lt.mpr h.le), ite_eq_left h]
    exact read_not_le hx zero_read (not_le.mpr h) (negOne hb)

theorem posSign_spec (hx : ArraySites.Reads u a v s b X x) (hb : 1 ≤ b) :
    ArraySites.Reads u a v s b (posSign X) (posSlope x) := by
  unfold posSign posSlope
  split
  next h => exact read_not_le hx zero_read (not_le.mpr h) (negOne hb)
  next h => exact read_le hx zero_read (le_of_not_gt h) zero_read

variable {P W : Expr Γ ℝ} {p ω : ℝ}

private theorem tail_read (hn : ArraySites.Reads u a v s b N n) (hb : 100 ≤ b) (hl : n ≤ b)
    (hp : ArraySites.Reads u a v s b P p) (hx : ArraySites.Reads u a v s b X x)
    (hy : ArraySites.Reads u a v s b Y y) (h : 0 < p) :
    ArraySites.Reads u a v s b (Expr.tailApprox N P X Y) (Smooth.tailApprox n p x y) := by
  refine ⟨Expr.tailApprox_ok _ _ _ _ hn.ok hp.ok hx.ok hy.ok hb (hn.eval.trans_le hl)
    (fun _ _ ↦ hp.eval.symm ▸ h), ?_⟩
  rw [Expr.tailApprox_eval, hn.eval, hp.eval, hx.eval, hy.eval]

private theorem offer_read (hn : ArraySites.Reads u a v s b N n) (hb : 100 ≤ b) (hl : n ≤ b)
    (hp : ArraySites.Reads u a v s b P p) (hw : ArraySites.Reads u a v s b W ω)
    (hx : ArraySites.Reads u a v s b X x) (hy : ArraySites.Reads u a v s b Y y) (h : 0 < p) :
    ArraySites.Reads u a v s b (Expr.offerApprox N P W X Y) (Smooth.offerApprox n p ω x y) := by
  refine ⟨Expr.offerApprox_ok _ _ _ _ _ hn.ok hp.ok hw.ok hx.ok hy.ok hb (hn.eval.trans_le hl)
    (fun _ ↦ hp.eval.symm ▸ h), ?_⟩
  rw [Expr.offerApprox_eval, hn.eval, hp.eval, hw.eval, hx.eval, hy.eval]

/-- Evaluate the chosen atom at the current point, at a single-coordinate probe,
and at uniformity, in that order. No coordinate scan is needed. -/
def weighted (N : Expr Γ ℕ) (q r z : Packet Γ) : Expr Γ ℝ :=
  let dx := r.x - z.x
  let dy := r.y - z.y
  let one := rewardLit (Γ := Γ) 1
  let tail := Expr.tailApprox N q.param q.x q.y * dx +
    (q.x + q.param * (one - q.y / rewardLit 2) * (q.x * (one - q.x))) * dy
  let offer := Expr.offerApprox N q.param q.weight q.x q.y * dx +
    (one - q.param * q.y) * q.x * dy
  q.c * ifLE q.tag (lit 0) dx (ifLE q.tag (lit 1) (absSign q.x * dx)
    (ifLE q.tag (lit 2) (posSign q.x * dx) (ifLE q.tag (lit 3) tail offer)))

variable {B : Type} {I : B → Type} [Fintype B] [∀ j, Fintype (I j)] [∀ j, Nonempty (I j)]
  {w : Point I} {c : ℝ} {A : Atom I} {q r z : Packet Γ} {j : B} {i : I j}

private theorem coeff_read {f : Form I} (hf : Canonical f)
    (hr : ArraySites.Reads u a v s b X (f.eval (probe j i)))
    (hz : ArraySites.Reads u a v s b Y (f.eval (uniform I))) :
    ArraySites.Reads u a v s b (X - Y) (f.coeff j i) := by
  rw [← hf.coeff]
  exact minus hr hz

/-- Local safety and exact agreement with the finite-series weighted slope.
Validity supplies the scale signs. Neither mass nor multiplier has to be positive. -/
theorem weighted_spec (hb : 100 ≤ b) (hl : n ≤ b) (hn : ArraySites.Reads u a v s b N n)
    (hc : Centered A) (ha : A.Valid) (hw : Reads u a v s b q c A w)
    (hr : Reads u a v s b r c A (probe j i)) (hz : Reads u a v s b z c A (uniform I)) :
    ArraySites.Reads u a v s b (weighted N q r z) (c * Smooth.approxSlope n A w j i) := by
  unfold weighted
  apply times hw.c
  have h1 : 1 ≤ b := by omega
  cases A with
  | affine f =>
    apply read_le hw.tag (tagLit 0 (by omega)) (show 0 ≤ 0 by decide)
    exact coeff_read (f := f) (j := j) (i := i) hc hr.x hz.x
  | negAbs f =>
    apply read_not_le hw.tag (tagLit 0 (by omega)) (show ¬ 1 ≤ 0 by decide)
    apply read_le hw.tag (tagLit 1 (by omega)) (show 1 ≤ 1 by decide)
    exact times (absSign_spec hw.x h1) (coeff_read (f := f) (j := j) (i := i) hc hr.x hz.x)
  | negPos f =>
    apply read_not_le hw.tag (tagLit 0 (by omega)) (show ¬ 2 ≤ 0 by decide)
    apply read_not_le hw.tag (tagLit 1 (by omega)) (show ¬ 2 ≤ 1 by decide)
    apply read_le hw.tag (tagLit 2 (by omega)) (show 2 ≤ 2 by decide)
    exact times (posSign_spec hw.x h1) (coeff_read (f := f) (j := j) (i := i) hc hr.x hz.x)
  | tail β f g =>
    apply read_not_le hw.tag (tagLit 0 (by omega)) (show ¬ 3 ≤ 0 by decide)
    apply read_not_le hw.tag (tagLit 1 (by omega)) (show ¬ 3 ≤ 1 by decide)
    apply read_not_le hw.tag (tagLit 2 (by omega)) (show ¬ 3 ≤ 2 by decide)
    apply read_le hw.tag (tagLit 3 (by omega)) (show 3 ≤ 3 by decide)
    obtain ⟨hf, hg⟩ := hc
    obtain ⟨hβ, _⟩ := ha
    have hx := coeff_read (f := f) (j := j) (i := i) hf hr.x hz.x
    have hy := coeff_read (f := g) (j := j) (i := i) hg hr.y hz.y
    exact plus (times (tail_read hn hb hl hw.param hw.x hw.y hβ) hx)
      (times (plus hw.x (times (times hw.param (minus (one h1) (half hw.y (by omega))))
        (times hw.x (minus (one h1) hw.x)))) hy)
  | offer δ ω f g =>
    apply read_not_le hw.tag (tagLit 0 (by omega)) (show ¬ 4 ≤ 0 by decide)
    apply read_not_le hw.tag (tagLit 1 (by omega)) (show ¬ 4 ≤ 1 by decide)
    apply read_not_le hw.tag (tagLit 2 (by omega)) (show ¬ 4 ≤ 2 by decide)
    apply read_not_le hw.tag (tagLit 3 (by omega)) (show ¬ 4 ≤ 3 by decide)
    obtain ⟨hf, hg⟩ := hc
    obtain ⟨hδ, _⟩ := ha
    have hx := coeff_read (f := f) (j := j) (i := i) hf hr.x hz.x
    have hy := coeff_read (f := g) (j := j) (i := i) hg hr.y hz.y
    exact plus (times (offer_read hn hb hl hw.param hw.weight hw.x hw.y hδ) hx)
      (times (times (minus (one h1) (times hw.param hw.y)) hw.x) hy)

end OnlineMetricMatching.PathAllocation.ArrayAtom
