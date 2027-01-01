module

public import OnlineMetricMatching.PathAllocation.Execution.Hierarchy.ArraySites
public import OnlineMetricMatching.PathAllocation.Execution.Solver.ArrayRewardOps
public import OnlineMetricMatching.PathAllocation.Solver.Payoff.AffineTests

/-!
# Reading a reward atom in a local array program

A packet keeps its scalar fields in separate expressions. `Reads` requires
exact values and local safety for each field. Its branch rules impose these
conditions only on the selected packet.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayAtom

open LocalArrays Updates Planes AffineTests
open LocalArrays.Expr (lit rewardLit)

variable {Γ : Scope} {u : Input} {a : Mem} {v : Γ.Val} {s b : ℕ}

/-- Tag, multiplier, curvature, offer weight, mass or residual, and price. -/
structure Packet (Γ : Scope) where
  tag : Expr Γ ℕ
  c : Expr Γ ℝ
  param : Expr Γ ℝ
  weight : Expr Γ ℝ
  x : Expr Γ ℝ
  y : Expr Γ ℝ

def Packet.affine (C X : Expr Γ ℝ) : Packet Γ :=
  ⟨lit 0, C, rewardLit 0, rewardLit 0, X, rewardLit 0⟩

def Packet.negAbs (C X : Expr Γ ℝ) : Packet Γ :=
  ⟨lit 1, C, rewardLit 0, rewardLit 0, X, rewardLit 0⟩

def Packet.negPos (C X : Expr Γ ℝ) : Packet Γ :=
  ⟨lit 2, C, rewardLit 0, rewardLit 0, X, rewardLit 0⟩

def Packet.tail (C P X Y : Expr Γ ℝ) : Packet Γ :=
  ⟨lit 3, C, P, rewardLit 0, X, Y⟩

def Packet.offer (C P W X Y : Expr Γ ℝ) : Packet Γ :=
  ⟨lit 4, C, P, W, X, Y⟩

/-- Use a packet under a new summation index. -/
def Packet.outer (q : Packet Γ) : Packet Γ.indexed :=
  ⟨q.tag.outer, q.c.outer, q.param.outer, q.weight.outer, q.x.outer, q.y.outer⟩

variable {α : Type} [Bank α] [LE α] [DecidableLE α] [Expr.Compare α]

/-- Select a packet by a comparison in either bank. -/
def Packet.ifLE (l r : Expr Γ α) (t f : Packet Γ) : Packet Γ :=
  ⟨Expr.ifLE l r t.tag f.tag, Expr.ifLE l r t.c f.c, Expr.ifLE l r t.param f.param,
    Expr.ifLE l r t.weight f.weight, Expr.ifLE l r t.x f.x, Expr.ifLE l r t.y f.y⟩

variable {l r : Expr Γ α} {L R : α} {β : Type} [Bank β] {e f : Expr Γ β} {z : β}

theorem read_le (hl : ArraySites.Reads u a v s b l L) (hr : ArraySites.Reads u a v s b r R)
    (h : L ≤ R) (he : ArraySites.Reads u a v s b e z) :
    ArraySites.Reads u a v s b (Expr.ifLE l r e f) z := by
  have g : l.eval u a v ≤ r.eval u a v := by rw [hl.eval, hr.eval]; exact h
  exact ⟨⟨hl.ok, hr.ok, fun _ ↦ he.ok, fun hn ↦ (hn g).elim⟩, (ite_eq_left g).trans he.eval⟩

theorem read_not_le (hl : ArraySites.Reads u a v s b l L) (hr : ArraySites.Reads u a v s b r R)
    (h : ¬ L ≤ R) (hf : ArraySites.Reads u a v s b f z) :
    ArraySites.Reads u a v s b (Expr.ifLE l r e f) z := by
  have g : ¬ l.eval u a v ≤ r.eval u a v := by rw [hl.eval, hr.eval]; exact h
  exact ⟨⟨hl.ok, hr.ok, fun hn ↦ (g hn).elim, fun _ ↦ hf.ok⟩, (ite_eq_right g).trans hf.eval⟩

variable {B : Type} {I : B → Type} [Fintype B] [∀ j, Fintype (I j)]

/-- Mathematical contents apart from the externally specified multiplier. -/
structure Fields where
  tag : ℕ
  param : ℝ
  weight : ℝ
  x : ℝ
  y : ℝ

def fields (A : Atom I) (w : Point I) : Fields :=
  match A with
  | .affine f => ⟨0, 0, 0, f.eval w, 0⟩
  | .negAbs f => ⟨1, 0, 0, f.eval w, 0⟩
  | .negPos f => ⟨2, 0, 0, f.eval w, 0⟩
  | .tail p f g => ⟨3, p, 0, f.eval w, g.eval w⟩
  | .offer p ω f g => ⟨4, p, ω, f.eval w, g.eval w⟩

/-- Exact readings, including zero in every unused field. -/
structure Reads (u : Input) (a : Mem) {Γ : Scope} (v : Γ.Val) (s b : ℕ)
    (q : Packet Γ) (c : ℝ) (A : Atom I) (w : Point I) : Prop where
  tag : ArraySites.Reads u a v s b q.tag (fields A w).tag
  c : ArraySites.Reads u a v s b q.c c
  param : ArraySites.Reads u a v s b q.param (fields A w).param
  weight : ArraySites.Reads u a v s b q.weight (fields A w).weight
  x : ArraySites.Reads u a v s b q.x (fields A w).x
  y : ArraySites.Reads u a v s b q.y (fields A w).y

variable {q t : Packet Γ} {c : ℝ} {A : Atom I} {w : Point I}

theorem Reads.outer (h : Reads u a v s b q c A w) (n : ℕ) :
    Reads u a (Γ := Γ.indexed) (v, n) s b q.outer c A w :=
  ⟨h.tag.outer n, ⟨h.c.ok, h.c.eval⟩, ⟨h.param.ok, h.param.eval⟩,
    ⟨h.weight.ok, h.weight.eval⟩, ⟨h.x.ok, h.x.eval⟩, ⟨h.y.ok, h.y.eval⟩⟩

theorem Reads.ifLE_of_le (hl : ArraySites.Reads u a v s b l L)
    (hr : ArraySites.Reads u a v s b r R) (h : L ≤ R) (hq : Reads u a v s b q c A w) :
    Reads u a v s b (Packet.ifLE l r q t) c A w :=
  ⟨read_le hl hr h hq.tag, read_le hl hr h hq.c,
    read_le hl hr h hq.param, read_le hl hr h hq.weight,
    read_le hl hr h hq.x, read_le hl hr h hq.y⟩

theorem Reads.ifLE_of_not_le (hl : ArraySites.Reads u a v s b l L)
    (hr : ArraySites.Reads u a v s b r R) (h : ¬ L ≤ R) (hq : Reads u a v s b q c A w) :
    Reads u a v s b (Packet.ifLE l r t q) c A w :=
  ⟨read_not_le hl hr h hq.tag, read_not_le hl hr h hq.c,
    read_not_le hl hr h hq.param, read_not_le hl hr h hq.weight,
    read_not_le hl hr h hq.x, read_not_le hl hr h hq.y⟩

variable [∀ j, Nonempty (I j)] {F H : Point I → ℝ} {C P W X Y : Expr Γ ℝ} {p ω : ℝ}

theorem zero_read : ArraySites.Reads u a v s b (rewardLit 0) 0 :=
  ⟨⟨Nat.zero_le _, trivial⟩, Nat.cast_zero⟩

theorem canonical_read (hw : IsPoint w) (hF : AffineTests.Affine F)
    (hx : ArraySites.Reads u a v s b X (F w)) :
    ArraySites.Reads u a v s b X ((canonical F).eval w) :=
  ⟨hx.ok, hx.eval.trans (hF.eval_canonical hw).symm⟩

theorem Reads.affine (budget : 4 ≤ b) (hw : IsPoint w)
    (hF : AffineTests.Affine F)
    (hc : ArraySites.Reads u a v s b C c)
    (hx : ArraySites.Reads u a v s b X (F w)) :
    Reads u a v s b (Packet.affine C X) c
      (.affine (canonical F)) w :=
  ⟨⟨show 0 ≤ b by omega, rfl⟩, hc, zero_read, zero_read, canonical_read hw hF hx, zero_read⟩

theorem Reads.negAbs (budget : 4 ≤ b) (hw : IsPoint w)
    (hF : AffineTests.Affine F)
    (hc : ArraySites.Reads u a v s b C c)
    (hx : ArraySites.Reads u a v s b X (F w)) :
    Reads u a v s b (Packet.negAbs C X) c
      (.negAbs (canonical F)) w :=
  ⟨⟨show 1 ≤ b by omega, rfl⟩, hc, zero_read, zero_read, canonical_read hw hF hx, zero_read⟩

theorem Reads.negPos (budget : 4 ≤ b) (hw : IsPoint w)
    (hF : AffineTests.Affine F)
    (hc : ArraySites.Reads u a v s b C c)
    (hx : ArraySites.Reads u a v s b X (F w)) :
    Reads u a v s b (Packet.negPos C X) c
      (.negPos (canonical F)) w :=
  ⟨⟨show 2 ≤ b by omega, rfl⟩, hc, zero_read, zero_read, canonical_read hw hF hx, zero_read⟩

theorem Reads.tail (budget : 4 ≤ b) (hw : IsPoint w)
    (hF : AffineTests.Affine F) (hH : AffineTests.Affine H)
    (hc : ArraySites.Reads u a v s b C c) (hp : ArraySites.Reads u a v s b P p)
    (hx : ArraySites.Reads u a v s b X (F w)) (hy : ArraySites.Reads u a v s b Y (H w)) :
    Reads u a v s b (Packet.tail C P X Y) c
      (.tail p (canonical F) (canonical H)) w :=
  ⟨⟨show 3 ≤ b by omega, rfl⟩, hc, hp, zero_read, canonical_read hw hF hx, canonical_read hw hH hy⟩

theorem Reads.offer (budget : 4 ≤ b) (hw : IsPoint w)
    (hF : AffineTests.Affine F) (hH : AffineTests.Affine H)
    (hc : ArraySites.Reads u a v s b C c) (hp : ArraySites.Reads u a v s b P p)
    (hω : ArraySites.Reads u a v s b W ω)
    (hx : ArraySites.Reads u a v s b X (F w)) (hy : ArraySites.Reads u a v s b Y (H w)) :
    Reads u a v s b (Packet.offer C P W X Y) c
      (.offer p ω (canonical F) (canonical H)) w :=
  ⟨⟨show 4 ≤ b by omega, rfl⟩, hc, hp, hω, canonical_read hw hF hx, canonical_read hw hH hy⟩

end OnlineMetricMatching.PathAllocation.ArrayAtom
