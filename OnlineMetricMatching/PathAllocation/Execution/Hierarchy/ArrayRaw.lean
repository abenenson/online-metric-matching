module

public import OnlineMetricMatching.PathAllocation.Execution.Hierarchy.ArrayDraw
public import OnlineMetricMatching.PathAllocation.Execution.Hierarchy.ArrayMetric

/-!
# Array expressions for hierarchy names

`raw` returns a site number. `sameRaw` compares two such numbers and `sameRefined`
compares the entire suffix, including the empty suffix at the root. The interface
`Context` uses the site's input number throughout. Its construction from a finite
draw is in `ArrayRawDraw`.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayRaw

open LocalArrays
open LocalArrays.Expr (acc index ifLE lit)
open ArraySites (Reads siteCount)
open scoped Classical

variable {Γ : Scope}

/-- Keep the incumbent on a tie or when the candidate lies outside the closed ball. -/
def update (run i x candidate best : Expr Γ ℕ) : Expr Γ ℕ :=
  ifLE (ArrayMetric.sites x candidate) (ArrayDraw.radius run i)
    (ifLE (ArrayDraw.rank run i best siteCount) (ArrayDraw.rank run i candidate siteCount)
      best candidate) best

/-- Start inside the ball and scan every site in input order. -/
def raw (run i x : Expr Γ ℕ) : Expr Γ ℕ :=
  siteCount.fold x (update (run.lift ℕ) (i.lift ℕ) (x.lift ℕ) (index ℕ) (acc ℕ))

/-- Equality of the two numerical center indices. -/
def sameRaw (run i x y : Expr Γ ℕ) : Expr Γ ℕ :=
  let p := raw run i x
  let q := raw run i y
  ifLE p q (Expr.indicator q p) (lit 0)

/-- Retain the previous bit below the cutoff. Above it a mismatch is permanent. -/
def checkLevel (run i x y j bit : Expr Γ ℕ) : Expr Γ ℕ :=
  ifLE i j (ifLE (lit 1) (sameRaw run j x y) bit (lit 0)) bit

/-- Number of sampled levels, also the index of the additional singleton root. -/
def levels : Expr Γ ℕ := Expr.topLevel.succ

/-- Compare the suffix starting at i. Its empty conjunction is true. -/
def sameRefined (run i x y : Expr Γ ℕ) : Expr Γ ℕ :=
  levels.fold (lit 1)
    (checkLevel (run.lift ℕ) (i.lift ℕ) (x.lift ℕ) (y.lift ℕ) (index ℕ) (acc ℕ))

/-- Cover metric and draw operations with room for the successor of the top level. -/
def budget (k : ℕ) := ArraySites.budget k + ArrayDraw.budget k + 1

theorem budget_poly : RunningTime.RAM.Poly budget :=
  .add (.add ArraySites.budget_poly ArrayDraw.budget_poly) (.const 1)

theorem levels_le (k : ℕ) : topLevel k + 1 ≤ budget k := by
  have h : topLevel k ≤ 2 * k ^ 2 :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_self (by decide : 1 < 4)).le
  unfold budget ArrayDraw.budget Expr.scaleBudget
  omega

theorem one_le (k : ℕ) : 1 ≤ budget k := Nat.succ_le_succ (Nat.zero_le _)

/-- Read the root index or use it as the length of a scan of nonroot levels. -/
theorem levels_spec {u : Input} {a : Mem} {z : Γ.Val} {s b : ℕ} (hb : budget u.k ≤ b) :
    Reads u a z s b levels (topLevel u.k + 1) := by
  have hs : Expr.scaleBudget u.k ≤ b := by
    unfold budget ArrayDraw.budget at hb
    omega
  exact ⟨⟨Expr.topLevel_ok hs, trivial⟩, congrArg Nat.succ Expr.topLevel_eval⟩

variable {X : Type} [Fintype X]

/-- Uniform reads at every loop depth. The indices l and t are in input order.
The tape already incorporates the relabeling of permutation outputs. -/
structure Context (u : Input) (b : ℕ) (e : Fin (Fintype.card X) ≃ X)
    (D : SiteMetric X) (run : Fin 2) (Ω : Tape X (topLevel u.k + 1)) : Prop where
  budget : ArrayRaw.budget u.k ≤ b
  sites_le : Fintype.card X ≤ u.k
  dist_le : ∀ p q, D.dist p q ≤ u.k ^ 2
  count : ∀ {Γ : Scope} {a : Mem} {z : Γ.Val} {s : ℕ},
    Reads u a z s b siteCount (Fintype.card X)
  table : ∀ {Γ : Scope} {a : Mem} {z : Γ.Val} {s : ℕ} {x y : Expr Γ ℕ}
    {l t : Fin (Fintype.card X)}, Reads u a z s b x l.val → Reads u a z s b y t.val →
    Reads u a z s b (ArrayMetric.sites x y) (D.dist (e l) (e t))
  raw : ∀ {Γ : Scope} {a : Mem} {z : Γ.Val} {s : ℕ} {r i x : Expr Γ ℕ}
    {j : Fin (topLevel u.k + 1)} {l : Fin (Fintype.card X)},
    Reads u a z s b r run.val → Reads u a z s b i j.val → Reads u a z s b x l.val →
    Reads u a z s b (raw r i x) (e.symm (D.raw Ω j (e l))).val
  sameRaw : ∀ {Γ : Scope} {a : Mem} {z : Γ.Val} {s : ℕ} {r i x y : Expr Γ ℕ}
    {j : Fin (topLevel u.k + 1)} {l t : Fin (Fintype.card X)},
    Reads u a z s b r run.val → Reads u a z s b i j.val →
    Reads u a z s b x l.val → Reads u a z s b y t.val →
    Reads u a z s b (sameRaw r i x y) (if D.raw Ω j (e l) = D.raw Ω j (e t) then 1 else 0)
  sameRefined : ∀ {Γ : Scope} {a : Mem} {z : Γ.Val} {s : ℕ} {r i x y : Expr Γ ℕ}
    {j : Fin (topLevel u.k + 1)} {l t : Fin (Fintype.card X)},
    Reads u a z s b r run.val → Reads u a z s b i j.val →
    Reads u a z s b x l.val → Reads u a z s b y t.val →
    Reads u a z s b (sameRefined r i x y)
      (if D.refined Ω j (e l) = D.refined Ω j (e t) then 1 else 0)
  sameRefined_root : ∀ {Γ : Scope} {a : Mem} {z : Γ.Val} {s : ℕ} {r i x y : Expr Γ ℕ}
    {l t : Fin (Fintype.card X)},
    Reads u a z s b r run.val → Reads u a z s b i (topLevel u.k + 1) →
    Reads u a z s b x l.val → Reads u a z s b y t.val →
    Reads u a z s b (ArrayRaw.sameRefined r i x y) 1

end OnlineMetricMatching.PathAllocation.ArrayRaw
