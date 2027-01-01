module

public import OnlineMetricMatching.PathAllocation.Execution.Hierarchy.ArrayNames
public import OnlineMetricMatching.PathAllocation.Execution.Hierarchy.ArrayRaw

/-!
# Closed balls on a sampled hierarchy

`sites_spec`, `raw_spec` and `refined_spec` count a ball in site order, using
the same distance operand. A pair test compares the two bound site numbers.
A target test instead holds the second site fixed, giving `uniform_spec`.
The statements allow any surrounding scope and any real radius.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayPopulation

open LocalArrays
open ArraySites (Reads siteCount)
open LocalArrays.Expr (idx lit)
open scoped Classical

variable {Γ : Scope} {u : Input} {m : Mem} {z : Γ.Val} {s b : ℕ}

/-- A natural read with the two bounds used by the offer arithmetic. -/
structure Counts (u : Input) (m : Mem) {Γ : Scope} (z : Γ.Val) (s b : ℕ)
    (c : Expr Γ ℕ) (n size : ℕ) (r : ℝ) : Prop extends Reads u m z s b c n where
  le : c.eval u m z ≤ size
  one : 0 ≤ r → 1 ≤ c.eval u m z

/-- Read the distance from a fixed site to the current scan index. -/
def distance (x : Expr Γ ℕ) : Expr Γ.indexed ℝ :=
  (ArrayMetric.sites x.outer idx).cast

/-- Compare two bound sites using the raw centers at one scale. -/
def rawPair (run i : Expr Γ ℕ) : Expr Γ.indexed.indexed ℕ :=
  ArrayRaw.sameRaw run.outer.outer i.outer.outer idx.outer idx

/-- Compare two bound sites using all coarser centers too. -/
def refinedPair (run i : Expr Γ ℕ) : Expr Γ.indexed.indexed ℕ :=
  ArrayRaw.sameRefined run.outer.outer i.outer.outer idx.outer idx

/-- Compare the current site with a fixed target site. -/
def target (run i y : Expr Γ ℕ) : Expr Γ.indexed ℕ :=
  ArrayRaw.sameRefined run.outer i.outer idx y.outer

/-- Population of the closed ball. -/
def sites (x : Expr Γ ℕ) (radius : Expr Γ ℝ) : Expr Γ ℕ :=
  ArrayNames.sites siteCount (distance x) radius

/-- Number of different raw centers seen in the ball. -/
def raw (run i x : Expr Γ ℕ) (radius : Expr Γ ℝ) : Expr Γ ℕ :=
  ArrayNames.distinct siteCount (distance x) radius (rawPair run i)

/-- Number of different refined names seen in the ball. -/
def refined (run i x : Expr Γ ℕ) (radius : Expr Γ ℝ) : Expr Γ ℕ :=
  ArrayNames.distinct siteCount (distance x) radius (refinedPair run i)

/-- The uniform mass of the target's refined name among those hit by the ball. -/
def uniform (run i x y : Expr Γ ℕ) (radius : Expr Γ ℝ) : Expr Γ ℝ :=
  ArrayNames.uniform siteCount (distance x) radius (refinedPair run i) (target run i y)

variable {X : Type} [Fintype X] [MetricSpace X] {e : Fin (Fintype.card X) ≃ X}
    {D : SiteMetric X} {run : Fin 2} {Ω : Tape X (topLevel u.k + 1)}
    {i : Fin (topLevel u.k + 1)} {x y : X} {r : ℝ}
    {R I A B : Expr Γ ℕ} {rad : Expr Γ ℝ}
    (ctx : ArrayRaw.Context u b e D run Ω) (hd : ∀ p q, dist p q = (D.dist p q : ℝ))

private theorem index_read (z : Γ.Val) (j : ℕ) :
    Reads u m (Γ := Γ.indexed) (z, j) s b idx j := ⟨trivial, rfl⟩

omit [MetricSpace X] in
include ctx in
private theorem length_le : siteCount.eval u m z ≤ b := by
  have hc : Reads u m z 0 b siteCount (Fintype.card X) := ctx.count
  have h := ctx.budget
  unfold ArrayRaw.budget ArraySites.budget at h
  rw [hc.eval]
  exact ctx.sites_le.trans (by nlinarith)

include ctx hd in
private theorem distance_read (hx : Reads u m z s b A (e.symm x).val)
    (j : Fin (Fintype.card X)) :
    Reads u m (Γ := Γ.indexed) (z, j.val) s b (distance A) (dist x (e j)) := by
  have h := ctx.table (t := j) (hx.outer j.val) (index_read z j.val)
  refine ⟨⟨h.ok, trivial⟩, ?_⟩
  change (↑((ArrayMetric.sites A.outer idx).eval u m (z, j.val)) : ℝ) = _
  rw [h.eval, e.apply_symm_apply, hd]

include ctx hd in
/-- The center contributes even at radius zero. -/
theorem sites_spec (hx : Reads u m z s b A (e.symm x).val) (hr : Reads u m z s b rad r) :
    Counts u m z s b (sites A rad) (ball x r).card (Fintype.card X) r := by
  have hc : Reads u m z s b siteCount (Fintype.card X) := ctx.count
  have h := distance_read ctx hd hx
  have eq : (sites A rad).eval u m z = (ball x r).card :=
    ArrayNames.sites_eval e (dist x) r hc.eval (fun j ↦ (h j).eval) hr.eval
  refine ⟨⟨ArrayNames.sites_ok ((ArrayRaw.one_le _).trans ctx.budget) hc.ok
    (length_le (z := z) (m := m) ctx) (fun j hj ↦ (h ⟨j, hj.trans_eq hc.eval⟩).ok)
    hr.ok, eq⟩, eq.trans_le (Finset.card_le_univ _), fun hr' ↦ ?_⟩
  rw [eq]
  exact Finset.card_pos.mpr ⟨x, mem_ball.mpr ((dist_self x).trans_le hr')⟩

/-- Evidence for the two-index comparison on numbered sites. -/
private def Compares {V : Type} (u : Input) (m : Mem) {Γ : Scope} (z : Γ.Val) (s b : ℕ)
    (e : Fin (Fintype.card X) ≃ X) (cell : X → V) (test : Expr Γ.indexed.indexed ℕ) :=
  ∀ j k : Fin (Fintype.card X),
    test.ok u m ((z, j.val), k.val) s b ∧
    (test.eval u m ((z, j.val), k.val) = 1 ↔ cell (e j) = cell (e k))

omit [MetricSpace X] in
include ctx in
private theorem raw_compare (hR : Reads u m z s b R run.val) (hI : Reads u m z s b I i.val) :
    Compares u m z s b e (D.raw Ω i) (rawPair R I) := by
  intro j k
  have h := ctx.sameRaw (l := j) (t := k) ((hR.outer j.val).outer k.val)
    ((hI.outer j.val).outer k.val) ((index_read z j.val).outer k.val)
    (index_read (Γ := Γ.indexed) (z, j.val) k.val)
  exact ⟨h.ok, by simp [rawPair, h.eval]⟩

omit [MetricSpace X] in
include ctx in
private theorem refined_compare (hR : Reads u m z s b R run.val) (hI : Reads u m z s b I i.val) :
    Compares u m z s b e (D.refined Ω i) (refinedPair R I) := by
  intro j k
  have h := ctx.sameRefined (l := j) (t := k) ((hR.outer j.val).outer k.val)
    ((hI.outer j.val).outer k.val) ((index_read z j.val).outer k.val)
    (index_read (Γ := Γ.indexed) (z, j.val) k.val)
  exact ⟨h.ok, by simp [refinedPair, h.eval]⟩

include ctx hd in
private theorem names_spec {V : Type} {cell : X → V} {test : Expr Γ.indexed.indexed ℕ}
    (hx : Reads u m z s b A (e.symm x).val) (hr : Reads u m z s b rad r)
    (hs : Compares u m z s b e cell test) :
    Counts u m z s b (ArrayNames.distinct siteCount (distance A) rad test)
      (ReferenceCost.names (dist x) cell r).card (Fintype.card X) r := by
  have hc : Reads u m z s b siteCount (Fintype.card X) := ctx.count
  have h := distance_read ctx hd hx
  have eq := ArrayNames.distinct_eval (same := test) e (dist x) r cell hc.eval
    (fun j ↦ (h j).eval) hr.eval (fun j k _ ↦ (hs j k).2)
  refine ⟨⟨ArrayNames.distinct_ok ((ArrayRaw.one_le _).trans ctx.budget) hc.ok
    (length_le (z := z) (m := m) ctx) (fun j hj ↦ (h ⟨j, hj.trans_eq hc.eval⟩).ok)
    hr.ok ?_, eq⟩, eq.trans_le (Finset.card_image_le.trans (Finset.card_le_univ _)), ?_⟩
  · intro j hj k hk
    exact (hs ⟨j, hj.trans_eq hc.eval⟩ ⟨k, hk.trans (hj.trans_eq hc.eval)⟩).1
  intro hp
  rw [eq]
  exact Finset.card_pos.mpr ⟨cell x, ReferenceCost.mem_names _ _ ((dist_self x).trans_le hp)⟩

include ctx hd

/-- Count raw names, even if several sites have the same center. -/
theorem raw_spec (hR : Reads u m z s b R run.val) (hI : Reads u m z s b I i.val)
    (hx : Reads u m z s b A (e.symm x).val) (hr : Reads u m z s b rad r) :
    Counts u m z s b (raw R I A rad)
      (ReferenceCost.names (dist x) (D.raw Ω i) r).card (Fintype.card X) r :=
  names_spec ctx hd hx hr (raw_compare ctx hR hI)

/-- Count the suffixes of raw names, with multiplicities discarded. -/
theorem refined_spec (hR : Reads u m z s b R run.val) (hI : Reads u m z s b I i.val)
    (hx : Reads u m z s b A (e.symm x).val) (hr : Reads u m z s b rad r) :
    Counts u m z s b (refined R I A rad)
      (ReferenceCost.names (dist x) (D.refined Ω i) r).card (Fintype.card X) r :=
  names_spec ctx hd hx hr (refined_compare ctx hR hI)

/-- Uniform reference at the refined name of y. The target can lie outside the ball. -/
theorem uniform_spec (hR : Reads u m z s b R run.val) (hI : Reads u m z s b I i.val)
    (hx : Reads u m z s b A (e.symm x).val) (hy : Reads u m z s b B (e.symm y).val)
    (hr : Reads u m z s b rad r) :
    Reads u m z s b (uniform R I A B rad)
      (RowCharge.uniform (ReferenceCost.names (dist x) (D.refined Ω i) r) (D.refined Ω i y)) := by
  have hc : Reads u m z s b siteCount (Fintype.card X) := ctx.count
  have h := distance_read ctx hd hx
  have hs := refined_compare ctx hR hI
  have ht (j : Fin (Fintype.card X)) :
      (target R I B).ok u m (z, j.val) s b ∧
      ((target R I B).eval u m (z, j.val) = 1 ↔ D.refined Ω i (e j) = D.refined Ω i y) := by
    have hit := ctx.sameRefined (l := j) (hR.outer j.val) (hI.outer j.val)
      (index_read z j.val) (hy.outer j.val)
    exact ⟨hit.ok, by simp [target, hit.eval]⟩
  refine ⟨ArrayNames.uniform_ok e (dist x) r (D.refined Ω i) (D.refined Ω i y)
    hc.eval (fun j ↦ (h j).eval) hr.eval (fun j k _ ↦ (hs j k).2) (fun j ↦ (ht j).2)
    ((ArrayRaw.one_le _).trans ctx.budget) hc.ok (length_le (z := z) (m := m) ctx)
    (fun j hj ↦ (h ⟨j, hj.trans_eq hc.eval⟩).ok) hr.ok ?_
    (fun j hj ↦ (ht ⟨j, hj.trans_eq hc.eval⟩).1), ?_⟩
  · intro j hj k hk
    exact (hs ⟨j, hj.trans_eq hc.eval⟩ ⟨k, hk.trans (hj.trans_eq hc.eval)⟩).1
  exact ArrayNames.uniform_eval e (dist x) r (D.refined Ω i) (D.refined Ω i y)
    hc.eval (fun j ↦ (h j).eval) hr.eval (fun j k _ ↦ (hs j k).2) (fun j ↦ (ht j).2)

/-- The counted sites are exactly those used in population ratios. -/
theorem sites_cast (hx : Reads u m z s b A (e.symm x).val) (hr : Reads u m z s b rad r) :
    Reads u m z s b (sites A rad).cast (pop x r) :=
  let h := sites_spec ctx hd hx hr
  ⟨⟨h.ok, trivial⟩, congrArg Nat.cast h.eval⟩

/-- Cast the raw count into the real bank. -/
theorem raw_cast (hR : Reads u m z s b R run.val) (hI : Reads u m z s b I i.val)
    (hx : Reads u m z s b A (e.symm x).val) (hr : Reads u m z s b rad r) :
    Reads u m z s b (raw R I A rad).cast (count (D.raw Ω i) x r) :=
  let h := raw_spec ctx hd hR hI hx hr
  ⟨⟨h.ok, trivial⟩, congrArg Nat.cast h.eval⟩

/-- Cast the refined count into the real bank. -/
theorem refined_cast (hR : Reads u m z s b R run.val) (hI : Reads u m z s b I i.val)
    (hx : Reads u m z s b A (e.symm x).val) (hr : Reads u m z s b rad r) :
    Reads u m z s b (refined R I A rad).cast (count (D.refined Ω i) x r) :=
  let h := refined_spec ctx hd hR hI hx hr
  ⟨⟨h.ok, trivial⟩, congrArg Nat.cast h.eval⟩

end OnlineMetricMatching.PathAllocation.ArrayPopulation
