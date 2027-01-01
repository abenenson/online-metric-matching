module

public import OnlineMetricMatching.PathAllocation.Execution.Expressions.ArrayFirst
public import OnlineMetricMatching.PathAllocation.Solver.GameMinimizer

/-!
# First live minimum

The outer search skips dead candidates. The inner universal test skips dead
competitors. Only a pair of live sites can trigger a score comparison.
`chooseReply_spec` applies the same scan at any point of the sample game.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayFirst

open LocalArrays
open ArraySites (Reads)
open LocalArrays.Expr (lit ifLE indicator)
open ScanOrder (size index)
open scoped Classical

variable {Γ : Scope} {u : Input} {a : Mem} {z : Γ.Val} {s b : ℕ}
  {count : Expr Γ ℕ} {live : Expr Γ.indexed ℕ} {score : Expr Γ.indexed ℝ}

/-- A dead competitor imposes no constraint on the candidate. -/
def compareLive (live : Expr Γ.indexed ℕ) (score : Expr Γ.indexed ℝ) :
    Expr Γ.indexed.indexed ℕ :=
  ifLE (inner live) (lit 0) (lit 1) (indicator score.outer (inner score))

/-- Check liveness before starting the inner loop. -/
def isMinimum (count : Expr Γ ℕ) (live : Expr Γ.indexed ℕ) (score : Expr Γ.indexed ℝ) :
    Expr Γ.indexed ℕ :=
  ifLE live (lit 0) (lit 0) (all count.outer (compareLive live score))

/-- The first site passing every weak comparison wins ties. -/
def minimum (count : Expr Γ ℕ) (live : Expr Γ.indexed ℕ) (score : Expr Γ.indexed ℝ) :
    Expr Γ ℕ :=
  sentinel count (isMinimum count live score)

private theorem skip {flag yes no : Expr Γ ℕ} {v : ℕ}
    (h : Reads u a z s b flag 0) (out : Reads u a z s b yes v) :
    Reads u a z s b (ifLE flag (lit 0) yes no) v := by
  refine ⟨⟨h.ok, Nat.zero_le _, fun _ ↦ out.ok, fun hn ↦ (hn h.eval.le).elim⟩, ?_⟩
  exact (ite_eq_left h.eval.le).trans out.eval

private theorem enter {flag yes no : Expr Γ ℕ} {v : ℕ}
    (h : Reads u a z s b flag 1) (out : Reads u a z s b no v) :
    Reads u a z s b (ifLE flag (lit 0) yes no) v := by
  have gt : ¬ flag.eval u a z ≤ 0 := by rw [h.eval]; decide
  refine ⟨⟨h.ok, Nat.zero_le _, fun le ↦ (gt le).elim, fun _ ↦ out.ok⟩, ?_⟩
  exact (ite_eq_right gt).trans out.eval

variable {X : Type} [ScanOrder X] {S : Finset X} (f : ↥S → ℝ)
  (hl : ∀ x : X, Reads u a (Γ := Γ.indexed) (z, (index x).val) s b live
    (if x ∈ S then 1 else 0))
  (hf : ∀ x : ↥S, Reads u a (Γ := Γ.indexed) (z, (index x.val).val) s b score (f x))

include hl hf in
private theorem compareLive_spec (one : 1 ≤ b) (x : ↥S) (y : X) :
    Reads u a (Γ := Γ.indexed.indexed) ((z, (index x.val).val), (index y).val) s b
      (compareLive live score) (if ∀ hy : y ∈ S, f x ≤ f ⟨y, hy⟩ then 1 else 0) := by
  have h := inner_spec (hl y) (index x.val).val
  by_cases hy : y ∈ S
  · rw [ite_eq_left hy] at h
    apply enter h
    have g := inner_spec (hf ⟨y, hy⟩) (index x.val).val
    refine ⟨⟨(hf x).ok, g.ok, fun _ ↦ one, fun _ ↦ Nat.zero_le _⟩, ?_⟩
    change (if score.eval u a (z, (index x.val).val) ≤ score.eval u a (z, (index y).val)
      then 1 else 0) = _
    rw [(hf x).eval, (hf ⟨y, hy⟩).eval]
    simp [hy]
  rw [ite_eq_right hy] at h
  rw [ite_eq_left (fun hh ↦ (hy hh).elim)]
  exact skip h ⟨one, rfl⟩

include hl hf in
/-- A successful test is exactly a live minimizer, including every tie. -/
theorem isMinimum_spec (hc : Reads u a z s b count (size (α := X)))
    (hb : size (α := X) ≤ b) (x : X) :
    Reads u a (Γ := Γ.indexed) (z, (index x).val) s b (isMinimum count live score)
      (if x ∈ S ∧ ∀ hx : x ∈ S, ∀ t, f ⟨x, hx⟩ ≤ f t then 1 else 0) := by
  have h := hl x
  by_cases hx : x ∈ S
  · rw [ite_eq_left hx] at h
    apply enter h
    have one : 1 ≤ b := (Nat.zero_le _).trans_lt (index x).isLt |>.trans_le hb
    have e : (∀ y, ∀ hy : y ∈ S, f ⟨x, hx⟩ ≤ f ⟨y, hy⟩) ↔
        x ∈ S ∧ ∀ hx : x ∈ S, ∀ t, f ⟨x, hx⟩ ≤ f t :=
      ⟨fun l ↦ ⟨hx, fun _ t ↦ l t t.property⟩, fun l y hy ↦ l.2 hx ⟨y, hy⟩⟩
    simpa only [e] using all_spec (fun y ↦ ∀ hy : y ∈ S, f ⟨x, hx⟩ ≤ f ⟨y, hy⟩)
      (hc.outer (index x).val) hb one
      (compareLive_spec f hl hf one ⟨x, hx⟩)
  rw [ite_eq_right hx] at h
  rw [ite_eq_right (fun q ↦ hx q.1)]
  exact skip h ⟨Nat.zero_le _, rfl⟩

include hl hf in
/-- The nonempty live set supplies a success, so the sentinel cannot escape. -/
theorem minimum_spec (hS : S.Nonempty) (hc : Reads u a z s b count (size (α := X)))
    (hb : size (α := X) ≤ b) :
    Reads u a z s b (minimum count live score)
      (index (pick (SampleGame.Data.exists_live_min hS f)).val).val :=
  sentinel_pick (SampleGame.Data.exists_live_min hS f) hc hb (isMinimum_spec f hl hf hc hb)

variable [Fintype X] [Nonempty X] [MetricSpace X] {R : Type} [Fintype R] {n k : ℕ}

variable (G : SampleGame.Data X R n k) (hS : G.S.Nonempty)
    (γ : ℝ) (j : ℕ) (v : Updates.Point G.I)
    (hc : Reads u a z s b count (size (α := X))) (hb : size (α := X) ≤ b)
    (hLive : ∀ x : X, Reads u a (Γ := Γ.indexed) (z, (index x).val) s b live
      (if x ∈ G.S then 1 else 0))
    (hScore : ∀ x : ↥G.S, Reads u a (Γ := Γ.indexed) (z, (index x.val).val) s b score
      (G.slope (Planes.mix γ v) x))

include hc hb hLive hScore hS

/-- Exact sample-game reply at any input point. Neither the prices of dead
sites nor bounds on any real values are needed. -/
theorem chooseReply_spec :
    Reads u a z s b (minimum count live score) (index (G.chooseReply hS γ j v).val).val :=
  minimum_spec _ hLive hScore hS hc hb

/-- At a specified live site, weak comparisons suffice precisely when all
earlier competitors are strictly worse. -/
theorem chooseReply_reads_iff (x : ↥G.S) :
    Reads u a z s b (minimum count live score) (index x.val).val ↔
      let cost := G.slope (Planes.mix γ v)
      (∀ y, cost x ≤ cost y) ∧ ∀ y : ↥G.S, index y.val < index x.val → cost x < cost y := by
  have h := chooseReply_spec G hS γ 0 v hc hb hLive hScore
  rw [← G.chooseReply_eq_iff hS γ 0 v x]
  refine ⟨fun hx ↦ Subtype.ext (index.injective (Fin.ext (h.eval.symm.trans hx.eval))), ?_⟩
  rintro rfl
  exact h

end OnlineMetricMatching.PathAllocation.ArrayFirst
