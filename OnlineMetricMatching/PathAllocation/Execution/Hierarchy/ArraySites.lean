module

public import OnlineMetricMatching.PathAllocation.Execution.Hierarchy.ArraySitesOrder
public import OnlineMetricMatching.PathAllocation.Execution.Expressions.ArrayExpr

/-!
# Recovering distinct sites from the copy metric

`isRep` tests for earlier copies at distance zero. Counting successful tests
gives `siteCount` and the rank of any representative. To convert in either
direction, scan the representatives for a specified rank or location.

Each specification pairs `Expr.ok` with exact evaluation, for any memory and
any surrounding loop variables. The common bound `budget` covers metric
addresses and scan lengths. Scratch placement remains the caller's choice.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArraySites

open LocalArrays Finset
open LocalArrays.Expr (idx lit ifLE indicator sumN)

variable {S X : Type} [Fintype S] [MetricSpace X] {v : S → X}
  {f : S ≃ Fin (Fintype.card S)} {Γ : Scope} {u : Input} {a : Mem}
  {z : Γ.Val} {s b : ℕ}

/-- The part of the input used here. No requirements on requests or the cache. -/
structure Describes (u : Input) (v : S → X) (f : S ≃ Fin (Fintype.card S)) : Prop where
  copies : u.m = Fintype.card S
  bound : u.m ≤ u.k
  metric : ∀ i j, u.metric ((f i).val * u.m + (f j).val) = dist (v i) (v j)

/-- Allow a unit literal even if there are no copies. -/
def budget (k : ℕ) : ℕ := k * k + 1

theorem budget_poly : RunningTime.RAM.Poly budget :=
  .add (.mul .input .input) (.const 1)

/-- The expression passes the compiler's local checks and returns `y`. -/
structure Reads (u : Input) (a : Mem) {Γ : Scope} (z : Γ.Val) (s b : ℕ)
    {α : Type} [Bank α] (e : Expr Γ α) (y : α) : Prop where
  ok : e.ok u a z s b
  eval : e.eval u a z = y

theorem Reads.outer {e : Expr Γ ℕ} {y : ℕ} (h : Reads u a z s b e y) (n : ℕ) :
    Reads u a (Γ := Γ.indexed) (z, n) s b e.outer y := ⟨h.ok, h.eval⟩

/-- Row-major lookup by two copy numbers. -/
def copyMetric (i j : Expr Γ ℕ) : Expr Γ ℝ := (i.mul Expr.m + j).metric

/-- Test whether two copies occupy the same site. -/
def same (i j : Expr Γ ℕ) : Expr Γ ℕ := indicator (copyMetric i j) (lit 0).cast

/-- A copy represents its site exactly when no earlier copy occupies it. -/
def isRep (i : Expr Γ ℕ) : Expr Γ ℕ := indicator (sumN i (same i.outer idx)) (lit 0)

/-- Scan a prefix for representatives. -/
def countBefore (i : Expr Γ ℕ) : Expr Γ ℕ := sumN i (isRep idx)

/-- The full scan counts distinct sites. -/
def siteCount : Expr Γ ℕ := countBefore Expr.m

variable (d : Describes u v f) (hb : budget u.k ≤ b)
  {i j : Expr Γ ℕ} {c r : S}

include d hb in
theorem copies_le : Fintype.card S ≤ b := by
  rw [← d.copies]
  exact d.bound.trans (le_trans (by unfold budget; nlinarith) hb)

include d hb in
/-- Read a copy distance with the row and column numbers supplied by the caller. -/
theorem copyMetric_spec (hi : Reads u a z s b i (f c).val)
    (hj : Reads u a z s b j (f r).val) :
    Reads u a z s b (copyMetric i j) (dist (v c) (v r)) := by
  have hm := copies_le d hb
  have hi' : i.eval u a z < u.m := by rw [hi.eval, d.copies]; exact (f c).isLt
  have hj' : j.eval u a z < u.m := by rw [hj.eval, d.copies]; exact (f r).isLt
  have len : u.m ≤ b := d.copies.trans_le hm
  have pos : i.eval u a z * u.m + j.eval u a z < u.m * u.m := by
    refine (Nat.add_lt_add_left hj' _).trans_le ?_
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hi'
  have room : u.m * u.m ≤ b :=
    (Nat.mul_le_mul d.bound d.bound).trans ((Nat.le_succ _).trans hb)
  refine ⟨⟨⟨⟨hi.ok, trivial, hi'.le.trans len, len⟩, hj.ok, hj'.le.trans len⟩,
    pos.le.trans room, pos⟩, ?_⟩
  change u.metric (i.eval u a z * u.m + j.eval u a z) = _
  rw [hi.eval, hj.eval, d.metric]

private theorem count_spec {n : ℕ} {term : Expr Γ.indexed ℕ}
    (hi : Reads u a z s b i n) (hn : n ≤ b) (one : 1 ≤ b)
    (p : ℕ → Prop) [DecidablePred p]
    (h : ∀ t < n, Reads u a (Γ := Γ.indexed) (z, t) s b term (if p t then 1 else 0)) :
    Reads u a z s b (sumN i term) ((range n).filter p).card := by
  constructor
  · refine ⟨hi.ok, hi.eval.trans_le hn, fun t ht ↦ ?_⟩
    have ht' := h t (ht.trans_eq hi.eval)
    exact ⟨ht'.ok, ht'.eval.trans_le (by split <;> omega)⟩
  change (∑ t ∈ range (i.eval u a z), term.eval u a (z, t)) = _
  rw [hi.eval, ← Nat.cast_id ((range n).filter p).card, natCast_card_filter]
  exact sum_congr rfl fun t ht ↦ (h t (mem_range.mp ht)).eval

private theorem copy_at {n : ℕ} (hn : n < Fintype.card S) :
    ∃ l : S, (f l).val = n := ⟨f.symm ⟨n, hn⟩, by simp⟩

include d hb in
private theorem same_spec (hi : Reads u a z s b i (f c).val)
    (hj : Reads u a z s b j (f r).val) :
    Reads u a z s b (same i j)
      (if u.metric ((f c).val * u.m + (f r).val) ≤ 0 then 1 else 0) := by
  have h := copyMetric_spec d hb hi hj
  refine ⟨⟨h.ok, ⟨Nat.zero_le _, trivial⟩, fun _ ↦ (Nat.le_add_left 1 _).trans hb,
    fun _ ↦ Nat.zero_le _⟩, ?_⟩
  change (if (copyMetric i j).eval u a z ≤ (↑(0 : ℕ) : ℝ) then 1 else 0) = _
  rw [h.eval, d.metric, Nat.cast_zero]

variable [Fintype X] (hv : Function.Surjective v)

include d in
private theorem no_earlier (c : S) :
    ((range (f c).val).filter (fun n ↦ u.metric ((f c).val * u.m + n) ≤ 0)).card = 0 ↔
      (f c).val ∈ reps f hv := by
  rw [card_eq_zero, filter_eq_empty_iff, mem_reps_iff]
  constructor
  · intro h
    refine le_antisymm (first_le f hv c) (le_of_not_gt fun lt ↦ ?_)
    apply h (mem_range.mpr lt)
    rw [first, d.metric, label_spec f hv, dist_self]
  · intro e n hn
    obtain ⟨r, rfl⟩ := copy_at (f := f) ((mem_range.mp hn).trans (f c).isLt)
    rw [d.metric, dist_le_zero]
    intro h
    exact (not_le_of_gt (mem_range.mp hn)) (e.symm.trans_le (h.symm ▸ first_le f hv r))

include d hb in
/-- The flag is one precisely at the least copy of a site. -/
theorem isRep_spec (hi : Reads u a z s b i (f c).val) :
    Reads u a z s b (isRep i) (if (f c).val ∈ reps f hv then 1 else 0) := by
  have one : 1 ≤ b := (Nat.le_add_left 1 _).trans hb
  have h := count_spec (term := same i.outer idx) hi ((f c).isLt.le.trans (copies_le d hb))
    one (fun n ↦ u.metric ((f c).val * u.m + n) ≤ 0) (by
      intro n hn
      obtain ⟨r, rfl⟩ := copy_at (f := f) (hn.trans (f c).isLt)
      exact same_spec d hb (hi.outer _) (c := c) (r := r) ⟨trivial, rfl⟩)
  refine ⟨⟨h.ok, Nat.zero_le _, fun _ ↦ one, fun _ ↦ Nat.zero_le _⟩, ?_⟩
  change (if (sumN i (same i.outer idx)).eval u a z ≤ 0 then 1 else 0) = _
  simp only [h.eval, Nat.le_zero, no_earlier d hv]

include d hb in
/-- Count representatives in any prefix, including the empty prefix. -/
theorem countBefore_spec {n : ℕ} (hi : Reads u a z s b i n) (hn : n ≤ Fintype.card S) :
    Reads u a z s b (countBefore i) (before f hv n) := by
  refine count_spec hi (hn.trans (copies_le d hb)) ((Nat.le_add_left 1 _).trans hb)
    (· ∈ reps f hv) ?_
  intro t ht
  obtain ⟨l, rfl⟩ := copy_at (f := f) (ht.trans_le hn)
  exact isRep_spec d hb hv (c := l) ⟨trivial, rfl⟩

include d hb hv in
/-- The total needs no assumptions on the initial memory or loop variables. -/
theorem siteCount_spec : Reads u a z s b siteCount (Fintype.card X) := by
  rw [← before_all f hv]
  exact countBefore_spec d hb hv ⟨trivial, d.copies⟩ le_rfl

include d hv in
/-- The site count is a legal loop length within the input size. -/
theorem sites_le : Fintype.card X ≤ u.k :=
  (Fintype.card_le_of_surjective v hv).trans (d.copies.symm.trans_le d.bound)

/-! ## Selecting one representative

Use a sum with one contributing index. Only representatives run the test,
so the test needs a specification just at the first copy of each site.
-/

/-- Contribute the current index on a successful test at a representative. -/
def contribution (test : Expr Γ.indexed ℕ) : Expr Γ.indexed ℕ :=
  ifLE (lit 1) (isRep idx) (ifLE (lit 1) test idx (lit 0)) (lit 0)

/-- Copy number selected by a test that succeeds at exactly one representative. -/
def pick (test : Expr Γ.indexed ℕ) : Expr Γ ℕ := sumN Expr.m (contribution test)

variable {test : Expr Γ.indexed ℕ} {x : X}

private theorem bit (p : Prop) [Decidable p] : 1 ≤ (if p then 1 else 0 : ℕ) ↔ p := by
  split <;> simp_all

include d hb in
private theorem contribution_spec
    (ht : ∀ y, test.ok u a (z, first f hv y) s b ∧
      (1 ≤ test.eval u a (z, first f hv y) ↔ y = x))
    (n : ℕ) (hn : n < Fintype.card S) :
    Reads u a (Γ := Γ.indexed) (z, n) s b (contribution test)
      (if n = first f hv x then n else 0) := by
  have one : 1 ≤ b := (Nat.le_add_left 1 _).trans hb
  have hr : Reads u a (Γ := Γ.indexed) (z, n) s b (isRep idx)
      (if n ∈ reps f hv then 1 else 0) := by
    obtain ⟨l, rfl⟩ := copy_at (f := f) hn
    exact isRep_spec d hb hv (c := l) ⟨trivial, rfl⟩
  have hit : 1 ≤ (isRep (idx (Γ := Γ))).eval u a (z, n) ↔ n ∈ reps f hv := by
    rw [hr.eval]
    exact bit _
  constructor
  · refine ⟨one, hr.ok, fun h ↦ ?_, fun _ ↦ Nat.zero_le _⟩
    obtain ⟨y, _, rfl⟩ := mem_image.mp (hit.mp h)
    exact ⟨one, (ht y).1, fun _ ↦ trivial, fun _ ↦ Nat.zero_le _⟩
  change (if 1 ≤ (isRep (idx (Γ := Γ))).eval u a (z, n) then
    (if 1 ≤ test.eval u a (z, n) then n else 0) else 0) = _
  rw [if_congr hit rfl rfl]
  split
  next h =>
    obtain ⟨y, _, rfl⟩ := mem_image.mp h
    exact if_congr ((ht y).2.trans (first_injective f hv).eq_iff.symm) rfl rfl
  next h =>
    exact (ite_eq_right (show n ≠ first f hv x from fun e ↦ h (e ▸ first_mem f hv x))).symm

include d hb in
/-- A unique hit among representatives returns its first copy number, even if zero. -/
theorem pick_spec
    (ht : ∀ y, test.ok u a (z, first f hv y) s b ∧
      (1 ≤ test.eval u a (z, first f hv y) ↔ y = x)) :
    Reads u a z s b (pick test) (first f hv x) := by
  have hm := copies_le d hb
  constructor
  · refine ⟨trivial, d.copies.trans_le hm, fun n hn ↦ ?_⟩
    have lt : n < Fintype.card S := lt_of_lt_of_eq hn d.copies
    have h := contribution_spec d hb hv ht n lt
    exact ⟨h.ok, h.eval.trans_le (by split <;> omega)⟩
  change (∑ n ∈ range u.m, (contribution test).eval u a (z, n)) = _
  rw [d.copies]
  have h : first f hv x ∈ range (Fintype.card S) := mem_range.mpr (first_lt f hv x)
  rw [sum_eq_single_of_mem _ h, (contribution_spec d hb hv ht _ (first_lt f hv x)).eval,
    ite_eq_left rfl]
  intro n hn ne
  rw [(contribution_spec d hb hv ht n (mem_range.mp hn)).eval, ite_eq_right ne]

/-- Test the current representative's rank against a supplied site index. -/
def atRank (j : Expr Γ ℕ) : Expr Γ.indexed ℕ :=
  ifLE (countBefore idx) j.outer (indicator j.outer (countBefore idx)) (lit 0)

/-- From a site index to its representative copy number. -/
def repCopy (j : Expr Γ ℕ) : Expr Γ ℕ := pick (atRank j)

/-- From any copy to the index of its site. -/
def siteIndex (i : Expr Γ ℕ) : Expr Γ ℕ := countBefore (pick (same idx i.outer))

/-- Distance in site coordinates. -/
def siteMetric (i j : Expr Γ ℕ) : Expr Γ ℝ := copyMetric (repCopy i) (repCopy j)

include d hb in
/-- The selected copy has the site's least input number. -/
theorem repCopy_spec {l : Fin (Fintype.card X)} (hj : Reads u a z s b j l.val) :
    Reads u a z s b (repCopy j) (first f hv (enum f hv l)) := by
  apply pick_spec d hb hv
  intro y
  have h : Reads u a (Γ := Γ.indexed) (z, first f hv y) s b (countBefore idx)
      (rank f hv y).val :=
    countBefore_spec d hb hv ⟨trivial, rfl⟩ (first_lt f hv y).le
  refine ⟨⟨h.ok, hj.ok, fun _ ↦ ⟨hj.ok, h.ok, fun _ ↦ (Nat.le_add_left 1 _).trans hb,
    fun _ ↦ Nat.zero_le _⟩, fun _ ↦ Nat.zero_le _⟩, ?_⟩
  change 1 ≤ (if (countBefore (idx (Γ := Γ))).eval u a (z, first f hv y) ≤ j.eval u a z
    then (if j.eval u a z ≤ (countBefore (idx (Γ := Γ))).eval u a (z, first f hv y)
      then 1 else 0) else 0) ↔ _
  rw [h.eval, hj.eval, ← (rank_bijective f hv).injective.eq_iff, rank_enum, Fin.ext_iff]
  split_ifs <;> omega

include d hb in
/-- The site index is independent of which copy at the site was supplied. -/
theorem siteIndex_spec (hi : Reads u a z s b i (f c).val) :
    Reads u a z s b (siteIndex i) (site f hv c).val := by
  apply countBefore_spec d hb hv _ (first_lt f hv (v c)).le
  apply pick_spec d hb hv
  intro y
  have h := same_spec d hb (i := idx) (c := label f hv y) (r := c)
    ⟨trivial, rfl⟩ (hi.outer (first f hv y))
  refine ⟨h.ok, ?_⟩
  rw [h.eval, d.metric, label_spec f hv, bit, dist_le_zero]

include d hb in
/-- The lookup returns the exact distance between the enumerated sites. -/
theorem siteMetric_spec {l t : Fin (Fintype.card X)}
    (hi : Reads u a z s b i l.val) (hj : Reads u a z s b j t.val) :
    Reads u a z s b (siteMetric i j) (dist (enum f hv l) (enum f hv t)) := by
  have h := copyMetric_spec d hb (c := label f hv (enum f hv l)) (r := label f hv (enum f hv t))
    (repCopy_spec d hb hv hi) (repCopy_spec d hb hv hj)
  rwa [label_spec f hv, label_spec f hv] at h

include d hb in
/-- A chronological request may be represented by any copy at the requested site. -/
theorem request_spec {n : ℕ} (hi : Reads u a z s b i n) (hn : n < u.n) (hn' : n ≤ b)
    (hx : ∃ c, v c = x ∧ u.request n = (f c).val) :
    Reads u a z s b (siteIndex i.request) (rank f hv x).val := by
  obtain ⟨c, rfl, hc⟩ := hx
  apply siteIndex_spec d hb hv (c := c)
  exact ⟨⟨hi.ok, hi.eval.trans_le hn', hi.eval.trans_lt hn⟩,
    (congrArg u.request hi.eval).trans hc⟩

end OnlineMetricMatching.PathAllocation.ArraySites
