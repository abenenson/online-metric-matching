module

public import OnlineMetricMatching.PathAllocation.Execution.Expressions.ArrayFirst
public import OnlineMetricMatching.PathAllocation.Execution.Memory.ArrayLayout
public import OnlineMetricMatching.PathAllocation.Execution.Hierarchy.ArrayMetric
public import OnlineMetricMatching.PathAllocation.Execution.Ensemble.EnsembleLabels

/-!
# Reading labels and reconciling a sampled row

The two counts use opposite orders. Older tokens have larger indices, while
earlier copies have smaller indices. Both scans count equal sites. A separate
forward table lets us compute each entry after the next input swap, even
when the inverse search falls back to its target.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayLabelRead

open LocalArrays Finset ScanOrder
open LocalArrays.Expr (lit idx ifLE sumN)
open ArraySites (Reads siteIndex)
open ArrayLayout (base lookup)

variable {Γ : Scope} {u : Input} {a : Mem} {z : Γ.Val} {s b n : ℕ}
  {N I J K T : Expr Γ ℕ} {L X : Type} [ScanOrder L] [ScanOrder X]

/-- Natural equality tested by comparisons in both directions. -/
def ifEq (i j yes no : Expr Γ ℕ) : Expr Γ ℕ :=
  ifLE i j (ifLE j i yes no) no

private theorem ifEq_spec {i j k t : ℕ}
    (hi : Reads u a z s b I i) (hj : Reads u a z s b J j)
    (hk : Reads u a z s b K k) (ht : Reads u a z s b T t) :
    Reads u a z s b (ifEq I J K T) (if i = j then k else t) := by
  refine ⟨⟨hi.ok, hj.ok, fun _ ↦ ⟨hj.ok, hi.ok, fun _ ↦ hk.ok, fun _ ↦ ht.ok⟩,
    fun _ ↦ ht.ok⟩, ?_⟩
  change (if I.eval u a z ≤ J.eval u a z then
    (if J.eval u a z ≤ I.eval u a z then K.eval u a z else T.eval u a z)
    else T.eval u a z) = _
  rw [hi.eval, hj.eval, hk.eval, ht.eval]
  split_ifs <;> omega

private theorem same_spec {α : Type} [ScanOrder α] [DecidableEq α] {x y : α}
    (one : 1 ≤ b) (hx : Reads u a z s b I (index x).val)
    (hy : Reads u a z s b J (index y).val) :
    Reads u a z s b (ifEq I J (lit 1) (lit 0)) (if x = y then 1 else 0) := by
  simpa only [Fin.val_inj, Equiv.apply_eq_iff_eq] using
    ifEq_spec hx hy (K := lit 1) (k := 1) ⟨one, rfl⟩ (T := lit 0) (t := 0) ⟨Nat.zero_le _, rfl⟩

/-- Indicator for indices in strict order with equal site numbers. -/
def ordered (i j x y : Expr Γ ℕ) : Expr Γ ℕ :=
  ifLE j i (lit 0) (ifEq x y (lit 1) (lit 0))

private theorem ordered_spec [DecidableEq X] {i j : ℕ} {x y : X}
    (one : 1 ≤ b) (hi : Reads u a z s b I i) (hj : Reads u a z s b J j)
    (hx : Reads u a z s b K (index x).val) (hy : Reads u a z s b T (index y).val) :
    Reads u a z s b (ordered I J K T) (if i < j ∧ x = y then 1 else 0) := by
  have h := same_spec one hx hy
  refine ⟨⟨hj.ok, hi.ok, fun _ ↦ Nat.zero_le _, fun _ ↦ h.ok⟩, ?_⟩
  change (if J.eval u a z ≤ I.eval u a z then 0 else
    (ifEq K T (lit 1) (lit 0)).eval u a z) = _
  rw [hj.eval, hi.eval, h.eval]
  rcases lt_or_ge i j with lt | ge
  · simp [lt, lt.not_ge]
  · simp [ge, ge.not_gt]

private theorem count_spec {test : Expr Γ.indexed ℕ} (p : Fin n → Prop) [DecidablePred p]
    (hc : Reads u a z s b N n) (hn : n ≤ b)
    (ht : ∀ i : Fin n, Reads u a (Γ := Γ.indexed) (z, i.val) s b test
      (if p i then 1 else 0)) :
    Reads u a z s b (sumN N test) #{i | p i} := by
  constructor
  · refine ⟨hc.ok, hc.eval.trans_le hn, fun i hi ↦ ?_⟩
    have hni := hi.trans_eq hc.eval
    have h := ht ⟨i, hni⟩
    exact ⟨h.ok, h.eval.trans_le (by split <;> omega)⟩
  change (∑ i ∈ range (N.eval u a z), test.eval u a (z, i)) = _
  rw [hc.eval, ← Fin.sum_univ_eq_sum_range, Finset.card_filter]
  exact sum_congr rfl fun i _ ↦ (ht i).eval

/-- Numbered copies give the site numbers in the same order as the tokens. -/
def Sites (u : Input) (b : ℕ) (v : L → X) : Prop :=
  ∀ {Γ : Scope} {a : Mem} {z : Γ.Val} {s : ℕ} {i : Expr Γ ℕ} {l : L},
    Reads u a z s b i (index l).val → Reads u a z s b (siteIndex i) (index (v l)).val

/-- The metric interface supplies the site reads when its two numberings agree. -/
theorem sites_of_context [Fintype L] [Fintype X] {v : L → X}
    {f : L ≃ Fin (Fintype.card L)} {e : Fin (Fintype.card X) ≃ X}
    {x : Fin n → X} {D : SiteMetric X} (h : ArrayMetric.Context u b v f x e D)
    (copies : ∀ l, (index l).val = (f l).val)
    (sites : ∀ p, (index p).val = (e.symm p).val) : Sites u b v := by
  intro Γ a z s i l hi
  rw [copies] at hi
  rw [sites]
  exact h.label hi

/-- Site numbers of the selected tokens, newest first. -/
def Tokens (u : Input) (a : Mem) (y : Fin n → X) : Prop :=
  ∀ r, entry ℕ a (base u.k 8 + r.val) = (index (y r)).val

/-- Count older tokens of the same site. -/
def earlier (N j : Expr Γ ℕ) : Expr Γ ℕ :=
  sumN N (ordered j.outer idx (lookup ℕ 8 idx) (lookup ℕ 8 j.outer))

/-- Count lower numbered copies of the same site. -/
def rank (i : Expr Γ ℕ) : Expr Γ ℕ :=
  sumN Expr.m (ordered idx i.outer (siteIndex idx) (siteIndex i.outer))

/-- Select the first copy with the requested site and rank. -/
def labels (N fallback j : Expr Γ ℕ) : Expr Γ ℕ :=
  ArrayFirst.first Expr.m fallback
    (ifEq (siteIndex idx) (lookup ℕ 8 j.outer)
      (ifEq (rank idx) (earlier N j).outer (lit 1) (lit 0)) (lit 0))

variable (hb : ArrayLayout.budget u.k ≤ b) (hm : u.m = size (α := L)) (hl : size (α := L) ≤ u.k)

private theorem fits (hb : ArrayLayout.budget u.k ≤ b) {m : ℕ} (h : m ≤ u.k) : m ≤ b :=
  (ArrayLayout.vector_le h).trans (ArrayLayout.W_le hb)

private theorem one_le (hb : ArrayLayout.budget u.k ≤ b) : 1 ≤ b := by
  unfold ArrayLayout.budget at hb
  omega

include hb in
theorem token_spec {y : Fin n → X} {r : Fin n} (hn : n ≤ u.k) (hy : Tokens u a y)
    (hj : Reads u a z s b J r.val) :
    Reads u a z s b (lookup ℕ 8 J) (index (y r)).val := by
  rw [← hy r]
  exact ArrayLayout.lookup_spec ((Nat.zero_lt_of_lt r.isLt).trans_le hn) hb ℕ (by decide) hj
    (r.isLt.trans_le (ArrayLayout.vector_le hn))

section Labels
variable [DecidableEq X] {v : L → X} {y : Fin n → X} {r : Fin n}

include hb in
theorem earlier_spec (hn : n ≤ u.k) (hy : Tokens u a y)
    (hc : Reads u a z s b N n) (hj : Reads u a z s b J r.val) :
    Reads u a z s b (earlier N J) (EnsembleLabels.earlier y r) := by
  refine count_spec _ hc (fits hb hn) ?_
  intro t
  exact ordered_spec (J := idx) (j := t.val) (one_le hb)
    (hj.outer t.val) ⟨trivial, rfl⟩
    (token_spec hb hn hy (J := idx) (r := t) ⟨trivial, rfl⟩) (token_spec hb hn hy (hj.outer t.val))

include hb hm hl in
theorem rank_spec (hv : Sites u b v) {l : L} (hi : Reads u a z s b I (index l).val) :
    Reads u a z s b (rank I) (EnsembleLabels.rank v l) := by
  refine count_spec _ ⟨trivial, hm⟩ (fits hb hl) ?_
  intro t
  have ht : Reads u a (Γ := Γ.indexed) (z, t.val) s b idx (index (index.symm t : L)).val := by
    rw [Equiv.apply_symm_apply]
    exact ⟨trivial, rfl⟩
  exact ordered_spec (I := idx) (i := t.val) (one_le hb)
    ⟨trivial, rfl⟩ (hi.outer t.val) (hv ht) (hv (hi.outer t.val))

include hb hm hl in
/-- No capacity bound is required. On an overfull row the scan can miss. -/
theorem labels_spec (hv : Sites u b v) (hn : n ≤ u.k) (hy : Tokens u a y)
    {fallback : Expr Γ ℕ} {d : L} (hc : Reads u a z s b N n)
    (hd : Reads u a z s b fallback (index d).val) (hj : Reads u a z s b J r.val) :
    Reads u a z s b (labels N fallback J) (index (EnsembleLabels.labels v y d r)).val := by
  let p := fun l ↦ v l = y r ∧ EnsembleLabels.rank v l = EnsembleLabels.earlier y r
  have eq : EnsembleScript.first d p = EnsembleLabels.labels v y d r := by
    rw [EnsembleScript.first, EnsembleScript.scan_eq p (fun l ↦ decide (p l)) (by simp)]
    rfl
  rw [← eq]
  refine ArrayFirst.first_spec d p ⟨trivial, hm⟩ (fits hb hl) hd ?_
  intro l
  have hi : Reads u a (Γ := Γ.indexed) (z, (index l).val) s b idx (index l).val :=
    ⟨trivial, rfl⟩
  have h := ifEq_spec (hv hi) (token_spec hb hn hy (hj.outer _))
    (ifEq_spec (rank_spec hb hm hl hv hi) ((earlier_spec hb hn hy hc hj).outer _)
      (K := lit 1) (k := 1) ⟨one_le hb, rfl⟩
      (T := lit 0) (t := 0) ⟨Nat.zero_le _, rfl⟩)
    (T := lit 0) (t := 0) ⟨Nat.zero_le _, rfl⟩
  simpa only [p, Fin.val_inj, Equiv.apply_eq_iff_eq, ite_and] using h

end Labels

/-- Forward map after processing the older pairs. -/
def Forward (u : Input) (a : Mem) (f : L → L) : Prop :=
  ∀ x, entry ℕ a (base u.k 13 + (index x).val) = (index (f x)).val

/-- Search the forward table for the first preimage, retaining the target on a miss. -/
def inverse (j : Expr Γ ℕ) : Expr Γ ℕ :=
  ArrayFirst.first Expr.m j (ifEq (lookup ℕ 13 idx) j.outer (lit 1) (lit 0))

/-- Exchange two inputs before the forward read. -/
def swap (i j x : Expr Γ ℕ) : Expr Γ ℕ :=
  let c := inverse j
  lookup ℕ 13 (ifEq x i c (ifEq x c i x))

variable {f : L → L} {i j x : L}

include hb hl in
theorem forward_spec (hf : Forward u a f) (hx : Reads u a z s b K (index x).val) :
    Reads u a z s b (lookup ℕ 13 K) (index (f x)).val := by
  rw [← hf x]
  exact ArrayLayout.lookup_spec ((Nat.zero_lt_of_lt (index x).isLt).trans_le hl) hb ℕ
    (by decide) hx ((index x).isLt.trans_le (ArrayLayout.vector_le hl))

variable [DecidableEq L]

include hb hm hl in
theorem inverse_spec (hf : Forward u a f) (hj : Reads u a z s b J (index j).val) :
    Reads u a z s b (inverse J) (index (EnsembleLabels.inverse f j)).val := by
  let p := fun l ↦ f l = j
  have eq : EnsembleScript.first j p = EnsembleLabels.inverse f j := by
    rw [EnsembleScript.first, EnsembleScript.scan_eq p (fun l ↦ decide (p l)) (by simp)]
    rfl
  rw [← eq]
  refine ArrayFirst.first_spec j p ⟨trivial, hm⟩ (fits hb hl) hj ?_
  intro l
  exact same_spec (one_le hb) (forward_spec hb hl hf (K := idx) (x := l) ⟨trivial, rfl⟩)
    (hj.outer (index l).val)

include hb hm hl in
/-- The table need not be a permutation. The fallbacks in the expression and
the mathematical swap agree for every forward map. -/
theorem swap_spec (hf : Forward u a f) (hi : Reads u a z s b I (index i).val)
    (hj : Reads u a z s b J (index j).val) (hx : Reads u a z s b K (index x).val) :
    Reads u a z s b (swap I J K)
      (index (f (if x = i then EnsembleLabels.inverse f j
        else if x = EnsembleLabels.inverse f j then i else x))).val := by
  have hc := inverse_spec hb hm hl hf hj
  apply forward_spec hb hl hf
  have h := ifEq_spec hx hi hc (ifEq_spec hx hc hi hx)
  simp only [Fin.val_inj, Equiv.apply_eq_iff_eq] at h
  split_ifs at * <;> exact h

open EnsembleLabels (remap)

/-- The empty suffix starts with identity, with no token reads. -/
theorem remap_zero (v w : Fin 0 → L) : remap v w = id := rfl

include hb hm hl in
theorem inverse_zero_spec (v w : Fin 0 → L) (hf : Forward u a (remap v w))
    (hj : Reads u a z s b J (index j).val) :
    Reads u a z s b (inverse J) (index j).val := by
  have h := inverse_spec hb hm hl hf hj
  have e : EnsembleLabels.inverse (remap v w) j = j :=
    EnsembleLabels.inverse_eq (Equiv.refl L) j
  rwa [e] at h

/-- Prepending a pair adds one input swap before lookup in the old suffix. -/
theorem remap_push (i j : L) (v w : Fin n → L) (x : L) :
    remap (push i v) (push j w) x =
      let f := remap v w
      let c := EnsembleLabels.inverse f j
      f (if x = i then c else if x = c then i else x) := by
  simp only [remap, EnsembleLabels.buildSwaps, push, Fin.tail_cons, Fin.cons_zero]
  rfl

include hb hm hl in
/-- Every entry of the next table is read using only the processed tails. -/
theorem remap_spec {v w : Fin (n+1) → L}
    (hf : Forward u a (remap (Fin.tail v) (Fin.tail w)))
    (hi : Reads u a z s b I (index (v 0)).val)
    (hj : Reads u a z s b J (index (w 0)).val)
    (hx : Reads u a z s b K (index x).val) :
    Reads u a z s b (swap I J K) (index (remap v w x)).val := by
  obtain ⟨i, v, rfl⟩ := Fin.exists_cons v
  obtain ⟨j, w, rfl⟩ := Fin.exists_cons w
  rw [remap_push]
  exact swap_spec hb hm hl hf hi hj hx

end OnlineMetricMatching.PathAllocation.ArrayLabelRead
