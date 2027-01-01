module

public import OnlineMetricMatching.PathAllocation.Execution.Expressions.ArrayExprScales
public import OnlineMetricMatching.PathAllocation.Execution.Hierarchy.ArraySites
public import OnlineMetricMatching.PathAllocation.Hierarchy.RawBallRank
public import OnlineMetricMatching.PathAllocation.Transfer.TwoPass

/-!
# Integer distances in site coordinates

The input table describes the ambient metric. Each lookup takes the ceiling
with a search of length k². The three specifications identify its cast with
the distance in `rounded X hk` without changing the ambient metric instance.

`context` packages the lookups for any integer metric with these distances.
A row r of a newest-first history has chronological address r.rev.val.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayMetric

open LocalArrays
open ArraySites (Reads Describes)

variable {Γ : Scope} {u : Input} {a : Mem} {z : Γ.Val} {s b n : ℕ}

/-- The search uses the global size, even inside a smaller component. -/
def roundUp (d : Expr Γ ℝ) : Expr Γ ℕ := d.ceilUpTo (Expr.k.mul Expr.k)

/-- Distance between two site numbers. -/
def sites (i j : Expr Γ ℕ) : Expr Γ ℕ := roundUp (ArraySites.siteMetric i j)

/-- Distance from a chronological request to a copy number. -/
def requestCopy (i j : Expr Γ ℕ) : Expr Γ ℕ := roundUp (ArraySites.copyMetric i.request j)

/-- Distance between two chronological requests. -/
def requests (i j : Expr Γ ℕ) : Expr Γ ℕ :=
  roundUp (ArraySites.copyMetric i.request j.request)

variable {X S : Type} [Fintype S] {v : S → X} {f : S ≃ Fin (Fintype.card S)}

/-- Interface to the numbered sites. All statements are uniform in the
memory, scratch base and enclosing loops. Consumers need only the integer metric. -/
structure Context [Fintype X] (u : Input) (b : ℕ) (v : S → X)
    (f : S ≃ Fin (Fintype.card S)) (x : Fin n → X)
    (e : Fin (Fintype.card X) ≃ X) (D : SiteMetric X) : Prop where
  budget : ArraySites.budget u.k ≤ b
  sites_le : Fintype.card X ≤ u.k
  dist_le : ∀ p q, D.dist p q ≤ u.k ^ 2
  count : ∀ {Γ : Scope} {a : Mem} {z : Γ.Val} {s : ℕ},
    Reads u a z s b ArraySites.siteCount (Fintype.card X)
  label : ∀ {Γ : Scope} {a : Mem} {z : Γ.Val} {s : ℕ} {j : Expr Γ ℕ} {c : S},
    Reads u a z s b j (f c).val →
    Reads u a z s b (ArraySites.siteIndex j) (e.symm (v c)).val
  request : ∀ {Γ : Scope} {a : Mem} {z : Γ.Val} {s : ℕ} {i : Expr Γ ℕ} {r : Fin n},
    Reads u a z s b i r.rev.val →
    Reads u a z s b (ArraySites.siteIndex i.request) (e.symm (x r)).val
  table : ∀ {Γ : Scope} {a : Mem} {z : Γ.Val} {s : ℕ} {i j : Expr Γ ℕ}
    {l t : Fin (Fintype.card X)}, Reads u a z s b i l.val → Reads u a z s b j t.val →
    Reads u a z s b (sites i j) (D.dist (e l) (e t))
  requestCopy : ∀ {Γ : Scope} {a : Mem} {z : Γ.Val} {s : ℕ} {i j : Expr Γ ℕ}
    {r : Fin n} {c : S}, Reads u a z s b i r.rev.val → Reads u a z s b j (f c).val →
    Reads u a z s b (requestCopy i j) (D.dist (x r) (v c))
  requests : ∀ {Γ : Scope} {a : Mem} {z : Γ.Val} {s : ℕ} {i j : Expr Γ ℕ}
    {r t : Fin n}, Reads u a z s b i r.rev.val → Reads u a z s b j t.rev.val →
    Reads u a z s b (requests i j) (D.dist (x r) (x t))

variable [MetricSpace X]

/-- Exact evaluation in both banks, and a bound for subsequent loops. -/
structure RoundedRead (u : Input) (a : Mem) {Γ : Scope} (z : Γ.Val) (s b : ℕ)
    (i : Expr Γ ℕ) (hk : 1 ≤ u.k) (p q : X) : Prop extends
    Reads u a z s b i ⌈dist p q⌉₊ where
  cast : Reads u a z s b i.cast ((rounded X hk).dist p q)
  bound : i.eval u a z ≤ u.k ^ 2

/-- A request row can name any copy at the requested site. -/
def AtRow (u : Input) (b : ℕ) (v : S → X) (f : S ≃ Fin (Fintype.card S))
    (r : ℕ) (p : X) : Prop :=
  r < u.n ∧ r ≤ b ∧ ∃ c, v c = p ∧ u.request r = (f c).val

variable {i j : Expr Γ ℕ} {p q : X} {r t : ℕ} {c : S}

omit [MetricSpace X] in
/-- Recover the encoded label without fixing a representative in advance. -/
theorem AtRow.read (h : AtRow u b v f r p) (hi : Reads u a z s b i r) :
    ∃ l, v l = p ∧ Reads u a z s b i.request (f l).val := by
  obtain ⟨hr, hb, l, e, hl⟩ := h
  exact ⟨l, e, ⟨hi.ok, hi.eval.trans_le hb, hi.eval.trans_lt hr⟩,
    (congrArg u.request hi.eval).trans hl⟩

variable (hk : 1 ≤ u.k) (g : TwoPass.Geometry X u.k) (hb : ArraySites.budget u.k ≤ b)

include g in
private theorem upper (p q : X) : dist p q ≤ (u.k : ℝ) ^ 2 := by
  by_cases h : p = q
  · simp [h]
  exact (g p q h).2

include g hb in
/-- The ceiling is exact even at the cap and on coincident copies. -/
theorem roundUp_spec {d : Expr Γ ℝ} (hd : Reads u a z s b d (dist p q)) :
    RoundedRead u a z s b (roundUp d) hk p q := by
  have cap : u.k * u.k ≤ b := (Nat.le_succ _).trans hb
  have size : u.k ≤ b := (Nat.le_mul_of_pos_right _ hk).trans cap
  have h := upper g p q
  have len : d.eval u a z ≤ (↑(u.k * u.k) : ℝ) := by
    rw [hd.eval, Nat.cast_mul, ← sq]
    exact h
  have ok : (roundUp d).ok u a z s b :=
    Expr.ceilUpTo_ok d (Expr.k.mul Expr.k) hd.ok ⟨trivial, trivial, size, size⟩ cap
  have eq : (roundUp d).eval u a z = ⌈dist p q⌉₊ :=
    (Expr.ceilUpTo_eval d (Expr.k.mul Expr.k) len).trans (congrArg Nat.ceil hd.eval)
  refine ⟨⟨ok, eq⟩, ⟨⟨ok, trivial⟩, ?_⟩, ?_⟩
  · change ((roundUp d).eval u a z : ℝ) = (⌈min (dist p q) ((u.k : ℝ) ^ 2)⌉₊ : ℝ)
    rw [eq, min_eq_left h]
  rw [eq, Nat.ceil_le, Nat.cast_pow]
  exact h

/-- Use any integer distance function agreeing with the rounded metric. -/
theorem RoundedRead.read {hk : 1 ≤ u.k} (h : RoundedRead u a z s b i hk p q)
    {m : ℕ} (hm : (m : ℝ) = (rounded X hk).dist p q) : Reads u a z s b i m :=
  ⟨h.ok, Nat.cast_injective (R := ℝ) (h.cast.eval.trans hm.symm)⟩

variable (d : Describes u v f)

include g hb d in
/-- Numbered sites use the enumeration by first copy. -/
theorem sites_spec [Fintype X] (hv : Function.Surjective v) {l m : Fin (Fintype.card X)}
    (hi : Reads u a z s b i l.val) (hj : Reads u a z s b j m.val) :
    RoundedRead u a z s b (sites i j) hk (ArraySites.enum f hv l) (ArraySites.enum f hv m) :=
  roundUp_spec hk g hb (ArraySites.siteMetric_spec d hb hv hi hj)

include g hb d in
/-- A request and a given copy can be read directly in copy coordinates. -/
theorem requestCopy_spec (hr : AtRow u b v f r p)
    (hi : Reads u a z s b i r) (hj : Reads u a z s b j (f c).val) :
    RoundedRead u a z s b (requestCopy i j) hk p (v c) := by
  obtain ⟨l, rfl, hl⟩ := hr.read hi
  exact roundUp_spec hk g hb (ArraySites.copyMetric_spec d hb hl hj)

include g hb d in
/-- Both rows may use arbitrary representatives, even at the same site. -/
theorem requests_spec (hr : AtRow u b v f r p) (ht : AtRow u b v f t q)
    (hi : Reads u a z s b i r) (hj : Reads u a z s b j t) :
    RoundedRead u a z s b (requests i j) hk p q := by
  obtain ⟨l, rfl, hl⟩ := ht.read hj
  exact requestCopy_spec hk g hb d hr hi hl

include g hb d in
/-- Construct the complete interface from the ambient table, the request encoding
and pointwise agreement with the rounded metric. -/
theorem context [Fintype X] (hv : Function.Surjective v) {x : Fin n → X}
    (rows : u.n = n) (hn : n ≤ Fintype.card S)
    (input : ∀ r, ∃ c, v c = x r ∧ u.request r.rev.val = (f c).val)
    {D : SiteMetric X} (agree : ∀ p q, (D.dist p q : ℝ) = (rounded X hk).dist p q) :
    Context u b v f x (ArraySites.enum f hv) D := by
  have row (r : Fin n) : AtRow u b v f r.rev.val (x r) :=
    ⟨r.rev.isLt.trans_eq rows.symm, r.rev.isLt.le.trans (hn.trans (ArraySites.copies_le d hb)),
      input r⟩
  refine ⟨hb, ArraySites.sites_le d hv, ?_, ArraySites.siteCount_spec d hb hv,
    fun h ↦ ArraySites.siteIndex_spec d hb hv h, ?_, ?_, ?_, ?_⟩
  · intro p q
    have eq := agree p q
    change (D.dist p q : ℝ) = (⌈min (dist p q) ((u.k : ℝ) ^ 2)⌉₊ : ℝ) at eq
    rw [Nat.cast_inj] at eq
    rw [eq, Nat.ceil_le, Nat.cast_pow]
    exact min_le_right _ _
  · intro Γ a z s i r hi
    exact ArraySites.request_spec d hb hv hi (row r).1 (row r).2.1 (row r).2.2
  · intro Γ a z s i j l m hi hj
    exact (sites_spec hk g hb d hv hi hj).read (agree _ _)
  · intro Γ a z s i j r c hi hj
    exact (requestCopy_spec hk g hb d (row r) hi hj).read (agree _ _)
  · intro Γ a z s i j r t hi hj
    exact (requests_spec hk g hb d (row r) (row t) hi hj).read (agree _ _)

section Bounds

variable [Fintype X] {x : Fin n → X} {e : Fin (Fintype.card X) ≃ X} {D : SiteMetric X}

omit [MetricSpace X] in
/-- The same polynomial budget covers the full range of integer distances. -/
theorem Context.square_le (h : Context u b v f x e D) : u.k ^ 2 ≤ b := by
  rw [sq]
  exact (Nat.le_succ _).trans h.budget

omit [MetricSpace X] in
/-- The site count can serve directly as a loop length. -/
theorem Context.count_le (h : Context u b v f x e D) : Fintype.card X ≤ b :=
  h.sites_le.trans ((Nat.le_self_pow (by decide) _).trans h.square_le)

end Bounds

end OnlineMetricMatching.PathAllocation.ArrayMetric
