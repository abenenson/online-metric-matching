module

public import OnlineMetricMatching.PathAllocation.Execution.Expressions.ArrayExprSums
public import OnlineMetricMatching.PathAllocation.Charge.Sampling.ReferenceCost
public import OnlineMetricMatching.PathAllocation.Coverage.CoverageGeometry

/-!
# Counting sites and cell names in a closed ball

`distinct` counts a site only if its name has not occurred earlier **inside** the ball.
The inner loop ends at the outer index. Neither the names nor the numbering need
a run-time representation beyond the two supplied equality tests. In particular,
`distinct_eval` applies to raw and refined cells by supplying their respective equality tests.
`uniform` performs the division only when the target name occurs.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayNames

open LocalArrays LocalArrays.Expr Finset
open scoped Classical

variable {Γ : Scope} {u : Input} {a : Mem} {v : Γ.Val} {s b n : ℕ}
    {X V : Type*} [Fintype X]

/-- Evaluate an indexed operand at the inner index, skipping the outer index. -/
def second (x : Expr Γ.indexed ℝ) : Expr Γ.indexed.indexed ℝ where
  eval u a v := x.eval u a (v.1.1, v.2)
  ok u a v := x.ok u a (v.1.1, v.2)
  extra := x.extra
  code p := x.code (p.1.1, p.2)
  spec r := x.spec ⟨r.le, r.base, r.locals.1.1, r.locals.2⟩

/-- A test succeeds exactly at one. Other natural outputs need no bound. -/
def selected (x r : Expr Γ ℝ) (test : Expr Γ ℕ) : Expr Γ ℕ :=
  ifLE x r (ifLE test (lit 1) (indicator (lit 1) test) (lit 0)) (lit 0)

/-- The common scan counts the sites in the ball passing a test. -/
def tally (count : Expr Γ ℕ) (distance : Expr Γ.indexed ℝ) (radius : Expr Γ ℝ)
    (test : Expr Γ.indexed ℕ) : Expr Γ ℕ :=
  sumN count (selected distance radius.outer test)

/-- Number of sites in a closed ball. -/
def sites (count : Expr Γ ℕ) (distance : Expr Γ.indexed ℝ) (radius : Expr Γ ℝ) : Expr Γ ℕ :=
  tally count distance radius (lit 1)

/-- Earlier occurrences of the current name in the ball. -/
def earlier (distance : Expr Γ.indexed ℝ) (radius : Expr Γ ℝ)
    (same : Expr Γ.indexed.indexed ℕ) : Expr Γ.indexed ℕ :=
  tally idx (second distance) radius.outer same

/-- Number of distinct cell names in the ball. -/
def distinct (count : Expr Γ ℕ) (distance : Expr Γ.indexed ℝ) (radius : Expr Γ ℝ)
    (same : Expr Γ.indexed.indexed ℕ) : Expr Γ ℕ :=
  tally count distance radius (indicator (earlier distance radius same) (lit 0))

/-- One if the ball meets the target cell and zero otherwise. -/
def member (count : Expr Γ ℕ) (distance : Expr Γ.indexed ℝ) (radius : Expr Γ ℝ)
    (hit : Expr Γ.indexed ℕ) : Expr Γ ℕ :=
  indicator (lit 1) (tally count distance radius hit)

/-- Uniform weight of the target among names hit by the ball. -/
def uniform (count : Expr Γ ℕ) (distance : Expr Γ.indexed ℝ) (radius : Expr Γ ℝ)
    (same : Expr Γ.indexed.indexed ℕ) (hit : Expr Γ.indexed ℕ) : Expr Γ ℝ :=
  ifLE (lit 1) (member count distance radius hit)
    ((lit 1).cast / (distinct count distance radius same).cast) (lit 0).cast

variable {count : Expr Γ ℕ} {distance : Expr Γ.indexed ℝ} {radius : Expr Γ ℝ}
    {same : Expr Γ.indexed.indexed ℕ} {hit : Expr Γ.indexed ℕ}

private theorem selected_eval (x r : Expr Γ ℝ) (test : Expr Γ ℕ) :
    (selected x r test).eval u a v =
      if x.eval u a v ≤ r.eval u a v ∧ test.eval u a v = 1 then 1 else 0 := by
  change (if x.eval u a v ≤ r.eval u a v then
    if test.eval u a v ≤ 1 then if 1 ≤ test.eval u a v then 1 else 0 else 0 else 0) = _
  by_cases hx : x.eval u a v ≤ r.eval u a v
  · simp only [hx, ite_true, true_and]
    split_ifs <;> omega
  · simp [hx]

private theorem tally_ok (room : 1 ≤ b) (hc : count.ok u a v s b)
    (bound : count.eval u a v ≤ b)
    (hd : ∀ i < count.eval u a v, distance.ok u a (v, i) s b) (hr : radius.ok u a v s b)
    (ht : ∀ i < count.eval u a v, hit.ok u a (v, i) s b) :
    (tally count distance radius hit).ok u a v s b := by
  refine ⟨hc, bound, fun i hi ↦ ⟨?_, ?_⟩⟩
  · have h := ht i hi
    exact ⟨hd i hi, hr, fun _ ↦ ⟨h, room, fun _ ↦
      ⟨room, h, fun _ ↦ room, fun _ ↦ Nat.zero_le _⟩, fun _ ↦ Nat.zero_le _⟩,
      fun _ ↦ Nat.zero_le _⟩
  · erw [selected_eval]
    split
    · exact room
    · exact Nat.zero_le _

/-- The site scan only reads distances in range. -/
theorem sites_ok (room : 1 ≤ b) (hc : count.ok u a v s b) (bound : count.eval u a v ≤ b)
    (hd : ∀ i < count.eval u a v, distance.ok u a (v, i) s b) (hr : radius.ok u a v s b) :
    (sites count distance radius).ok u a v s b :=
  tally_ok (hit := lit 1) room hc bound hd hr fun _ _ ↦ room

/-- Equality is only tested at pairs with the second index strictly smaller. -/
theorem distinct_ok (room : 1 ≤ b) (hc : count.ok u a v s b) (bound : count.eval u a v ≤ b)
    (hd : ∀ i < count.eval u a v, distance.ok u a (v, i) s b) (hr : radius.ok u a v s b)
    (hs : ∀ i < count.eval u a v, ∀ j < i, same.ok u a ((v, i), j) s b) :
    (distinct count distance radius same).ok u a v s b := by
  apply tally_ok (hit := indicator (earlier distance radius same) (lit 0)) room hc bound hd hr
  intro i hi
  have h : (earlier distance radius same).ok u a (v, i) s b :=
    tally_ok (Γ := Γ.indexed) (u := u) (a := a) (count := idx)
      (distance := second distance) (radius := radius.outer)
      (hit := same) (v := (v, i)) room trivial (hi.le.trans bound)
      (fun j hj ↦ hd j (lt_trans hj hi)) hr (hs i hi)
  exact ⟨h, Nat.zero_le _, fun _ ↦ room, fun _ ↦ Nat.zero_le _⟩

/-- Safety of the membership test does not require a bound on the values of `hit`. -/
theorem member_ok (room : 1 ≤ b) (hc : count.ok u a v s b) (bound : count.eval u a v ≤ b)
    (hd : ∀ i < count.eval u a v, distance.ok u a (v, i) s b) (hr : radius.ok u a v s b)
    (ht : ∀ i < count.eval u a v, hit.ok u a (v, i) s b) :
    (member count distance radius hit).ok u a v s b :=
  ⟨room, tally_ok room hc bound hd hr ht, fun _ ↦ room, fun _ ↦ Nat.zero_le _⟩

variable (e : Fin n ≃ X) (d : X → ℝ) (r : ℝ)

private theorem tally_eval (P : X → Prop) [DecidablePred P] (hc : count.eval u a v = n)
    (hd : ∀ i : Fin n, distance.eval u a (v, i.val) = d (e i)) (hr : radius.eval u a v = r)
    (ht : ∀ i : Fin n, hit.eval u a (v, i.val) = 1 ↔ P (e i)) :
    (tally count distance radius hit).eval u a v =
      (univ.filter fun x ↦ d x ≤ r ∧ P x).card := by
  change (∑ i ∈ range (count.eval u a v),
    (selected distance radius.outer hit).eval u a (v, i)) = _
  rw [hc, ← Fin.sum_univ_eq_sum_range]
  let f := fun x ↦ if d x ≤ r ∧ P x then 1 else (0 : ℕ)
  calc
    _ = ∑ i : Fin n, f (e i) := by
      refine sum_congr rfl fun i _ ↦ ?_
      erw [selected_eval]
      change (if distance.eval u a (v, i.val) ≤ radius.eval u a v ∧
        hit.eval u a (v, i.val) = 1 then 1 else 0) = _
      simp only [hd i, hr, ht i, f]
    _ = ∑ x, f x := e.sum_comp f
    _ = _ := by simp [f]

/-- Count all sites within the inclusive radius, in any enumeration. -/
theorem sites_eval (hc : count.eval u a v = n)
    (hd : ∀ i : Fin n, distance.eval u a (v, i.val) = d (e i)) (hr : radius.eval u a v = r) :
    (sites count distance radius).eval u a v = (univ.filter fun x ↦ d x ≤ r).card := by
  simpa [sites] using tally_eval (hit := lit 1) e d r (fun _ ↦ True) hc hd hr
    (fun _ ↦ iff_of_true rfl trivial)

variable (cell : X → V)

omit [Fintype X] in
private theorem earlier_zero (hd : ∀ i : Fin n, distance.eval u a (v, i.val) = d (e i))
    (hr : radius.eval u a v = r)
    (hs : ∀ i j : Fin n, j < i →
      (same.eval u a ((v, i.val), j.val) = 1 ↔ cell (e i) = cell (e j))) (i : Fin n) :
    (earlier distance radius same).eval u a (v, i.val) = 0 ↔
      ∀ y, e.symm y < i → d y ≤ r → cell (e i) ≠ cell y := by
  change (∑ j ∈ range i.val,
    (selected (second distance) radius.outer.outer same).eval u a ((v, i.val), j)) = 0 ↔ _
  rw [sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)]
  have step (j : Fin n) (hj : j < i) :
      (selected (second distance) radius.outer.outer same).eval u a ((v, i.val), j.val) = 0 ↔
        (d (e j) ≤ r → cell (e i) ≠ cell (e j)) := by
    erw [selected_eval]
    change (if distance.eval u a (v, j.val) ≤ radius.eval u a v ∧
      same.eval u a ((v, i.val), j.val) = 1 then 1 else 0) = 0 ↔ _
    simp [hd j, hr, hs i j hj]
  constructor
  · intro h y hy
    simpa using (step (e.symm y) hy).mp (h _ (mem_range.mpr hy))
  intro h j hj
  let k : Fin n := ⟨j, (mem_range.mp hj).trans i.isLt⟩
  exact (step k (mem_range.mp hj)).mpr (h (e k) (by simpa using
    (show k < i from mem_range.mp hj)))

private theorem first_card :
    (univ.filter fun x ↦ d x ≤ r ∧
      ∀ y, e.symm y < e.symm x → d y ≤ r → cell x ≠ cell y).card =
        (ReferenceCost.names d cell r).card := by
  refine card_bij (fun x _ ↦ cell x) (fun x hx ↦
    ReferenceCost.mem_names d cell (mem_filter.mp hx).2.1) ?_ ?_
  · intro x hx y hy h
    obtain ⟨dx, fx⟩ := (mem_filter.mp hx).2
    obtain ⟨dy, fy⟩ := (mem_filter.mp hy).2
    rcases lt_trichotomy (e.symm x) (e.symm y) with lt | eq | gt
    · exact (fy x lt dx h.symm).elim
    · exact e.symm.injective eq
    · exact (fx y gt dy h).elim
  intro z hz
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
  let t := univ.filter fun y ↦ d y ≤ r ∧ cell y = cell x
  have h : x ∈ t := mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2, rfl⟩
  obtain ⟨y, hy, least⟩ := t.exists_min_image e.symm ⟨x, h⟩
  obtain ⟨dy, eq⟩ := (mem_filter.mp hy).2
  refine ⟨y, mem_filter.mpr ⟨mem_univ _, dy, ?_⟩, eq⟩
  intro w lt dw hw
  exact (least w (mem_filter.mpr ⟨mem_univ _, dw, hw.symm.trans eq⟩)).not_gt lt

/-- Use raw equality for raw names and refined equality for refined names. -/
theorem distinct_eval (hc : count.eval u a v = n)
    (hd : ∀ i : Fin n, distance.eval u a (v, i.val) = d (e i)) (hr : radius.eval u a v = r)
    (hs : ∀ i j : Fin n, j < i →
      (same.eval u a ((v, i.val), j.val) = 1 ↔ cell (e i) = cell (e j))) :
    (distinct count distance radius same).eval u a v = (ReferenceCost.names d cell r).card := by
  rw [← first_card e]
  refine tally_eval (hit := indicator (earlier distance radius same) (lit 0)) e d r
    (fun x ↦ ∀ y, e.symm y < e.symm x → d y ≤ r → cell x ≠ cell y) hc hd hr ?_
  intro i
  change (if (earlier distance radius same).eval u a (v, i.val) ≤ 0 then 1 else 0) = 1 ↔ _
  simp [earlier_zero e d r cell hd hr hs]

variable (target : V)

/-- The membership bit tests the image of the ball, even when the ball is empty. -/
theorem member_eval (hc : count.eval u a v = n)
    (hd : ∀ i : Fin n, distance.eval u a (v, i.val) = d (e i)) (hr : radius.eval u a v = r)
    (ht : ∀ i : Fin n, hit.eval u a (v, i.val) = 1 ↔ cell (e i) = target) :
    (member count distance radius hit).eval u a v =
      if target ∈ ReferenceCost.names d cell r then 1 else 0 := by
  change (if 1 ≤ (tally count distance radius hit).eval u a v then 1 else 0) = _
  rw [tally_eval e d r (fun x ↦ cell x = target) hc hd hr ht]
  have h : 0 < (univ.filter fun x ↦ d x ≤ r ∧ cell x = target).card ↔
      target ∈ ReferenceCost.names d cell r := by
    simp [card_pos, Finset.Nonempty, ReferenceCost.names]
  simp only [Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, h]

/-- Evaluate the uniform reference weight, including zero for an absent name. -/
theorem uniform_eval (hc : count.eval u a v = n)
    (hd : ∀ i : Fin n, distance.eval u a (v, i.val) = d (e i)) (hr : radius.eval u a v = r)
    (hs : ∀ i j : Fin n, j < i →
      (same.eval u a ((v, i.val), j.val) = 1 ↔ cell (e i) = cell (e j)))
    (ht : ∀ i : Fin n, hit.eval u a (v, i.val) = 1 ↔ cell (e i) = target) :
    (uniform count distance radius same hit).eval u a v =
      RowCharge.uniform (ReferenceCost.names d cell r) target := by
  change (if 1 ≤ (member count distance radius hit).eval u a v then
    (↑(1 : ℕ) : ℝ) / ↑((distinct count distance radius same).eval u a v) else ↑(0 : ℕ)) = _
  rw [member_eval e d r cell target hc hd hr ht, distinct_eval e d r cell hc hd hr hs]
  by_cases h : target ∈ ReferenceCost.names d cell r <;> simp [h, RowCharge.uniform]

/-- A successful hit witnesses a nonzero denominator on the division branch. -/
theorem uniform_ok (hc : count.eval u a v = n)
    (hd : ∀ i : Fin n, distance.eval u a (v, i.val) = d (e i)) (hr : radius.eval u a v = r)
    (hs : ∀ i j : Fin n, j < i →
      (same.eval u a ((v, i.val), j.val) = 1 ↔ cell (e i) = cell (e j)))
    (ht : ∀ i : Fin n, hit.eval u a (v, i.val) = 1 ↔ cell (e i) = target)
    (room : 1 ≤ b) (oc : count.ok u a v s b) (bound : count.eval u a v ≤ b)
    (od : ∀ i < count.eval u a v, distance.ok u a (v, i) s b) (orad : radius.ok u a v s b)
    (os : ∀ i < count.eval u a v, ∀ j < i, same.ok u a ((v, i), j) s b)
    (ot : ∀ i < count.eval u a v, hit.ok u a (v, i) s b) :
    (uniform count distance radius same hit).ok u a v s b := by
  refine ⟨room, member_ok room oc bound od orad ot, fun h ↦
    ⟨⟨room, trivial⟩, ⟨distinct_ok room oc bound od orad os, trivial⟩, fun _ ↦ ?_⟩,
    fun _ ↦ ⟨Nat.zero_le _, trivial⟩⟩
  change 1 ≤ (member count distance radius hit).eval u a v at h
  rw [member_eval e d r cell target hc hd hr ht] at h
  have hm : target ∈ ReferenceCost.names d cell r := by
    by_contra absent
    simp [absent] at h
  change (↑((distinct count distance radius same).eval u a v) : ℝ) ≠ 0
  rw [distinct_eval e d r cell hc hd hr hs]
  exact_mod_cast (card_pos.mpr ⟨target, hm⟩).ne'

section Metric

variable {Y C : Type} [MetricSpace Y] [Fintype Y] (number : Fin n ≃ Y) (x : Y) (t : ℝ)

/-- Casting the site count gives the original ball population. -/
theorem sites_cast (hc : count.eval u a v = n)
    (hd : ∀ i : Fin n, distance.eval u a (v, i.val) = dist x (number i))
    (hr : radius.eval u a v = t) :
    (sites count distance radius).cast.eval u a v = pop x t :=
  congrArg Nat.cast (sites_eval number (dist x) t hc hd hr)

/-- Casting the name count gives the original cell count for any partition. -/
theorem distinct_cast (label : Y → C) (hc : count.eval u a v = n)
    (hd : ∀ i : Fin n, distance.eval u a (v, i.val) = dist x (number i))
    (hr : radius.eval u a v = t)
    (hs : ∀ i j : Fin n, j < i →
      (same.eval u a ((v, i.val), j.val) = 1 ↔ label (number i) = label (number j))) :
    (distinct count distance radius same).cast.eval u a v = PathAllocation.count label x t :=
  congrArg Nat.cast (distinct_eval number (dist x) t label hc hd hr hs)

end Metric

end OnlineMetricMatching.PathAllocation.ArrayNames
