module

public import OnlineMetricMatching.PathAllocation.Lift.Concavity

/-!
# Count tails and vertex prices

`LiftTree.tail_change` separates the linear transport of the means from the
adverse change at a parent. `largestExtension` uses the live prices alone.
-/

@[expose] public section
noncomputable section

open Finset Set
open scoped Classical

namespace OnlineMetricMatching.PathAllocation

variable {V N : Type*} [Fintype V] [Fintype N]

/-- Fixed tree and prefix data. The root has no incoming edge or tail requirement.
Distances are explicit so the vertex type needs no ambient metric instance. -/
structure LiftTree (V N : Type*) where
  root : V
  parent : V → V
  len : V → ℝ
  dist : V → V → ℝ
  tail : V → N → ℝ
  mass : ℝ

/-- One-sided form with both vertex orders quantified. -/
def PriceLip (D : V → V → ℝ) (f : V → ℝ) := ∀ x y, f x - f y ≤ D x y

/-- The largest extension of the prices on the nonempty support. -/
def largestExtension (D : V → V → ℝ) (f : V → ℝ) (S : Finset V) (h : S.Nonempty)
    (x : V) := S.inf' h fun y ↦ f y + D x y

omit [Fintype V] in
theorem largestExtension_spec {D : V → V → ℝ} {f : V → ℝ}
    (self : ∀ x, D x x = 0) (tri : ∀ x y z, D x z ≤ D x y + D y z)
    (hf : PriceLip D f) {S : Finset V} (h : S.Nonempty) :
    let g := largestExtension D f S h
    PriceLip D g ∧ f ≤ g ∧ (∀ w ∈ S, g w = f w) ∧
      ∀ p, PriceLip D p → (∀ w ∈ S, p w = f w) → p ≤ g := by
  intro g
  have upper (x y : V) (hy : y ∈ S) : g x ≤ f y + D x y :=
    inf'_le _ hy
  have greatest (p : V → ℝ) (hp : PriceLip D p) (he : ∀ w ∈ S, p w = f w) :
      p ≤ g := by
    intro x
    exact le_inf' _ _ fun y hy ↦ by linarith [hp x y, he y hy]
  have le := greatest f hf fun _ _ ↦ rfl
  refine ⟨?_, le, fun w hw ↦ le_antisymm ?_ (le w), greatest⟩
  · intro x y
    obtain ⟨z, hz, hz'⟩ := exists_mem_eq_inf' h (fun z ↦ f z + D y z)
    change g y = _ at hz'
    linarith [upper x z hz, tri x y z]
  · simpa [self] using upper w w hw

omit [Fintype V] in
theorem priceRange_of_dist {D : V → V → ℝ} {f : V → ℝ} (hf : PriceLip D f)
    {x y : V} {r : ℝ} (hr : 0 < r) (h : D x y ≤ r) (h' : D y x ≤ r) :
    (f x - f y) / r ∈ priceRange := by
  exact ⟨(le_div_iff₀ hr).mpr (by linarith [hf y x]),
    (div_le_iff₀ hr).mpr (by linarith [hf x y])⟩

namespace LiftTree

variable (T : LiftTree V N)

/-- Child vertices of paid tree edges. -/
def edges := univ.erase T.root

/-- Mean count. The root carries the total mass. -/
def mean (v : V) := if v = T.root then T.mass else ∑ i, T.tail v i

/-- Half the expected absolute difference of two independent counts. -/
def variation (v : V) := ∑ i, T.tail v i * (1 - T.tail v i)

/-- Normalized price change from parent to child. -/
def slope (f : V → ℝ) (v : V) := (f v - f (T.parent v)) / T.len v

/-- The contribution of one nonroot vertex to the price value. -/
def term (β l : ℝ) (f : V → ℝ) (v : V) :=
  l * T.len v * (∑ i, tailValue β (T.tail v i, T.slope f v)) -
    (1 - l) * T.len v * T.mean v

/-- Distance and count hypotheses needed on actual edges. -/
structure Valid : Prop where
  self : ∀ x, T.dist x x = 0
  tri : ∀ x y z, T.dist x z ≤ T.dist x y + T.dist y z
  symm : ∀ x y, T.dist x y = T.dist y x
  pos : ∀ v ∈ T.edges, 0 < T.len v
  bound : ∀ v ∈ T.edges, T.dist v (T.parent v) ≤ T.len v
  prob : ∀ v ∈ T.edges, ∀ i, T.tail v i ∈ Icc (0 : ℝ) 1
  mass : 0 ≤ T.mass

variable {T} {v : V} {f g : V → ℝ} {β l : ℝ}

theorem mean_edge (hv : v ∈ T.edges) : T.mean v = ∑ i, T.tail v i :=
  ite_eq_right (mem_erase.mp hv).1

theorem Valid.nonneg (h : T.Valid) (v : V) : 0 ≤ T.mean v := by
  by_cases hv : v = T.root
  · simpa [mean, hv] using h.mass
  · have he : v ∈ T.edges := mem_erase.mpr ⟨hv, mem_univ _⟩
    rw [mean_edge he]
    exact sum_nonneg fun i _ ↦ (h.prob v he i).1

omit [Fintype N] in
theorem Valid.slope (h : T.Valid) (hf : PriceLip T.dist f) (hv : v ∈ T.edges) :
    T.slope f v ∈ priceRange :=
  priceRange_of_dist hf (h.pos v hv) (h.bound v hv)
    ((h.symm _ _).le.trans (h.bound v hv))

private lemma tail_step {s t p r x y : ℝ} (hs : s ∈ priceRange) (ht : t ∈ priceRange)
    (hp : p ∈ Icc (0 : ℝ) 1) (hb : 0 < β)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (he : r * (s - t) = x - y) :
    p * (x - y) - β * (3/2) * (p * (1-p)) * y ≤
      r * (tailValue β (p,s) - tailValue β (p,t)) := by
  obtain ⟨a, ha, e⟩ := tailValue_increment hs ht β p
  rw [e, mul_left_comm r, he]
  have hv := mul_nonneg hp.1 (sub_nonneg.mpr hp.2)
  have ha' : 0 ≤ a := by linarith [ha.1]
  linear_combination mul_nonneg (mul_nonneg (mul_nonneg hb.le ha') hv) hx +
    mul_nonneg (mul_nonneg (mul_nonneg hb.le (sub_nonneg.mpr ha.2)) hv) hy

/-- Only the price rise at the parent can cause a nonlinear loss. -/
theorem tail_change (h : T.Valid) (hv : v ∈ T.edges) (hb : 0 < β) (hl : 0 ≤ l)
    (hf : PriceLip T.dist f) (hg : PriceLip T.dist g) (le : f ≤ g) :
    l * T.mean v * (g - f) v - l * T.mean v * (g - f) (T.parent v) -
      l * (β * (3/2) * T.variation v * (g - f) (T.parent v)) ≤
      T.term β l g v - T.term β l f v := by
  have he : T.len v * (T.slope g v - T.slope f v) =
      (g - f) v - (g - f) (T.parent v) := by
    simp only [slope, Pi.sub_apply, mul_sub, mul_div_cancel₀ _ (h.pos v hv).ne']
    ring
  have hi := sum_le_sum (s := univ) fun i _ ↦
    tail_step (h.slope hg hv) (h.slope hf hv) (h.prob v hv i) hb
      (sub_nonneg.mpr (le v)) (sub_nonneg.mpr (le (T.parent v))) he
  simp only [sum_sub_distrib, ← sum_mul, ← mul_sum] at hi
  simp only [term, mean_edge hv, variation, Pi.sub_apply]
  linear_combination mul_le_mul_of_nonneg_left hi hl

end LiftTree
end OnlineMetricMatching.PathAllocation
