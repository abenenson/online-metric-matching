module

public import OnlineMetricMatching.PathAllocation.Transfer.TwoPassScales
public import Mathlib.Algebra.BigOperators.Expect

/-!
# Two independent services on labeled copies

`algorithm` uses the first draw to generate marks and only the second to serve.
`fullPositive` combines the marked primitive (10) with (15) and (16). The
comparison for the second call is chosen inside the first expectation.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.TwoPass

open Finset Function Filter

variable {X S : Type} [Fintype S] {k e n : ℕ} {C : ℝ}

/-- Online deterministic computation from requests and auxiliary labels.
The tail law is needed only on legal simulation histories. -/
structure Marker (X S : Type) [Fintype S] where
  marks : ∀ {n : ℕ}, (Fin n → X) → (Fin n → S) → Fin n → ℝ
  past : ∀ {n : ℕ} (x : Fin n → X) (y : X) (a : Fin (n + 1) → S), Injective a →
    Fin.tail (marks (push y x) a) = marks x (Fin.tail a)

/-- The input to a service call. -/
def marked (x : Fin n → X) (r : Fin n → ℝ) : Fin n → X × ℝ := fun i ↦ (x i, r i)

/-- First call with the smallest admissible mark on every row. -/
def simulation (k : ℕ) (u : Rule (X × ℝ) S) : Rule X S :=
  u.pull fun x ↦ (x, 1 / (k : ℝ))

/-- Feed the marks from the simulation to the actual service. -/
def compose (k : ℕ) (M : Marker X S) (u w : Rule (X × ℝ) S) : Rule X S where
  run x h := w.run (marked x (M.marks x ((simulation k u).run x h))) h
  legal x h := w.legal _ h
  past x y h := by
    let z := marked (push y x) (M.marks (push y x) ((simulation k u).run (push y x) h))
    have he : Fin.tail z =
        marked x (M.marks x ((simulation k u).run x (Nat.le_of_succ_le h))) := by
      have ht := M.past x y _ ((simulation k u).legal (push y x) h)
      rw [(simulation k u).past] at ht
      funext i
      exact Prod.ext rfl (congrFun ht i)
    have hw := w.past (Fin.tail z) (z 0) h
    rw [push, Fin.cons_self_tail, he] at hw
    exact hw

/-- Two independent draws even when the primitive uses a nonuniform lottery. -/
def algorithm (k : ℕ) (M : Marker X S) (p : Algorithm (X × ℝ) S) : Algorithm X S where
  Coin := p.Coin × p.Coin
  prob ij := p.prob ij.1 * p.prob ij.2
  nonneg ij := mul_nonneg (p.nonneg _) (p.nonneg _)
  total := by simp [Fintype.sum_prod_type, ← mul_sum, p.total]
  draw ij := compose k M (p.draw ij.1) (p.draw ij.2)

variable [MetricSpace X] {v : S → X} {p : Algorithm (X × ℝ) S} {M : Marker X S}

/-- Only the second assignment is charged, in the original metric. -/
theorem expected_algorithm (k : ℕ) (M : Marker X S) (p : Algorithm (X × ℝ) S)
    (v : S → X) (x : Fin n → X) (h : n ≤ Fintype.card S) :
    expected v (algorithm k M p) x h =
      p.mean (fun u ↦ p.mean fun w ↦ cost v x ((compose k M u w).run x h)) := by
  change (∑ ij : p.Coin × p.Coin, p.prob ij.1 * p.prob ij.2 *
    cost v x ((compose k M (p.draw ij.1) (p.draw ij.2)).run x h)) = _
  rw [Fintype.sum_prod_type]
  simp only [Lottery.mean, mul_sum, mul_assoc]

section Uniform

open scoped BigOperators
variable {Ω : Type} [Fintype Ω] [Nonempty Ω]

/-- Realize a primitive specified by a rule for each uniform finite tape. -/
def uniformTape (u : Ω → Rule (X × ℝ) S) : Algorithm (X × ℝ) S where
  Coin := Ω
  prob _ := (Fintype.card Ω : ℝ)⁻¹
  nonneg _ := by positivity
  total := by simp [Fintype.card_ne_zero]
  draw := u

omit [MetricSpace X] in
/-- Convert a single service estimate in finite expectation notation. -/
theorem mean_uniform (u : Ω → Rule (X × ℝ) S) (f : Rule (X × ℝ) S → ℝ) :
    (uniformTape u).mean f = 𝔼 i, f (u i) := by
  rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul, mul_sum]
  rfl

/-- With uniform tapes, the second average is over a fresh tape at every
fixed value of the first. -/
theorem expected_uniform (k : ℕ) (M : Marker X S) (u : Ω → Rule (X × ℝ) S)
    (v : S → X) (x : Fin n → X) (h : n ≤ Fintype.card S) :
    expected v (algorithm k M (uniformTape u)) x h =
      𝔼 i, 𝔼 j, cost v x ((compose k M (u i) (u j)).run x h) := by
  simp only [expected_algorithm, mean_uniform]

end Uniform

/-- Distances to the labels of an arbitrary comparison. -/
def lengths (v : S → X) (x : Fin n → X) (a : Fin n → S) (i : Fin n) : ℝ :=
  dist (x i) (v (a i))

/-- Mark range used by the service. -/
def Valid (k : ℕ) (r : Fin n → ℝ) : Prop :=
  ∀ i, 1 / (k : ℝ) ≤ r i ∧ r i ≤ (k : ℝ) ^ 4

/-- Estimate (10) with a common constant bounding the additive and multiplicative
terms. The marks and comparison are fixed before taking this expectation. -/
def Primitive (k e : ℕ) (C : ℝ) (v : S → X) (p : Algorithm (X × ℝ) S) : Prop :=
  ∀ x : Fin (Fintype.card S) → X, 0 < opt v x →
    ∀ r, Valid k r → ∀ b, Injective b →
      p.mean (fun w ↦ cost v x (w.run (marked x r) le_rfl)) ≤
        C + C * K k * L k ^ e * ∑ i, (r i + loss (lengths v x b i) (r i))

/-- Pathwise mark budget (15) and comparison rearrangement (16). No computation
of the rearranged labels is required of the marker. -/
def MarkBounds (k : ℕ) (C : ℝ) (v : S → X) (M : Marker X S) : Prop :=
  ∀ (x : Fin (Fintype.card S) → X) (a : Fin (Fintype.card S) → S), Injective a →
    let r := M.marks x a
    Valid k r ∧ (∑ i, r i) ≤ 1 + C / K₀ k ^ 5 * cost v x a ∧
    ∀ b, Injective b → ∃ c, Injective c ∧ cost v x c ≤ C * cost v x b ∧
      exceptional k (lengths v x c) r ≤ C / K₀ k ^ 3 * cost v x b

/-- Normalized geometry. Integrality is unnecessary for this step. -/
def Geometry (X : Type) [MetricSpace X] (k : ℕ) : Prop :=
  ∀ x y : X, x ≠ y → 1 ≤ dist x y ∧ dist x y ≤ (k : ℝ) ^ 2

lemma Geometry.upper (g : Geometry X k) (x y : X) : dist x y ≤ (k : ℝ) ^ 2 := by
  by_cases h : x = y
  · simp [h]
  exact (g x y h).2

/-- A positive optimum pays at least one nonlocal edge. -/
theorem Geometry.one_le_opt (g : Geometry X k) {x : Fin n → X}
    (h : n ≤ Fintype.card S) (hx : 0 < opt v x) : 1 ≤ opt v x := by
  obtain ⟨b, _, he, _⟩ := exists_optimal v x h
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ v (b i) := by
    by_contra! hl
    rw [← he, cost] at hx
    simp [hl] at hx
  rw [← he]
  exact (g _ _ hi).1.trans (single_le_sum (f := lengths v x b)
    (fun _ _ ↦ dist_nonneg) (mem_univ i))

variable {x : Fin (Fintype.card S) → X}

/-- Simulation at constant marks. The mark sum is m/k, at most one. -/
theorem simulation_bound (hk : 1 ≤ k) (hm : Fintype.card S ≤ k) (g : Geometry X k)
    (hC : 0 ≤ C) (hp : Primitive k e C v p) (hx : 0 < opt v x) :
    p.mean (fun u ↦ cost v x ((simulation k u).run x le_rfl)) ≤
      5 * C * K₀ k ^ 2 * L k ^ e * opt v x := by
  have s := scales hk
  have hK := s.star_one.trans s.star_K
  have h0 := hK.trans s.K_mark
  have hL := s.ell_one.trans s.ell_L
  have hP := g.one_le_opt le_rfl hx
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hr : Valid k (fun _ : Fin (Fintype.card S) ↦ 1 / (k : ℝ)) :=
    fun _ ↦ ⟨le_rfl, (div_le_one_of_le₀ hk' (by positivity)).trans (one_le_pow₀ hk')⟩
  obtain ⟨b, hb, he, _⟩ := exists_optimal v x le_rfl
  have hd : ∑ i, loss (lengths v x b i) (1 / (k : ℝ)) ≤ 3 * K₀ k * opt v x := by
    rw [← he, cost, mul_sum]
    exact sum_le_sum fun i _ ↦ loss_le hk dist_nonneg (g.upper _ _) le_rfl
  have hsum : ∑ _i : Fin (Fintype.card S), 1 / (k : ℝ) ≤ 1 := by
    simpa [div_eq_mul_inv] using
      (div_le_one_of_le₀ (show (Fintype.card S : ℝ) ≤ k by exact_mod_cast hm) (by positivity))
  have hw := one_le_mul_of_one_le_of_one_le h0 hP
  have ht : 1 ≤ K₀ k ^ 2 * L k ^ e * opt v x :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ h0) (one_le_pow₀ hL)) hP
  apply (hp x hx _ hr b hb).trans
  rw [sum_add_distrib]
  calc
    _ ≤ C * (K₀ k ^ 2 * L k ^ e * opt v x) +
        C * K₀ k * L k ^ e * (4 * K₀ k * opt v x) := by
      apply add_le_add (le_mul_of_one_le_right hC ht)
      apply mul_le_mul_of_nonneg_left (show _ ≤ 4 * K₀ k * opt v x by linarith)
        (show 0 ≤ C * K k * L k ^ e by positivity) |>.trans
      gcongr
      exact s.K_mark
    _ = _ := by ring

/-- The mark budget is small in expectation even though it is computed from
the simulation. This is the only use of the large-scale threshold. -/
theorem mark_sum (hk : 1 ≤ k) (hm : Fintype.card S ≤ k) (g : Geometry X k)
    (hC : 0 ≤ C) (hp : Primitive k e C v p) (hM : MarkBounds k C v M)
    (hs : L k ^ e ≤ K₀ k ^ 3) (hx : 0 < opt v x) :
    p.mean (fun u ↦ ∑ i, M.marks x ((simulation k u).run x le_rfl) i) ≤
      (1 + 5 * C * C) * opt v x := by
  have s := scales hk
  have h0 := s.star_one.trans (s.star_K.trans s.K_mark)
  have ht := simulation_bound hk hm g hC hp hx
  apply (p.mono fun u ↦ (hM x _ ((simulation k u).legal x le_rfl)).2.1).trans
  rw [p.add, p.const, p.mul, add_mul, one_mul]
  apply add_le_add (g.one_le_opt le_rfl hx)
  apply (mul_le_mul_of_nonneg_left ht (show 0 ≤ C / K₀ k ^ 5 by positivity)).trans
  calc
    _ = 5 * C * C * opt v x * (L k ^ e / K₀ k ^ 3) := by field_simp
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ hs (by positivity))

/-- Conditional on a first draw, (16) bounds the distance contribution for
one rearranged comparison chosen before the second draw. -/
theorem rearranged_loss (hk : 1 ≤ k) (g : Geometry X k)
    (hC : 0 ≤ C) (hM : MarkBounds k C v M) (hx : 0 < opt v x)
    (a : Fin (Fintype.card S) → S) (ha : Injective a) :
    ∃ c, Injective c ∧ (∑ i, loss (lengths v x c i) (M.marks x a i)) ≤
      75 * C * ell k * opt v x := by
  obtain ⟨b, hb, he, _⟩ := exists_optimal v x le_rfl
  obtain ⟨hr, _, h⟩ := hM x a ha
  obtain ⟨c, hc, ht, hu⟩ := h b hb
  rw [he] at ht hu
  have s := scales hk
  have h0 := s.star_one.trans (s.star_K.trans s.K_mark)
  have hl := s.ell_one
  refine ⟨c, hc, ?_⟩
  apply (loss_sum hk (lengths v x c) (M.marks x a) (fun _ ↦ dist_nonneg)
    (fun _ ↦ g.upper _ _) (fun i ↦ (hr i).1)).trans
  have hrest : 3 * K₀ k * (C / K₀ k ^ 3 * opt v x) ≤ 3 * C * ell k * opt v x := by
    calc
      _ = 3 * C * opt v x / K₀ k ^ 2 := by field_simp
      _ ≤ 3 * C * opt v x := div_le_self (by positivity) (one_le_pow₀ h0)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hl) hx.le
  apply (add_le_add (mul_le_mul_of_nonneg_left ht (show 0 ≤ 72 * ell k by positivity))
    ((mul_le_mul_of_nonneg_left hu (show 0 ≤ 3 * K₀ k by positivity)).trans hrest)).trans
  exact le_of_eq (by ring)

/-- Apply (10) to any comparison chosen after seeing the first draw.
The comparison and marks are independent of the inner draw. -/
theorem conditional (hp : Primitive k e C v p) (hM : MarkBounds k C v M)
    (hx : 0 < opt v x) (u : Rule (X × ℝ) S)
    (c : Fin (Fintype.card S) → S) (hc : Injective c) :
    let r := M.marks x ((simulation k u).run x le_rfl)
    p.mean (fun w ↦ cost v x ((compose k M u w).run x le_rfl)) ≤
      C + C * K k * L k ^ e * ∑ i, (r i + loss (lengths v x c i) (r i)) :=
  hp x hx _ (hM x _ ((simulation k u).legal x le_rfl)).1 c hc

/-- Coefficient after changing both logarithms to natural logarithms. -/
def factor (C : ℝ) (e : ℕ) : ℝ :=
  C + 4 * C * 10 ^ e * (1 + 5 * C * C + 75 * C)

private lemma collect (hk : 1 ≤ k) (hC : 0 ≤ C) {P : ℝ} (hP : 1 ≤ P) :
    C + C * K k * L k ^ e * ((1 + 5 * C * C) * P + 75 * C * ell k * P) ≤
      factor C e * star k * ell k ^ (e + 1) * P := by
  have s := scales hk
  have hK := s.star_one.trans s.star_K
  have hL := s.ell_one.trans s.ell_L
  have hs := s.star_one
  have hl := s.ell_one
  have hu := s.K_mark.trans s.mark_star
  have ht : 1 ≤ star k * ell k ^ (e + 1) * P :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hs (one_le_pow₀ hl)) hP
  calc
    _ ≤ C * (star k * ell k ^ (e + 1) * P) +
        C * (4 * star k) * (10 * ell k) ^ e *
          ((1 + 5 * C * C) * ell k * P + 75 * C * ell k * P) := by
      apply add_le_add (le_mul_of_one_le_right hC ht)
      have hv := s.L_ell
      have hw : 1 + 5 * C * C ≤ (1 + 5 * C * C) * ell k :=
        le_mul_of_one_le_right (by positivity) hl
      gcongr
    _ = _ := by rw [factor, mul_pow, pow_succ]; ring

/-- Full positive-input guarantee from (10), (15) and (16), for any exponent
of the primitive. The threshold depends only on this exponent. -/
theorem fullPositive (hk : 1 ≤ k) (hm : Fintype.card S ≤ k) (g : Geometry X k)
    (hC : 0 ≤ C) (hp : Primitive k e C v p) (hM : MarkBounds k C v M)
    (hs : L k ^ e ≤ K₀ k ^ 3) :
    FullPositive v (algorithm k M p) (factor C e * star k * ell k ^ (e + 1)) := by
  intro x hx
  have s := scales hk
  have hK := s.star_one.trans s.star_K
  have hL := s.ell_one.trans s.ell_L
  have hw : 0 ≤ C * K k * L k ^ e := by positivity
  rw [expected_algorithm]
  have h (u : Rule (X × ℝ) S) :
      p.mean (fun w ↦ cost v x ((compose k M u w).run x le_rfl)) ≤
        C + C * K k * L k ^ e * ((∑ i, M.marks x ((simulation k u).run x le_rfl) i) +
          75 * C * ell k * opt v x) := by
    obtain ⟨c, hc, ht⟩ := rearranged_loss hk g hC hM hx _ ((simulation k u).legal x le_rfl)
    apply (conditional hp hM hx u c hc).trans
    rw [sum_add_distrib]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl ht) hw)
  apply (p.mono h).trans
  rw [p.add, p.const, p.mul, p.add, p.const]
  apply le_trans _ (collect hk hC (g.one_le_opt le_rfl hx))
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (mark_sum hk hm g hC hp hM hs hx) le_rfl) hw)

/-- Specialize the primitive power to twelve. The extra factor comes from
the logarithm on covered rows. -/
theorem target (hk : 1 ≤ k) (hm : Fintype.card S ≤ k) (g : Geometry X k)
    (hC : 0 ≤ C) (hp : Primitive k 12 C v p) (hM : MarkBounds k C v M)
    (hs : L k ^ 12 ≤ K₀ k ^ 3) :
    FullPositive v (algorithm k M p) (factor C 12 * (10 + Real.log k) *
      (1 + Real.log (10 + Real.log k)) ^ logLogPower) :=
  fullPositive hk hm g hC hp hM hs

/-- A deterministic fallback, serving in a fixed order of the labels. -/
def fallback (X S : Type) [Fintype S] : Algorithm X S where
  Coin := Unit
  prob _ := 1
  nonneg _ := zero_le_one
  total := by simp
  draw _ := {
    run := fun {n} _ h i ↦ (Fintype.equivFin S).symm ⟨n - 1 - i.val, by omega⟩
    legal := by
      intro n _ h i j he
      have ht := congrArg Fin.val ((Fintype.equivFin S).symm.injective he)
      dsimp only at ht
      exact Fin.ext (by omega)
    past := by
      intro n _ _ h
      funext i
      apply congrArg (Fintype.equivFin S).symm
      apply Fin.ext
      simp only [Fin.val_succ]
      omega }

/-- Diameter times the number of assignments bounds any full service,
including the empty placement. -/
theorem Geometry.cost_cap {N : ℕ} (g : Geometry X k) (hm : Fintype.card S ≤ k)
    (h : k ≤ N ∨ Fintype.card S = 0) (v : S → X)
    (x : Fin (Fintype.card S) → X) (a : Fin (Fintype.card S) → S) :
    cost v x a ≤ (N : ℝ) ^ 3 := by
  calc
    _ ≤ ∑ _i : Fin (Fintype.card S), (k : ℝ) ^ 2 := sum_le_sum fun _ _ ↦ g.upper _ _
    _ = (Fintype.card S : ℝ) * k ^ 2 := by simp
    _ ≤ _ := by
      rcases h with hk | hz
      · rw [pow_succ' (N : ℝ) 2]
        gcongr
        exact hm.trans hk
      · simp [hz]

/-- Every feasible rule suffices in a bounded initial range. This also covers
the empty placement for any global parameter. -/
theorem initial_range {N : ℕ} (hm : Fintype.card S ≤ k) (g : Geometry X k)
    (h : k ≤ N ∨ Fintype.card S = 0) (v : S → X) (q : Algorithm X S) :
    FullPositive v q ((N : ℝ) ^ 3) := by
  intro x hx
  have hP := g.one_le_opt le_rfl hx
  apply (q.mono fun w ↦ g.cost_cap hm h v x (w.run x le_rfl)).trans
  rw [q.const]
  exact le_mul_of_one_le_right (by positivity) hP

/-- The remaining algorithm inputs on normalized sites. Only sufficiently large
global parameters and nonempty supplies are needed. -/
def Inputs (e : ℕ) (C : ℝ) : Prop :=
  ∀ᶠ k : ℕ in atTop, ∀ (X S : Type) [MetricSpace X] [Finite X] [Fintype S] (v : S → X),
    Surjective v → 1 ≤ Fintype.card S → Fintype.card S ≤ k →
    Geometry X k → (∀ x y : X, x ≠ y → ∃ m : ℕ, dist x y = m) →
    ∃ (p : Algorithm (X × ℝ) S) (M : Marker X S), Primitive k e C v p ∧ MarkBounds k C v M

/-- One constant works for all sizes and all placements. -/
theorem normalized (hC : 0 ≤ C) (h : Inputs e C) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ k : ℕ, 1 ≤ k →
      IntegerNormalized k (D * star k * ell k ^ (e + 1)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h.and (eventually_small e))
  let D := max (factor C e) (max 1 ((N : ℝ) ^ 3))
  have hD : 1 ≤ D := le_max_of_le_right (le_max_left _ _)
  refine ⟨D, hD, ?_⟩
  intro k hk X S _ _ _ v hv hm hd
  have g : Geometry X k := fun x y hn ↦ ⟨(hd x y hn).1, (hd x y hn).2.1⟩
  have hs := (scales hk).star_one
  have hl := (scales hk).ell_one
  by_cases ht : k ≤ N ∨ Fintype.card S = 0
  · refine ⟨fallback X S, ?_⟩
    intro x hx
    apply (initial_range hm g ht v (fallback X S) x hx).trans
    apply mul_le_mul_of_nonneg_right _ hx.le
    calc
      _ ≤ D := le_max_of_le_right (le_max_right _ _)
      _ ≤ D * star k := le_mul_of_one_le_right (by positivity) hs
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl)
  obtain ⟨hi, hsmall⟩ := hN k (by omega)
  obtain ⟨p, M, hp, hM⟩ := hi X S v hv (by omega) hm g (fun x y hn ↦ (hd x y hn).2.2)
  refine ⟨algorithm k M p, ?_⟩
  intro x hx
  apply (fullPositive hk hm g hC hp hM hsmall x hx).trans
  gcongr
  exact le_max_left _ _

/-- Conditional cost theorem with the shared target power. -/
theorem matchingBound (hC : 0 ≤ C) (h : Inputs 12 C) : MatchingBound :=
  matchingBound_of_integer (normalized hC h)

end OnlineMetricMatching.PathAllocation.TwoPass
