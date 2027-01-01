module

public import OnlineMetricMatching.PathAllocation.Hierarchy.SampleTree
public import OnlineMetricMatching.PathAllocation.Laws.PrefixDataLocal

/-! A common finite table for distance offers. A missing entry has zero weight
and the incoming edge length as its budget. -/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.SampleMenu
open Finset
open scoped Classical BigOperators
open SampleTree (H K budgetTape exponents cellData)
open OfferBudget (level level_pos dyad dyad_pos below radii nearWeight farWeight splitAt)

abbrev B (k : ℕ) := ↥(exponents k)
abbrev Choice (n k : ℕ) := Fin (n+1) × Option (B k)
abbrev Local (n k : ℕ) := Unit ⊕ B k × Choice n k
abbrev O (R : Type) (n k : ℕ) := R × Local n k

def lo {k : ℕ} (a : B k) := dyad a.val

theorem lo_pos {k : ℕ} (a : B k) : 0 < lo a := dyad_pos _

variable {X : Type} [Fintype X] [MetricSpace X] {n : ℕ}
  (D : SiteMetric X) (ω : Tape X (n+1)) (k J : ℕ) (x : X) (i : Fin (n+1))

def quoteAt (w b : ℝ) (p : Prop) : ℝ × ℝ :=
  if p ∧ level i ≤ b then (w,b) else (0,level i)

def near (a : B k) (j : Fin (n+1)) :=
  nearBudget ((budgetTape D (n+1)).raw ω j) (K k) (level j) (lo a) x

def far (j : Fin (n+1)) (r : ℝ) :=
  level j * bits (count ((budgetTape D (n+1)).raw ω j) x (8*r))

def split (r : ℝ) := 1 < count ((budgetTape D (n+1)).refined ω i) x (2*r)

def table (a : B k) : Choice n k → ℝ × ℝ
  | (j, none) => quoteAt i (nearWeight (lo a) (level j)) (near D ω k x a j) (j ∈ below J i)
  | (j, some h) => quoteAt i (farWeight (lo a) (lo h)) (far D ω x j (lo h))
      (j ∈ below J i ∧ h.val ∈ radii (exponents k) (lo a) (level j) ∧ split D ω x i (lo h))

def weight (a : B k) (c : Choice n k) := (table D ω k J x i a c).1
def budget (a : B k) (c : Choice n k) := (table D ω k J x i a c).2

theorem bounds (a : B k) (c : Choice n k) :
    weight D ω k J x i a c ∈ Set.Icc (0 : ℝ) 1 ∧ level i ≤ budget D ω k J x i a c ∧
    (weight D ω k J x i a c = 0 → budget D ω k J x i a c = level i) := by
  have aux (w b : ℝ) (p : Prop) (hw : 0 < w) (hu : w ≤ 1) :
      (quoteAt i w b p).1 ∈ Set.Icc (0 : ℝ) 1 ∧ level i ≤ (quoteAt i w b p).2 ∧
      ((quoteAt i w b p).1 = 0 → (quoteAt i w b p).2 = level i) := by
    unfold quoteAt
    split
    · rename_i h
      exact ⟨⟨hw.le,hu⟩, h.2, fun e => (hw.ne' e).elim⟩
    exact ⟨⟨le_rfl,zero_le_one⟩, le_rfl, fun _ => rfl⟩
  have ha := lo_pos a
  unfold weight budget
  rcases c with ⟨j,_|h⟩
  · have := level_pos j
    exact aux _ _ _ (by unfold nearWeight; positivity) (min_le_left ..)
  · have := lo_pos h
    exact aux _ _ _ (by unfold farWeight; positivity) (min_le_left ..)

theorem weight_nn (a : B k) (c : Choice n k) : 0 ≤ weight D ω k J x i a c :=
  (bounds D ω k J x i a c).1.1

theorem large (a : B k) (c : Choice n k) : level i ≤ budget D ω k J x i a c :=
  (bounds D ω k J x i a c).2.1

/-- Evaluate both sums by the same bijection, once with the first projection
and once with the product of weight and budget. -/
private theorem table_sum (a : B k) (f : ℝ → ℝ → ℝ) (hf : ∀ b, f 0 b = 0) :
    ∑ c, f (weight D ω k J x i a c) (budget D ω k J x i a c) =
    ∑ j ∈ below J i,
      ((if level i ≤ near D ω k x a j then
          f (nearWeight (lo a) (level j)) (near D ω k x a j) else 0) +
        ∑ h ∈ radii (exponents k) (lo a) (level j),
          if level i ≤ far D ω x j (dyad h) then
            f (farWeight (lo a) (dyad h)) (far D ω x j (dyad h)) *
              splitAt (budgetTape D (n+1)) x i (2*dyad h) ω else 0) := by
  rw [Fintype.sum_prod_type, show below J i = univ.filter (· ∈ below J i) by simp, sum_filter]
  apply sum_congr rfl
  intro j _
  rw [Fintype.sum_option]
  by_cases hj : j ∈ below J i
  · rw [ite_eq_left hj]
    congr 1
    · simp only [weight, budget, table, quoteAt, hj, true_and]
      split <;> simp [hf]
    · rw [OfferBudget.radii, sum_filter, ← sum_coe_sort (exponents k)]
      apply sum_congr rfl
      intro h _
      have hm : h.val ∈ radii (exponents k) (lo a) (level j) ↔
          lo a ≤ dyad h.val ∧ dyad h.val < level j / 64 :=
        ⟨fun e => (mem_filter.mp e).2, fun e => mem_filter.mpr ⟨h.property, e⟩⟩
      simp only [weight, budget, table, quoteAt, hj, hm,
        true_and, splitAt, mark, split]
      unfold lo
      by_cases hs : 1 < count ((budgetTape D (n+1)).refined ω i) x (2*dyad h.val)
      · simp only [hs, ↓reduceIte, and_true, mul_one]
        split_ifs <;> first | rfl | exact hf _ | tauto
      · simp [hs, hf]
  · simp [weight, budget, table, quoteAt, hj, hf]

theorem weight_sum (a : B k) :
    ∑ c, weight D ω k J x i a c =
      OfferBudget.menuWeight (budgetTape D (n+1)) x (exponents k) J (K k) (lo a) i ω :=
  table_sum D ω k J x i a (fun w _ => w) (fun _ => rfl)

theorem limit (a : B k) : ∑ c, weight D ω k J x i a c ≤ 5 * J :=
  (weight_sum D ω k J x i a).trans_le
    (OfferBudget.menuWeight_le _ _ _ _ _ (lo_pos a) i ω)

theorem entry_sum (a : B k) :
    ∑ c, weight D ω k J x i a c * budget D ω k J x i a c =
      ∑ j ∈ below J i, OfferBudget.entry (budgetTape D (n+1)) x (exponents k)
        (K k) (lo a) j i ω :=
  table_sum D ω k J x i a (· * ·) zero_mul

theorem total_budget (a : B k) :
    ∑ i, ∑ c, weight D ω k J x i a c * budget D ω k J x i a c =
      OfferBudget.F (budgetTape D (n+1)) x (exponents k) J (K k) (lo a) ω :=
  sum_congr rfl fun i _ => entry_sum D ω k J x i a

end OnlineMetricMatching.PathAllocation.SampleMenu
