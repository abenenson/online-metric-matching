module

public import OnlineMetricMatching.PathAllocation.Service.BatchedPolicy
public import OnlineMetricMatching.PathAllocation.Rounding.SampleLevels
public import OnlineMetricMatching.PathAllocation.Charge.Sampling.SampleRow
public import OnlineMetricMatching.PathAllocation.Transfer.TapePolicyIdeal

/-!
# Sampling a hierarchy and an ensemble row

`rule` uses the two coordinates of one seed. The controller sees only the hierarchy.
`Comparisons` concerns its chronological trace, before sampling the ensemble row.
The endpoint charges use physical distances, while service is priced on leaves.
-/

@[expose] public section
noncomputable section

namespace OnlineMetricMatching.PathAllocation.SamplePrimitive

open Finset
open scoped BigOperators
open Transport (newest repeatUnits)
open SampleTree (H depth)

variable {X S : Type} [Fintype X] [DecidableEq X] [Nonempty X] [Fintype S] {k : ℕ}
    (D : SiteMetric X) (v : S → X) (f : S ≃ Fin (Fintype.card S))
    (sites : Fin (Fintype.card X) ≃ X)
    (g : Tape X (topLevel k + 1) → BatchedGame X (X × ℝ) (k^24) (k^8))

/-- A certificate for each actual run of the controller. Only the first block of
`card S` arrivals has mark restrictions. Each charge is repeated once per unit. -/
def Comparisons [MetricSpace X] : Prop :=
  letI : ScanOrder X := ⟨_, sites.symm⟩
  ∀ (ω : Tape X (topLevel k + 1)) (u : ℕ → X × ℝ),
    (∀ i, i < Fintype.card S → 1 / (k : ℝ) ≤ (u i).2 ∧ (u i).2 ≤ (k : ℝ)^4) →
    ∀ b : Fin (Fintype.card S) → S, Function.Injective b →
    ∃ err p pooled charge : ℕ → ℝ,
      ((g ω).trace v u).Comparison (H D ω).leafMetric.dist (k^24)
        (Fintype.card S * k^8) (repeatUnits (k^8) (Prod.fst ∘ u)) err p pooled
        (∑ t ∈ range (Fintype.card S * k^8), repeatUnits (k^8) charge t) ∧
      (∀ t, t < Fintype.card S * k^8 → err t ≤ 100 / (k : ℝ)^16) ∧
      ∀ i : Fin (Fintype.card S), charge i.val ≤
        SampleRow.charge D ω k (depth k) (u i.val).1 (u i.val).2 (v (b i)) + 1 / (k : ℝ)^20

variable [DecidableEq S]

theorem rowCount (k : ℕ) : k^32 = k^24 * k^8 := pow_add k 24 8

/-- The site and copy enumerations determine every scan, independently of the row. -/
def rule (sample : TapePolicy.Seed X k) : Rule (X × ℝ) S :=
  letI : ScanOrder X := ⟨_, sites.symm⟩
  letI : ScanOrder S := ⟨_, f⟩
  letI := (H D sample.2).leafMetric
  ((g sample.2).policy v Prod.fst).row ((H D sample.2).levels sites.symm)
    (Fin.cast (rowCount k) sample.1)

/-- Conditional lottery given the hierarchy. -/
def ensemble (ω : Tape X (topLevel k + 1)) : Algorithm (X × ℝ) S :=
  letI : ScanOrder X := ⟨_, sites.symm⟩
  letI : ScanOrder S := ⟨_, f⟩
  letI := (H D ω).leafMetric
  (g ω).lottery v Prod.fst ((H D ω).levels sites.symm)

private theorem split_mean {Ω : Type} [Fintype Ω] {a b : ℕ} (h : a = b)
    (m : Ω → Fin b → ℝ) :
    (𝔼 z : Fin a × Ω, m z.2 (Fin.cast h z.1)) =
      𝔼 ω, ∑ i, (b : ℝ)⁻¹ * m ω i := by
  subst b
  have split : (𝔼 z : Fin a × Ω, m z.2 z.1) = 𝔼 i, 𝔼 ω, m ω i :=
    expect_product univ univ (fun z ↦ m z.2 z.1)
  change (𝔼 z : Fin a × Ω, m z.2 z.1) = _
  rw [split, expect_comm]
  refine expect_congr rfl fun ω _ ↦ ?_
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, div_eq_inv_mul, mul_sum]

/-- Integrate the row coordinate first, without changing the uniform seed law. -/
theorem mean (hk : 1 ≤ k) (F : Rule (X × ℝ) S → ℝ) :
    (TapePolicy.ideal hk (rule D v f sites g)).mean F =
      𝔼 ω, (ensemble D v f sites g ω).mean F := by
  let : NeZero k := ⟨Nat.ne_of_gt hk⟩
  cases Subsingleton.elim (Classical.typeDecidableEq X) (inferInstance : DecidableEq X)
  classical
  refine (TwoPass.mean_uniform (rule D v f sites g) F).trans ?_
  exact split_mean (rowCount k) (fun ω i ↦ F ((ensemble D v f sites g ω).draw i))

private theorem overhead {n m : ℕ} (hk : 1 ≤ k) (hn : n ≤ k) (hm : m ≤ k)
    (err : ℕ → ℝ) (he : ∀ t, t < n * k^8 → err t ≤ 100 / (k : ℝ)^16) :
    (2 * ∑ t ∈ range (n * k^8), err t + 3 * m * (64/3 * (k : ℝ)^2)) /
      ((k^8 : ℕ) : ℝ) ≤ 264 := by
  have h : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hm' : (m : ℝ) ≤ k := by exact_mod_cast hm
  have hn' : ((n * k^8 : ℕ) : ℝ) ≤ (k : ℝ)^16 := by
    rw [Nat.cast_mul, Nat.cast_pow]
    calc
      _ ≤ (k : ℝ) * k^8 := by gcongr
      _ = (k : ℝ)^9 := by ring
      _ ≤ _ := pow_le_pow_right₀ h (by decide)
  have hs : ∑ t ∈ range (n * k^8), err t ≤ 100 := by
    refine (sum_le_card_nsmul _ _ _ (fun t ht ↦ he t (mem_range.mp ht))).trans ?_
    rw [card_range, nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm]
    gcongr
  rw [Nat.cast_pow, div_le_iff₀ (by positivity)]
  have hd : (m : ℝ) * (k : ℝ)^2 ≤ (k : ℝ)^8 := by
    calc
      _ ≤ (k : ℝ) * (k : ℝ)^2 := by gcongr
      _ = (k : ℝ)^3 := by ring
      _ ≤ _ := pow_le_pow_right₀ h (by decide)
  linarith only [hs, hd, one_le_pow₀ (n := 8) h]

private theorem charges {n : ℕ} (hk : 1 ≤ k) (hn : n ≤ k) (charge : ℕ → ℝ)
    (q : Fin n → ℝ) (hc : ∀ i : Fin n, charge i.val ≤ q i.rev + 1 / (k : ℝ)^20) :
    ∑ i ∈ range n, charge i ≤ (∑ i, q i) + 1 := by
  rw [← Transport.sum_newest]
  have h : (1 : ℝ) ≤ k := by exact_mod_cast hk
  calc
    _ ≤ ∑ i, (q i + 1 / (k : ℝ)^20) := by
      refine sum_le_sum fun i _ ↦ ?_
      simpa only [newest, Fin.rev_rev] using hc i.rev
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← mul_div_assoc, mul_one, add_le_add_iff_left, div_le_iff₀ (by positivity), one_mul]
      exact (show (n : ℝ) ≤ k by exact_mod_cast hn).trans (le_self_pow₀ h (by decide))

variable [MetricSpace X] (hd : ∀ a b, dist a b = (D.dist a b : ℝ))
    (hb : ∀ a b, D.dist a b ≤ k^2) (hk : 1 ≤ k)
    (hs : Fintype.card S ≤ k) (hc : Fintype.card X ≤ k)
    (h : Comparisons D v sites g)

include hd hb hk hs hc h in
/-- Pay for one fixed tree, with the comparison in newest-first order.
The ensemble contributes a factor nine and the physical distance a factor two. -/
theorem fixed (ω : Tape X (topLevel k + 1)) (x : Fin (Fintype.card S) → X)
    (r : Fin (Fintype.card S) → ℝ) (hr : TwoPass.Valid k r)
    (b : Fin (Fintype.card S) → S) (hi : Function.Injective b) :
    (ensemble D v f sites g ω).mean (fun w ↦ cost v x (w.run (TwoPass.marked x r) le_rfl)) ≤
      4788 + 36 * ∑ i, SampleRow.charge D ω k (depth k) (x i) (r i) (v (b i)) := by
  let : ScanOrder X := ⟨_, sites.symm⟩
  let : ScanOrder S := ⟨_, f⟩
  let u := BatchedGame.pad (TwoPass.marked x r) (Classical.arbitrary X, 0)
  have hu : newest (Fintype.card S) u = TwoPass.marked x r := BatchedGame.newest_pad _ _
  have atRow (i : Fin (Fintype.card S)) : u i.val = (x i.rev, r i.rev) := by
    simp [u, BatchedGame.pad, TwoPass.marked]
  have valid (i : ℕ) (hi : i < Fintype.card S) :
      1 / (k : ℝ) ≤ (u i).2 ∧ (u i).2 ≤ (k : ℝ)^4 := by
    rw [atRow ⟨i, hi⟩]
    exact hr _
  obtain ⟨err, p, pooled, charge, comp, he, hq⟩ :=
    h ω u valid (b ∘ Fin.rev) (hi.comp Fin.rev_injective)
  have hcharge := charges hk hs charge
    (fun i ↦ SampleRow.charge D ω k (depth k) (x i) (r i) (v (b i))) (by
      intro i
      simpa only [atRow, Function.comp_apply] using hq i)
  have herr := overhead hk hs hc err he
  let A := ensemble D v f sites g ω
  let treeCost (w : Rule (X × ℝ) S) :=
    @cost X S _ (H D ω).leafMetric v x (w.run (TwoPass.marked x r) le_rfl)
  have transfer : A.mean (fun w ↦ cost v x (w.run (TwoPass.marked x r) le_rfl)) ≤
      2 * A.mean treeCost := by
    rw [Lottery.mean, Lottery.mean, mul_sum]
    refine sum_le_sum fun i _ ↦ ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (SampleTree.cost_le_tree D hk hb ω hd v x _) (A.nonneg i)
  obtain ⟨hn, hn', hz, hsym, htri, _, hdiam⟩ := SampleTree.geometry D hk hb ω
  have geom : Transport.Geometry (H D ω).leafMetric.dist (64/3 * (k : ℝ)^2) :=
    ⟨hn', hz, hsym, htri, hdiam, hn⟩
  let tree := (H D ω).leafMetric
  have ht := (g ω).expected_cost_of_comparison v Prod.fst ((H D ω).levels sites.symm)
    u geom charge comp
  rw [hu] at ht
  refine transfer.trans ((mul_le_mul_of_nonneg_left ht (by norm_num : (0 : ℝ) ≤ 2)).trans ?_)
  linarith only [hcharge, herr]

/-- A common bound for the additive overhead and the coefficient of the row sum. -/
def constant : ℝ := 36 * SampleRow.constant

theorem constant_pos : 0 < constant := mul_pos (by norm_num) SampleRow.constant_pos

include hd hb hk hs h in
/-- Average over the shared hierarchy after taking the conditional row average.
The fixed comparison is independent of both coordinates. -/
theorem primitive_pow (hv : Function.Surjective v) (e : ℕ) (he : 12 ≤ e) :
    TwoPass.Primitive k e constant v (TapePolicy.ideal hk (rule D v f sites g)) := by
  intro x _ r hr b hi
  have hc := (Fintype.card_le_of_surjective v hv).trans hs
  rw [mean]
  refine (expect_le_expect (s := univ) (fun ω _ ↦
    fixed D v f sites g hd hb hk hs hc h ω x r hr b hi)).trans ?_
  rw [expect_add_distrib, Fintype.expect_const, ← mul_expect]
  have hsum := SampleRow.charge_sum D hd hb hk hc v x r hr b e he
  refine add_le_add ?_ ((mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 36)).trans_eq ?_)
  · norm_num [constant, SampleRow.constant]
  · simp only [constant, mul_assoc]

include hd hb hk hs h in
/-- The marked primitive at power twelve. -/
theorem primitive (hv : Function.Surjective v) :
    TwoPass.Primitive k 12 constant v (TapePolicy.ideal hk (rule D v f sites g)) :=
  primitive_pow D v f sites g hd hb hk hs h hv 12 le_rfl

omit [Fintype X] [DecidableEq X] [Nonempty X] [DecidableEq S] in
/-- Enlarge the coefficient to share a bound with the marker. -/
theorem mono {e : ℕ} {C C' : ℝ} {A : Algorithm (X × ℝ) S}
    (hp : TwoPass.Primitive k e C v A) (hC : C ≤ C') : TwoPass.Primitive k e C' v A := by
  intro x hx r hr b hi
  have hs : 0 ≤ ∑ i, (r i + TwoPass.loss (TwoPass.lengths v x b i) (r i)) := by
    refine sum_nonneg fun i _ ↦ add_nonneg ((by positivity : (0 : ℝ) ≤ 1 / k).trans (hr i).1) ?_
    unfold TwoPass.loss TwoPass.lengths
    exact mul_nonneg dist_nonneg (add_nonneg zero_le_one (le_max_left _ _))
  refine (hp x hx r hr b hi).trans (add_le_add hC ?_)
  have hK : 0 ≤ TwoPass.K k := by unfold TwoPass.K; positivity
  have hL : 0 ≤ TwoPass.L k := by unfold TwoPass.L; positivity
  gcongr

end OnlineMetricMatching.PathAllocation.SamplePrimitive
