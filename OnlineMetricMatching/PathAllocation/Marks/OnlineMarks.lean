module

public import OnlineMetricMatching.PathAllocation.Marks.OnlineMarksLevel
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Online marks for path allocation

`onlineMarks_spec` gives the cost and geometry certificate on chronological histories.
`onlineScale_past` states prefix consistency in newest-first coordinates. Each level
runs independently. A row can fund or receive marks at several levels, so the estimate
retains the level count explicitly. The parameter `K` represents the local logarithm K₀.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation

open Finset

variable {X : Type} [MetricSpace X] {n m : ℕ}

/-- Last exponent, inclusive, in the dyadic scan. -/
def markTop (k : ℕ) : ℕ := Nat.clog 2 (2 * k ^ 3)

theorem markTop_le_iff (k D : ℕ) : markTop k ≤ D ↔ 2 * k ^ 3 ≤ 2 ^ D :=
  Nat.clog_le_iff_le_pow (by decide)

/-- Level-dependent mark resources and the scale charged on each arrival. -/
structure OnlineMarks (x : Fin n → X) (a : Fin n → ℝ) (k : ℕ) (K : ℝ) (D : ℕ)
    (B : Fin (D + 1) → Fin n → Finset (Fin n)) (R : Fin n → ℝ) : Prop where
  level : ∀ l, LevelMarks x a (K⁻¹ ^ 3 * 2 ^ l.val) (K⁻¹ ^ 10 * 2 ^ l.val) (B l)
  floor : ∀ i, (k : ℝ)⁻¹ ≤ R i
  upper : ∀ i, R i ≤ (k : ℝ) ^ 4
  direct : ∀ i, K⁻¹ ^ 6 * a i ≤ R i
  marked : ∀ l i, i ∈ B l i → K⁻¹ ^ 6 * (K⁻¹ ^ 10 * 2 ^ l.val) ≤ R i
  total : (∑ i, R i) ≤ 1 + ((D + 2 : ℝ) * K⁻¹ ^ 6) * ∑ i, a i

/-- The resource test at the time of registration, before testing the resource score. -/
def markEligible (x : Fin n → X) (a : Fin n → ℝ) (K : ℝ) {D : ℕ}
    (B : Fin (D + 1) → Fin n → Finset (Fin n)) (l : Fin (D + 1)) (i j : Fin n) : Prop :=
  if K⁻¹ ^ 10 * 2 ^ l.val ≤ a i then j = i
  else j ∈ B l j ∧ dist (x i) (x j) ≤ K⁻¹ ^ 3 * 2 ^ l.val

section Resources

variable {x : Fin n → X} {a R : Fin n → ℝ} {k D : ℕ} {K : ℝ}
  {B : Fin (D + 1) → Fin n → Finset (Fin n)}

/-- Any spent row can nominate its owner. -/
theorem OnlineMarks.spent_eligible (h : OnlineMarks x a k K D B R)
    {l i j} (hi : i ∈ B l j) : markEligible x a K B l i j := by
  rw [markEligible, ite_eq_right ((h.level l).small hi).2.not_ge]
  exact ⟨(h.level l).self hi, (h.level l).close hi⟩

/-- A single scale covers every eligible level of a resource. -/
theorem OnlineMarks.eligible_le (h : OnlineMarks x a k K D B R)
    {l i j} (hi : markEligible x a K B l i j) :
    K⁻¹ ^ 6 * (K⁻¹ ^ 10 * 2 ^ l.val) ≤ R j := by
  unfold markEligible at hi
  split at hi
  · subst j
    exact le_trans (mul_le_mul_of_nonneg_left ‹_› (by positivity)) (h.direct i)
  · exact h.marked l j hi.1

/-- Registration moves by at most the radius. Any distinct recipient is itself a
small positive marked row, even if the recipient is eligible at other levels. -/
theorem OnlineMarks.eligible_geometry (h : OnlineMarks x a k K D B R) (hK : 0 < K)
    {l i j} (hi : markEligible x a K B l i j) :
    dist (x i) (x j) ≤ K⁻¹ ^ 3 * 2 ^ l.val ∧
      (j ≠ i → j ∈ B l j ∧ 0 < a j ∧ a j < K⁻¹ ^ 10 * 2 ^ l.val) := by
  unfold markEligible at hi
  split at hi
  · subst j
    rw [dist_self]
    exact ⟨by positivity, fun hne ↦ (hne rfl).elim⟩
  · exact ⟨hi.2, fun _ ↦ ⟨hi.1, (h.level l).small hi.1⟩⟩

/-- The scale of an eligible resource covers eight level lengths plus the radius. -/
theorem OnlineMarks.eligible_cover (h : OnlineMarks x a k K D B R) (hK : 3 ≤ K)
    {l i j} (hi : markEligible x a K B l i j) :
    (8 + K⁻¹ ^ 3) * 2 ^ l.val ≤ K ^ 18 * R j := by
  have hp : 0 < K := by linarith
  have he : K⁻¹ ^ 3 ≤ 1 :=
    pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  have hc : 8 + K⁻¹ ^ 3 ≤ K ^ 2 := by nlinarith
  apply le_trans (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (2 : ℝ) ^ l.val))
  apply le_trans _ (mul_le_mul_of_nonneg_left (h.eligible_le hi) (by positivity : 0 ≤ K ^ 18))
  rw [← mul_assoc (K⁻¹ ^ 6), ← pow_add, inv_pow, ← mul_assoc, show 18 = 2 + (6 + 10) by decide,
    pow_add K 2, mul_assoc (K ^ 2), mul_inv_cancel₀ (by positivity), mul_one]

end Resources

variable (k : ℕ) (K : ℝ) (D : ℕ) (a : Fin n → ℝ)
  (B : Fin (D + 1) → Fin n → Finset (Fin n))

/-- Mass threshold at this row if it is a mark, zero otherwise. -/
def markCharge (i : Fin n) (l : Fin (D + 1)) : ℝ :=
  if i ∈ B l i then K⁻¹ ^ 10 * 2 ^ l.val else 0

/-- Take the maximum over all mark levels, the auxiliary distance and the floor. -/
def rowScale (i : Fin n) : ℝ :=
  max (k : ℝ)⁻¹ (K⁻¹ ^ 6 * max (a i) (univ.sup' univ_nonempty (markCharge K D B i)))

private theorem charge_nonneg (i : Fin n) (l : Fin (D + 1)) :
    0 ≤ markCharge K D B i l := by
  unfold markCharge
  split <;> positivity

private theorem rowScale_total (hn : n ≤ k) (hk : 1 ≤ k) (ha : ∀ i, 0 ≤ a i)
    (hB : ∀ l, (∑ i, markCharge K D B i l) ≤ ∑ i, a i) :
    (∑ i, rowScale k K D a B i) ≤ 1 + ((D + 2 : ℝ) * K⁻¹ ^ 6) * ∑ i, a i := by
  have cost : (∑ i, ∑ l, markCharge K D B i l) ≤ (D + 1 : ℝ) * ∑ i, a i := by
    rw [sum_comm]
    exact (sum_le_sum (s := univ) fun l _ ↦ hB l).trans_eq (by simp)
  have floorCost : (n : ℝ) * (k : ℝ)⁻¹ ≤ 1 := by
    have h : (n : ℝ) ≤ k := by exact_mod_cast hn
    exact (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (k : ℝ)⁻¹)).trans_eq
      (mul_inv_cancel₀ (by positivity))
  calc
    _ ≤ ∑ i, ((k : ℝ)⁻¹ + K⁻¹ ^ 6 * (a i + ∑ l, markCharge K D B i l)) := by
      apply sum_le_sum
      intro i _
      apply max_le
      · exact le_add_of_nonneg_right (mul_nonneg (by positivity)
          (add_nonneg (ha i) (sum_nonneg fun l _ ↦ charge_nonneg K D B i l)))
      apply le_add_of_nonneg_of_le (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine max_le (le_add_of_nonneg_right (sum_nonneg fun l _ ↦ charge_nonneg K D B i l))
        (sup'_le _ _ ?_)
      intro l hl
      exact le_add_of_nonneg_of_le (ha i)
        (single_le_sum (fun p _ ↦ charge_nonneg K D B i p) hl)
    _ ≤ 1 + K⁻¹ ^ 6 * ((∑ i, a i) + (D + 1 : ℝ) * ∑ i, a i) := by
      rw [sum_add_distrib, ← mul_sum, sum_add_distrib, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      exact add_le_add floorCost (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl cost) (by positivity))
    _ = _ := by ring

/-- The numerical estimate uses only the per-level certificate. Even the largest funded
threshold is bounded by the total auxiliary cost, independently of the number of levels. -/
theorem rowScale_spec (x : Fin n → X) (hn : n ≤ k) (hk : 1 ≤ k) (hK : 1 ≤ K)
    (ha : ∀ i, 0 ≤ a i) (ha' : ∀ i, a i ≤ (k : ℝ) ^ 2)
    (hB : ∀ l, LevelMarks x a (K⁻¹ ^ 3 * 2 ^ l.val) (K⁻¹ ^ 10 * 2 ^ l.val) (B l)) :
    OnlineMarks x a k K D B (rowScale k K D a B) := by
  have charge : ∀ l, (∑ i, markCharge K D B i l) ≤ ∑ i, a i :=
    fun l ↦ (hB l).charge ha
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have k3 : (∑ i, a i) ≤ (k : ℝ) ^ 3 := by
    calc
      _ ≤ ∑ _i : Fin n, (k : ℝ) ^ 2 := sum_le_sum fun i _ ↦ ha' i
      _ = (n : ℝ) * (k : ℝ) ^ 2 := by simp
      _ ≤ (k : ℝ) * (k : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)
      _ = _ := by ring
  refine ⟨hB, fun _ ↦ le_max_left .., ?_, ?_, ?_, rowScale_total k K D a B hn hk ha charge⟩
  · intro i
    refine max_le ((inv_le_one_of_one_le₀ hk').trans (one_le_pow₀ hk')) ?_
    have hmax : max (a i) (univ.sup' univ_nonempty (markCharge K D B i)) ≤ ∑ j, a j := by
      refine max_le (single_le_sum (fun j _ ↦ ha j) (mem_univ i)) (sup'_le _ _ ?_)
      intro l _
      exact (single_le_sum (fun j _ ↦ charge_nonneg K D B j l) (mem_univ i)).trans (charge l)
    exact (mul_le_mul_of_nonneg_left hmax (by positivity : 0 ≤ K⁻¹ ^ 6)).trans
      ((mul_le_of_le_one_left (sum_nonneg fun j _ ↦ ha j)
        (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hK))).trans
          (k3.trans (pow_le_pow_right₀ hk' (by decide))))
  · intro i
    exact le_max_of_le_right (mul_le_mul_of_nonneg_left (le_max_left ..) (by positivity))
  · intro l i h
    apply le_max_of_le_right
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply le_max_of_le_right
    apply le_sup'_of_le (markCharge K D B i) (mem_univ l)
    simp [markCharge, h]

section Algorithm
variable [Nonempty X]

/-- Each dyadic level uses its own spending state. -/
def onlineBatches (x : Fin n → X) (l : Fin (D + 1)) : Fin n → Finset (Fin n) :=
  levelBatches x a (K⁻¹ ^ 3 * 2 ^ l.val) (K⁻¹ ^ 10 * 2 ^ l.val)

/-- Chronological auxiliary costs. -/
def auxLengths (v : Fin m → X) (x : Fin n → X) (A : Fin n → Fin m) (i : Fin n) : ℝ :=
  dist (x i) (v (A i))

/-- Chronological online scales for the specified auxiliary history. -/
def onlineScale (v : Fin m → X) (x : Fin n → X) (A : Fin n → Fin m) : Fin n → ℝ :=
  rowScale k K D (auxLengths v x A) (onlineBatches K D (auxLengths v x A) x)

/-- The complete certificate for any cutoff, including `D = markTop k`. Auxiliary
injectivity is unnecessary for spending. The distance bound alone suffices. -/
theorem onlineMarks_spec (v : Fin m → X) (x : Fin n → X) (A : Fin n → Fin m)
    (hm : 1 ≤ m) (hmk : m ≤ k) (hn : n ≤ m) (hK : 1 ≤ K)
    (hd : ∀ u w : X, dist u w ≤ (k : ℝ) ^ 2) :
    OnlineMarks x (auxLengths v x A) k K D (onlineBatches K D (auxLengths v x A) x)
      (onlineScale k K D v x A) := by
  have hpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  apply rowScale_spec k K D _ _ x (hn.trans hmk) (hm.trans hmk) hK
    (fun _ ↦ dist_nonneg) (fun _ ↦ hd _ _)
  intro l
  exact levelBatches_spec _ _ _ _ (fun _ ↦ dist_nonneg) (by positivity) (by positivity)

/-- Equal prefixes of possibly different lengths give the same output at the last
common row. No knowledge of the horizon or the future auxiliary labels is needed. -/
theorem onlineScale_congr (v : Fin m → X) {p : ℕ} {x : Fin n → X} {A : Fin n → Fin m}
    {y : Fin p → X} {C : Fin p → Fin m} {j : Fin n} {q : Fin p} (e : j.val = q.val)
    (hx : ∀ i : Fin n, ∀ u : Fin p, i ≤ j → i.val = u.val → x i = y u)
    (hA : ∀ i : Fin n, ∀ u : Fin p, i ≤ j → i.val = u.val → A i = C u) :
    onlineScale k K D v x A j = onlineScale k K D v y C q := by
  have ha (i : Fin n) (u : Fin p) (hi : i ≤ j) (he : i.val = u.val) :
      auxLengths v x A i = auxLengths v y C u := by
    rw [auxLengths, auxLengths, hx i u hi he, hA i u hi he]
  have eq : markCharge K D (onlineBatches K D (auxLengths v x A) x) j =
      markCharge K D (onlineBatches K D (auxLengths v y C) y) q := by
    funext l
    unfold markCharge onlineBatches
    simp only [levelBatches_congr x (auxLengths v x A) (K⁻¹ ^ 3 * 2 ^ l.val)
      (K⁻¹ ^ 10 * 2 ^ l.val) e hx ha]
  unfold onlineScale rowScale
  rw [ha j q le_rfl e, eq]

/-- Read and return the outer library's tuples with the most recent row at zero. -/
def newestScale (v : Fin m → X) (x : Fin n → X) (A : Fin n → Fin m) (i : Fin n) : ℝ :=
  onlineScale k K D v (x ∘ Fin.rev) (A ∘ Fin.rev) i.rev

/-- The tail law in the same form as the library's online rules. -/
theorem onlineScale_past (v : Fin m → X) (x : Fin n → X) (A : Fin n → Fin m)
    (y : X) (C : Fin (n + 1) → Fin m) (hp : Fin.tail C = A) :
    Fin.tail (newestScale k K D v (Fin.cons y x) C) = newestScale k K D v x A := by
  funext i
  change onlineScale k K D v (Fin.cons y x ∘ Fin.rev) (C ∘ Fin.rev) i.succ.rev =
    onlineScale k K D v (x ∘ Fin.rev) (A ∘ Fin.rev) i.rev
  symm
  apply onlineScale_congr
  · rw [Fin.rev_succ]; rfl
  · intro j u _ he
    have hu : u = j.castSucc := Fin.ext he.symm
    simp [hu, Fin.rev_castSucc]
  · intro j u _ he
    have hu : u = j.castSucc := Fin.ext he.symm
    simp only [hu, Function.comp_apply, Fin.rev_castSucc]
    exact (congrFun hp j.rev).symm

end Algorithm

/-- A linear bound on the level count gives the inverse fifth power with the same
constant. Here `D+2` counts the levels and one extra charge for the original lengths. -/
theorem OnlineMarks.total_decay {x : Fin n → X} {a R : Fin n → ℝ} {k D : ℕ} {K c : ℝ}
    {B : Fin (D + 1) → Fin n → Finset (Fin n)} (h : OnlineMarks x a k K D B R)
    (ha : ∀ i, 0 ≤ a i) (hK : 0 < K) (hc : (D + 2 : ℝ) ≤ c * K) :
    (∑ i, R i) ≤ 1 + (c * K⁻¹ ^ 5) * ∑ i, a i := by
  apply h.total.trans
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun i _ ↦ ha i)
  apply (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ K⁻¹ ^ 6)).trans_eq
  rw [pow_succ, mul_comm (K⁻¹ ^ 5), ← mul_assoc, mul_assoc c K, mul_inv_cancel₀ hK.ne',
    mul_one]

/-- The first covering power gives the level-count hypothesis with constant two. -/
theorem markTop_count (hk : 1 ≤ k) (hK : 10 + (Nat.clog 2 (k ^ 2) : ℝ) ≤ K) :
    (markTop k + 2 : ℝ) ≤ 2 * K := by
  let u := Nat.clog 2 (k ^ 2)
  have hu : k ^ 2 ≤ 2 ^ u := Nat.le_pow_clog (by decide) _
  have he : markTop k ≤ 1 + u * 2 := by
    rw [markTop_le_iff, pow_add, pow_one, pow_mul]
    apply Nat.mul_le_mul_left
    calc
      k ^ 3 ≤ k ^ (2 * 2) := Nat.pow_le_pow_right hk (by decide)
      _ = (k ^ 2) ^ 2 := pow_mul ..
      _ ≤ _ := Nat.pow_le_pow_left hu _
  have he' : (markTop k : ℝ) ≤ 1 + (u : ℝ) * 2 := by exact_mod_cast he
  change 10 + (u : ℝ) ≤ K at hK
  linarith

/-- The online estimate with the first covering dyadic power and constant two.
The bound applies to every auxiliary history on normalized sites, including zero cost. -/
theorem onlineMarks_bound [Nonempty X] (v : Fin m → X) (x : Fin n → X)
    (A : Fin n → Fin m) (hm : 1 ≤ m) (hmk : m ≤ k) (hn : n ≤ m)
    (hK : 10 + (Nat.clog 2 (k ^ 2) : ℝ) ≤ K)
    (hd : ∀ u w : X, dist u w ≤ (k : ℝ) ^ 2) :
    OnlineMarks x (auxLengths v x A) k K (markTop k)
      (onlineBatches K (markTop k) (auxLengths v x A) x) (onlineScale k K (markTop k) v x A) ∧
    (∑ i, onlineScale k K (markTop k) v x A i) ≤
      1 + (2 * K⁻¹ ^ 5) * ∑ i, dist (x i) (v (A i)) := by
  have h1 : 1 ≤ K := by linarith [Nat.cast_nonneg (α := ℝ) (Nat.clog 2 (k ^ 2))]
  have h := onlineMarks_spec k K (markTop k) v x A hm hmk hn h1 hd
  exact ⟨h, h.total_decay (fun _ ↦ dist_nonneg) (by linarith)
    (markTop_count k K (hm.trans hmk) hK)⟩

end OnlineMetricMatching.PathAllocation
