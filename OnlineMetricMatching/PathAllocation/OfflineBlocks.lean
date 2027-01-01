module

public import Mathlib.Algebra.Order.Archimedean.Basic

public import OnlineMetricMatching.PathAllocation.Marks.OfflineBlocksRemove

/-!
# Existence of a registered permutation layout

`certificate_exists` starts with singleton blocks and descends on a natural number.
A positive block with zero credit either raises a score or loses its start. When
neither step is needed the live credits define the desired partial injection.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.OfflineMarks

open Finset

variable {X : Type} [MetricSpace X] {n k D : ℕ}

variable {x y : Fin n → X} {a : Fin n → ℝ} {π : Equiv.Perm (Fin n)}
variable {K : ℝ} {B : Fin (D + 1) → Fin n → Finset (Fin n)}
  {z : Book n D} {i j : Fin n} {l : Fin (D + 1)}

/-- At most n comparison edges and n auxiliary links can contribute to a walk. -/
theorem budget_le (hn : n ≤ k) (ha : ∀ q, a q = dist (x q) (y q))
    (hd : ∀ u v : X, u ≠ v → dist u v ≤ (k : ℝ) ^ 2)
    (π : Equiv.Perm (Fin n)) (U : Finset (Fin n)) :
    budget x y a π U ≤ 2 * (k : ℝ) ^ 3 := by
  have bound (u v : X) : dist u v ≤ (k : ℝ) ^ 2 := by
    by_cases e : u = v
    · rw [e, dist_self]; positivity
    exact hd u v e
  have sum (f : Fin n → ℝ) (hf : ∀ q, f q ≤ (k : ℝ) ^ 2) (S : Finset (Fin n)) :
      (∑ q ∈ S, f q) ≤ (k : ℝ) ^ 3 := by
    have hs : S.card ≤ k := (card_le_univ S).trans (by simpa using hn)
    calc
      _ ≤ ∑ _q ∈ S, (k : ℝ) ^ 2 := sum_le_sum fun q _ ↦ hf q
      _ = (S.card : ℝ) * (k : ℝ) ^ 2 := by simp
      _ ≤ (k : ℝ) * (k : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity)
      _ = _ := by ring
  rw [budget, two_mul]
  exact add_le_add (sum _ (fun _ ↦ bound _ _) _) (sum _ (fun q ↦ (ha q).le.trans (bound _ _)) _)

/-- A positive block has a dyadic bin inside the supplied scan. -/
theorem Valid.bin (h : Valid x y a π K B z) (hn : n ≤ k)
    (ha : ∀ q, a q = dist (x q) (y q)) (hd : ∀ u v : X, u ≠ v → dist u v ≤ (k : ℝ) ^ 2)
    (hD : markTop k ≤ D) (hw : 0 < z.g.w i) :
    ∃ l : Fin (D + 1), 2 ^ l.val ≤ z.g.w i ∧ z.g.w i < 2 * 2 ^ l.val := by
  obtain ⟨p, lo, up⟩ := exists_nat_pow_near (h.geom.unit i hw) (by norm_num : (1 : ℝ) < 2)
  have cover : 2 * (k : ℝ) ^ 3 ≤ 2 ^ D := by
    exact_mod_cast (markTop_le_iff k D).mp hD
  have cap : z.g.w i ≤ 2 ^ D :=
    (single_le_sum (fun q _ ↦ h.geom.nonneg q) (mem_univ i)).trans
      (h.geom.length.trans ((budget_le hn ha hd π _).trans cover))
  have hp : p ≤ D := (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp (lo.trans cap)
  exact ⟨⟨p, Nat.lt_succ_of_le hp⟩, lo, by simpa [pow_succ'] using up⟩

/-- The measure decreases at every transition, including displacement and discard. -/
theorem finish {R : Fin n → ℝ} (marks : OnlineMarks x a k K D B R)
    (hn : n ≤ k) (ha : ∀ q, a q = dist (x q) (y q))
    (hd : ∀ u v : X, u ≠ v → dist u v ≤ (k : ℝ) ^ 2) (hD : markTop k ≤ D)
    (h : Valid x y a π K B z) :
    ∃ u, Valid x y a π K B u ∧ ∀ i ∈ u.g.U, 0 < u.g.w i → u.c i ≠ 0 := by
  induction z using (measure rank).wf.induction with
  | h z ih =>
    by_cases done : ∀ i ∈ z.g.U, 0 < z.g.w i → z.c i ≠ 0
    · exact ⟨z, h, done⟩
    push Not at done
    obtain ⟨i, hi, hw, ci⟩ := done
    obtain ⟨l, low, high⟩ := h.bin hn ha hd hD hw
    obtain ⟨u, hu, lt⟩ := h.step marks ha hi ci hw low high
    exact ih u lt hu

/-- At termination the live recipients form the required partial injection.
Rows without a live registration use the same level slot for their removal record. -/
def Valid.certificate (h : Valid x y a π K B z)
    (done : ∀ i ∈ z.g.U, 0 < z.g.w i → z.c i ≠ 0) :
    Certificate x y a π K D B where
  U := z.g.U
  p := z.g.p
  w := z.g.w
  level := z.l
  recipient := z.j
  s := z.s
  b := z.g.b
  t := z.g.t
  l := z.l
  fixed := h.geom.fixed
  unused := h.geom.unused
  nonneg := h.geom.nonneg
  length_sum := h.geom.length
  endpoint i hi := by
    obtain ⟨e, f⟩ := h.geom.start i hi
    simpa [e, f] using h.geom.suffix i
  eligible i hi hw := (h.live i (done i hi hw)).2.2.2.2.2
  scale i hi hw := by
    obtain ⟨_, e, lo, up, _⟩ := h.live i (done i hi hw)
    exact ⟨e.ge.trans lo, by rwa [← e]⟩
  inj := by
    intro u hu v hv e
    exact h.inj u v (done u hu.1 hu.2) (done v hv.1 hv.2) e
  score_nonneg := h.score
  score_sum := h.pay.trans ((payment_le h.geom.nonneg h.credit).trans
    (mul_le_mul_of_nonneg_left h.geom.length (by positivity)))
  offset i _ := ⟨h.geom.pos i, h.geom.offset i⟩
  cover i hi := (h.removed i hi).1
  close i _ j _ := h.geom.pair i j
  charge i hi := (h.removed i hi).2

/-- For a full history the two label bijections differ by a permutation π on rows.
Every such comparison admits a registered layout on normalized sites. The proof
requires no lower bound on K beyond the supplied online guarantees. -/
theorem certificate_exists (π : Equiv.Perm (Fin n)) {R : Fin n → ℝ}
    (marks : OnlineMarks x a k K D B R) (hn : n ≤ k)
    (ha : ∀ q, a q = dist (x q) (y q))
    (hd : ∀ u v : X, u ≠ v → 1 ≤ dist u v ∧ dist u v ≤ (k : ℝ) ^ 2)
    (hD : markTop k ≤ D) : Nonempty (Certificate x y a π K D B) := by
  have h : Valid x y a π K B (blank D x y π) :=
    blank_valid (fun u v e ↦ (hd u v e).1)
  obtain ⟨_, hu, done⟩ := finish marks hn ha (fun u v e ↦ (hd u v e).2) hD h
  exact ⟨hu.certificate done⟩

end OnlineMetricMatching.PathAllocation.OfflineMarks
