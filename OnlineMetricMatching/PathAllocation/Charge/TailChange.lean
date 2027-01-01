module

public import OnlineMetricMatching.PathAllocation.Lift.Concavity

/-!
# Changes of ordered count tails

A unit decrement produces disjoint intervals between the two tail functions.
`tail_change` packs the intervals against either endpoint of the unit interval.
`Coupling.changes` applies the bound to binary entropy and variance.
-/

@[expose] public section
noncomputable section

open Real Finset

namespace OnlineMetricMatching.PathAllocation.RowCharge

/-- Increments decrease as their starting point moves right. -/
def Slides (f : ℝ → ℝ) : Prop :=
  ∀ x y d : ℝ, 0 ≤ x → x ≤ y → 0 ≤ d → y + d ≤ 1 →
    f (y + d) - f y ≤ f (x + d) - f x

theorem entropy_slides : Slides binEntropy := by
  intro x y d hx hxy hd h1
  rcases (show 0 ≤ y + d - x by linarith).eq_or_lt with h | h
  · rw [show d = 0 by linarith]
    simp
  let a := d / (y + d - x)
  let b := (y - x) / (y + d - x)
  have ha : 0 ≤ a := div_nonneg hd h.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hxy) h.le
  have hab : a + b = 1 := by unfold a b; field_simp; ring
  have hcon := strictConcave_binEntropy.concaveOn.2
    (show x ∈ Set.Icc (0 : ℝ) 1 from ⟨hx, by linarith⟩)
    (show y + d ∈ Set.Icc (0 : ℝ) 1 from ⟨by linarith, h1⟩)
  have u := hcon ha hb hab
  have v := hcon hb ha ((add_comm b a).trans hab)
  simp only [smul_eq_mul] at u v
  rw [show a * x + b * (y + d) = y by unfold a b; field_simp; ring] at u
  rw [show b * x + a * (y + d) = x + d by unfold a b; field_simp; ring] at v
  linarith [congrArg (fun z ↦ z * binEntropy x) hab,
    congrArg (fun z ↦ z * binEntropy (y+d)) hab]

private lemma pack {f : ℝ → ℝ} (hs : Slides f) (h0 : f 0 = 0)
    (n : ℕ) (p q : ℕ → ℝ) (hp : p 0 ≤ 1)
    (ho : ∀ i, 0 ≤ q i ∧ q i ≤ p i ∧ p (i+1) ≤ q i) :
    let d := ∑ i ∈ range n, (p i - q i)
    let t := ∑ i ∈ range n, (f (p i) - f (q i))
    0 ≤ d ∧ d ≤ p 0 ∧ t ≤ f d ∧ f (p 0) - f (p 0 - d) ≤ t := by
  induction n generalizing p q with
  | zero => simp [h0, (ho 0).1.trans (ho 0).2.1]
  | succ n ih =>
    obtain ⟨hq,hqp,hn⟩ := ho 0
    obtain ⟨hd,hdp,ht,hl⟩ := ih (fun i ↦ p (i+1)) (fun i ↦ q (i+1))
      (hn.trans (hqp.trans hp)) (fun i ↦ ho (i+1))
    let d := ∑ i ∈ range n, (p (i+1) - q (i+1))
    have hq' : d ≤ q 0 := hdp.trans hn
    dsimp only
    rw [sum_range_succ', sum_range_succ']
    refine ⟨add_nonneg hd (sub_nonneg.mpr hqp), by linarith, ?_, ?_⟩
    · have h := hs d (q 0) (p 0 - q 0) hd hq' (sub_nonneg.mpr hqp) (by linarith)
      rw [add_sub_cancel] at h
      linarith
    · have h := hs (p 1 - d) (q 0 - d) d (sub_nonneg.mpr hdp)
        (sub_le_sub_right hn _) hd (by linarith)
      rw [sub_add_cancel, sub_add_cancel] at h
      rw [show p 0 - (d + (p 0 - q 0)) = q 0 - d by ring]
      linarith

/-- Total signed change in a symmetric concave statistic of the tails. -/
theorem tail_change {f : ℝ → ℝ} (hs : Slides f) (h0 : f 0 = 0)
    (hsym : ∀ x, f (1-x) = f x)
    (n : ℕ) (p q : ℕ → ℝ) (hp : p 0 ≤ 1)
    (ho : ∀ i, 0 ≤ q i ∧ q i ≤ p i ∧ p (i+1) ≤ q i) :
    |(∑ i ∈ range n, f (q i)) - ∑ i ∈ range n, f (p i)| ≤
      f (∑ i ∈ range n, (p i - q i)) := by
  obtain ⟨hd,hp',ht,hl⟩ := pack hs h0 n p q hp ho
  let d := ∑ i ∈ range n, (p i - q i)
  have h := hs (p 0 - d) (1 - d) d (sub_nonneg.mpr hp')
    (sub_le_sub_right hp _) hd (by linarith)
  rw [sub_add_cancel, sub_add_cancel, hsym, show f 1 = 0 by simpa [h0] using hsym 0] at h
  rw [abs_sub_comm, ← sum_sub_distrib]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- A local probability table. The event of decrement has probability `u`. -/
structure Coupling (Ω : Type*) [Fintype Ω] (n : ℕ) (u : ℝ) where
  mass : Ω → ℝ
  nonneg : ∀ a, 0 ≤ mass a
  total : ∑ a, mass a = 1
  pre : Ω → ℕ
  post : Ω → ℕ
  bound : ∀ a, pre a ≤ n
  step : ∀ a, post a ≤ pre a ∧ pre a ≤ post a + 1
  event : ∑ a, (if post a < pre a then mass a else 0) = u

namespace Coupling

variable {Ω : Type*} [Fintype Ω] {n : ℕ} {u : ℝ} (c : Coupling Ω n u)

/-- Tail above threshold i. -/
def tail (N : Ω → ℕ) (i : ℕ) := ∑ a, if i < N a then c.mass a else 0

theorem mean (N : Ω → ℕ) (h : ∀ a, N a ≤ n) :
    ∑ i ∈ range n, c.tail N i = ∑ a, (N a : ℝ) * c.mass a := by
  unfold tail
  rw [sum_comm]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [← sum_filter, show (range n).filter (· < N a) = range (N a) by
    ext i
    simp only [mem_filter, mem_range]
    exact and_iff_right_of_imp fun hi ↦ hi.trans_le (h a)]
  simp

theorem drop :
    ∑ i ∈ range n, (c.tail c.pre i - c.tail c.post i) = u := by
  rw [sum_sub_distrib, c.mean c.pre c.bound, c.mean c.post
    (fun a ↦ (c.step a).1.trans (c.bound a)), ← sum_sub_distrib]
  refine Eq.trans ?_ c.event
  refine sum_congr rfl fun a _ ↦ ?_
  obtain ⟨h,k⟩ := c.step a
  split_ifs with ha
  · rw [show c.pre a = c.post a + 1 by omega, Nat.cast_add, Nat.cast_one]
    ring
  · rw [show c.pre a = c.post a by omega, sub_self]

/-- A terminal whose room is its mean remaining count has at least as much
room before the row. -/
theorem room : (∑ i ∈ range n, c.tail c.post i) ≤ ∑ i ∈ range n, c.tail c.pre i := by
  have h := c.drop
  rw [sum_sub_distrib] at h
  apply sub_nonneg.mp
  rw [h]
  refine le_trans ?_ c.event.le
  exact sum_nonneg fun a _ ↦ by split <;> simp [c.nonneg a]

private lemma change {f : ℝ → ℝ} (hs : Slides f) (h0 : f 0 = 0)
    (hsym : ∀ x, f (1-x) = f x) :
    |(∑ i ∈ range n, f (c.tail c.post i)) - ∑ i ∈ range n, f (c.tail c.pre i)| ≤
      f u := by
  refine (tail_change hs h0 hsym n (c.tail c.pre) (c.tail c.post) ?_ ?_).trans_eq
    (congrArg f c.drop)
  · unfold tail
    exact (sum_le_sum fun a _ ↦ by split <;> simp [c.nonneg a]).trans_eq c.total
  · intro i
    unfold tail
    refine ⟨sum_nonneg fun a _ ↦ by split <;> simp [c.nonneg a],
      sum_le_sum fun a _ ↦ ?_, sum_le_sum fun a _ ↦ ?_⟩
    all_goals
      obtain ⟨h,k⟩ := c.step a
      split_ifs <;> first | exact le_rfl | exact c.nonneg a | omega

/-- The sum of the individual tail variances. -/
def variance (N : Ω → ℕ) := ∑ i ∈ range n, c.tail N i * (1 - c.tail N i)

/-- The sum of the individual binary entropies. -/
def entropy (N : Ω → ℕ) := ∑ i ∈ range n, binEntropy (c.tail N i)

/-- Both changes are bounded with constant one, including deterministic events. -/
theorem changes (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    |c.entropy c.post - c.entropy c.pre| ≤ binEntropy u ∧
    |c.variance c.post - c.variance c.pre| ≤ binEntropy u := by
  refine ⟨c.change entropy_slides binEntropy_zero binEntropy_one_sub, ?_⟩
  refine (c.change (f := fun p ↦ p * (1-p)) ?_ (by simp) (fun x ↦ by ring)).trans ?_
  · intro x y d _ h hd _
    nlinarith
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  apply le_add_of_le_of_nonneg _ (negMulLog_nonneg (sub_nonneg.mpr hu.2)
    (sub_le_self _ hu.1))
  rcases hu.1.eq_or_lt with h|h
  · simp [← h, negMulLog]
  unfold negMulLog
  nlinarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos h) hu.1]

end Coupling
end OnlineMetricMatching.PathAllocation.RowCharge
