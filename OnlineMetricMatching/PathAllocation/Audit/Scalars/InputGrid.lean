module

public import OnlineMetricMatching.PathAllocation.Audit.Scalars.InputGridBasic
public import OnlineMetricMatching.PathAllocation.Audit.Scalars.UpdateBits
public import OnlineMetricMatching.RunningTime.DoublingReplay
public import Mathlib.Data.Finset.NAry

/-!
# One input grid throughout a projected replay

Histories put the newest request first. Removing it leaves a subset of
the original phase budgets. A reset either retains a previous budget or
doubles a sum of at most k copy distances. Thus the heights of the scale
factors are controlled even when a positive budget is very small.

`inputGrid` chooses the denominator once for the entire history.
`InputGrid.tail` preserves it and the same width at every earlier prefix.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation
open Finset RunningTime

variable {X : Type} [MetricSpace X] {k n q L b : ℕ}

/-- The phase budgets actually encountered, including the empty prefix. -/
def prefixBudgets (v : Fin k → X) (hk : 1 ≤ k) : {n : ℕ} → (Fin n → X) → Finset ℝ
  | 0, _ => {0}
  | _+1, x => insert (Doubling.budget (sites v) (Doubling.nearest v hk ∘ x))
      (prefixBudgets v hk (Fin.tail x))

variable {v : Fin k → X} {hk : 1 ≤ k} {x : Fin n → X}

lemma budget_mem (v : Fin k → X) (hk : 1 ≤ k) (x : Fin n → X) :
    Doubling.budget (sites v) (Doubling.nearest v hk ∘ x) ∈ prefixBudgets v hk x := by
  cases n with
  | zero => simp [prefixBudgets, Doubling.budget]
  | succ => rw [prefixBudgets]; exact mem_insert_self _ _

lemma card_prefixBudgets (v : Fin k → X) (hk : 1 ≤ k) (x : Fin n → X) :
    (prefixBudgets v hk x).card ≤ n + 1 := by
  induction n with
  | zero => simp [prefixBudgets]
  | succ n ih =>
    rw [prefixBudgets]
    exact (card_insert_le _ _).trans (Nat.succ_le_succ (ih (Fin.tail x)))

/-- The two divisions and the scaled distances use real total division. -/
structure PhaseGrid (q L : ℕ) (v : Fin k → X) (H : ℝ) : Prop where
  budget : OnGrid q L H
  divK : OnGrid q L (H / k)
  scale : OnGrid q L ((k : ℝ) / H)
  scaled : ∀ i j, OnGrid q L (dist (v i) (v j) * ((k : ℝ) / H))

/-- The common grid covers exactly the required input rows and phase operations.
The predicate imposes no condition on requests outside this history. -/
structure InputGrid (q L : ℕ) (v : Fin k → X) (hk : 1 ≤ k) (x : Fin n → X) : Prop where
  pos : 1 ≤ q
  le : q ≤ 2 ^ L
  zero : OnGrid q L 0
  one : OnGrid q L 1
  metric : ∀ i j, OnGrid q L (dist (v i) (v j))
  request : ∀ r j, OnGrid q L (dist (x r) (v j))
  phases : ∀ H ∈ prefixBudgets v hk x, PhaseGrid q L v H

namespace InputGrid

theorem tail {y : Fin (n + 1) → X} (h : InputGrid q L v hk y) :
    InputGrid q L v hk (Fin.tail y) := by
  refine ⟨h.pos, h.le, h.zero, h.one, h.metric, fun r j ↦ h.request r.succ j,
    fun H hH ↦ h.phases H ?_⟩
  rw [prefixBudgets]
  exact mem_insert_of_mem hH

theorem current (h : InputGrid q L v hk x) :
    PhaseGrid q L v (Doubling.budget (sites v) (Doubling.nearest v hk ∘ x)) :=
  h.phases _ (budget_mem v hk x)

theorem budget (h : InputGrid q L v hk x) :
    OnGrid q L (Doubling.budget (sites v) (Doubling.nearest v hk ∘ x)) :=
  h.current.budget

theorem divK (h : InputGrid q L v hk x) :
    OnGrid q L (Doubling.budget (sites v) (Doubling.nearest v hk ∘ x) / k) :=
  h.current.divK

theorem scale (h : InputGrid q L v hk x) :
    OnGrid q L ((k : ℝ) / Doubling.budget (sites v) (Doubling.nearest v hk ∘ x)) :=
  h.current.scale

theorem scaled (h : InputGrid q L v hk x) (i j : Fin k) :
    OnGrid q L (dist (v i) (v j) *
      ((k : ℝ) / Doubling.budget (sites v) (Doubling.nearest v hk ∘ x))) :=
  h.current.scaled i j

end InputGrid

/-- A reset scales only the latest optimum. It never doubles an old numerator
repeatedly, even when the sequence has many phases. -/
theorem prefixBudget_fits (v : Fin k → X) (hk : 1 ≤ k) (x : Fin n → X) (hn : n ≤ k)
    (hv : ∀ i j, Fits b (dist (v i) (v j))) :
    ∀ H ∈ prefixBudgets v hk x, 0 ≤ H ∧ Fits (1 + k * (b + 1)) H := by
  induction n with
  | zero =>
    simp only [prefixBudgets, mem_singleton]
    rintro _ rfl
    exact ⟨le_rfl, Fits.zero.mono (Nat.zero_le _)⟩
  | succ n ih =>
    specialize ih (Fin.tail x) (Nat.le_of_succ_le hn)
    intro H hH
    rw [prefixBudgets, mem_insert] at hH
    rcases hH with rfl | hold
    · rw [Doubling.budget, Doubling.reset]
      split
      · have hcard : n + 1 ≤ Fintype.card (Fin k) := by simpa using hn
        refine ⟨mul_nonneg (by norm_num) (opt_nonneg hcard), ?_⟩
        obtain ⟨a, _, he, _⟩ := exists_optimal (sites v) (Doubling.nearest v hk ∘ x) hcard
        rw [← he]
        have ht : Fits 1 2 := by
          rw [← one_add_one_eq_two]
          exact Fits.one.add Fits.one
        apply ht.mul
        unfold cost
        refine (UpdateBits.sumFits _ _ (b := b) ?_).mono ?_
        · intro r _
          change Fits b (dist (Doubling.nearest v hk (x r)).val (v (a r)))
          obtain ⟨i, hi⟩ := (Doubling.nearest v hk (x r)).property
          rw [← hi]
          exact hv i (a r)
        · rw [card_univ, Fintype.card_fin]
          exact Nat.mul_le_mul_right _ hn
      exact ih _ (budget_mem v hk (Fin.tail x))
    exact ih H hold

/-- For m = k + b, the first factor bounds the number of distinct values.
The second allows for a site distance times a ratio of k and a budget. -/
def inputBits (m : ℕ) :=
  (m*m + m*m + (m+1) + (m+1) + (m+1) + m*m*(m+1)) * (m + (m + (1 + m*(m+1))))

theorem inputBits_poly : RAM.Poly inputBits := by
  unfold inputBits
  repeat' first | exact RAM.Poly.input | apply RAM.Poly.const | apply RAM.Poly.add | apply RAM.Poly.mul

/-- One denominator for the actual inputs and the entire projected replay. -/
theorem inputGrid (v : Fin k → X) (hk : 1 ≤ k) (x : Fin n → X) (hn : n ≤ k)
    (hv : ∀ i j, Fits b (dist (v i) (v j))) (hx : ∀ r j, Fits b (dist (x r) (v j))) :
    ∃ q, InputGrid q (inputBits (k + b)) v hk x := by
  let m := k + b
  let w := 1 + m * (m + 1)
  let D := image₂ (fun i j ↦ dist (v i) (v j)) univ univ
  let R := image₂ (fun r j ↦ dist (x r) (v j)) univ univ
  let B := prefixBudgets v hk x
  let S := D ∪ R ∪ B ∪ B.image (fun H ↦ H / k) ∪ B.image (fun H ↦ (k : ℝ) / H) ∪
    image₂ (fun d H ↦ d * ((k : ℝ) / H)) D B
  have km : k ≤ m := Nat.le_add_right _ _
  have bm : b ≤ m := Nat.le_add_left _ _
  have cd : D.card ≤ m*m := (card_image₂_le _ _ _).trans (by
    rw [card_univ, Fintype.card_fin]
    exact Nat.mul_le_mul km km)
  have cr : R.card ≤ m*m := (card_image₂_le _ _ _).trans (by
    simp only [card_univ, Fintype.card_fin]
    exact Nat.mul_le_mul (hn.trans km) km)
  have cb : B.card ≤ m+1 := (card_prefixBudgets v hk x).trans (Nat.succ_le_succ (hn.trans km))
  have cs : S.card ≤ m*m + m*m + (m+1) + (m+1) + (m+1) + m*m*(m+1) := by
    refine (card_union_le _ _).trans (Nat.add_le_add ?_
      ((card_image₂_le _ _ _).trans (Nat.mul_le_mul cd cb)))
    refine (card_union_le _ _).trans (Nat.add_le_add ?_ (card_image_le.trans cb))
    refine (card_union_le _ _).trans (Nat.add_le_add ?_ (card_image_le.trans cb))
    exact (card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add cd cr)) cb)
  have hd : ∀ d ∈ D, Fits m d :=
    forall_mem_image₂.mpr fun i _ j _ ↦ (hv i j).mono bm
  have hb (H) (hH : H ∈ B) : 0 ≤ H ∧ Fits w H := by
    obtain ⟨hp, hf⟩ := prefixBudget_fits v hk x hn hv H hH
    exact ⟨hp, hf.mono (Nat.add_le_add_left (Nat.mul_le_mul km (Nat.succ_le_succ bm)) _)⟩
  have fk := UpdateBits.natFits km
  have hs (H) (hH : H ∈ B) : Fits (m + w) ((k : ℝ) / H) := by
    obtain ⟨hp, hf⟩ := hb H hH
    rcases hp.eq_or_lt with he | ht
    · rw [← he, div_zero]
      exact Fits.zero.mono (Nat.zero_le _)
    exact fk.div hf ht
  have hf : ∀ z ∈ S, Fits (m + (m + w)) z := by
    simp only [S, forall_mem_union, forall_mem_image, forall_mem_image₂]
    refine ⟨⟨⟨⟨⟨fun d h ↦ (hd d h).mono (by omega), ?_⟩,
      fun H h ↦ (hb H h).2.mono (by omega)⟩, ?_⟩, ?_⟩, ?_⟩
    · exact forall_mem_image₂.mpr fun r _ j _ ↦ (hx r j).mono (by omega)
    · intro H h
      exact ((hb H h).2.div fk (by positivity)).mono (by omega)
    · intro H h
      exact (hs H h).mono (by omega)
    exact fun d hd' H h ↦ (hd d hd').mul (hs H h)
  obtain ⟨q, hp, hq, hg⟩ := commonGrid S hf
  have hl : S.card * (m + (m + w)) ≤ inputBits m := Nat.mul_le_mul_right _ cs
  have hu := hq.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hl)
  have g : ∀ z ∈ S, OnGrid q (inputBits m) z := fun z h ↦ (hg z h).mono hl
  simp only [S, forall_mem_union, forall_mem_image, forall_mem_image₂] at g
  obtain ⟨⟨⟨⟨⟨gd, gr⟩, gb⟩, gk⟩, gs⟩, gm⟩ := g
  have memD (i j : Fin k) : dist (v i) (v j) ∈ D :=
    mem_image₂_of_mem (mem_univ i) (mem_univ j)
  exact ⟨q, hp, hu, OnGrid.zero, OnGrid.one hu, fun i j ↦ gd _ (memD i j),
    fun r j ↦ gr _ (mem_image₂_of_mem (mem_univ r) (mem_univ j)),
    fun H h ↦ ⟨gb _ h, gk h, gs h, fun i j ↦ gm _ (memD i j) H h⟩⟩

end OnlineMetricMatching.PathAllocation
