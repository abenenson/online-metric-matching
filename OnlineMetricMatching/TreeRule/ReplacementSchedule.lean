module

public import OnlineMetricMatching.TreeRule.OccupiedCopies

/-!
# A schedule independent of the node's private prices

Until saturation, an increase in the child union is a potential replacement.
The other growing steps are insertions. The cumulative shortfall of the union
pays for insertions and remains monotone after saturation. The node rule applies the private
price bound to this schedule.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.Tree
open Finset Function
open scoped Classical

variable {X S : Type} [Fintype S] {n : ℕ} {u : Finset X} {v : S → X} {V : Trace X S}

theorem Task.extra_nonpos (T : Task S) {p : S → ℝ} (hp : ∀ i, p i ≤ 0) : T.extra p ≤ 0 :=
  sub_nonpos.mpr (sum_le_sum_of_subset_of_nonpos (T.fill p).forced (fun i _ _ ↦ hp i))

namespace Partial
variable (h : Partial v u V)

def gap (_h : Partial v u V) (x : Fin n → X) : ℝ := (demand u x : ℝ) - (V n x).card

theorem gap_nonneg (x : Fin n → X) : 0 ≤ h.gap x :=
  sub_nonneg.mpr (by exact_mod_cast h.small x)

theorem gap_mono (x : Fin n → X) (y : X) : h.gap x ≤ h.gap (push y x) := by
  unfold gap
  have ht := h.step x y
  rw [demand_push, Nat.cast_add]
  have he : ((V _ (push y x)).card : ℝ) ≤ (V _ x).card + ↑(if y ∈ u then 1 else 0 : ℕ) := by
    exact_mod_cast ht
  linarith

theorem unchanged (x : Fin n → X) (y : X) (he : (h.task (push y x)).size = (h.task x).size)
    (p : S → ℝ) : h.complete p _ (push y x) = h.complete p _ x :=
  (eq_of_subset_of_card_le ((h.full p).mono x y)
    (by rw [(h.full p).size, (h.full p).size]; exact he.le)).symm

theorem progress (x : Fin n → X) (y : X)
    (he : (h.task (push y x)).size ≠ (h.task x).size) :
    y ∈ u ∧ (h.task x).size < (pool v u).card ∧
      (h.task (push y x)).size = (h.task x).size + 1 := by
  simp only [task, demand_push] at he ⊢
  by_cases hy : y ∈ u
  · rw [ite_eq_left hy] at he ⊢
    exact ⟨hy, by omega, by omega⟩
  · simp [hy] at he

variable [MetricSpace X] {D : ℝ}

/-- Schedule of possible replacements. Both estimates hold for every private order. -/
theorem schedule (hd : 0 ≤ D) (diam : ∀ x ∈ u, ∀ y ∈ u, dist x y ≤ D) (x : Fin n → X) :
    ∃ (r : ℕ) (a : Fin r → Arrival S),
      (∀ i, (a i).pool = pool v u) ∧
      (∀ p : S → ℝ, (∀ i, p i ∈ Set.Icc (-1 : ℝ) 0) →
        ∑ i, (a i).inc p ≤ h.gap x + (h.task x).extra p) ∧
      ∀ p, spend v (h.complete p) x ≤ spend v V x + D * h.gap x +
        ∑ i, dist (v (a i).s) (v ((a i).out p)) := by
  induction x using Fin.consInduction with
  | elim0 =>
    have hv := card_eq_zero.mp (Nat.eq_zero_of_le_zero (h.small (Fin.elim0 : Fin 0 → X)))
    refine ⟨0, Fin.elim0, fun i ↦ Fin.elim0 i, ?_, ?_⟩
    · intro p _
      have hu : (h.task Fin.elim0).chosen p = ∅ := card_eq_zero.mp
        (((h.task Fin.elim0).fill p).size.trans (by simp [task, demand]))
      rw [Task.extra, Task.total, hu]
      simp [gap, task, demand, hv]
    · intro p; simp [spend, gap, demand, hv]
  | @cons n y x ih =>
    obtain ⟨r, a, ha, hb, hc⟩ := ih
    have hm := h.gap_mono x y
    by_cases he : (h.task (push y x)).size = (h.task x).size
    · refine ⟨r, a, ha, ?_, ?_⟩
      · intro p hp
        refine (hb p hp).trans (add_le_add hm ?_)
        have hq : (h.task (push y x)).chosen p = (h.task x).chosen p := h.unchanged x y he p
        unfold Task.extra Task.total
        rw [hq]
        exact sub_le_sub_left (sum_le_sum_of_subset_of_nonpos (h.mono x y)
          (fun i _ _ ↦ (hp i).2)) _
      · intro p
        rw [spend_push, spend_push, h.unchanged x y he, charge, Finset.sdiff_self,
          sum_empty, add_zero]
        exact (hc p).trans (add_le_add (add_le_add (le_add_of_nonneg_right
          (sum_nonneg fun _ _ ↦ dist_nonneg)) (mul_le_mul_of_nonneg_left hm hd)) le_rfl)
    obtain ⟨hy, hroom, hsize⟩ := h.progress x y he
    by_cases hv : V (n + 1) (push y x) = V n x
    · have hg : h.gap (push y x) = h.gap x + 1 := by
        unfold gap
        rw [hv, demand_push, ite_eq_left hy, Nat.cast_add, Nat.cast_one]; ring
      have gain (p : S → ℝ) : ∃ i ∈ pool v u, i ∉ h.complete p n x ∧
          h.complete p _ (push y x) = insert i (h.complete p n x) := by
        have ht := (h.task (push y x)).fill p
        rw [hsize] at ht
        exact ((h.task x).fill p).gain ht (h.mono x y)
          (by change (V _ (push y x)).card ≤ (V _ x).card + 1; rw [hv]; omega)
      refine ⟨r, a, ha, ?_, ?_⟩
      · intro p hp
        obtain ⟨i, _, hi, ht⟩ := gain p
        refine (hb p hp).trans ?_
        change _ ≤ h.gap (push y x) +
          ((∑ j ∈ h.complete p _ (push y x), p j) - ∑ j ∈ V _ (push y x), p j)
        rw [hg, ht, sum_insert hi, hv]
        change h.gap x + ((∑ j ∈ h.complete p _ x, p j) - ∑ j ∈ V _ x, p j) ≤ _
        linarith [(hp i).1]
      · intro p
        obtain ⟨i, hi, ho, ht⟩ := gain p
        rw [spend_push, spend_push, ht, charge_insert ho, hv, charge, Finset.sdiff_self,
          sum_empty, hg]
        linarith [hc p, diam _ hy _ (mem_pool.mp hi)]
    have hstep := h.step x y
    have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨h.mono x y, Ne.symm hv⟩)
    rw [ite_eq_left hy] at hstep
    obtain ⟨s, hs, hnew⟩ := singleton_gain (h.mono x y) (by omega)
    let b : Arrival S := ⟨h.task x, s, h.inside _ (hnew.symm ▸ mem_insert_self _ _), hs, hroom⟩
    have ht : h.task (push y x) = b.after := by
      have hw : min (demand u (push y x)) (pool v u).card = (h.task x).size + 1 := hsize
      simp only [task, hw, hnew]
      rfl
    refine ⟨r + 1, push b a, ?_, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => rfl
      | succ i => exact ha i
    · intro p hp
      rw [Fin.sum_univ_succ, ht]
      simp only [push, Fin.cons_zero, Fin.cons_succ]
      rw [← b.extra_diff]
      have ht' : b.toTask = h.task x := rfl
      rw [ht']
      linarith [hb p hp]
    · intro p
      have hg : h.complete p _ (push y x) = insert (b.out p) (h.complete p _ x) := by
        unfold complete
        rw [ht, (b.out_spec p).2.2]
      rw [spend_push, spend_push, hg, charge_insert (A := h.complete p n x) (b.out_spec p).2.1,
        hnew, charge_insert hs,
        Fin.sum_univ_succ]
      simp only [push, Fin.cons_zero, Fin.cons_succ]
      change _ ≤ _ + (dist (v s) (v (b.out p)) + _)
      linarith [hc p, dist_triangle y (v s) (v (b.out p)), mul_le_mul_of_nonneg_left hm hd]

end Partial
end OnlineMetricMatching.Tree
