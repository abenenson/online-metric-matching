module

public import OnlineMetricMatching.PathAllocation.Laws.SeparateLaws

/-!
# Deleting one row of the separate laws

The true decrement probabilities come from the local last-row marginals.
The table at each edge can be projected to the same finite index type.
Only the indices are shared, not the weights.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation
open Finset
open scoped Classical

variable {V X R : Type} [Fintype X] [Fintype R] {n : ℕ}

namespace SeparateLaws

variable {cap : X → ℕ} {cell : V → X → Prop} (D : SeparateLaws cap cell R)
  (T : LiftTree V (Fin n))

/-- Delete the same row from each local law and restrict the global table. -/
def delete (r : R) : SeparateLaws cap cell {j // j ≠ r} where
  law v := (D.law v).delete r
  μ j := D.μ j.val

theorem delete_μ (r : R) (j : {j // j ≠ r}) : (D.delete r).μ j = D.μ j.val := rfl

theorem delete_ν (r : R) (v : V) (j : {j // j ≠ r}) :
    (D.delete r).ν v j = D.ν v j.val := rfl

theorem delete_mass (r : R) :
    (D.tree T).mass = ((D.delete r).tree T).mass - 1 :=
  ((D.single T.root).delete_transition r).mass T

theorem delete_mean (hn : ∑ x, cap x ≤ n) (root : ∀ x, cell T.root x) (r : R) (v : V) :
    ((D.delete r).tree T).mean v = (D.tree T).mean v + D.localProb v r (cell v) :=
  ((D.single v).delete_transition r).mean T hn root v

theorem delete_room (hn : ∑ x, cap x ≤ n) (root : ∀ x, cell T.root x) (r : R) :
    (D.tree T).mean ≤ ((D.delete r).tree T).mean := by
  intro v
  rw [D.delete_mean T hn root]
  exact le_add_of_nonneg_right (sum_nonneg fun x _ ↦
    mul_nonneg ((D.ν v r).nn x) (mark_nn (cell v x)))

/-- Both tails agree at every natural threshold, including the padded range. -/
theorem coupling (hn : ∑ x, cap x ≤ n) (r : R) (v : V) :
    ∃ c : RowCharge.Coupling (CountSample n) n (D.localProb v r (cell v)),
      (∀ k, c.tail c.pre k = (D.delete r).tails v k) ∧
      (∀ k, c.tail c.post k = D.tails v k) :=
  ((D.single v).delete_transition r).coupling hn v rfl

theorem localProb_mem (r : R) (v : V) (s : X → Prop) :
    D.localProb v r s ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨sum_nonneg fun x _ ↦ mul_nonneg ((D.ν v r).nn x) (mark_nn (s x)), ?_⟩
  apply le_trans _ (D.ν v r).total.le
  exact sum_le_sum fun x _ ↦ mul_le_of_le_one_right ((D.ν v r).nn x)
    (show mark (s x) ≤ 1 by unfold mark; split <;> simp)

variable [Fintype V]

/-- The precise saving is the deleted row's contribution to disagreement. -/
theorem E_split (r : R) :
    D.E T = (∑ v ∈ T.edges, D.rowError v r) + (D.delete r).E T := by
  unfold E
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  exact Fintype.sum_eq_add_sum_subtype_ne (D.rowError v) r

theorem delete_E (r : R) : (D.delete r).E T ≤ D.E T := by
  rw [D.E_split T r]
  exact le_add_of_nonneg_left (sum_nonneg fun v _ ↦ D.rowError_nonneg v r)

/-- Total variation distance from the global last-row law. -/
theorem tv_error {v : V} (hv : v ∈ T.edges) (r : R) :
    (∑ x, |(D.ν v r).mass x - (D.μ r).mass x|) / 2 ≤ D.E T := by
  change D.rowError v r / 2 ≤ _
  linarith only [D.row_le_E T hv r, D.E_nonneg T]

theorem decrement_error (hn : ∑ x, cap x ≤ n) (root : ∀ x, cell T.root x)
    (r : R) {v : V} (hv : v ∈ T.edges) :
    |(((D.delete r).tree T).mean v - (D.tree T).mean v) -
      (D.μ r).avg (fun x ↦ mark (cell v x))| ≤ D.E T := by
  rw [D.delete_mean T hn root, add_sub_cancel_left]
  exact D.event_error T hv r _

/-- Event parameter for a genuine slot or a zero-probability padding slot. -/
def slotProb (r : R) (v : V) := if v = T.root then 0 else D.localProb v r (cell v)

def slotTail (v : V) (k : ℕ) := if v = T.root then 0 else D.tails v k

omit [Fintype V] in
theorem slotProb_mem (r : R) (v : V) : D.slotProb T r v ∈ Set.Icc (0 : ℝ) 1 := by
  unfold slotProb
  split
  · exact ⟨le_rfl,zero_le_one⟩
  exact D.localProb_mem r v _

omit [Fintype V] in
theorem slotCoupling (hn : ∑ x, cap x ≤ n) (r : R) (v : V) :
    ∃ c : RowCharge.Coupling (CountSample n) n (D.slotProb T r v),
      (∀ k, c.tail c.pre k = (D.delete r).slotTail T v k) ∧
      (∀ k, c.tail c.post k = D.slotTail T v k) := by
  by_cases hv : v = T.root
  · rw [show D.slotProb T r v = 0 by simp [slotProb,hv]]
    simp only [slotTail,ite_eq_left hv]
    let p (i : CountSample n) := mark (i = (0,false))
    have ht : ∑ i, p i = 1 := by
      rw [sum_eq_single (0,false)]
      · exact mark_true rfl
      · exact fun i _ hi ↦ mark_false hi
      · simp
    refine ⟨⟨p,fun _ ↦ mark_nn _,ht,fun _ ↦ 0,fun _ ↦ 0,fun _ ↦ Nat.zero_le _,
      fun _ ↦ ⟨le_rfl,Nat.zero_le _⟩, by simp⟩, ?_, ?_⟩ <;> simp [RowCharge.Coupling.tail]
  rw [show D.slotProb T r v = D.localProb v r (cell v) by simp [slotProb,hv]]
  simpa only [slotTail,ite_eq_right hv] using D.coupling hn r v

variable {J W S A K : Type} [Fintype J] [Fintype W] [Fintype A] [Fintype K]

/-- Simultaneous input to the row error estimate. The row's own visit
probabilities are compared with the true parameters of the local couplings. -/
theorem rowCouplings (hn : ∑ x, cap x ≤ n) (r : R) (b : RowCharge.Row X S J W A K)
    (idx : J × W → V)
    (visit : ∀ e x, b.P.visit e x = if idx e = T.root then 0 else mark (cell (idx e) x)) :
    ∃ c : ∀ e, RowCharge.Coupling (CountSample n) n (D.slotProb T r (idx e)),
      (∀ e k, (c e).tail (c e).pre k = (D.delete r).slotTail T (idx e) k) ∧
      (∀ e k, (c e).tail (c e).post k = D.slotTail T (idx e) k) ∧
      (∀ e, |D.slotProb T r (idx e) - b.u (D.μ r) e| ≤ D.E T) := by
  choose c h₀ h₁ using fun e ↦ D.slotCoupling T hn r (idx e)
  refine ⟨c,h₀,h₁,?_⟩
  intro e
  by_cases hv : idx e = T.root
  · simpa [slotProb,RowCharge.Row.u,RowCharge.Law.avg,visit,hv] using D.E_nonneg T
  simp only [slotProb, RowCharge.Row.u, RowCharge.Law.avg, visit, ite_eq_right hv]
  exact D.event_error T (mem_erase.mpr ⟨hv,mem_univ _⟩) r _

end SeparateLaws
end OnlineMetricMatching.PathAllocation
