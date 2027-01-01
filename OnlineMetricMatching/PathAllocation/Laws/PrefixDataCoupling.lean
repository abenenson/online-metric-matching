module

public import OnlineMetricMatching.PathAllocation.Laws.PrefixData

/-!
# Local transitions on a common finite type

The two prefixes can come from a history with independently supplied local
count laws. For each cell only the consecutive count and destination table
is used. Projecting it to the new count and the membership bit gives a
common index type for `RowCharge`, with different weights at each edge.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation
open Finset
open scoped Classical

variable {V X R : Type} [Fintype X] [Fintype R] {n : ℕ}

/-- The new count and the indicator of decrement. -/
abbrev CountSample (n : ℕ) := Fin (n+1) × Bool

namespace CountSample

def post (a : CountSample n) : ℕ := a.1.val

/-- Clamp the impossible atom with new count n and a decrement. -/
def pre (a : CountSample n) : ℕ := min n (post a + if a.2 then 1 else 0)

theorem step (a : CountSample n) : post a ≤ pre a ∧ pre a ≤ post a + 1 := by
  have h := a.1.isLt
  unfold pre post
  split <;> omega

end CountSample

namespace Law

theorem avg_congr_mass {I : Type} [Fintype I] (P : Law I) {f g : I → ℝ}
    (h : ∀ i, P.p i ≠ 0 → f i = g i) : P.avg f = P.avg g := by
  apply sum_congr rfl
  intro i _
  by_cases hi : P.p i = 0
  · simp [hi]
  rw [h i hi]

private theorem avg_indicator {I : Type} [Fintype I] (P : Law I)
    (a b : I → ℕ) :
    (∑ i, if a i < b i then P.p i else 0) = P.avg (fun i ↦ mark (a i < b i)) := by
  apply sum_congr rfl
  intro i _
  by_cases h : a i < b i <;> simp [h]

/-- Compress a local transition. No common probability measure on the sample
types of different cells is required. -/
theorem project_step {m : ℕ} (hm : m ≤ n) (s : X → Prop)
    (C : Law (Fin (m+1) × Fin (m+1) × X))
    (step : ∀ a, C.p a ≠ 0 → a.1.val = a.2.1.val + if s a.2.2 then 1 else 0)
    {u : ℝ} (hu : C.avg (fun a ↦ mark (s a.2.2)) = u) :
    ∃ c : RowCharge.Coupling (CountSample n) n u,
      (∀ k, c.tail c.pre k = (C.image Prod.fst).tail k) ∧
      (∀ k, c.tail c.post k = (C.image (fun a ↦ a.2.1)).tail k) := by
  let g (a : Fin (m+1) × Fin (m+1) × X) : CountSample n :=
    (⟨a.2.1.val, by omega⟩, decide (s a.2.2))
  have old (a) (ha : C.p a ≠ 0) : CountSample.pre (g a) = a.1.val := by
    have he := step a ha
    have hl := a.1.isLt
    simp only [CountSample.pre, CountSample.post, g, decide_eq_true_eq]
    omega
  let Q := C.image g
  have ev : ∑ a, (if CountSample.post a < CountSample.pre a then Q.p a else 0) = u := by
    rw [avg_indicator Q CountSample.post CountSample.pre, ← hu]
    unfold Q
    rw [avg_image]
    apply C.avg_congr_mass
    intro a ha
    rw [old a ha, step a ha]
    change mark (a.2.1.val < _) = _
    by_cases hs : s a.2.2 <;> simp [hs]
  refine ⟨⟨Q.p, Q.nn, Q.total, CountSample.pre, CountSample.post, fun _ ↦ min_le_left _ _,
    CountSample.step, ev⟩, ?_, ?_⟩
  · intro k
    apply (avg_indicator Q (fun _ ↦ k) CountSample.pre).trans
    unfold Q tail
    rw [avg_image, avg_image]
    exact C.avg_congr_mass fun a ha ↦ by rw [old a ha]
  · intro k
    apply (avg_indicator Q (fun _ ↦ k) CountSample.post).trans
    unfold Q tail
    rw [avg_image, avg_image]
    rfl

end Law

namespace PrefixData

variable {cap : X → ℕ} {cell : V → X → Prop} (D : PrefixData cap cell R)
  (T : LiftTree V (Fin n))

/-- Delete the specified row separately from every cell law. -/
def delete (r : R) : PrefixData cap cell {j // j ≠ r} where
  law v := (D.law v).delete r
  μ j := D.μ j.val
  common v := by
    funext j x
    rw [LocalLaw.delete_marginal, D.common]

variable {R₀ : Type} [Fintype R₀] (B : PrefixData cap cell R₀)

/-- Input from two consecutive entries of the prefix polytope. The surviving
rows are identified by an equivalence. Only the three marginals and support
of each local transition table are prescribed. -/
structure Transition (r : R) : Prop where
  rows : ∃ e : R₀ ≃ {j // j ≠ r}, ∀ j, B.μ j = D.μ (e j).val
  table : ∀ v, ∃ C : Law (Fin (cellCap cap (cell v) + 1) × Fin (cellCap cap (cell v) + 1) × X),
    C.image Prod.fst = (B.law v).countLaw (cell v) ∧
    C.image (fun a ↦ a.2.1) = (D.law v).countLaw (cell v) ∧
    (∀ x, (C.image (fun a ↦ a.2.2)).p x = D.μ r x) ∧
    ∀ a, C.p a ≠ 0 → a.1.val = a.2.1.val + if cell v a.2.2 then 1 else 0

theorem delete_transition (r : R) : D.Transition (D.delete r) r := by
  refine ⟨⟨Equiv.refl _,fun _ ↦ rfl⟩, ?_⟩
  intro v
  obtain ⟨C,h₀,h₁,hd,_,hs⟩ := (D.law v).delete_coupling (cell v) r
  rw [D.common] at hd
  exact ⟨C,h₀,h₁,hd,hs⟩

variable {D B} {r : R}

theorem Transition.slack (h : D.Transition B r) (x : X) :
    B.slack x = D.slack x + D.μ r x := by
  obtain ⟨e,he⟩ := h.rows
  unfold PrefixData.slack
  rw [Fintype.sum_eq_add_sum_subtype_ne (fun j ↦ D.μ j x) r]
  simp only [he]
  rw [e.sum_comp (fun j ↦ D.μ j.val x)]
  ring

theorem Transition.mass (h : D.Transition B r) :
    (D.tree T).mass = (B.tree T).mass - 1 := by
  rw [D.mass_eq T T.root, B.mass_eq T T.root]
  simp only [h.slack, sum_add_distrib]
  have ht : ∑ x, D.μ r x = 1 := (D.rowLaw T.root r).total
  rw [ht, add_sub_cancel_right]

theorem Transition.room (h : D.Transition B r) (s : X → Prop) :
    B.roomFor s = D.roomFor s + ∑ x, D.μ r x * mark (s x) := by
  simp only [roomFor, h.slack, add_mul, sum_add_distrib]

theorem Transition.mean (h : D.Transition B r) (hn : ∑ x, cap x ≤ n)
    (root : ∀ x, cell T.root x) (v : V) :
    (B.tree T).mean v = (D.tree T).mean v + ∑ x, D.μ r x * mark (cell v x) := by
  rw [B.mean T hn root, D.mean T hn root, h.room]

theorem Transition.coupling (h : D.Transition B r) (hn : ∑ x, cap x ≤ n)
    (v : V) {u : ℝ} (hu : ∑ x, D.μ r x * mark (cell v x) = u) :
    ∃ c : RowCharge.Coupling (CountSample n) n u,
      (∀ k, c.tail c.pre k = B.tails v k) ∧ (∀ k, c.tail c.post k = D.tails v k) := by
  obtain ⟨C,h₀,h₁,hd,hs⟩ := h.table v
  have he : C.avg (fun a ↦ mark (cell v a.2.2)) = u := by
    rw [← C.avg_image (fun a ↦ a.2.2) (fun x ↦ mark (cell v x))]
    simpa only [Law.avg, hd] using hu
  have hc := C.project_step ((cellCap_le _ _).trans hn) (cell v) hs he
  rw [h₀,h₁] at hc
  exact hc

end PrefixData
end OnlineMetricMatching.PathAllocation
