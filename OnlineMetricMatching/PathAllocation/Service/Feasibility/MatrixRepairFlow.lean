module

public import OnlineMetricMatching.PathAllocation.Lift.Allocation
public import OnlineMetricMatching.PathAllocation.Coverage.Coverage
import Mathlib.Tactic.Linarith

/-!
# Deleting excess mass

First trim the two margins of a nonnegative table. In the routed case,
split each retained entry among its old destinations in the old proportions.
The discarded mass stays at the same offer and goes to its dummy choice.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation
open Finset

variable {O T D : Type*} [Fintype O] [Fintype T] [Fintype D]

/-- Split an amount among slots without exceeding their available masses.
When there is no mass, every slot receives zero. -/
theorem splitMass {a : T → ℝ} (ha : ∀ t, 0 ≤ a t) {b : ℝ} (hb : 0 ≤ b)
    (hle : b ≤ ∑ t, a t) :
    ∃ u : T → ℝ, (∀ t, 0 ≤ u t) ∧ u ≤ a ∧ ∑ t, u t = b := by
  rcases hb.eq_or_lt with h | h
  · exact ⟨fun _ ↦ 0, fun _ ↦ le_rfl, ha, by simp [← h]⟩
  have hp := h.trans_le hle
  refine ⟨fun t ↦ a t * (b / ∑ j, a j), fun t ↦ mul_nonneg (ha t) (div_nonneg hb hp.le),
    fun t ↦ mul_le_of_le_one_right (ha t) ((div_le_one hp).mpr hle), ?_⟩
  rw [← sum_mul, mul_div_cancel₀ _ hp.ne']

/-- Violations of one family of upper bounds. -/
def excess (s : O → ℝ) (x : O → T → ℝ) : ℝ :=
  ∑ o, max ((∑ t, x o t) - s o) 0

/-- Sum of the positive offer and terminal excesses before any deletion. -/
def flowViolation (s : O → ℝ) (q : T → ℝ) (x : O → T → ℝ) : ℝ :=
  excess s x + excess q (Function.swap x)

variable {x : O → T → ℝ} {s s' : O → ℝ} {q q' : T → ℝ} {edge : O → T → Prop}

private theorem trimRows (hx : ∀ o t, 0 ≤ x o t) (hs : ∀ o, 0 ≤ s o) :
    ∃ y : O → T → ℝ, (∀ o t, 0 ≤ y o t) ∧ y ≤ x ∧ (∀ o, ∑ t, y o t ≤ s o) ∧
      allocated x - allocated y = excess s x := by
  choose y hn hl he using fun o ↦ splitMass (hx o)
    (le_min (sum_nonneg fun t _ ↦ hx o t) (hs o)) (min_le_left _ _)
  refine ⟨y, hn, hl, fun o ↦ (he o).trans_le (min_le_right _ _), ?_⟩
  unfold allocated excess
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro o _
  rw [he]
  rcases le_total (∑ t, x o t) (s o) with h | h
  · rw [min_eq_left h, sub_self, max_eq_right (sub_nonpos.mpr h)]
  rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]

/-- Trim rows, then columns. Only the original excesses are charged. -/
theorem trimTable (hx : ∀ o t, 0 ≤ x o t) (hs : ∀ o, 0 ≤ s o) (hq : ∀ t, 0 ≤ q t) :
    ∃ y : O → T → ℝ, (∀ o t, 0 ≤ y o t) ∧ y ≤ x ∧ (∀ o, ∑ t, y o t ≤ s o) ∧
      (∀ t, ∑ o, y o t ≤ q t) ∧ allocated x - allocated y ≤ flowViolation s q x := by
  obtain ⟨u,hn,hl,hr,he⟩ := trimRows hx hs
  obtain ⟨w,hw,hw',hc,hf⟩ := trimRows (x := Function.swap u) (fun t o ↦ hn o t) hq
  refine ⟨Function.swap w, fun o t ↦ hw t o, fun o t ↦ (hw' t o).trans (hl o t),
    fun o ↦ (sum_le_sum fun t _ ↦ hw' t o).trans (hr o), hc, ?_⟩
  have hm : excess q (Function.swap u) ≤ excess q (Function.swap x) :=
    sum_le_sum fun t _ ↦ max_le_max (sub_le_sub (sum_le_sum fun o _ ↦ hl o t) le_rfl) le_rfl
  have hu : allocated (Function.swap u) = allocated u := sum_comm
  have hw₁ : allocated (Function.swap w) = allocated w := sum_comm
  rw [hu] at hf
  rw [hw₁, flowViolation]
  linarith only [hm,he,hf]

/-- A feasible coverage comparator survives changes in both capacities. -/
theorem Feasible.trim (h : Feasible edge s q x) (hs : ∀ o, 0 ≤ s' o) (hq : ∀ t, 0 ≤ q' t) :
    ∃ y, Feasible edge s' q' y ∧ y ≤ x ∧ allocated x - allocated y ≤
      (∑ o, max (s o - s' o) 0) + ∑ t, max (q t - q' t) 0 := by
  obtain ⟨y,hn,hl,hr,hc,he⟩ := trimTable h.nonneg hs hq
  refine ⟨y, ⟨hn, fun o t ht ↦ le_antisymm ((hl o t).trans_eq (h.support o t ht))
    (hn o t), hr, hc⟩, hl, he.trans ?_⟩
  exact add_le_add
    (sum_le_sum fun o _ ↦ max_le_max (sub_le_sub (h.offer o) le_rfl) le_rfl)
    (sum_le_sum fun t _ ↦ max_le_max (sub_le_sub (h.terminal t) le_rfl) le_rfl)

/-- Change capacities directly on the matrix supplied by the coverage theorem. -/
theorem CoverageFeasible.trim {A B : Type} [Fintype A] [Fintype B] {e : A → B → Prop}
    {a a' : A → ℝ} {b b' : B → ℝ} {u : A → B → ℝ}
    (h : CoverageFeasible e a b u) (ha : ∀ i, 0 ≤ a' i) (hb : ∀ j, 0 ≤ b' j) :
    ∃ y, CoverageFeasible e a' b' y ∧ y ≤ u ∧ allocated u - allocated y ≤
      (∑ i, max (a i - a' i) 0) + ∑ j, max (b j - b' j) 0 := by
  have hf : Feasible e a b u := ⟨h.nonneg,h.support,h.row,h.col⟩
  obtain ⟨y,hy,hl,he⟩ := hf.trim ha hb
  exact ⟨y,⟨hy.nonneg,hy.support,hy.offer,hy.terminal⟩,hl,he⟩

variable {z u : O → T → D → ℝ}

/-- The loss on any set of routes of one offer is bounded by the total loss. -/
theorem routeFlow_loss (hl : u ≤ z) (o : O) (path : Finset (T × D)) :
    |routeFlow o path z - routeFlow o path u| ≤
      allocated (collapse z) - allocated (collapse u) := by
  have hn (i : O) (j : T × D) : 0 ≤ z i j.1 j.2 - u i j.1 j.2 := sub_nonneg.mpr (hl i _ _)
  unfold routeFlow
  rw [← sum_sub_distrib, abs_of_nonneg (sum_nonneg fun j _ ↦ hn o j)]
  apply (sum_le_sum_of_subset_of_nonneg (subset_univ path) (fun j _ _ ↦ hn o j)).trans
  apply (single_le_sum (f := fun i ↦ ∑ j : T × D, (z i j.1 j.2 - u i j.1 j.2))
    (fun i _ ↦ sum_nonneg fun j _ ↦ hn i j) (mem_univ o)).trans
  simp only [Fintype.sum_prod_type, sum_sub_distrib, allocated, collapse, le_refl]

/-- Trim an unnormalized route table, retaining its eligibility constraints. -/
theorem Routed.repair {allowed : O → T → D → Prop}
    (hn : ∀ o t d, 0 ≤ z o t d)
    (ha : ∀ o t d, ¬allowed o t d → z o t d = 0)
    (he : ∀ o t, ¬edge o t → collapse z o t = 0)
    (hs : ∀ o, 0 ≤ s o) (hq : ∀ t, 0 ≤ q t) :
    ∃ u, Routed edge s q allowed u ∧ u ≤ z ∧
      allocated (collapse z) - allocated (collapse u) ≤ flowViolation s q (collapse z) ∧
      ∀ o path, |routeFlow o path z - routeFlow o path u| ≤
        allocated (collapse z) - allocated (collapse u) := by
  have hp (o t) : 0 ≤ collapse z o t := sum_nonneg fun d _ ↦ hn o t d
  obtain ⟨y,hy,hl,hr,hc,hd⟩ := trimTable hp hs hq
  choose u hu hu' hu'' using fun o t ↦ splitMass (hn o t) (hy o t) (hl o t)
  have hle : u ≤ z := hu'
  have hc' : collapse u = y := funext fun o ↦ funext (hu'' o)
  refine ⟨u, ⟨hu, fun o t d h ↦ le_antisymm ((hle o t d).trans_eq (ha o t d h))
    (hu o t d), ?_⟩, hle, by rwa [hc'], routeFlow_loss hle⟩
  rw [hc']
  exact ⟨hy, fun o t h ↦ le_antisymm ((hl o t).trans_eq (he o t h)) (hy o t), hr,hc⟩

/-- Return the lost mass to the offer's own dummy, preserving its block total. -/
theorem refundDummy (hl : u ≤ z) {dummy budget : O → ℝ} (hd : ∀ o, 0 ≤ dummy o)
    (ht : ∀ o, dummy o + ∑ t, collapse z o t = budget o) :
    ∃ d : O → ℝ, (∀ o, 0 ≤ d o) ∧ dummy ≤ d ∧
      (∀ o, d o + ∑ t, collapse u o t = budget o) ∧
      ∑ o, (d o - dummy o) = allocated (collapse z) - allocated (collapse u) := by
  let d o := dummy o + ((∑ t, collapse z o t) - ∑ t, collapse u o t)
  have h : dummy ≤ d := fun o ↦ le_add_of_nonneg_right (sub_nonneg.mpr
    (sum_le_sum fun t _ ↦ sum_le_sum fun j _ ↦ hl o t j))
  exact ⟨d, fun o ↦ (hd o).trans (h o), h,
    fun o ↦ by rw [← ht o]; unfold d; rw [add_assoc, sub_add_cancel],
    by simp [d, sum_sub_distrib, allocated]⟩

/-- Repair a block of eligible routes and a dummy per offer. The block budget
can be any nonnegative scale, including zero. No support condition on the
collapsed table is required separately. -/
theorem Routed.repairWithDummy {allowed : O → T → D → Prop} {dummy budget : O → ℝ}
    (hn : ∀ o t d, 0 ≤ z o t d) (ha : ∀ o t d, ¬allowed o t d → z o t d = 0)
    (he : ∀ o t d, allowed o t d → edge o t)
    (hs : ∀ o, 0 ≤ s o) (hq : ∀ t, 0 ≤ q t) (hd : ∀ o, 0 ≤ dummy o)
    (ht : ∀ o, dummy o + ∑ t, collapse z o t = budget o) :
    ∃ u d, Routed edge s q allowed u ∧ u ≤ z ∧ dummy ≤ d ∧ (∀ o, 0 ≤ d o) ∧
      (∀ o, d o + ∑ t, collapse u o t = budget o) ∧
      (∑ o, (d o - dummy o)) = allocated (collapse z) - allocated (collapse u) ∧
      allocated (collapse z) - allocated (collapse u) ≤ flowViolation s q (collapse z) ∧
      ∀ o path, |routeFlow o path z - routeFlow o path u| ≤
        allocated (collapse z) - allocated (collapse u) := by
  have h (o t) (h' : ¬edge o t) : collapse z o t = 0 :=
    sum_eq_zero fun d _ ↦ ha o t d (fun a ↦ h' (he o t d a))
  obtain ⟨u,hu,hl,hv,hp⟩ := Routed.repair hn ha h hs hq
  obtain ⟨d,hd',hle,ht',heq⟩ := refundDummy hl hd ht
  exact ⟨u,d,hu,hl,hle,hd',ht',heq,hv,hp⟩

end OnlineMetricMatching.PathAllocation
