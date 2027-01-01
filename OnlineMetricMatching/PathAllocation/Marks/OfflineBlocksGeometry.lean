module

public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

public import OnlineMetricMatching.PathAllocation.Marks.OfflineBlocksCertificate

/-!
# Geometry of a splice in the permutation of active starts
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.OfflineMarks

open Finset

variable {X : Type} [MetricSpace X] {n k D : ℕ}

/-- Lengths are indexed by current starts or the last start of a discarded cycle. -/
structure Layout (n : ℕ) where
  U : Finset (Fin n)
  p : Equiv.Perm (Fin n)
  w : Fin n → ℝ
  b : Fin n → Fin n
  t : Fin n → ℝ

/-- The endpoint bound records the unused suffix of the walk from every occurrence. -/
structure Sound (x y : Fin n → X) (a : Fin n → ℝ) (π : Equiv.Perm (Fin n))
    (g : Layout n) : Prop where
  fixed : ∀ i ∉ g.U, g.p i = i
  start : ∀ i ∈ g.U, g.b i = i ∧ g.t i = 0
  unused : ∀ i, g.b i ≠ i → g.w i = 0
  nonneg : ∀ i, 0 ≤ g.w i
  unit : ∀ i, 0 < g.w i → 1 ≤ g.w i
  length : (∑ i, g.w i) ≤ budget x y a π g.U
  pos : ∀ i, 0 ≤ g.t i
  suffix : ∀ i, dist (x i) (y (g.p (g.b i))) ≤ g.w (g.b i) - g.t i
  pair : ∀ i j, g.b i = g.b j → dist (x i) (x j) ≤ |g.t i - g.t j|

variable {x y : Fin n → X} {a : Fin n → ℝ} {π : Equiv.Perm (Fin n)}
variable {g : Layout n} {i r : Fin n}

theorem Sound.offset (h : Sound x y a π g) (q : Fin n) : g.t q ≤ g.w (g.b q) :=
  sub_nonneg.mp (dist_nonneg.trans (h.suffix q))

theorem Sound.front (h : Sound x y a π g) (hi : i ∈ g.U) (q : Fin n) (hq : g.b q = i) :
    dist (x i) (x q) ≤ g.t q := by
  have f := h.pair q i (hq.trans (h.start i hi).1.symm)
  rwa [dist_comm, (h.start i hi).2, sub_zero, abs_of_nonneg (h.pos q)] at f

/-- Local control of a two-entry change in a sum. -/
theorem sum_pair {f f' : Fin n → ℝ} (ne : i ≠ r)
    (same : ∀ q, q ≠ i → q ≠ r → f' q = f q) :
    ∑ q, f' q = (∑ q, f q) + (f' i - f i) + (f' r - f r) := by
  have e (q : Fin n) : f' q = f q + (if q = i then f' i - f i else 0) +
      (if q = r then f' r - f r else 0) := by
    by_cases u : q = i
    · subst q; simp [ne]
    by_cases v : q = r
    · subst q; simp [ne.symm]
    simp [u, v, same q u v]
  calc
    _ = _ := sum_congr rfl fun q _ ↦ e q
    _ = _ := by rw [sum_add_distrib, sum_add_distrib]; simp

/-- Attach the block at i after its predecessor r. -/
def splice (g : Layout n) (a : Fin n → ℝ) (i r : Fin n) : Layout n where
  U := g.U.erase i
  p := (Equiv.swap i r).trans g.p
  w q := if q = i then 0 else if q = r then g.w r + a i + g.w i else g.w q
  b q := if g.b q = i then r else g.b q
  t q := if g.b q = i then g.w r + a i + g.t q else g.t q

private theorem bridge (h : Sound x y a π g) (ha : ∀ q, a q = dist (x q) (y q))
    (hi : i ∈ g.U) (hr : g.p r = i) {u v : Fin n} (hu : g.b u = r) (hv : g.b v = i) :
    dist (x u) (x v) ≤ |g.t u - (g.w r + a i + g.t v)| := by
  have e := h.suffix u
  rw [hu, hr] at e
  have d := dist_triangle4 (x u) (y i) (x i) (x v)
  rw [dist_comm (y i), ← ha i] at d
  exact le_trans (by linarith [h.front hi v hv]) (neg_le_abs _)

private theorem splice_pair (h : Sound x y a π g) (ha : ∀ q, a q = dist (x q) (y q))
    (hi : i ∈ g.U) (hr : g.p r = i) (u v : Fin n)
    (e : (splice g a i r).b u = (splice g a i r).b v) :
    dist (x u) (x v) ≤ |(splice g a i r).t u - (splice g a i r).t v| := by
  by_cases hu : g.b u = i <;> by_cases hv : g.b v = i <;> simp [splice, hu, hv] at e ⊢
  · exact h.pair u v (hu.trans hv.symm)
  · rw [dist_comm, abs_sub_comm]
    exact bridge h ha hi hr e.symm hu
  · exact bridge h ha hi hr e hv
  · exact h.pair u v e

private theorem splice_suffix (h : Sound x y a π g) (ha : ∀ q, a q = dist (x q) (y q))
    (hr : g.p r = i) (ne : i ≠ r) (q : Fin n) :
    dist (x q) (y ((splice g a i r).p ((splice g a i r).b q))) ≤
      (splice g a i r).w ((splice g a i r).b q) - (splice g a i r).t q := by
  have e := h.suffix q
  by_cases hi : g.b q = i
  · rw [hi] at e
    simp only [splice, hi, ite_true, ite_eq_right ne.symm, Equiv.trans_apply,
      Equiv.swap_apply_right]
    linarith
  by_cases hj : g.b q = r
  · rw [hj, hr] at e
    have d := dist_triangle4 (x q) (y i) (x i) (y (g.p i))
    rw [dist_comm (y i), ← ha i] at d
    have f : dist (x i) (y (g.p i)) ≤ g.w i := by
      have hh : i ∈ g.U := by
        by_contra hn
        exact ne (g.p.injective ((h.fixed i hn).trans hr.symm))
      simpa [(h.start i hh).1, (h.start i hh).2] using h.suffix i
    simp only [splice, hj, ite_eq_right ne.symm, ite_true,
      Equiv.trans_apply, Equiv.swap_apply_right]
    linarith
  simpa [splice, hi, hj, Equiv.swap_apply_of_ne_of_ne hi hj] using e

theorem budget_erase (x y : Fin n → X) (a : Fin n → ℝ) (π : Equiv.Perm (Fin n))
    {U : Finset (Fin n)} (hi : i ∈ U) :
    budget x y a π (U.erase i) = budget x y a π U + a i := by
  rw [budget, budget, compl_erase, sum_insert (by simp [hi])]
  ring

theorem splice_sound (h : Sound x y a π g) (ha : ∀ q, a q = dist (x q) (y q))
    (hi : i ∈ g.U) (hr : g.p r = i) (ne : i ≠ r) (hw : 1 ≤ g.w i) :
    Sound x y a π (splice g a i r) := by
  have ar : r ∈ g.U := by
    by_contra hn
    exact ne (hr.symm.trans (h.fixed r hn))
  have hsum : 1 ≤ g.w r + a i + g.w i := by
    have : 0 ≤ a i := by rw [ha]; exact dist_nonneg
    linarith [h.nonneg r]
  constructor
  · intro q hq
    by_cases e : q = i
    · simp [splice, e, hr]
    have er : q ≠ r := by rintro rfl; exact hq (mem_erase.mpr ⟨ne.symm, ar⟩)
    exact (congrArg g.p (Equiv.swap_apply_of_ne_of_ne e er)).trans
      (h.fixed q (fun f ↦ hq (mem_erase.mpr ⟨e, f⟩)))
  · intro q hq
    obtain ⟨e, f⟩ := mem_erase.mp hq
    simp [splice, (h.start q f).1, (h.start q f).2, e]
  · intro q hq
    by_cases qi : q = i
    · simp [splice, qi]
    have u : g.b q ≠ q := by
      intro e
      exact hq (by simp [splice, e, qi])
    have qr : q ≠ r := by rintro rfl; exact u (h.start _ ar).1
    simp [splice, qi, qr, h.unused q u]
  · intro q
    simp only [splice]
    split_ifs <;> first | exact le_rfl | exact h.nonneg q | linarith
  · intro q
    simp only [splice]
    split_ifs <;> first | exact h.unit q | exact fun _ ↦ hsum | simp
  · have e := sum_pair (f := g.w) (f' := (splice g a i r).w) ne
      (fun q qi qr ↦ by simp [splice, qi, qr])
    rw [e, show (splice g a i r).U = g.U.erase i from rfl, budget_erase _ _ _ _ hi]
    simp only [splice, ite_true, ite_eq_right ne.symm]
    linarith [h.length]
  · intro q
    simp only [splice]
    split
    · rw [ha]; exact add_nonneg (add_nonneg (h.nonneg r) dist_nonneg) (h.pos q)
    · exact h.pos q
  · exact splice_suffix h ha hr ne
  · exact splice_pair h ha hi hr

/-- Information passed from the geometric step to the score accounting. -/
structure Move (a : Fin n → ℝ) (i : Fin n) (g f : Layout n) : Prop where
  erase : f.U = g.U.erase i
  kept : ∀ q, q ≠ i → g.w q ≤ f.w q
  longer : ∀ q, g.w (g.b q) ≤ f.w (f.b q)
  form : f.w = g.w ∨ ∃ r, i ≠ r ∧ f = splice g a i r

/-- Close a one-block cycle in place, or splice into the unique predecessor. -/
theorem Sound.remove (h : Sound x y a π g) (ha : ∀ q, a q = dist (x q) (y q))
    (hi : i ∈ g.U) (hw : 0 < g.w i) :
    ∃ f, Sound x y a π f ∧ Move a i g f := by
  have ai : 0 ≤ a i := by rw [ha]; exact dist_nonneg
  let r := g.p.symm i
  have hr : g.p r = i := g.p.apply_symm_apply i
  by_cases ne : i = r
  · refine ⟨{ g with U := g.U.erase i }, ?_,
      ⟨rfl, fun _ _ ↦ le_rfl, fun _ ↦ le_rfl, Or.inl rfl⟩⟩
    refine ⟨?_, fun q hq ↦ h.start q (mem_erase.mp hq).2, h.unused, h.nonneg, h.unit,
      ?_, h.pos, h.suffix, h.pair⟩
    · intro q hq
      by_cases eq : q = i
      · exact eq.symm ▸ (congrArg g.p ne).trans hr
      exact h.fixed q fun f ↦ hq (mem_erase.mpr ⟨eq, f⟩)
    · change (∑ q, g.w q) ≤ budget x y a π (g.U.erase i)
      rw [budget_erase _ _ _ _ hi]
      exact h.length.trans (le_add_of_nonneg_right ai)
  change i ≠ r at ne
  refine ⟨_, splice_sound h ha hi hr ne (h.unit i hw),
    ⟨rfl, ?_, ?_, Or.inr ⟨r, ne, rfl⟩⟩⟩
  · intro q qi
    by_cases qr : q = r
    · simp only [splice, qr, ite_eq_right ne.symm, ite_true]
      linarith
    simp [splice, qi, qr]
  · intro q
    by_cases qi : g.b q = i
    · simp only [splice, qi, ite_true, ite_eq_right ne.symm]
      linarith [h.nonneg r]
    by_cases qr : g.b q = r
    · simp only [splice, qr, ite_eq_right ne.symm, ite_true]
      linarith
    simp [splice, qi, qr]

/-- The singleton partition follows the comparison permutation. -/
def initial (x y : Fin n → X) (π : Equiv.Perm (Fin n)) : Layout n :=
  ⟨univ, π, fun i ↦ dist (x i) (y (π i)), id, fun _ ↦ 0⟩

theorem initial_sound (lo : ∀ u v : X, u ≠ v → 1 ≤ dist u v) :
    Sound x y a π (initial x y π) := by
  refine ⟨by simp [initial], by simp [initial], by simp [initial],
    fun _ ↦ dist_nonneg, fun _ h ↦ lo _ _ (dist_pos.mp h), by simp [budget, initial],
    fun _ ↦ le_rfl, by simp [initial], ?_⟩
  intro i j e
  change i = j at e
  simp [e]

end OnlineMetricMatching.PathAllocation.OfflineMarks
