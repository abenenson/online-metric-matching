module

public import OnlineMetricMatching.PathAllocation.Rounding.EnsembleTransfer

/-!
# One complete request

The input is a service vector in ticks. In the middle of the update the
ensemble may exceed leaf capacities. The bound on the new cumulative service
implies feasibility of every row at the request boundary.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation
open Finset Function
open scoped Classical

variable {X : Type} [Fintype X] [MetricSpace X] {D : ℕ}

def addRequest (R : Rows D X) (a : X) : Rows D X := fun i z ↦ R i z + unitAt a z

omit [Fintype X] [MetricSpace X] in
theorem mass_addRequest (R : Rows D X) (a z : X) :
    mass (addRequest R a) z = mass R z + D * unitAt a z := by
  simp [mass, addRequest, sum_add_distrib]

def tickCost (a : X) (s : X → ℕ) : ℝ := ∑ z, s z * dist a z

namespace Levels

variable (H : Levels X) {R : Rows D X}

theorem add_good (hr : H.Good R) (a : X) : H.Good (addRequest R a) := by
  constructor
  · intro i x
    exact add_nonneg (hr.live i x) (by unfold unitAt; split <;> decide)
  intro k z i j
  have p := hr.range k z i j
  unfold count addRequest
  simp only [ite_add_zero, sum_add_distrib]
  unfold count at p
  omega

variable [ScanOrder X]

def ticks (hd : 0 < D) (a : X) (hr : H.Good R) (s : X → ℕ) (n : ℕ)
    (total : ∑ z, s z = n) (enough : (n : ℤ) ≤ mass R a) :
    Result R ((4 * H.top + 3) * n) fun S c ↦ H.Good S ∧
      (∀ z, mass S z = mass R z + s z - n * unitAt a z) ∧
      ∑ i, c i ≤ 9 * tickCost a s := by
  induction n generalizing R s with
  | zero =>
    have e : s = 0 := by
      funext z
      exact Nat.eq_zero_of_le_zero ((single_le_sum (f := s) (fun _ _ ↦ Nat.zero_le _)
        (mem_univ z)).trans total.le)
    subst s
    exact ⟨R, 0, .relax (.stay R) (Nat.zero_le _), hr, by simp, by simp [tickCost]⟩
  | succ n ih =>
    obtain ⟨b, _, hb⟩ := pick (exists_ne_zero_of_sum_ne_zero (total ▸ Nat.succ_ne_zero n :
      ∑ z, s z ≠ 0))
    let t := fun z ↦ s z - if z = b then 1 else 0
    have e (z) : t z + (if z = b then 1 else 0) = s z := by
      unfold t
      split <;> subst_vars <;> omega
    have sm := congrArg (fun f : X → ℕ ↦ ∑ z, f z) (funext e)
    simp only [sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte, total] at sm
    have diff (z) : (t z : ℤ) + unitAt b z = s z := by
      rw [← e z]
      simp [unitAt]
    have pay : tickCost a t + dist a b = tickCost a s := by
      unfold tickCost
      conv => rhs; arg 2; ext z; rw [← e z]
      simp [add_mul, ite_mul, sum_add_distrib]
    obtain ⟨S, c, w, g, m, l⟩ := H.transferData hd hr (a := a) (by omega) b
    have h : (n : ℤ) ≤ mass S a := by
      rw [m]
      unfold unitAt
      split_ifs <;> omega
    obtain ⟨T, d, w', g', m', l'⟩ := ih g t (by omega) h
    refine ⟨T, c+d, .relax (w.join w') (by rw [Nat.mul_succ, Nat.add_comm]), g', ?_, ?_⟩
    · intro z
      rw [m', m, ← diff z, Nat.cast_succ, add_mul, one_mul]
      omega
    · simp only [Pi.add_apply, sum_add_distrib]
      linarith

omit [ScanOrder X] in
theorem capacity (hr : H.Good R) (cap : X → ℤ)
    (bound : ∀ z, mass R z ≤ D * cap z) (i : Fin D) (z : X) : R i z ≤ cap z := by
  by_contra! h
  have lo (j : Fin D) (_ : j ∈ univ) : cap z ≤ R j z := by
    have p := hr.range 0 z i j
    simp only [H.bottom] at p
    omega
  have gt := sum_lt_sum lo ⟨i, mem_univ _, h⟩
  exact (bound z).not_gt (by simpa [mass] using gt)

/-- Full arrival. In particular the next request needs no slack invariant. -/
def requestData (hd : 0 < D) (hr : H.Good R) (a : X) (s : X → ℕ)
    (hs : ∑ z, s z = D) (cap : X → ℤ) (bound : ∀ z, mass R z + s z ≤ D * cap z) :
    Result (addRequest R a) ((4 * H.top + 3) * D) fun S c ↦ H.Good S ∧
      (∀ z, mass S z = mass R z + s z) ∧ (∀ i z, S i z ≤ cap z) ∧
      ∑ i, c i ≤ 9 * tickCost a s := by
  have t : 0 ≤ mass R a := sum_nonneg fun i _ ↦ hr.live i a
  obtain ⟨S, c, w, g, m, pay⟩ := H.ticks hd a (H.add_good hr a) s D hs
    (by simpa [mass_addRequest, unitAt] using t)
  have eq (z) : mass S z = mass R z + s z := by
    rw [m, mass_addRequest]
    omega
  exact ⟨S, c, w, g, eq, H.capacity g cap (fun z ↦ (eq z).trans_le (bound z)), pay⟩

theorem request (hd : 0 < D) (hr : H.Good R) (a : X) (s : X → ℕ)
    (hs : ∑ z, s z = D) (cap : X → ℤ) (bound : ∀ z, mass R z + s z ≤ D * cap z) :
    ∃ S c, Nonempty (Walk (addRequest R a) S c ((4 * H.top + 3) * D)) ∧ H.Good S ∧
      (∀ z, mass S z = mass R z + s z) ∧ (∀ i z, S i z ≤ cap z) ∧
      ∑ i, c i ≤ 9 * tickCost a s :=
  ⟨_, _, ⟨(H.requestData hd hr a s hs cap bound).walk⟩, (H.requestData hd hr a s hs cap bound).valid⟩

end Levels
end OnlineMetricMatching.PathAllocation
