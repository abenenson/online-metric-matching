module

public import OnlineMetricMatching.RunningTime.Assembly.ComponentKernel

/-!
# One law for every budget and component

A single collection of local rules on the original tape works for
all calls of the component routine. The numbering of each finite set
of labels is unique. At zero budget every distance in a component is
zero, and with no labels the only feasible history is empty.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.Doubling

open Finset Function Local RAM MeasureTheory
open scoped Classical

variable {k T n : ℕ} {X S : Type} [MetricSpace X]

variable {cmd : Cmd} {B : ℕ} {v : Fin k → X}

lemma normalized_nonneg (k : ℕ) : 0 ≤ normalizedRatio k := by
  have := factor_nn k
  have := SegmentGuides.m_pos k
  have := SegmentGuides.K_pos k
  unfold normalizedRatio SegmentGuides.distanceLoss
  positivity

lemma Kernel.cell (h : Kernel k T cmd B) (hk : 1 ≤ k) [Fintype X]
    (hv : Surjective v) (b : Budgets v) (c : Part X b.val) :
    ∃ G : Tape T → Rule (Point (Fin k) c) (Index v c), ObservableRule G ∧
      (∀ {n : ℕ} (x : Fin n → Point (Fin k) c) (hx : n ≤ Fintype.card (Index v c)),
        (∫ ω, cost (supply v c) x ((G ω).run x hx) ∂tapeLaw T) ≤ normalizedRatio k *
          opt (supply v c) x) ∧
      ∀ (p : Ports k T), 0 < b.val → ∀ e : Numbering v c, 0 < Fintype.card (Index v c) →
        ∀ {n : ℕ} (x : Fin n → Point (Fin k) c)
          (hx : n ≤ Fintype.card (Index v c)) (s : State), PolicyInput 29 40 p.tape e x s →
          Exec p cmd s B (fun t ↦ PolicyFrame s t ∧
            ∀ r, t.nat (s.nat 88 + r.rev.val) = (e ((G p.tape).run x hx r)).val) := by
  by_cases he : 0 < b.val ∧ 0 < Fintype.card (Index v c)
  · let e : Numbering v c := (monoEquivOfFin _ rfl).symm
    obtain ⟨G,hG,⟨P,hP,hc⟩,hE⟩ := h.scale hk hv he.1 c he.2 e
    refine ⟨G,hG,?_,?_⟩
    · intro n x hx
      rw [hP.cost_eq]
      exact hc x hx
    · intro p _ f _
      rw [Subsingleton.elim f e]
      exact hE p
  refine ⟨fun _ ↦ orderedRule _ _,fun _ _ _ _ ↦ MeasurableSet.const _,?_,
    fun _ hp _ hn ↦ (he ⟨hp,hn⟩).elim⟩
  intro n x hx
  have hz (a : Fin n → Index v c) : cost (supply v c) x a = 0 := by
    apply sum_eq_zero
    intro i _
    have hz : b.val = 0 := le_antisymm
      (not_lt.mp fun hp ↦ he ⟨hp,lt_of_lt_of_le (Nat.zero_lt_of_lt i.isLt) hx⟩) (current_nonneg b)
    apply dist_eq_zero.mpr
    apply Cell.ext_point
    have hd := component_diameter (current_nonneg b)
      ((x i).inside.trans (supply v c (a i)).inside.symm)
    conv_rhs at hd => rw [hz,mul_zero]
    exact dist_eq_zero.mp (le_antisymm hd dist_nonneg)
  simpa only [hz,integral_zero] using mul_nonneg (normalized_nonneg k) (opt_nonneg (v := supply v c)
    (x := x) hx)

theorem Kernel.family (h : Kernel k T cmd B) (hk : 1 ≤ k) [Finite X]
    (w : Fin k → X) :
    ∃ F : Tape T → Family (sites w), ObservableComponents F ∧ Marginals F (normalizedRatio k) ∧
      ∀ p : Ports k T, PolicySpec p cmd (F p.tape) 29 40 B := by
  let _ := Fintype.ofFinite (Set.range w)
  have hv : Surjective (sites w) := by
    rintro ⟨_,i,rfl⟩
    exact ⟨i,rfl⟩
  choose G hm hb he using h.cell hk hv
  exact ⟨fun ω b c ↦ G b c ω,hm,hb,fun p b hp c ↦ he b c p hp⟩

end OnlineMetricMatching.RunningTime.Doubling
