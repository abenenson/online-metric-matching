module

public import OnlineMetricMatching.RunningTime.Paths.ResidualPath

/-!
# Deleting a cycle at a repeated copy

Closing a residual cycle separates the proposed walk into a shorter
path and a permutation of the old assignment. The permutation has
nonnegative extra cost by optimality. The shorter path was already
available in the previous round, which also rules out a tie.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.Paths
open Finset Function

variable {n k : ℕ} {a b : Fin n → Fin k} {s t f : Fin k} {i j : Fin n}
  {r : ℕ} {C : Fin n → Fin k → ℝ}

lemma exchange_score (C : Fin n → Fin k → ℝ) (c : Fin n → Fin k) (h : i ≠ j) :
    score C (c ∘ Equiv.swap i j) = score C c + (C i (c j) - C i (c i)) +
      (C j (c i) - C j (c j)) := by
  have he : c ∘ Equiv.swap i j = update (update c i (c j)) j (c i) := by
    funext l
    by_cases hi : l = i
    · simp [hi,h]
    by_cases hj : l = j
    · simp [hj]
    simp [Equiv.swap_apply_of_ne_of_ne hi hj,hi,hj]
  rw [he,score_update,score_update,update_of_ne h.symm]

lemma Path.split_cycle (hp : Path a f s b) (ha : Injective a) (C : Fin n → Fin k → ℝ)
    (hi : b i ≠ a i) :
    ∃ d c, Path a f (a i) d ∧ Injective c ∧ c i = s ∧
      (∀ l, b l = a l → d l = a l ∧ c l = a l) ∧
      score C d + score C c = score C b + score C a + (C i s - C i (a i)) := by
  induction hp with
  | stop => exact (hi rfl).elim
  | @step t b hp j hj ih =>
    by_cases he : i = j
    · subst j
      refine ⟨_,a,hp.step i hj,ha,rfl,fun _ hl ↦ ⟨hl,rfl⟩,?_⟩
      ring
    rw [update_of_ne he] at hi
    obtain ⟨d,c,hd,hc,hci,hfix,hcost⟩ := ih hi
    have hcj := (hfix j hj).2
    refine ⟨d,c ∘ Equiv.swap i j,hd,hc.comp (Equiv.swap i j).injective,
      by simp [hcj],?_,?_⟩
    · intro l hl
      have hlj : l ≠ j := by
        rintro rfl
        rw [update_self,← hj] at hl
        exact (hp.legal ha).2.1 (mem_used.mpr ⟨_,hl.symm⟩)
      rw [update_of_ne hlj] at hl
      have hli : l ≠ i := fun h ↦ hi (h ▸ hl)
      rw [comp_apply,Equiv.swap_apply_of_ne_of_ne hli hlj]
      exact hfix l hl
    rw [exchange_score C c he,score_update,hci,hcj,hj]
    linarith

lemma Path.shorten (hp : Path a f s b) (ho : Optimal C a) (hi : b i ≠ a i) :
    ∃ d, Injective d ∧ a i ∉ used d ∧ (changed a d).card ≤ (changed a b).card ∧
      score C d ≤ score C b + (C i s - C i (a i)) := by
  obtain ⟨d,c,hd,hc,_,hfix,he⟩ := hp.split_cycle ho.1 C hi
  obtain ⟨hin,hfree,_⟩ := hd.legal ho.1
  refine ⟨d,hin,hfree,card_le_card ?_,by linarith [ho.2 c hc]⟩
  intro j hj
  exact mem_filter.mpr ⟨mem_univ _,fun hh ↦ (mem_filter.mp hj).2 (hfix j hh).1⟩

end OnlineMetricMatching.RunningTime.Paths
