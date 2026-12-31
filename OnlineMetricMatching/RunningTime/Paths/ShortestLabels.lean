module

public import OnlineMetricMatching.RunningTime.Paths.Relaxation

/-!
# Optimality of the residual distance table

After r rounds the label at a copy beats every way of freeing it
that changes at most r rows. Restore the owner of that copy to recover
a candidate for the preceding round. Conversely every retained label
represents a simple path, by deleting a cycle at any repeated row.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.Paths
open Finset Function

variable {n k : ℕ} {a b : Fin n → Fin k} {s t f : Fin k} {i j : Fin n}
  {r : ℕ} {C : Fin n → Fin k → ℝ}

lemma free_label (C : Fin n → Fin k → ℝ) (hs : s ∉ used a) (r : ℕ) :
    (table C a r).get s = some ⟨0,s,a⟩ := by
  have he : owner a s = none := by
    cases h : owner a s with
    | none => rfl
    | some l => exact (hs (mem_used.mpr ⟨_,owner_some h⟩)).elim
  induction r with
  | zero => simp [table_zero,initial,he]
  | succ r ih => simp [table_next,relax,he,ih]

lemma table_bound (ho : Optimal C a) (hb : Injective b) (hs : s ∉ used b)
    (hr : (changed a b).card ≤ r) :
    Beats ((table C a r).get s) (score C b - score C a) := by
  induction r generalizing b s with
  | zero =>
    have he : b = a := by
      funext i
      by_contra h
      have hh := card_pos.mpr (show (changed a b).Nonempty from ⟨i,by simp [changed,h]⟩)
      omega
    subst b
    exact ⟨_,free_label C hs 0,sub_nonneg.mpr le_rfl⟩
  | succ r ih =>
    by_cases hf : s ∈ used a
    · obtain ⟨i,rfl⟩ := mem_used.mp hf
      have hi : b i ≠ a i := fun he ↦ hs (mem_used.mpr ⟨i,he⟩)
      have hl := changed_restore hi
      have hh := ih (replace_inj hb hs i) (replace_avoids hb hs i) (by omega)
      rw [table_next]
      apply (relax_edge (C := C) ho.1 i hh).trans
      rw [score_update]
      linarith
    exact ⟨_,free_label C hf _,sub_nonneg.mpr (ho.2 b hb)⟩

lemma table_path (ho : Optimal C a) {e : Label n k} (he : (table C a r).get s = some e) :
    Path a e.data.1 s e.data.2 ∧ (changed a e.data.2).card ≤ r ∧
      e.key = score C e.data.2 - score C a := by
  induction r generalizing e s with
  | zero =>
    rw [table_zero,initial] at he
    cases h : owner a s with
    | some l => simp [h] at he
    | none =>
      simp only [h,Option.isSome_none,Bool.false_eq_true,ite_false,Option.some.injEq] at he
      subst e
      exact ⟨.stop (owner_none h),by simp [changed],by simp⟩
  | succ r ih =>
    rw [table_next] at he
    rcases relax_cases he with he|⟨i,t,q,rfl,hq,rfl,hlt⟩
    · obtain ⟨hp,hc,hv⟩ := ih he
      exact ⟨hp,Nat.le_succ_of_le hc,hv⟩
    obtain ⟨hp,hc,hv⟩ := ih hq
    have hi : q.data.2 i = a i := by
      by_contra h
      obtain ⟨d,hd,hf,hl,he⟩ := hp.shorten ho h
      apply hlt
      apply (table_bound ho hd hf (hl.trans hc)).trans
      simp only [advance,hv]
      linarith
    refine ⟨hp.step i hi,(changed_step ..).trans (Nat.succ_le_succ hc),?_⟩
    simp only [advance,hv,score_update,hi]
    ring

lemma table_complete (ho : Optimal C a) (hk : n < k) (s : Fin k) :
    ∃ e, (table C a n).get s = some e := by
  obtain ⟨t,_,ht⟩ := exists_mem_notMem_of_card_lt_card
    (show (used a).card < (univ : Finset (Fin k)).card by simpa [used_card ho.1])
  by_cases hs : s ∈ used a
  · obtain ⟨i,rfl⟩ := mem_used.mp hs
    have hr : (changed a (update a i t)).card ≤ n := by
      simpa using card_le_univ (changed a (update a i t))
    obtain ⟨e,he,_⟩ := table_bound ho (replace_inj ho.1 ht i) (replace_avoids ho.1 ht i) hr
    exact ⟨_,he⟩
  exact ⟨_,free_label C hs _⟩

end OnlineMetricMatching.RunningTime.Paths
