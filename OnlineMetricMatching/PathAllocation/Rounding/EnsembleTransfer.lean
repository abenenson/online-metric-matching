module

public import OnlineMetricMatching.PathAllocation.Rounding.EnsembleSwap

/-!
# An elementary grid transfer

Choose the row at the last separating level. Prepare its two paths by
local exchanges, then move one token. There is no capacity test until the
whole request is complete.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation
open Finset Function
open scoped Classical

variable {X : Type} [Fintype X] [MetricSpace X] {D : ℕ}

namespace Levels

variable (H : Levels X) {R S T : Rows D X} {h : ℕ} {a b : X} {i j : Fin D}
  {c d : Fin D → ℝ} {u v : ℝ}

theorem Rearrange.chain (p : H.Rearrange R S c u) (q : H.Rearrange S T d v)
    {w : ℝ} (hw : u + v ≤ w) : H.Rearrange R T (c + d) w := by
  refine ⟨q.good, q.total.trans p.total, ?_⟩
  simp only [Pi.add_apply, sum_add_distrib]
  exact (add_le_add p.bound q.bound).trans hw

theorem stay (hr : H.Good R) (hu : 0 ≤ u) : H.Rearrange R R 0 u :=
  ⟨hr, rfl, by simpa⟩

/-- True for a maximum on the removal path, false for a minimum on the addition path. -/
def Extreme (high : Bool) (f : Fin D → ℤ) (i : Fin D) :=
  ∀ j, if high then f j ≤ f i else f i ≤ f j

theorem high_after (hr : H.Good R) (lt : H.count R h a i < H.count R h a j) :
    Extreme true (H.count R h a ∘ Equiv.swap j i) i := by
  intro l
  simp only [↓reduceIte, comp_apply, Equiv.swap_apply_right]
  have := hr.range h a (Equiv.swap j i l) i
  omega

theorem low_after (hr : H.Good R) (lt : H.count R h a j < H.count R h a i) :
    Extreme false (H.count R h a ∘ Equiv.swap i j) i := by
  intro l
  simp only [Bool.false_eq_true, ↓reduceIte, comp_apply, Equiv.swap_apply_left]
  have := hr.range h a i (Equiv.swap i j l)
  omega

variable [ScanOrder X]

def prepare (hr : H.Good R) (high : Bool)
    (p : Extreme high (H.count R (h+1) a) i) :
    Result R 2 fun S c ↦ H.Rearrange R S c (2 * H.scale h) ∧ Extreme high (H.count S h a) i ∧
      ∀ k z, (h < k ∨ H.cell (h+1) z ≠ H.cell (h+1) a) → H.count S k z = H.count R k z := by
  by_cases good : Extreme high (H.count R h a) i
  · exact ⟨R, 0, .relax (.stay R) (Nat.zero_le _), H.stay hr (by linarith [H.pos h]), good, fun _ _ _ ↦ rfl⟩
  have aux (x : X) (e : H.cell (h+1) x = H.cell (h+1) a) (k : ℕ) (z : X)
      (hz : h < k ∨ H.cell (h+1) z ≠ H.cell (h+1) a) :
      h < k ∨ (H.cell h z ≠ H.cell h a ∧ H.cell h z ≠ H.cell h x) := by
    rcases hz with l | n
    · exact .inl l
    exact .inr ⟨fun t ↦ n (H.coarse (Nat.le_succ h) t),
      fun t ↦ n ((H.coarse (Nat.le_succ h) t).trans e)⟩
  cases high <;> simp [Extreme] at good p
  · obtain ⟨j, hj⟩ := pick good
    obtain ⟨x, e, lt⟩ := pick (H.sibling hj (.inl (p j)))
    obtain ⟨S, c, code, w, f, r⟩ := H.swap hr e.symm hj lt
    exact ⟨S, c, code, w, f.symm ▸ H.low_after hr hj, fun k z hz ↦ r k z (aux x e k z hz)⟩
  · obtain ⟨j, hj⟩ := pick good
    obtain ⟨x, e, lt⟩ := pick (H.sibling hj (.inl (p j)))
    obtain ⟨S, c, code, w, f, r⟩ := H.swap hr e.symm hj lt
    exact ⟨S, c, code, w, f.symm ▸ H.high_after hr hj, fun k z hz ↦ r k z (aux x e k z hz)⟩

/-- The sum of both directions of all exchanges below level h costs
at most one scale h. The other branch remains untouched. -/
def path (hr : H.Good R) (high : Bool) (p : Extreme high (H.count R h a) i) :
    Result R (2*h) fun S c ↦ H.Rearrange R S c (H.scale h) ∧
      (∀ k ≤ h, Extreme high (H.count S k a) i) ∧
      ∀ k z, (h ≤ k ∨ H.cell h z ≠ H.cell h a) → H.count S k z = H.count R k z := by
  induction h generalizing R with
  | zero =>
    exact ⟨R, 0, .relax (.stay R) (Nat.zero_le _), H.stay hr (H.pos 0), fun k hk ↦ Nat.eq_zero_of_le_zero hk ▸ p,
      fun _ _ _ ↦ rfl⟩
  | succ h ih =>
    obtain ⟨S, c, code, w, q, eq⟩ := H.prepare hr high p
    obtain ⟨T, d, code', w', q', eq'⟩ := ih w.good q
    have cost := w.chain H w' (w := H.scale (h+1)) (by linarith [H.grow h, H.pos h])
    refine ⟨T, c+d, .relax (code.join code') (by omega), cost, ?_, ?_⟩
    · intro k hk
      rcases Nat.eq_or_lt_of_le hk with rfl | lt
      · rw [eq' _ _ (.inl (Nat.le_succ h)), eq _ _ (.inl (Nat.lt_succ_self h))]
        exact p
      exact q' k (Nat.le_of_lt_succ lt)
    · intro k z hz
      rw [eq' k z, eq k z hz]
      exact hz.imp (Nat.le_trans (Nat.le_succ _)) fun ne e ↦ ne (H.coarse (Nat.le_succ h) e)

/-- The two preferred child counts can be put in a common row at one swap's cost. -/
def start (hd : 0 < D) (hr : H.Good R)
    (ne : H.cell h a ≠ H.cell h b) (e : H.cell (h+1) a = H.cell (h+1) b) :
    Result R 2 fun S c ↦ H.Rearrange R S c (2 * H.scale h) ∧ ∃ i,
      Extreme true (H.count S h a) i ∧ Extreme false (H.count S h b) i := by
  have ready := H.stay hr (u := 2 * H.scale h) (by linarith [H.pos h])
  have un : (univ : Finset (Fin D)).Nonempty := ⟨⟨0, hd⟩, mem_univ _⟩
  obtain ⟨i, _, hi⟩ := pick (exists_max_image univ (H.count R h a) un)
  obtain ⟨j, _, hj⟩ := pick (exists_min_image univ (H.count R h b) un)
  have pa : Extreme true (H.count R h a) i := fun l ↦ by simpa using hi l (mem_univ l)
  have pb : Extreme false (H.count R h b) j := fun l ↦ by simpa using hj l (mem_univ l)
  by_cases ha : H.count R h a j < H.count R h a i
  · by_cases hb : H.count R h b j < H.count R h b i
    · obtain ⟨x, ex, lt⟩ := pick (H.sibling hb (.inr ⟨hr.range _ _ _ _, a, e, ne, ha⟩))
      obtain ⟨S, c, code, w, f, eq⟩ := H.swap hr ex.symm hb lt
      have n : H.cell h a ≠ H.cell h x := by
        intro t
        rw [H.same t] at ha
        exact lt.not_ge ha.le
      refine ⟨S, c, code, w, i, ?_, ?_⟩
      · rwa [eq _ _ (.inr ⟨ne, n⟩)]
      · rw [f]; exact H.low_after hr hb
    · exact ⟨R, 0, .relax (.stay R) (Nat.zero_le _), ready, i, pa, fun l ↦ by
        simpa using (le_of_not_gt hb).trans (hj l (mem_univ l))⟩
  · exact ⟨R, 0, .relax (.stay R) (Nat.zero_le _), ready, j, fun l ↦ by
      simpa using (hi l (mem_univ l)).trans (le_of_not_gt ha), pb⟩

omit [ScanOrder X] in
theorem finish (hr : H.Good R) (pos : 0 < mass R a)
    (ne : H.cell h a ≠ H.cell h b) (e : H.cell (h+1) a = H.cell (h+1) b)
    (pa : ∀ k ≤ h, Extreme true (H.count R k a) i)
    (pb : ∀ k ≤ h, Extreme false (H.count R k b) i) :
    0 < R i a ∧ H.Good (move R i a b) := by
  have live : 0 < R i a := by
    by_contra! hn
    exact pos.not_ge (sum_nonpos fun l _ ↦ le_trans (by simpa using pa 0 (Nat.zero_le _) l) hn)
  refine ⟨live, move_live hr.live live b, ?_⟩
  intro k z l m
  rw [H.count_move, H.count_move]
  have old := hr.range k z l m
  by_cases hk : h < k
  · simpa [H.coarse hk e] using old
  have hk' := le_of_not_gt hk
  by_cases ea : H.cell k a = H.cell k z
  · have eb : H.cell k b ≠ H.cell k z := fun t ↦ ne (H.coarse hk' (ea.trans t.symm))
    have top : H.count R k z l ≤ H.count R k z i := by
      rw [← H.same ea]; simpa using pa k hk' l
    simp only [ea, eb, ↓reduceIte]
    split_ifs <;> subst_vars <;> omega
  by_cases eb : H.cell k b = H.cell k z
  · have bot : H.count R k z i ≤ H.count R k z m := by
      rw [← H.same eb]; simpa using pb k hk' m
    simp only [ea, eb, ↓reduceIte]
    split_ifs <;> subst_vars <;> omega
  simpa [ea, eb] using old

/-- Transfer one tick, counting all row movements including the exchanges. -/
def transferData (hd : 0 < D) (hr : H.Good R) (pos : 0 < mass R a) (b : X) :
    Result R (4 * H.top + 3) fun S c ↦ H.Good S ∧
      (∀ z, mass S z = mass R z + (unitAt b z - unitAt a z)) ∧
      ∑ i, c i ≤ 9 * dist a b := by
  by_cases ab : a = b
  · subst b
    exact ⟨R, 0, .relax (.stay R) (Nat.zero_le _), hr, by simp, by simp⟩
  let s := (range (H.top+1)).filter fun k ↦ H.cell k a ≠ H.cell k b
  have sn : s.Nonempty := ⟨0, by simp [s, H.zero, ab]⟩
  let h := s.max' sn
  obtain ⟨mem, ne⟩ := mem_filter.mp (show h ∈ s from max'_mem _ _)
  have e : H.cell (h+1) a = H.cell (h+1) b := by
    have le := mem_range.mp mem
    have nt : h ≠ H.top := fun t ↦ ne (t.symm ▸ H.root a b)
    by_contra nn
    have : h+1 ≤ h := le_max' s _ (mem_filter.mpr ⟨mem_range.mpr (by omega), nn⟩)
    omega
  obtain ⟨S, c, code, w, existsRow⟩ := H.start hd hr ne e
  obtain ⟨i, u, v⟩ := pick existsRow
  obtain ⟨T, d, code', w', pa, eq⟩ := H.path w.good true u
  rw [← eq h b (.inl le_rfl)] at v
  obtain ⟨U, f, code'', w'', pb, eq'⟩ := H.path w'.good false v
  have p : 0 < mass U a := by rwa [w''.total, w'.total, w.total]
  obtain ⟨l, g⟩ := H.finish w''.good p ne e
    (fun k hk ↦ by rw [eq' k a (.inr ne)]; exact pa k hk) pb
  have fuel : 2 + 2*h + 2*h + 1 ≤ 4 * H.top + 3 := by
    have := mem_range.mp mem
    omega
  refine ⟨_, _, .relax (((code.join code').join code'').join (.step U i a b l)) fuel, g,
    ?_, ?_⟩
  · intro z
    rw [mass_move, w''.total, w'.total, w.total]
  · simp only [Pi.add_apply, sum_add_distrib, sum_charge]
    linarith [w.bound, w'.bound, w''.bound, H.sep h a b ne]

theorem transfer (hd : 0 < D) (hr : H.Good R) (pos : 0 < mass R a) (b : X) :
    ∃ S c, Nonempty (Walk R S c (4 * H.top + 3)) ∧ H.Good S ∧
      (∀ z, mass S z = mass R z + (unitAt b z - unitAt a z)) ∧
      ∑ i, c i ≤ 9 * dist a b :=
  ⟨_, _, ⟨(H.transferData hd hr pos b).walk⟩, (H.transferData hd hr pos b).valid⟩

end Levels
end OnlineMetricMatching.PathAllocation
