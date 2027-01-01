module

public import OnlineMetricMatching.PathAllocation.Execution.Game.ArrayGameInput

/-!
# Constructing the input context

The copy scan counts every label, including repeated sites. Chronological
request numbers are reversed only when indexing the newest-first history.
`context` combines these two facts with the marks and pooled inventory.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayGameInput

open LocalArrays Finset
open LocalArrays.Expr (idx sumN)
open ArraySites (Reads)
open SampleService (prefixData batchIndex)
open scoped Classical

variable {X L : Type} [Fintype X] [Fintype L] {Γ : Scope} {v : Γ.Val}
  {n t s b : ℕ} {u : Input} {a : Mem} {i : Expr Γ ℕ}
  {e : Fin (Fintype.card X) ≃ X} {D : SiteMetric X}
  {w : L → X} {f : L ≃ Fin (Fintype.card L)} {x : Fin n → X}

private theorem atSite_read (metric : ArrayMetric.Context u b w f x e D)
    (one : 1 ≤ b) {p : X} (hi : Reads u a v s b i (e.symm p).val) (l : L) :
    Reads u a (Γ := Γ.indexed) (v, (f l).val) s b (atSite i.outer idx)
      (if p = w l then 1 else 0) := by
  have hl := metric.label (Γ := Γ.indexed) (a := a) (z := (v, (f l).val))
    (s := s) (j := idx) (c := l) ⟨trivial, rfl⟩
  refine ⟨⟨hi.ok, hl.ok, fun _ ↦ ⟨hl.ok, hi.ok, fun _ ↦ one, fun _ ↦ Nat.zero_le _⟩,
    fun _ ↦ Nat.zero_le _⟩, ?_⟩
  let y := (ArraySites.siteIndex (idx (Γ := Γ))).eval u a (v, (f l).val)
  change (if i.eval u a v ≤ y then (if y ≤ i.eval u a v then 1 else 0) else 0) = _
  have hy : y = (e.symm (w l)).val := hl.eval
  rw [hi.eval, hy]
  by_cases h : p = w l
  · simp [h]
  have ne : (e.symm p).val ≠ (e.symm (w l)).val :=
    fun he ↦ h (e.symm.injective (Fin.ext he))
  rw [ite_eq_right h]
  split_ifs <;> omega

private theorem capacity_read (metric : ArrayMetric.Context u b w f x e D)
    (hk : 1 ≤ u.k) (hb : budget u.k ≤ b) (hm : u.m = Fintype.card L) (hmk : u.m ≤ u.k)
    {p : X} (hi : Reads u a v s b i (e.symm p).val) :
    Reads u a v s b (cap i) (u.k^8 * BatchedGame.capacity w p) := by
  have c : ArrayControls.Valid u a v s b := ArrayControls.valid hk ((controls_le _).trans hb)
  have one := hk.trans c.size_le
  have labels := hmk.trans c.size_le
  have term := atSite_read metric one hi
  have count : Reads u a v s b (sumN Expr.m (atSite i.outer idx))
      (BatchedGame.capacity w p) := by
    constructor
    · refine ⟨trivial, labels, fun j hj ↦ ?_⟩
      obtain ⟨l, rfl⟩ : ∃ l, (f l).val = j :=
        ⟨f.symm ⟨j, lt_of_lt_of_eq hj hm⟩, by simp⟩
      exact ⟨(term l).ok, (term l).eval.trans_le (by split <;> omega)⟩
    change (∑ j ∈ range u.m, (atSite i.outer idx).eval u a (v, j)) = _
    rw [hm, ← Fin.sum_univ_eq_sum_range]
    refine (f.sum_comp (fun j ↦ (atSite i.outer idx).eval u a (v, j.val))).symm.trans ?_
    exact sum_congr rfl fun l _ ↦ (term l).eval
  have bound : BatchedGame.capacity w p ≤ b := by
    refine (single_le_sum (f := BatchedGame.capacity w) (fun _ _ ↦ Nat.zero_le _)
      (mem_univ p)).trans ?_
    rw [BatchedGame.capacity_total, ← hm]
    exact labels
  exact ⟨⟨c.M_ok, count.ok, c.M_le, count.eval.trans_le bound⟩,
    congrArg (u.k^8 * ·) count.eval⟩

variable [Nonempty X] [MetricSpace X] {run : Fin 2} {Ω : Tape X (topLevel u.k + 1)}
  {y : Fin (t / u.k^8 + 1) → X × ℝ} {q : X → ℕ}

/-- The input of a single call, before spending any of the pooled ticks.
The marks are needed only for the observed prefix. On run zero their
agreement with `markAt` asks for the constant mark alone. -/
theorem context (metric : ArrayMetric.Context u b w f x e D)
    (raw : ArrayRaw.Context u b e D run Ω)
    (hd : ∀ p r, dist p r = (D.dist p r : ℝ))
    (hk : 1 ≤ u.k) (bounds : SampleParameters.Bounds u.k) (hb : budget u.k ≤ b)
    (hm : u.m = Fintype.card L) (hmk : u.m ≤ u.k) (hn : u.n = n) (hnm : n ≤ u.m)
    (ht : t < n * u.k^8)
    (hx : ∀ (j : Fin (t / u.k^8 + 1)) (hj : j.val < n),
      (y j).1 = x (Fin.rev ⟨j.val, hj⟩))
    (valid : ∀ j, 1 / (u.k : ℝ) ≤ (y j).2 ∧ (y j).2 ≤ (u.k : ℝ)^4)
    (marks : ∀ j, (y j).2 = markAt u a run j.val)
    (limit : ∀ p, q p ≤ u.k^33) (pos : 0 < ∑ p, q p)
    (stored : ∀ p, a.nat (2 * (pooledBase u.k + (e.symm p).val) + 1) = q p) :
    Context u a s b e run (prefixData D Ω w t y q) := by
  have full := SampleService.prefix_capacity D Ω w y q
  have time := ht.trans_le (Nat.mul_le_mul_right _ hnm)
  have small : u.m * u.k^8 ≤ u.k^10 := by
    refine (Nat.mul_le_mul_right _ hmk).trans ?_
    rw [mul_comm, ← pow_succ]
    exact Nat.pow_le_pow_right hk (by decide)
  have read : ticks u a e = q := funext stored
  have live : ∃ p, 0 < q p := by
    obtain ⟨p, _, hp⟩ := exists_ne_zero_of_sum_ne_zero pos.ne'
    exact ⟨p, Nat.pos_of_ne_zero hp⟩
  have mark_eq (j : Fin (t+1)) : rowMark u a run j = (y (batchIndex u.k j)).2 :=
    (marks (batchIndex u.k j)).symm
  refine ⟨raw, hd, hk, bounds, hb, hmk, hn.trans_le hnm, by rwa [hn], ?_, full,
    ?_, ?_, rfl, rfl, rfl, ?_, ?_, SampleService.prefix_live D Ω w y q live,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [full, ← hm]
    exact time
  · rw [hm]
    rfl
  · rw [hm] at small
    exact small
  · intro j
    rw [mark_eq]
    exact valid _
  · intro j
    rw [mark_eq]
    rfl
  · rw [read]
    exact limit
  · intro p
    rw [read]
    exact mem_filter.trans (and_iff_right (mem_univ p))
  · rw [read]
    rfl
  · intro Γ a' v i p hi
    exact capacity_read metric hk hb hm hmk hi
  · intro Γ a' v i j hi
    have hj := (Nat.le_of_lt_succ j.isLt).trans_lt ht
    have lt := (Nat.div_lt_iff_lt_mul (Nat.pow_pos hk)).mpr hj
    have bound : j.val ≤ b := by
      have hp := (Nat.pow_le_pow_left (Nat.le_succ u.k) 10).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide : 10 ≤ 100))
      exact (Nat.le_of_lt_succ j.isLt).trans (time.le.trans
        (small.trans (hp.trans ((base_le _).trans hb))))
    have r := row_read hk hb hi bound
    let l : Fin n := ⟨j.val / u.k^8, lt⟩
    have hr : Reads u a' v s b (row i) l.rev.rev.val := by rw [Fin.rev_rev]; exact r
    change Reads u a' v s b (xs i) (e.symm (y (batchIndex u.k j)).1).val
    rw [hx _ lt]
    exact metric.request (r := l.rev) hr

end OnlineMetricMatching.PathAllocation.ArrayGameInput
