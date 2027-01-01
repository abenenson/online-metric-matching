module

public import OnlineMetricMatching.PathAllocation.Execution.Marks.ArrayMarkProgramExpr

/-!
# Loop rules for the three marker tables

`traverse` preserves the lower scalar registers. `writeFlag` and `writeScore`
describe exactly the entry changed by a store.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayMarkProgram

open LocalArrays
open ArraySites (Reads)
open TwoPass

variable {X : Type} [MetricSpace X] {n b : ℕ} {u : Input}
  (E : Env X n u b) {m : Mem} {F : Fin n → ℕ} {Y : Fin n → ℝ}

/-- The first i scalar registers retain their values. -/
def Keep (i : ℕ) (a m : Mem) := ∀ r < i, m.nat (2*r) = a.nat (2*r)

/-- Prefix of a table already replaced by its new values. -/
def mix {α : Type} (before after : Fin n → α) (p : ℕ) (i : Fin n) : α :=
  if i.val < p then after i else before i

variable {a z : Mem} {i j w : ℕ}

theorem Keep.trans (h : Keep i a m) (g : Keep i m z) : Keep i a z :=
  fun r hr ↦ (g r hr).trans (h r hr)

theorem Keep.lower (h : Keep i a m) (le : j ≤ i) : Keep j a m :=
  fun r hr ↦ h r (hr.trans_le le)

theorem keep_frame (h : Frame i w a m) : Keep i a m :=
  fun _ hr ↦ h.keep ℕ hr

variable {E} in
theorem Tables.frame (h : Tables E a F Y) (f : Frame i w a m) : Tables E m F Y :=
  ⟨fun r ↦ (f _ (by intros; omega)).1.trans (h.answer r),
   fun r ↦ (f _ (by intros; omega)).1.trans (h.flag r),
   fun r ↦ (f _ (by intros; omega)).2.trans (h.score r)⟩

/-- Traverse using slot i. Its initial and final writes are invisible to I. -/
theorem traverse {c : NatE} {body : Stmt} (hi : i < 4) (hc : Reads u a () 4 b c j)
    (len : j ≤ b) (space : 2*(4+c.extra) ≤ b) (I : ℕ → Mem → Prop)
    (stable : ∀ {r m z w}, I r m → Frame i w m z → I r z)
    (start : I 0 a)
    (step : ∀ r < j, ∀ m, m.nat (2*i) = r → I r m →
      body.Safe u b m ∧ Keep (i+1) m (body.run u m) ∧ I (r+1) (body.run u m)) :
    (c.traverse 4 i body).Safe u b a ∧ Keep i a ((c.traverse 4 i body).run u a) ∧
    I j ((c.traverse 4 i body).run u a) := by
  obtain ⟨safe, final, _⟩ := c.traverse_spec (body := body) hi hc.ok (hc.eval.trans_le len)
    space (fun r m ↦ Keep i a m ∧ I r m) (by
      intro m f
      have g := f.widen hi.le le_rfl
      have p := Frame.putN m i 0
      exact ⟨(keep_frame g).trans (keep_frame p), stable (stable start g) p⟩) (by
      rintro r hr m idx ⟨k, s⟩
      obtain ⟨hs, hk, next⟩ := step r (hr.trans_eq hc.eval) m idx s
      have p := Frame.putN (body.run u m) i (r+1)
      exact ⟨hs, (hk i (by omega)).trans idx,
        (k.trans (hk.lower (by omega))).trans (keep_frame p), stable next p⟩)
  rw [hc.eval] at final
  exact ⟨safe, final⟩

@[simp] theorem mix_zero {α : Type} (x y : Fin n → α) : mix x y 0 = x := by
  funext i
  simp [mix]

@[simp] theorem mix_end {α : Type} (x y : Fin n → α) : mix x y n = y := by
  funext i
  simp [mix]

theorem mix_step {α : Type} (x y : Fin n → α) (t : Fin n) :
    Function.update (mix x y t.val) t (y t) = mix x y (t.val+1) := by
  funext i
  by_cases e : i = t
  · subst i; simp [mix]
  rw [Function.update_of_ne e]
  have := mt Fin.ext e
  unfold mix
  split_ifs <;> first | rfl | omega

include E in
theorem scratch (h : i ≤ scratchSize) : 2*(4+i) ≤ b := by
  have := E.bound
  unfold budget at this
  omega

variable {t : Fin n}

/-- An odd natural write changes the specified flag only. -/
theorem writeFlag (h : Tables E a F Y) {e : NatE} {w : ℕ}
    (idx : a.nat 6 = t.val) (v : Reads u a () 4 b e w)
    (space : (flag cursor).address.space e ≤ scratchSize) :
    (flags e).Safe u b a ∧ Keep 4 a ((flags e).run u a) ∧
      Tables E ((flags e).run u a) (Function.update F t w) Y := by
  have c : Reads u a () 4 b cursor t.val := ⟨show 3 < 4 by decide, idx⟩
  obtain ⟨pos, hb⟩ := flag_read E c
  obtain ⟨hs, hf⟩ := e.store_spec (flag cursor) v.ok pos.ok (by rw [pos.eval]; exact hb)
    (scratch E space)
  rw [pos.eval, v.eval] at hf
  change Frame _ _ (a.putN (2*(8+u.k+t.val)+1) w) _ at hf
  refine ⟨hs, Keep.trans ?_ (keep_frame hf), Tables.frame ?_ hf⟩
  · intro r _
    exact Function.update_of_ne (by omega) _ _
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, h.score⟩
  · have := E.size
    exact (Function.update_of_ne (by omega) _ _).trans (h.answer i)
  by_cases he : i = t
  · subst i; simp [Mem.putN]
  have := mt Fin.ext he
  rw [Function.update_of_ne he]
  exact (Function.update_of_ne (by omega) _ _).trans (h.flag i)

/-- A real write updates one maximum without touching answers or flags. -/
theorem writeScore (h : Tables E a F Y) {e : RealE} {w : ℝ}
    (idx : a.nat 2 = t.val) (v : Reads u a () 4 b e w)
    (space : (row time).address.space e ≤ scratchSize) :
    (scores e).Safe u b a ∧ Keep 4 a ((scores e).run u a) ∧
      Tables E ((scores e).run u a) F (Function.update Y t w) := by
  have c : Reads u a () 4 b time t.val := ⟨show 1 < 4 by decide, idx⟩
  obtain ⟨pos, hb⟩ := row_read E c
  obtain ⟨hs, hf⟩ := e.store_spec (row time) v.ok pos.ok (by rw [pos.eval]; exact hb)
    (scratch E space)
  rw [pos.eval, v.eval] at hf
  change Frame _ _ (a.putR (2*(8+t.val)+1) w) _ at hf
  refine ⟨hs, fun r hr ↦ keep_frame hf r hr, Tables.frame ?_ hf⟩
  refine ⟨h.answer, h.flag, fun i ↦ ?_⟩
  by_cases he : i = t
  · subst i; simp [Mem.putR]
  have := mt Fin.ext he
  rw [Function.update_of_ne he]
  exact (Function.update_of_ne (by omega) _ _).trans (h.score i)

include E

theorem n_read : Reads u a () 4 b (Expr.n (Γ := Scope.empty)) n := ⟨trivial, E.rows⟩

theorem n_le : n ≤ b := E.size.trans (by have := room E; omega)

/-- Complete a table of scores by a single chronological traversal. -/
theorem sweep_spec (h : Tables E a F Y) (Z : Fin n → ℝ) (e : RealE)
    (space : (row time).address.space e ≤ scratchSize)
    (read : ∀ (t : Fin n) (m : Mem), m.nat 2 = t.val → Tables E m F (mix Y Z t.val) →
      Reads u m () 4 b e (Z t)) :
    (sweep e).Safe u b a ∧ Tables E ((sweep e).run u a) F Z := by
  have step : ∀ j < n, ∀ m : Mem, m.nat (2*1) = j → Tables E m F (mix Y Z j) →
      (scores e).Safe u b m ∧ Keep (1+1) m ((scores e).run u m) ∧
      Tables E ((scores e).run u m) F (mix Y Z (j+1)) := by
    intro j hj m idx tab
    let t : Fin n := ⟨j, hj⟩
    obtain ⟨hs, hk, ht⟩ := writeScore E tab (t := t) idx (read t m idx tab) space
    rw [mix_step Y Z t] at ht
    exact ⟨hs, hk.lower (by decide), ht⟩
  obtain ⟨hs, _, ht⟩ := traverse (by decide : 1 < 4) (n_read E) (n_le E)
    (scratch E (by unfold scratchSize; omega)) (fun j m ↦ Tables E m F (mix Y Z j))
    (fun h f ↦ h.frame f) (by rw [mix_zero]; exact h) step
  rw [mix_end] at ht
  exact ⟨hs, ht⟩

/-- A partial sweep of the flags. The read at j sees the unchanged suffix from j on. -/
theorem flagSweep (h : Tables E a F Y) (G : Fin n → ℕ) (e c : NatE)
    (hc : Reads u a () 4 b c j) (len : j ≤ n)
    (countSpace : c.extra ≤ scratchSize) (space : (flag cursor).address.space e ≤ scratchSize)
    (tail : ∀ i : Fin n, j ≤ i.val → F i = G i)
    (read : ∀ (t : Fin n), t.val < j → ∀ m : Mem, m.nat 6 = t.val → Keep 3 a m →
      Tables E m (mix F G t.val) Y → Reads u m () 4 b e (G t)) :
    (c.traverse 4 3 (flags e)).Safe u b a ∧ Keep 3 a ((c.traverse 4 3 (flags e)).run u a) ∧
      Tables E ((c.traverse 4 3 (flags e)).run u a) G Y := by
  let I := fun p m ↦ Keep 3 a m ∧ Tables E m (mix F G p) Y
  have step : ∀ p < j, ∀ m : Mem, m.nat (2*3) = p → I p m →
      (flags e).Safe u b m ∧ Keep 4 m ((flags e).run u m) ∧ I (p+1) ((flags e).run u m) := by
    rintro p hp m idx ⟨k, tab⟩
    let t : Fin n := ⟨p, hp.trans_le len⟩
    obtain ⟨hs, hk, ht⟩ := writeFlag E tab (t := t) idx (read t hp m idx k tab) space
    rw [mix_step F G t] at ht
    exact ⟨hs, hk, k.trans (hk.lower (by decide)), ht⟩
  obtain ⟨hs, hk, _, ht⟩ := traverse (by decide : 3 < 4) hc (len.trans (n_le E))
    (scratch E countSpace) I (fun h f ↦ ⟨h.1.trans (keep_frame f), h.2.frame f⟩)
    ⟨fun _ _ ↦ rfl, by rw [mix_zero]; exact h⟩ step
  have eq : mix F G j = G := by
    funext r
    unfold mix
    split
    · rfl
    exact tail r (by omega)
  rw [eq] at ht
  exact ⟨hs, hk, ht⟩

end OnlineMetricMatching.PathAllocation.ArrayMarkProgram
