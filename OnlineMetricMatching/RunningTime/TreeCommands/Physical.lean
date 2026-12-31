module

public import OnlineMetricMatching.RunningTime.TreeCommands.Regions

/-!
# The component policy in its physical registers

`physical_batch` derives every separation and address bound from the
shared slot layout. The remaining hypotheses are register equalities,
the mathematical meaning of the inputs, and the cached draws.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM.TreeCommands
open Finset Function OnlineMetricMatching.Tree PrivateTree
open scoped Classical

open Scales (L)
open OnlineMetricMatching.RunningTime.Layout (stride)
open Doubling (slot)
variable {k n b : ℕ} {s : State} {ds : Fin n → Route.Data b}

/-- Scalar registers and semantic entries of the chronological input. -/
structure Physical (k : ℕ) (ds : Fin n → Route.Data b) (s : State) : Prop
    extends Pointers k s where
  one : s.nat 3 = 1
  zero : s.nat 4 = 0
  size : s.nat 81 = b
  height : s.nat 23 = L k + 1
  length : s.nat 82 = n
  requestsAt : ∀ i : Fin n, s.nat (s.nat 85+i.val) = (ds i).request.val
  row : ∀ i, (ds i).row = i.val
  levels : ∀ i, (ds i).height = L k+1
  rankBound : ∀ i, (ds i).rank (ds i).request < b
  guideBound : ∀ i j, j < (ds i).height → (ds i).guide j ≤ L k+1
  rankAt : ∀ i, s.nat (s.nat 28 + (ds i).request.val) = (ds i).rank (ds i).request
  ordinalAt : ∀ i j, j < (ds i).height →
    s.nat (s.nat 27 + (ds i).rank (ds i).request * (ds i).height + j) = (ds i).guide j
  adviceAt : ∀ i j, j < (ds i).height →
    s.nat (s.nat 21 + (ds i).guide j * b + (ds i).row) = ((ds i).destination j).val

lemma physical_advice (hk : 1 ≤ k) (hb : b ≤ k) (hn : n ≤ b)
    (h : Physical k ds s) (i : Fin n)
    (hw : ∀ j < (ds i).height, ∀ y : Fin b,
      s.nat (s.nat 24+j*b+y.val) = (ds i).id j y) :
    Advice (ds i) ((k+1)^50) n s := by
  have bd := Layout.dimensions hk
  have h₁ := hb.trans bd.2.2.le
  have h₂ := hn.trans h₁
  have h₃ := (h.levels i).le.trans bd.1.le
  have hm := stride_cap hk
  have er := h.ranks
  have eo := h.ordinals
  have et := h.advice
  have ew := h.winners
  have eu := h.occupied
  have low : ∀ a, a = 21 ∨ a = 24 ∨ a = 27 ∨ a = 28 →
      256 ≤ s.nat a ∧ s.nat a ≤ (k+1)^50 := by
    rintro a (rfl|rfl|rfl|rfl) <;> simp only [et,ew,eo,er] <;> exact slot_bound hk (by decide)
  have hr := h.rankBound i
  have hy := (ds i).request.isLt
  have ei := h.row i
  constructor
  · refine ⟨by simp [State.putN,h.zero],by simp [State.putN],by simp [State.putN],
      by simp [State.putN,h.height,h.levels],by simp [State.putN,h.size],?_,
      h₁.trans hm,h₃.trans hm,by omega,by omega,
      fun j hj ↦ ((h.guideBound i j hj).trans bd.1.le).trans hm,?_,?_,?_,?_⟩
    · intro a ha
      simpa [State.putN,show a ≠ 12 by omega,show a ≠ 13 by omega] using low a ha
    · have := (low 28 (by decide)).1
      simpa [State.putN,show s.nat 28+(ds i).request.val ≠ 12 by omega,
        show s.nat 28+(ds i).request.val ≠ 13 by omega] using h.rankAt i
    · intro j hj
      have := (low 27 (by decide)).1
      simp (disch := omega) only [State.putN,Function.update_of_ne]
      exact h.ordinalAt i j hj
    · intro j hj
      have := (low 21 (by decide)).1
      simp (disch := omega) only [State.putN,Function.update_of_ne]
      exact h.adviceAt i j hj
    intro j hj y
    have := (low 24 (by decide)).1
    simp (disch := omega) only [State.putN,Function.update_of_ne]
    exact hw j hj y
  · rintro a (rfl|rfl|rfl|rfl) <;> simp only [h.answers,et,ew,eo,er] <;>
      exact (Nat.add_le_add_left h₂ _).trans (slot_step hk (by decide))
  · rw [er,eu]
    exact (Nat.add_lt_add_left (hy.trans_le h₁) _).trans_le (slot_step hk (by decide))
  · intro j hj
    have f := row_lt (hr.trans_le h₁) (⟨j,hj⟩ : Fin (ds i).height)
    have g := f.trans_le (Nat.mul_le_mul_left _ h₃)
    rw [eo,eu,Nat.add_assoc]
    exact (Nat.add_lt_add_left g _).trans_le (slot_gap hk (by decide))
  · intro j hj
    have hg := (h.guideBound i j hj).trans_lt bd.1
    have gj := row_lt hg (⟨i.val,i.isLt.trans_le hn⟩ : Fin b)
    rw [et,eu,ei,Nat.add_assoc]
    exact (Nat.add_lt_add_left (gj.trans_le (Nat.mul_le_mul_left _ h₁)) _).trans_le
      (slot_gap hk (by decide))
  rw [ew,eu]
  exact (Nat.add_le_add_left (Nat.mul_le_mul h₃ h₁) _).trans (slot_gap hk (by decide))

open SegmentGuides
open Scales (Space L levels)

variable {X : Type} [MetricSpace X] [Fintype X] {u : ℝ} {σ : Offset k}
  {N : Nets X} {z : Colors} {c : ℕ → X → X}

variable {S : Type} [Fintype S] {v : S → X} {T : ℕ}
  (hk : Space k X) (hn : Valid k u σ N) (hc : Chosen k u σ N z c)
  (e : Slots (hierarchy hk hn hc) T) (ω : Tape T)
  (hv : Surjective v) (f : S ≃ Fin (Fintype.card S)) (hcard : Fintype.card S ≤ k)

/-- Physical inputs yield the full contract of `history_spec`. -/
theorem physical_batch {ds : Fin n → Route.Data (Fintype.card S)} (h₁ : 1 ≤ k)
    (hpick : e.pick = pickSite hv f)
    (hpos : ∀ a, (e.positions a).val = Layout.treeIndex (siteIndex hv f hcard) a)
    (cache : Cached ω ((k+1)^29) s) (hn' : n ≤ Fintype.card S) (h : Physical k ds s)
    (hw : ∀ j < L k+1, ∀ i : Fin (Fintype.card S),
      s.nat (s.nat 24+j*Fintype.card S+i.val) = winnerID k u σ c hv f j (v (f.symm i)))
    (hid : ∀ i j, j < (ds i).height → ∀ y,
      (ds i).id j y = winnerID k u σ c hv f j (v (f.symm y))) :
    Batch (table hk hn hc e ω hv f hcard) ((k+1)^50) ds s := by
  have bd := Layout.dimensions h₁
  have hb := hcard.trans bd.2.2.le
  have he := hn'.trans hb
  have hr : Registers k ((k+1)^50) u σ c hv f s := by
    refine ⟨h.one,h.zero,h.size,h.height,?_,?_,hw,h.width,stride_cap h₁,
      h.tape,base_cap h₁,?_,?_,.inl ?_⟩
    · rw [h.winners]
      exact le_trans (by decide : 230 ≤ 256) (slot_bound h₁ (by decide)).1
    · rw [h.winners]
      exact (slot_bound h₁ (by decide)).2
    · rw [h.occupied]
      exact le_trans (by decide : 230 ≤ 256) (slot_bound h₁ (by decide)).1
    · rw [h.occupied]
      exact (slot_bound h₁ (by decide)).2
    rw [h.winners,h.occupied]
    exact (Nat.add_le_add_left (Nat.mul_le_mul bd.1.le hb) _).trans (slot_gap h₁ (by decide))
  refine ⟨ready_from_cache hk hn hc e ω hv f hcard h₁ hpick hpos hr cache,
    h.length,hn',?_,?_,?_,?_,?_,h.requestsAt,h.row,?_⟩
  · rw [h.requests]
    exact (slot_bound h₁ (by decide)).1
  · rw [h.requests]
    exact (slot_bound h₁ (by decide)).2
  · rw [h.requests,h.answers]
    exact (Nat.add_le_add_left he _).trans (slot_step h₁ (by decide))
  · rw [h.answers]
    exact (slot_bound h₁ (by decide)).2
  · rw [h.answers,h.occupied]
    exact (Nat.add_le_add_left he _).trans (slot_step h₁ (by decide))
  intro i
  apply physical_advice h₁ hcard hn' h i
  intro j hj y
  rw [hid _ _ hj]
  exact hw j (by rwa [← h.levels i]) y

end OnlineMetricMatching.RunningTime.RAM.TreeCommands
