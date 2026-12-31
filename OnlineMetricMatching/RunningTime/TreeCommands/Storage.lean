module

public import OnlineMetricMatching.RunningTime.TreeCommands.Minimum

/-!
# The occupied matrix and its initialization

The persistent part consists of one natural bit per level and label.
The matrix is separate from the input identifiers. The tape is in the
real bank. A fresh component zeros its entire matrix, including leaves.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM.TreeCommands
open Finset Function OnlineMetricMatching.Tree PrivateTree
open scoped Classical

variable {X S : Type} [Fintype X] [Fintype S] {b T n : ℕ} (D : Data X S b T)
variable {k M : ℕ} {s t u : State} (p : Ports k T)
variable {D} {A : Table D}
variable {x : Fin n → X} {y : X} {l : ℕ}

/-- Number of occupied bits, including both the root and the leaf row. -/
def cells (D : Data X S b T) := (D.H.J+2)*b

/-- The inputs and a reserved matrix disjoint from the identifiers. -/
structure Ready (A : Table D) (M : ℕ) (s : State) : Prop extends Inputs A M s where
  baseBit : 230 ≤ s.nat 200
  topBit : s.nat 200 ≤ M
  apart : s.nat 24 + (D.H.J+1)*b ≤ s.nat 200 ∨ s.nat 200 + cells D ≤ s.nat 24

/-- The bit matrix matches the prefix at all heights. -/
def Stored (D : Data X S b T) (x : Fin n → X) (s : State) :=
  ∀ r ≤ D.H.J+1, ∀ i : Fin b, 0 < s.nat (s.nat 200 + r*b + i.val) ↔ D.bit x r i

/-- Places unaffected by service, including the cache and the request quota. -/
structure Frame (D : Data X S b T) (s t : State) : Prop where
  nat : ∀ i, i ≠ 1 → i ≠ 22 → i < 201 ∨ 229 < i →
    i < s.nat 200 ∨ s.nat 200 + cells D ≤ i → t.nat i = s.nat i
  real : ∀ i, i < 96 ∨ 105 < i → i < 201 ∨ 229 < i → t.real i = s.real i
  draws : t.draws = s.draws
  remaining : t.remaining = s.remaining

lemma Keep.frame {d : ℕ} (g : Keep d s t) (D : Data X S b T) (hd : 201 ≤ d := by decide) :
    Frame D s t :=
  ⟨fun i e _ f _ ↦ (g.lower hd).nat i e f,(g.lower hd).real,g.draws,g.rem⟩

lemma Frame.get (f : Frame D s t) (hb : 230 ≤ s.nat 200) (i : ℕ)
    (hi : i < 201 := by decide) (e : i ≠ 1 := by decide) (a : i ≠ 22 := by decide) :
    t.nat i = s.nat i := f.nat i e a (.inl hi) (.inl (by omega))

lemma Frame.trans (f : Frame D s t) (g : Frame D t u) (hb : 230 ≤ s.nat 200) :
    Frame D s u := by
  refine ⟨?_,fun i a b ↦ (g.real i a b).trans (f.real i a b),
    g.draws.trans f.draws,g.remaining.trans f.remaining⟩
  intro i e h a w
  exact (g.nat i e h a (by rw [f.get hb 200]; exact w)).trans (f.nat i e h a w)

lemma row_lt {r m : ℕ} (hr : r < m) (i : Fin b) : r*b+i.val < m*b := by
  have h := Nat.mul_le_mul_right b hr
  rw [Nat.succ_mul] at h
  omega

lemma Ready.frame (h : Ready A M s) (f : Frame D s t) : Ready A M t := by
  refine ⟨⟨(f.get h.baseBit 3).trans h.one,(f.get h.baseBit 4).trans h.zero,
    (f.get h.baseBit 81).trans h.size,(f.get h.baseBit 23).trans h.height,
    h.bound,h.high,by rw [f.get h.baseBit 24]; exact h.base,
    by rw [f.get h.baseBit 24]; exact h.top,?_,
    (f.get h.baseBit 26).trans h.width,h.dim,by rw [f.get h.baseBit 25]; exact h.tape,?_,
    by rw [f.get h.baseBit 25]; exact h.start⟩,
    by rw [f.get h.baseBit 200]; exact h.baseBit,by rw [f.get h.baseBit 200]; exact h.topBit,
    by rw [f.get h.baseBit 24,f.get h.baseBit 200]; exact h.apart⟩
  · intro r hr i
    have := h.base
    have := row_lt hr i
    have := h.apart
    rw [f.get h.baseBit 24,f.nat _ (by omega) (by omega) (.inr (by omega)) (by omega)]
    exact h.wins r hr i
  intro j hj z i
  have := h.start
  rw [f.get h.baseBit 25,f.real _ (.inr (by omega)) (.inr (by omega))]
  exact h.coins j hj z i

lemma Data.empty (l : ℕ) (i : Fin b) : ¬ D.bit Fin.elim0 l i := by
  rintro ⟨h,hm⟩
  have hp := (D.node l (D.site i) h).property.small Fin.elim0
  have := card_pos.mpr ⟨_,hm⟩
  change _ ≤ 0 at hp
  omega

/-- Zero the full matrix, using only the current component dimensions. -/
def init : Cmd :=
  .seq (.op (.succ 201 23)) <|
  .seq (mul 202 201 81) <|
  .seq (.op (.copyN 203 200)) <|
  .loop 202 (.seq (.op (.storeN 203 4)) (.op (.succ 203 203)))

/-- Polynomial tick bound for matrix initialization. -/
def initCost (M : ℕ) := 1+1+(1+(3+M*(2+2*M))+(1+1+(1+M*M+M*M*3)))

/-- The first i entries are zero and the pointer targets the next entry. -/
def Cleared (D : Data X S b T) (s : State) (i : ℕ) (t : State) :=
  Frame D s t ∧ t.nat 203 = s.nat 200+i ∧ ∀ a < i, t.nat (s.nat 200+a) = 0

lemma clear_step (h : Ready A M s) {i : ℕ} (hi : i < cells D) (w : Cleared D s i t) :
    Exec p (.seq (.op (.storeN 203 4)) (.op (.succ 203 203))) t.tick 3
      (Cleared D s (i+1)) := by
  obtain ⟨f,e,z⟩ := w
  have hb := h.baseBit
  have h₀ := (f.get hb 4).trans h.zero
  unfold Exec Cleared
  simp only [Cmd.run,Op.apply,Option.bind_some,Option.some.injEq,exists_eq_left',
    State.putN,State.tick,e,h₀,Function.update_of_ne (show 203 ≠ s.nat 200+i by omega)]
  refine ⟨le_rfl,⟨?_,f.real,f.draws,f.remaining⟩,?_,?_⟩
  · intro a h₁ h₂ h₃ h₄
    simp only [Function.update_of_ne (show a ≠ 203 by omega),
      Function.update_of_ne (show a ≠ s.nat 200+i by omega)]
    exact f.nat a h₁ h₂ h₃ h₄
  · simp [Nat.add_assoc]
  intro a ha
  rw [Function.update_of_ne (show s.nat 200+a ≠ 203 by omega)]
  by_cases g : a = i
  · simp [g]
  rw [Function.update_of_ne (show s.nat 200+a ≠ s.nat 200+i by omega)]
  exact z _ (by omega)

/-- Clear all rows in the reserved region before the first redirected request. -/
theorem init_spec (h : Ready A M s) :
    Exec p init s (initCost M) (fun t ↦ Frame D s t ∧ Ready A M t ∧ Stored D Fin.elim0 t) := by
  let v := s.tick.tick.putN 201 (s.nat 23+1)
  let u := advance (v.tick.putN 202 (v.tick.nat 201*v.tick.nat 81))
    (3+v.tick.nat 201*(2+2*v.tick.nat 81))
  let w := u.tick.tick.putN 203 (u.nat 200)
  have fg : Keep 201 s w := by
    refine ⟨fun a _ h₁ ↦ ?_,fun _ _ _ ↦ rfl,rfl,rfl⟩
    simp [w,u,v,State.tick,State.putN,advance,show a ≠ 201 by omega,
      show a ≠ 202 by omega,show a ≠ 203 by omega]
  have hw : w.nat 202 = cells D := by
    simp [w,u,v,State.tick,State.putN,advance,h.height,h.size,cells]
  have cap := Nat.mul_le_mul h.high h.bound
  refine Exec.seq (I := fun t ↦ t = v) (Exec.op rfl rfl rfl) ?_
  rintro _ rfl
  refine Exec.seq (I := fun t ↦ t = u)
    ⟨_,run_mul p v.tick 202 201 81 (by decide) (by decide),?_,rfl⟩ ?_
  · simp [advance,State.putN,State.tick,v,h.height,h.size]
    exact Nat.mul_le_mul h.high (by have := h.bound; omega)
  rintro _ rfl
  refine Exec.seq (I := fun t ↦ t = w) (Exec.op rfl rfl rfl) ?_
  rintro _ rfl
  refine (Exec.loop_const (Cleared D s) 3 hw ?_ (fun _ hi _ a ↦ clear_step p h hi a)).mono ?_ ?_
  · exact ⟨(fg.trans (Keep.tick _ _)).frame D,
      by simp [w,u,v,State.tick,State.putN,advance],by simp⟩
  · unfold cells
    omega
  rintro t ⟨f,_,g⟩
  refine ⟨f,h.frame f,?_⟩
  intro r hr i
  rw [f.get h.baseBit 200,Nat.add_assoc,g _ (row_lt (Nat.lt_succ_of_le hr) i)]
  simp [Data.empty]

end OnlineMetricMatching.RunningTime.RAM.TreeCommands
