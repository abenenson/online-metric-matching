module

public import OnlineMetricMatching.RunningTime.GuideLoop.Call

/-!
# Physical placement of the guide arrays

The path command uses a full stride for each live array. The matrix and
the advice table are at slots 233 and 21 respectively. Only the current
advice interval and the internal path arrays may change above register 255.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM

open Function

def guideBase (s : State) (j : ℕ) := s.nat 31 + j*s.nat 9

/-- All writes visible to the caller, with the advice interval only in the natural bank. -/
structure OptimizeFrame (s : State) (r b n : ℕ) (t : State) : Prop where
  nat : ∀ i, i ≠ 1 → (i < 96 ∨ 127 < i) →
    (i < guideBase s 35 ∨ guideBase s 46 ≤ i) →
    (i < guideBase s 21+r*b ∨ guideBase s 21+r*b+n ≤ i) → t.nat i = s.nat i
  real : ∀ i, (i < 96 ∨ 127 < i) →
    (i < guideBase s 35 ∨ guideBase s 46 ≤ i) → t.real i = s.real i
  draws : t.draws = s.draws
  remaining : t.remaining = s.remaining

namespace GuideLoop

def live (j : ℕ) := Paths.buffer j ∨ j = 47

private lemma distinct {i j : ℕ} (hi : live i) (hj : live j) (hne : i ≠ j) :
    bank i ≠ bank j := by
  unfold live Paths.buffer at hi hj
  unfold bank
  split_ifs <;> omega

private lemma ordered (A W : ℕ) {i j : ℕ} (h : i < j) :
    A+i*W+W ≤ A+j*W := by
  have e := Nat.mul_le_mul_right W h
  rw [Nat.succ_mul] at e
  omega

def layout (s : State) (A W : ℕ) (ha : 256 ≤ A) : Layout where
  base j := A+bank j*W
  active := live
  width := W
  cap := A+233*W
  start := by intros; omega
  stop := by
    intro j hj
    apply Nat.add_le_add_left
    apply Nat.mul_le_mul_right
    unfold live Paths.buffer at hj
    unfold bank
    split_ifs <;> omega
  apart := by
    intro i j hi hj hne
    exact (lt_or_gt_of_ne (distinct hi hj hne)).imp (ordered A W) (ordered A W)
  keep i := 256 ≤ i ∧ ∀ j, live j → i < A+bank j*W ∨ A+bank j*W+W ≤ i
  high _ h := h.1
  outside _ _ h := h.2 _
  initial := s

variable {A W b n r : ℕ} {ha : 256 ≤ A} {s t : State} {g : Heap}
    {C : Fin n → Fin b → ℝ} {hn : n ≤ b}

private lemma cleanSlot {j i : ℕ} (lo : A+bank j*W ≤ i)
    (hi : i < A+bank j*W+W) (outside : i < A+35*W ∨ A+46*W ≤ i) (ne : j ≠ 47) :
    ¬loopSlot j := by
  intro h
  unfold loopSlot Paths.pathSlot Paths.scratch at h
  have e : bank j = j := by unfold bank; split_ifs <;> omega
  rw [e] at lo hi
  have lower := Nat.mul_le_mul_right W (show 35 ≤ j by omega)
  have upper := ordered A W (show j < 46 by omega)
  omega

private lemma highCells (rep : Rep (layout s A W ha) g t)
    (ans : Result (Heap.ofState (layout s A W ha) s) r C hn g) (i : ℕ) (h : 256 ≤ i)
    (outside : i < A+35*W ∨ A+46*W ≤ i) :
    t.real i = s.real i ∧
      ((i < A+21*W+r*b ∨ A+21*W+r*b+n ≤ i) → t.nat i = s.nat i) := by
  classical
  by_cases safe : ∀ j, live j → i < A+bank j*W ∨ A+bank j*W+W ≤ i
  · exact ⟨(rep.keep i ⟨h,safe⟩).2,fun _ ↦ (rep.keep i ⟨h,safe⟩).1⟩
  push Not at safe
  obtain ⟨j,hj,lo,hi⟩ := safe
  let x := i - (A+bank j*W)
  have hx : x < W := by unfold x; omega
  have he : (layout s A W ha).base j + x = i := Nat.add_sub_of_le lo
  have en := rep.N j x hj hx
  have er := rep.R j x hj hx
  rw [he] at en er
  by_cases e : j = 47
  · subst j
    rw [ans.real] at er
    refine ⟨er.trans (congrArg s.real he),fun away ↦ ?_⟩
    have eq : A+21*W+x = i := he
    rw [ans.other x (by omega)] at en
    exact en.trans (congrArg s.nat he)
  have clean := cleanSlot lo hi outside e
  rw [ans.frame.N _ clean] at en
  rw [ans.frame.R _ clean] at er
  exact ⟨er.trans (congrArg s.real he),fun _ ↦ en.trans (congrArg s.nat he)⟩

theorem physical (a : s.nat 31 = A) (w : s.nat 9 = W)
    (rep : Rep (layout s A W ha) g t)
    (ans : Result (Heap.ofState (layout s A W ha) s) r C hn g)
    (room : r*b+n ≤ W) :
    OptimizeFrame s r b n t ∧ ∀ i : Fin n,
      t.nat (guideBase s 21 + r*b + i.val) = ((Paths.optimize C hn).run i.rev).val := by
  refine ⟨⟨?_,?_,rep.draws,rep.rem⟩,?_⟩
  · intro i ne u out away
    by_cases low : i < 256
    · exact (rep.n i low ne).trans (ans.frame.n _ (by unfold localReg; omega))
    simp only [guideBase,a,w] at out away
    exact (highCells rep ans i (by omega) out).2 away
  · intro i u out
    by_cases low : i < 256
    · exact (rep.r i low).trans (ans.frame.r _ (by unfold localReg; omega))
    simp only [guideBase,a,w] at out
    exact (highCells rep ans i (by omega) out).1
  intro i
  have he := rep.N 47 (r*b+i.val) (Or.inr rfl) (show r*b+i.val < W by omega)
  have e : (layout s A W ha).base 47 = guideBase s 21 := by rw [guideBase,a,w]; rfl
  rw [e,← Nat.add_assoc] at he
  exact he.trans (by simpa only [Fin.rev_rev] using ans.advice i.rev)

end GuideLoop
end OnlineMetricMatching.RunningTime.RAM
