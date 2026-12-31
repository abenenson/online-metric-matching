module

public import OnlineMetricMatching.RunningTime.GuideLoop.Registers

/-!
# A complete call to one guide

The command saves the caller's registers 32 through 63 in both banks,
loads the path pointers, starts with optimum zero, processes all rows and
restores the caller's registers. The result survives in the advice table.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM

open Cmd GuideLoop

/-- Compute one row of the guide advice table, indexed by register 230. -/
def optimizeGuide :=
  seq (copyBlock 32 96 32) <| seq (install 14) <|
  seq (op (.copyN 32 81)) <| seq (op (.cast 32 4)) <|
  seq rows (copyBlock 96 32 32)

namespace GuideLoop
open Paths
variable {k T b n r : ℕ} {p : Ports k T} {L : Layout} {h g : Heap}
    {C : Fin n → Fin b → ℝ}

def callTime (L : Layout) (A W b n : ℕ) :=
  1+(1+4*32)+(1+installTime A W 14+(1+1+(1+1+(1+rowsTime L b n+(1+4*32)))))

structure Input (L : Layout) (h : Heap) (r : ℕ) (C : Fin n → Fin b → ℝ) : Prop where
  one : h.n 3 = 1
  zero : h.n 4 = 0
  copies : h.n 81 = b
  count : h.n 82 = n
  guide : h.n 230 = r
  active : ∀ d, buffer d ∨ d = 47 → L.active d
  base : ∀ d, L.base d = h.n 31 + bank d * h.n 9
  fits : b*b ≤ L.width
  row : r ≤ L.width
  room : r*b+n ≤ L.width
  matrix : ∀ i j, h.R 34 (i.rev.val*b+j.val) = C i j

def localReg (i : ℕ) := 96 ≤ i ∧ i ≤ 127

structure Result (h : Heap) (r : ℕ) (C : Fin n → Fin b → ℝ) (hn : n ≤ b) (g : Heap) : Prop where
  frame : Frame h g localReg loopSlot
  real : g.R 47 = h.R 47
  other : ∀ i, (i < r*b ∨ r*b+n ≤ i) → g.N 47 i = h.N 47 i
  advice : Assigned g 47 (r*b) (optimize C hn).run

private def work (i : ℕ) := 32 ≤ i ∧ i ≤ 63

private lemma restore {a t : Heap} (save : Copied h 32 96 32 a)
    (f : Frame a t work loopSlot) (back : Copied t 96 32 32 g) :
    Frame h g localReg loopSlot := by
  have outside (i : ℕ) (hi : ¬localReg i) :
      g.n i = h.n i ∧ g.r i = h.r i := by
    unfold localReg at hi
    by_cases hw : 32 ≤ i ∧ i < 64
    · obtain ⟨j,hj,rfl⟩ : ∃ j < 32, i = 32+j := ⟨i-32,by omega,by omega⟩
      have ne : ¬work (96+j) := by unfold work; omega
      exact ⟨(back.nat j hj).trans ((f.n _ ne).trans (save.nat j hj)),
        (back.real j hj).trans ((f.r _ ne).trans (save.real j hj))⟩
    have u : ¬(32 ≤ i ∧ i < 32+32) := by omega
    have v : ¬work i := by unfold work; omega
    have w : ¬(96 ≤ i ∧ i < 96+32) := by omega
    exact ⟨(back.frame.n i u).trans ((f.n i v).trans (save.frame.n i w)),
      (back.frame.r i u).trans ((f.r i v).trans (save.frame.r i w))⟩
  exact ⟨fun i hi ↦ (outside i hi).1,fun i hi ↦ (outside i hi).2,
    fun i hi ↦ (back.frame.N i id).trans ((f.N i hi).trans (save.frame.N i id)),
    fun i hi ↦ (back.frame.R i id).trans ((f.R i hi).trans (save.frame.R i id))⟩

theorem call_spec (e : Input L h r C) (hn : n ≤ b) :
    Runs p L optimizeGuide h (callTime L (h.n 31) (h.n 9) b n) (Result h r C hn) := by
  unfold optimizeGuide callTime
  apply (copyBlock_spec (by decide) (by decide) (by decide) (by decide)).seq
  intro a save
  have saved (i : ℕ) (hi : i < 96) := save.frame.n i (by omega)
  apply (install_spec (by decide) (saved 31 (by decide)) (saved 9 (by decide))).seq
  intro u inst
  refine Step.seq (Step.copyN (by decide) ⟨by decide,by decide⟩) <|
    Step.seq (Step.cast (by decide) ⟨by decide,by decide⟩) ?_
  let v := (u.set 32 (u.n 81)).real 32 (u.n 4)
  have fv : Frame a v work (fun _ ↦ False) := by
    have f : Frame a u work (fun _ ↦ False) :=
      inst.frame.widen (by unfold changing work; intros; omega) (fun _ z ↦ z)
    exact (f.set (by unfold work; omega) _).real (by unfold work; omega) _
  have same (i : ℕ) (hi : i < 96) (hw : ¬ work i) := (fv.n i hw).trans (saved i hi)
  have ptr (d : ℕ) (lo : 34 ≤ d) (hi : d < 48) : v.n d = L.base d := by
    rw [e.base,← inst.ptr d lo hi]
    simp [v,Heap.real,Heap.set,show d ≠ 32 by omega]
  have setup : Setup L b n r v := by
    have z : u.n 4 = 0 := (inst.frame.n 4 (by unfold changing; omega)).trans
      ((saved 4 (by decide)).trans e.zero)
    have c : u.n 81 = b := (inst.frame.n 81 (by unfold changing; omega)).trans
      ((saved 81 (by decide)).trans e.copies)
    refine ⟨(same 3 (by decide) ?_).trans e.one,(same 4 (by decide) ?_).trans e.zero,
      by simp [v,Heap.real,Heap.set,c],(same 82 (by decide) ?_).trans e.count,
      (fv.n 230 ?_).trans ((save.frame.n 230 (by omega)).trans e.guide),
      by simp [v,Heap.real,z],fun d hd ↦ e.active d (Or.inl hd),fun d hd ↦ ptr d ?_ ?_,
      e.active 47 (Or.inr rfl),ptr 47 (by decide) (by decide),e.fits,e.row,e.room⟩
    all_goals simp only [work,buffer] at *; omega
  have mat : ∀ i j, v.R 34 (i.rev.val*b+j.val) = C i j := by
    intro i j
    rw [fv.R _ id,save.frame.R _ id,e.matrix]
  apply (rows_spec setup C hn mat).seq
  intro t ans
  apply (copyBlock_spec (by decide) (by decide) (by decide) (by decide)).post
  intro g back
  have f : Frame a t work loopSlot :=
    (fv.widen (fun _ z ↦ z) (fun _ z ↦ z.elim)).trans
      (ans.frame.widen (by unfold loopReg pathReg queryReg temp work; intros; omega)
        (fun _ z ↦ z))
  refine ⟨restore save f back,?_,?_,?_⟩
  · rw [back.frame.R _ id,ans.real,fv.R _ id,save.frame.R _ id]
  · intro i hi
    rw [back.frame.N _ id,ans.other i hi,fv.N _ id,save.frame.N _ id]
  intro i
  rw [back.frame.N _ id,ans.advice]

end GuideLoop
end OnlineMetricMatching.RunningTime.RAM
