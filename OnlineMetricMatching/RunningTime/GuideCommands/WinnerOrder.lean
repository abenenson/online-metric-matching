module

public import OnlineMetricMatching.RunningTime.GuideCommands.CenterRows
public import OnlineMetricMatching.RunningTime.UniformCoins.UniqueWinner
public import OnlineMetricMatching.RunningTime.Commands.TapeCache

/-!
# Ordering the score, distance and row index

The scan keeps the earliest minimum in score and then distance.
The row index resolves the remaining equality. This total ordering
applies on all tapes including endpoints and exact ties.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime
open Finset MeasureTheory Function Filter SegmentGuides
open Scales (Space levels L ind)
open Tree.Plan (clamp)
open scoped Classical

namespace RAM
open Direction
variable {k t j r : ℕ} {X : Type} [MetricSpace X] [Fintype X] {u : ℝ} {σ : Offset k}
  {N : Nets X} {x y : X}
open Competition

def rowKey (A : Row) (f : ℕ → ℝ) (i : ℕ) := toLex (f i,toLex (A.gap i,i))

def Row.Wins (A : Row) (f : ℕ → ℝ) (n i : ℕ) :=
  i < n ∧ ∀ a < n, rowKey A f i ≤ rowKey A f a

def winsTest (n : ℕ) (z d v w : ℝ) : Prop :=
  n = 0 ∨ z < v ∨ z = v ∧ d < w

lemma wins_next {A : Row} {f : ℕ → ℝ} {n i : ℕ} (h : 0 < n → A.Wins f n i) :
    A.Wins f (n+1) (if winsTest n (f n) (A.gap n) (f i) (A.gap i) then n else i) := by
  by_cases h₀ : n = 0
  · subst n
    simp [Row.Wins,winsTest]
  obtain ⟨hi,ho⟩ := h (by omega)
  have he : rowKey A f n ≤ rowKey A f i ↔ winsTest n (f n) (A.gap n) (f i) (A.gap i) := by
    simp only [rowKey,Prod.Lex.toLex_le_toLex',winsTest,h₀,false_or]
    constructor
    · rintro ⟨hle,hlt⟩
      rcases hle.eq_or_lt with h'|h'
      · exact Or.inr ⟨h',lt_of_le_of_ne (hlt h').1 (fun e ↦ hi.not_ge ((hlt h').2 e))⟩
      exact Or.inl h'
    rintro (h'|⟨h',hl⟩)
    · exact ⟨h'.le,fun e ↦ (h'.ne e).elim⟩
    exact ⟨h'.le,fun _ ↦ ⟨hl.le,fun e ↦ (hl.ne e).elim⟩⟩
  split_ifs with hw
  · refine ⟨by omega,fun a ha ↦ ?_⟩
    rcases Nat.lt_succ_iff.mp ha |>.eq_or_lt with h'|h'
    · rw [h']
    exact (he.mpr hw).trans (ho a h')
  refine ⟨by omega,fun a ha ↦ ?_⟩
  rcases Nat.lt_succ_iff.mp ha |>.eq_or_lt with h'|h'
  · rw [h']
    exact le_of_not_ge (mt he.mp hw)
  exact ho a h'

lemma Row.Wins.spec {A : Row} {f : ℕ → ℝ} {n i : ℕ} (h : A.Wins f n i) (a : ℕ) (ha : a < n) :
    f i ≤ f a ∧ (f i = f a → A.gap i ≤ A.gap a ∧ (A.gap i = A.gap a → i ≤ a)) := by
  simpa only [rowKey,Prod.Lex.toLex_le_toLex'] using h.2 a ha

def rankedWinner (k : ℕ) (u : ℝ) (σ : Offset k) (N : Nets X) (z : Colors)
    (j : ℕ) (x : X) (a : ℕ → X) (n i : ℕ) : Prop :=
  i < n ∧ raw N z j (group k u σ j x) x (a i) = F k u σ N z j x ∧
    ∀ l < n, raw N z j (group k u σ j x) x (a l) = F k u σ N z j x →
      dist x (a i) ≤ dist x (a l) ∧ (dist x (a i) = dist x (a l) → i ≤ l)

lemma rankedWinner.eq {z : Colors} {a : ℕ → X} {n i : ℕ} {A : Row}
    (h : rankedWinner k u σ N z j x a n i) (ha : A.Models k u σ N j x a)
    (hl : n = A.len) (hj : j ∈ levels k) (hz : UniqueCenters k u σ N z) :
    a i = winner k u σ N z j x := by
  apply hz j hj x
  exact mem_filter.mpr ⟨ha.image ▸ mem_image_of_mem a
    (mem_range.mpr (hl ▸ h.1 : i < A.len)),h.2.1⟩

lemma winner_of_wins {z : Colors} {a : ℕ → X} {i : ℕ} {A : Row} {f : ℕ → ℝ}
    (ha : A.Models k u σ N j x a)
    (he : ∀ l < A.len, f l = raw N z j (group k u σ j x) x (a l))
    (hw : A.Wins f A.len i) : rankedWinner k u σ N z j x a A.len i := by
  have hi : a i ∈ (N j (group k u σ j x)).centers := by
    rw [← ha.image]
    exact mem_image_of_mem a (mem_range.mpr hw.1)
  have hf : f i = F k u σ N z j x := by
    refine le_antisymm ?_ ((F_le z hi).trans_eq (he i hw.1).symm)
    unfold F best
    refine le_csInf ⟨_,a i,hi,rfl⟩ ?_
    rintro _ ⟨p,hp,rfl⟩
    rw [← ha.image] at hp
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hp
    exact (hw.spec l (mem_range.mp hl)).1.trans_eq (he l (mem_range.mp hl))
  refine ⟨hw.1,(he i hw.1).symm.trans hf,?_⟩
  intro l hl hv
  have hd := (hw.spec l hl).2 (hf.trans ((he l hl).trans hv).symm)
  rw [ha.gap i hw.1,ha.gap l hl] at hd
  exact ⟨(div_le_div_iff_of_pos_right (R_pos j)).mp hd.1,
    fun e ↦ hd.2 (congrArg (· / R j) e)⟩

end RAM

end OnlineMetricMatching.RunningTime
