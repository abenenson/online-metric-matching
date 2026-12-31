module

public import OnlineMetricMatching.RunningTime.GuideDistance
public import OnlineMetricMatching.RunningTime.GuideCommands.HingeSum
public import OnlineMetricMatching.RunningTime.Commands.Arrays

/-!
# Center rows for the finite competition

Each center row carries its color and distance in units of the current
radius. The two header cells give its length and the group, including
the cut bit. Row order is arbitrary for distances and breaks residual
ties in the winner scan.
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

structure Row where
  len : ℕ
  tag : ℕ
  color : ℕ → ℕ
  gap : ℕ → ℝ

def groupNumber (g : Key) := 2 * g.1 + g.2.toNat

lemma groupNumber_inj : Injective groupNumber := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  cases b <;> cases d <;> simp [groupNumber] at h ⊢ <;> omega

structure Row.Read (A : Row) (s : State) (h : ℕ) : Prop where
  high : 256 ≤ h
  len : s.nat h = A.len
  tag : s.nat (h+1) = A.tag
  color : ∀ i < A.len, s.nat (h+2+i) = A.color i
  gap : ∀ i < A.len, s.real (h+2+i) = A.gap i

structure Row.Models (A : Row) (k : ℕ) (u : ℝ) (σ : Offset k) (N : Nets X)
    (j : ℕ) (x : X) (a : ℕ → X) : Prop where
  len : A.len ≤ k
  tag : A.tag = groupNumber (group k u σ j x)
  image : (range A.len).image a = (N j (group k u σ j x)).centers
  color : ∀ i < A.len, A.color i = (N j (group k u σ j x)).color (a i)
  gap : ∀ i < A.len, A.gap i = dist x (a i) / R j

structure Keeps (s z : State) (lo hi : ℕ) : Prop where
  nat : ∀ i, i < lo ∨ hi < i → z.nat i = s.nat i
  real : ∀ i, i < lo ∨ hi < i → z.real i = s.real i
  draws : z.draws = s.draws
  remaining : z.remaining = s.remaining

variable {s z w : State} {l h : ℕ}

lemma Keeps.refl (s : State) (l h : ℕ) : Keeps s s l h :=
  ⟨fun _ _ ↦ rfl,fun _ _ ↦ rfl,rfl,rfl⟩

lemma Keeps.trans (a : Keeps s z l h) (b : Keeps z w l h) : Keeps s w l h :=
  ⟨fun i hi ↦ (b.nat i hi).trans (a.nat i hi),fun i hi ↦ (b.real i hi).trans (a.real i hi),
    b.draws.trans a.draws,b.remaining.trans a.remaining⟩

lemma Keeps.widen {l' h' : ℕ} (a : Keeps s z l h) (hl : l' ≤ l) (hh : h ≤ h') : Keeps s z l' h' :=
  ⟨fun i hi ↦ a.nat i (by omega),fun i hi ↦ a.real i (by omega),a.draws,a.remaining⟩

lemma Row.Read.keep {A : Row} {b : ℕ} (hr : A.Read s b) (a : Keeps s z l h) (hh : h < 256) :
    A.Read z b := by
  have hi := hr.high
  exact ⟨hi,(a.nat b (by omega)).trans hr.len,(a.nat _ (by omega)).trans hr.tag,
    fun i he ↦ (a.nat (b+2+i) (by omega)).trans (hr.color i he),
    fun i he ↦ (a.real (b+2+i) (by omega)).trans (hr.gap i he)⟩

def foldMin (f : ℕ → ℝ) (n : ℕ) :=
  if h : (range n).Nonempty then (range n).inf' h f else 0

def foldMax (f : ℕ → ℝ) (n : ℕ) :=
  if h : (range n).Nonempty then (range n).sup' h f else 0

lemma foldMin_step (f : ℕ → ℝ) (n : ℕ) :
    foldMin f (n+1) = if n ≤ 0 then f n else min (foldMin f n) (f n) := by
  cases n with
  | zero => simp [foldMin]
  | succ n =>
    have h : (range (n+1)).Nonempty := nonempty_range_iff.mpr (by omega)
    have h' : (range (n+1+1)).Nonempty := nonempty_range_iff.mpr (by omega)
    rw [foldMin,foldMin,dite_eq_left h,dite_eq_left h']
    simp only [@range_add_one (n+1),inf'_insert h]
    simp [min_comm]

lemma foldMax_step (f : ℕ → ℝ) (n : ℕ) :
    foldMax f (n+1) = if n ≤ 0 then f n else max (foldMax f n) (f n) := by
  cases n with
  | zero => simp [foldMax]
  | succ n =>
    have h : (range (n+1)).Nonempty := nonempty_range_iff.mpr (by omega)
    have h' : (range (n+1+1)).Nonempty := nonempty_range_iff.mpr (by omega)
    rw [foldMax,foldMax,dite_eq_left h,dite_eq_left h']
    simp only [@range_add_one (n+1),sup'_insert h]
    simp [max_comm]

omit [MetricSpace X] [Fintype X] in
lemma foldMin_image (a : ℕ → X) (f : X → ℝ) (n : ℕ) :
    foldMin (f ∘ a) n =
      if h : ((range n).image a).Nonempty then ((range n).image a).inf' h f else 0 := by
  by_cases h : (range n).Nonempty
  · rw [foldMin,dite_eq_left h,dite_eq_left (h.image a),inf'_image]
  simp [foldMin,h]

omit [MetricSpace X] [Fintype X] in
lemma foldMax_image (a : ℕ → X) (f : X → ℝ) (n : ℕ) :
    foldMax (f ∘ a) n =
      if h : ((range n).image a).Nonempty then ((range n).image a).sup' h f else 0 := by
  by_cases h : (range n).Nonempty
  · rw [foldMax,dite_eq_left h,dite_eq_left (h.image a),sup'_image]
  simp [foldMax,h]

def Row.score (A : Row) (g c : ℕ) (z : ℝ) (i : ℕ) :=
  A.gap i - if A.tag = g ∧ A.color i = c then z else 0

def Row.scan (A : Row) (g c : ℕ) (z : ℝ) := foldMin (A.score g c z) A.len

def Row.offer (A B : Row) (v w : ℝ) (i : ℕ) :=
  peak v w (B.gap i) (A.scan B.tag (B.color i) 0) (A.scan B.tag (B.color i) 1)

lemma Row.Models.scan_eq {A : Row} {a : ℕ → X} (h : A.Models k u σ N j x a) (g : Key)
    (c : ℕ) (z : ℝ) : A.scan (groupNumber g) c z = Direction.scan k u σ N j x g c z := by
  let f := fun q ↦ dist x q / R j - if group k u σ j x = g ∧
    (N j (group k u σ j x)).color q = c then z else 0
  rw [Direction.scan,← h.image,← foldMin_image a f]
  unfold Row.scan foldMin
  split_ifs
  · apply inf'_congr _ rfl
    intro i hi
    have hi' := mem_range.mp hi
    simp [score,f,h.gap i hi',h.color i hi',h.tag,groupNumber_inj.eq_iff]
  rfl

lemma Row.Models.competition_eq {A B : Row} {a b : ℕ → X}
    (ha : A.Models k u σ N j x a) (hb : B.Models k u σ N j y b) :
    foldMax (A.offer B (p k u σ r j x) (p k u σ r j y)) B.len =
      competition k u σ N r j x y := by
  rw [competition,← hb.image,← foldMax_image b (Direction.offer k u σ N r j x y)]
  unfold foldMax
  split_ifs
  · apply sup'_congr _ rfl
    intro i hi
    have hi' := mem_range.mp hi
    simp only [Row.offer,hb.gap i hi',hb.tag,hb.color i hi',ha.scan_eq,comp_apply,Direction.offer]
  rfl

end RAM

end OnlineMetricMatching.RunningTime
