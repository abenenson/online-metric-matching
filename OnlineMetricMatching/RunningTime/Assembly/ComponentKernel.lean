module

public import OnlineMetricMatching.RunningTime.ReplayCommands.OrderedLaw
public import OnlineMetricMatching.RunningTime.ReplayCommands.Initialize

/-!
# A normalized kernel suffices for all replay calls

Use a fixed numbering of the local copies. Rescaling the component
metric leaves its request and copy types unchanged. The same rules
therefore serve as witnesses in the command simulation and in the
component marginals. The zero-budget branch needs no division.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.Doubling

open Finset Function Local RAM MeasureTheory
open scoped Classical

variable {k T n : ℕ} {X S : Type} [MetricSpace X]

structure LocalInput [Fintype S] (v : S → X) (f : S ≃ Fin (Fintype.card S))
    (k : ℕ) (ω : Tape T) (x : Fin n → X) (s : State) : Prop extends Ready k 29 40 ω s where
  scratch : s.nat 31 = slot k 29 40 96
  copies : s.nat 81 = Fintype.card S
  rows : s.nat 82 = n
  pointers : ∀ j, j = 85 ∨ j = 87 ∨ j = 88 → s.nat j = slot k 29 40 j
  requests : ∀ r, ∃ i, v i = x r ∧ s.nat (s.nat 85 + r.rev.val) = (f i).val
  metric : ∀ i j, s.real (s.nat 87 + (f i).val * Fintype.card S + (f j).val) = dist (v i) (v j)

def Plays [Fintype S] (v : S → X) (f : S ≃ Fin (Fintype.card S))
    (k : ℕ) (cmd : Cmd) (B : ℕ) (G : Tape T → Rule X S) : Prop :=
  ∀ (p : Ports k T) {n : ℕ} (x : Fin n → X) (hn : n ≤ Fintype.card S) (s : State),
    LocalInput v f k p.tape x s →
      Exec p cmd s B (fun t ↦ PolicyFrame s t ∧
        ∀ r, t.nat (s.nat 88 + r.rev.val) = (f ((G p.tape).run x hn r)).val)

def Kernel (k T : ℕ) (cmd : Cmd) (B : ℕ) : Prop :=
  ∀ {Y S : Type} [MetricSpace Y] [Fintype Y] [Fintype S], Scales.Space k Y →
    ∀ (v : S → Y), Surjective v → 0 < Fintype.card S → Fintype.card S ≤ k →
    ∀ f : S ≃ Fin (Fintype.card S), ∃ G : Tape T → Rule Y S,
      Plays v f k cmd B G ∧ ObservableRule G ∧
      ∃ P, Represents G P ∧ Competitive v P (normalizedRatio k)

variable {cmd : Cmd} {B : ℕ} {v : Fin k → X} {b : Budgets v}

lemma Kernel.scale (h : Kernel k T cmd B) (hk : 1 ≤ k) [Fintype X]
    (hv : Surjective v) (hb : 0 < b.val) (c : Part X b.val)
    (hn : 0 < Fintype.card (Index v c)) (e : Numbering v c) :
    ∃ G : Tape T → Rule (Point (Fin k) c) (Index v c), ObservableRule G ∧
      (∃ P, Represents G P ∧ Competitive (supply v c) P (normalizedRatio k)) ∧
      ∀ (p : Ports k T) {n : ℕ} (x : Fin n → Point (Fin k) c)
        (hx : n ≤ Fintype.card (Index v c)) (s : State), PolicyInput 29 40 p.tape e x s →
        Exec p cmd s B (fun t ↦ PolicyFrame s t ∧
          ∀ r, t.nat (s.nat 88 + r.rev.val) = (e ((G p.tape).run x hx r)).val) := by
  let Y := Point (Fin k) c
  let _ : Fintype Y := Fintype.ofFinite _
  have hs : Surjective (supply v c) := by
    intro x
    obtain ⟨i, hi⟩ := hv x.point
    exact ⟨⟨i,by rw [hi]; exact x.inside⟩,Cell.ext_point hi⟩
  have hS : Fintype.card (Index v c) ≤ k := by
    simpa only [Fintype.card_fin] using
      Fintype.card_le_of_injective _ (Subtype.val_injective (p := fun i ↦ label b.val (v i) = c))
  have hu : 0 < b.val / (k : ℝ) := by positivity
  have hX := Fintype.card_le_of_surjective v hv
  have hd (x y : Y) (hne : x ≠ y) :
      1 ≤ dist x y / (b.val / k) ∧ dist x y / (b.val / k) ≤ 2 ^ Scales.L k := by
    obtain ⟨l,u⟩ := aspect hX hb x y hne
    have he : levels k = Scales.L k := by
      rw [levels_eq,Scales.L,Real.logb,← mul_div_assoc]
    rw [← he,le_div_iff₀ hu,one_mul,div_le_iff₀ hu]
    simp only [Fintype.card_fin] at l u
    exact ⟨l,u.trans (mul_le_mul_of_nonneg_right (levels_cover k) hu.le)⟩
  have hY : @Scales.Space k Y (rescaled Y hu) _ := by
    let _ : MetricSpace Y := rescaled Y hu
    refine ⟨hk,(Fintype.card_le_of_surjective _ hs).trans hS,fun x y h ↦ (hd x y h).1,?_⟩
    intro x y
    by_cases he : x = y
    · rw [he,dist_self]; positivity
    exact (hd x y he).2
  obtain ⟨G,hG,hm,P,hp,hc⟩ := @h Y _ (rescaled Y hu) _ _ hY (supply v c) hs hn hS e.toEquiv
  refine ⟨G,hm,⟨P,hp,transfer _ hu _ hc⟩,?_⟩
  intro p n x hx s hi
  let _ : MetricSpace Y := rescaled Y hu
  exact hG p x hx s ⟨hi.toReady,hi.scratch,hi.copies,hi.rows,hi.pointers,hi.requests,hi.metric⟩

end OnlineMetricMatching.RunningTime.Doubling
