module

public import OnlineMetricMatching.RunningTime.GuideCommands.WinnerOrder

/-!
# Addressing the shared competition colors

The row's first color position comes from a pair of bounded natural
multiplications. All additions iterate over a stride, a group number
or a fixed offset. No operation loops over a distance or a site address.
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

def colorBase (k j tag : ℕ) := 256 + (2 + (j * Layout.stride k + tag) * Layout.stride k)

def addressCost (k : ℕ) := 10000 * (Layout.stride k + 1)^3

def colorAddress : Cmd :=
  .seq (mul 104 5 8) <|
  .seq (mul 105 96 104) <|
  .seq (.op (.succ 106 97)) <|
  .seq (.op (.loadN 107 106)) <|
  .seq (incBy 105 107) <|
  .seq (mul 108 105 104) <|
  .seq (incBy 108 5) <|
  .seq (.op (.succ 108 108)) <|
  .op (.succ 108 108)

lemma address_bound {tag : ℕ} (hj : j < Layout.stride k) (hg : tag < Layout.stride k) :
    8 + (3+256*(2+2*(k+1))) + (3+j*(2+2*Layout.stride k)) + 2 + (1+2*tag) +
      (3+(j*Layout.stride k+tag)*(2+2*Layout.stride k)) + (1+2*256) + 2 ≤ addressCost k := by
  have hh := Layout.pack_lt hj hg
  have hm := Nat.mul_le_mul_right (2+2*Layout.stride k) hh.le
  have hn := Nat.mul_le_mul_right (2+2*Layout.stride k) hj.le
  have ht : k+1 ≤ Layout.stride k := by unfold Layout.stride; omega
  unfold addressCost
  nlinarith [Nat.zero_le (Layout.stride k ^ 3)]

lemma run_colorAddress (p : Ports k t) (s : State) {A : Row}
    (ha : A.Read s (s.nat 97)) (hb : s.nat 5 = 256) (hk : s.nat 8 = k+1)
    (he : s.nat 96 = j) (hj : j < Layout.stride k) (hg : A.tag < Layout.stride k) :
    Exec p colorAddress s (addressCost k)
      (fun z ↦ z.nat 108 = colorBase k j A.tag ∧ Keeps s z 104 108) := by
  have h := ha.high
  unfold Exec
  simp only [colorAddress,Cmd.run,Op.apply,
    run_mul _ _ 104 5 8 (by decide) (by decide),
    run_mul _ _ 105 96 104 (by decide) (by decide),
    run_mul _ _ 108 105 104 (by decide) (by decide),run_incBy,Option.bind_some]
  simp [State.tick,advance,State.putN,hb,hk,he,ha.tag,← show Layout.stride k = 256*(k+1) by rfl,
    Function.update_of_ne (show s.nat 97+1 ≠ 104 by omega),
    Function.update_of_ne (show s.nat 97+1 ≠ 105 by omega),
    Function.update_of_ne (show s.nat 97+1 ≠ 106 by omega)]
  refine ⟨?_,?_,⟨?_,fun _ _ ↦ rfl,rfl,rfl⟩⟩
  · have := address_bound hj hg
    omega
  · unfold colorBase
    omega
  intro a ha
  simp only [Function.update_of_ne (show a ≠ 104 by omega),
    Function.update_of_ne (show a ≠ 105 by omega),Function.update_of_ne (show a ≠ 106 by omega),
    Function.update_of_ne (show a ≠ 107 by omega),Function.update_of_ne (show a ≠ 108 by omega)]

end RAM

end OnlineMetricMatching.RunningTime
