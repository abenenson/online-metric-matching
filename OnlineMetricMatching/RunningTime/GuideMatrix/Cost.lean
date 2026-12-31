module

public import OnlineMetricMatching.RunningTime.GuideMatrix.Loop

/-!
# Polynomial tick bound for all priced edges

The limit includes every natural loop operand used for addresses.
An individual distance call costs at most a cubic in the number of
server copies. No metric diameter enters the bound.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM.GuideMatrix
open Finset Cmd SegmentGuides Tables
open Scales (Space levels L)
open scoped Classical

variable {X : Type} [MetricSpace X] [Fintype X] {k T n b i j : ℕ}
  {ports : Ports k T} {s t u : State} {g : Guide k X} {v : Fin b → X} {x : Fin n → X}

lemma operandTime_eq (M : ℕ) : operandTime M = 58 + 59*unitCost M := by
  simp only [operandTime,serverPrice,leftBase,rightBase,leftStop,rightStop,normalized,
    stopExpr,baseExpr,requestLabel,block,plus,times,lit,reg,fetch,load,one,binary,unary]
  ring

lemma limit_poly {step : ℕ → ℕ} (hs : Poly step) : Poly (fun k ↦ limit k (step k)) := by
  have hd : Poly Layout.stride := (Poly.const 256).mul (Poly.input.add (Poly.const 1))
  exact ((Poly.const 256).add ((Poly.const 250).mul hs)).add ((Poly.const 4).mul (hd.pow 3))

lemma matrixTime_poly {M : ℕ → ℕ} (hm : Poly M) : Poly (fun k ↦ matrixTime k (M k)) := by
  have hc : Poly (fun k ↦ unitCost (M k)) :=
    ((Poly.const 600).add ((Poly.const 12).mul hm)).add
      (hm.mul ((Poly.const 2).add ((Poly.const 2).mul hm)))
  have ha : Poly (fun k ↦ operandTime (M k)) := by
    simp only [operandTime_eq]
    exact (Poly.const 58).add ((Poly.const 59).mul hc)
  have hb : Poly (fun k ↦ setupTime (M k)) :=
    ((Poly.const 1).add ha).add
      (((Poly.const 1).add ((Poly.const 18).add ((Poly.const 4).mul hm))).add (Poly.const 9))
  have he : Poly (fun k ↦ edgeTime k (M k)) :=
    ((Poly.const 1).add hb).add (((Poly.const 1).add
      ((Poly.const (10^6)).mul ((Poly.input.add (Poly.const 1)).pow 3))).add (Poly.const 1))
  have ht : Poly (fun k ↦ stepTime k (M k)) :=
    ((Poly.const 1).add he).add (Poly.const 5)
  have hl : Poly (fun k ↦ lineTime k (M k)) :=
    ((Poly.const 1).add (((Poly.const 1).add hm).add (hm.mul ht))).add (Poly.const 3)
  have hs : Poly (fun k ↦ (block 233).cost (M k)) := by
    simp only [block,plus,reg,times,lit,binary,one]
    repeat' first | exact hc | apply Poly.const | apply Poly.add
  exact ((Poly.const 1).add hs).add
    ((Poly.const (1+5)).add (((Poly.const 1).add hm).add (hm.mul hl)))

end OnlineMetricMatching.RunningTime.RAM.GuideMatrix
