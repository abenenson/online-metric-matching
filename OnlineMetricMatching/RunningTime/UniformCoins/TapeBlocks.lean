module

public import OnlineMetricMatching.RunningTime.UniformCoins.ExponentialDraw
public import OnlineMetricMatching.GuideDerivatives.GuideCoins
public import OnlineMetricMatching.Prices.ExpectedCrossings
public import Mathlib.Probability.Independence.Basic

/-!
# Disjoint uniform tape coordinates

An injection into the tape is enough for independent draws, even when the
tape contains unused slots. Different coordinate maps may be used on the
same block, with the rates fixed before reading the block.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime
open MeasureTheory Real Set
open Tree.Plan (clamp)
open scoped Classical

open ProbabilityTheory SegmentGuides

variable {ι : Type} [Fintype ι] {T : ℕ}

theorem tape_projection (e : ι ↪ Fin T) :
    MeasurePreserving (fun ω : Tape T ↦ fun i ↦ ω (e i)) (tapeLaw T)
      (Measure.pi fun _ : ι ↦ uniform) := by
  refine ⟨by fun_prop,?_⟩
  have hi : iIndepFun (fun (i : Fin T) (ω : Tape T) ↦ ω i) (tapeLaw T) :=
    iIndepFun_pi (μ := fun _ : Fin T ↦ uniform) (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
  have ht := hi.precomp e.injective
  have he (i : ι) : (tapeLaw T).map (fun ω ↦ ω (e i)) = uniform :=
    (measurePreserving_eval (fun _ : Fin T ↦ uniform) (e i)).map_eq
  exact (ht.map_fun_eq_pi_map (fun i ↦ (measurable_pi_apply (e i)).aemeasurable)).trans
    (congrArg Measure.pi (funext he))

def drawBlock (e : ι ↪ Fin T) (b : ι → ℝ) (ω : Tape T) (i : ι) :=
  uniformToCoin (b i) (ω (e i))

theorem drawBlock_law (e : ι ↪ Fin T) {b : ι → ℝ} (hb : ∀ i, 0 < b i) :
    MeasurePreserving (drawBlock e b) (tapeLaw T) (Measure.pi fun i ↦ Tree.coin (b i)) := by
  let _ : ∀ i, IsProbabilityMeasure (Tree.coin (b i)) := fun i ↦ Tree.coin_probability (hb i)
  exact (measurePreserving_pi (fun _ ↦ uniform) (fun i ↦ Tree.coin (b i))
    (fun i ↦ uniformToCoin_law (hb i))).comp (tape_projection e)

theorem drawBlock_integral (e : ι ↪ Fin T) {b : ι → ℝ} (hb : ∀ i, 0 < b i)
    {f : (ι → ℝ) → ℝ} (hf : Measurable f) :
    (∫ ω, f (drawBlock e b ω) ∂tapeLaw T) =
      ∫ z, f z ∂Measure.pi (fun i ↦ Tree.coin (b i)) := by
  have h := drawBlock_law e hb
  rw [← h.map_eq,integral_map h.aemeasurable (by exact hf.aestronglyMeasurable)]

theorem threshold_law (i : Fin T) :
    MeasurePreserving (fun ω : Tape T ↦ clamp (ω i)) (tapeLaw T) Scales.uniform := by
  have hp : MeasurePreserving (Function.eval i) (tapeLaw T) uniform :=
    measurePreserving_eval (fun _ : Fin T ↦ uniform) i
  have h : ∀ᵐ u ∂uniform, clamp u = u :=
    (ae_restrict_mem measurableSet_Icc).mono fun _ hu ↦ Tree.Plan.clamp_eq hu
  refine ⟨by unfold clamp; fun_prop,?_⟩
  have he := hp.quasiMeasurePreserving.ae h
  exact (Measure.map_congr he).trans
    (hp.map_eq.trans uniform_eq)

variable {X S : Type} {k : ℕ} {N : Nets X}

open Competition

theorem guideBlock_law (e : Coord k N (Private k) ↪ Fin T) :
    MeasurePreserving (drawBlock e rates) (tapeLaw T) (Integration.law rates) :=
  drawBlock_law e fun _ ↦ zero_lt_one.trans_le (rates_ge _)

theorem privateBlock_law (P : Tree.Plan S k) (e : P.Axis ↪ Fin T) :
    MeasurePreserving (drawBlock e (fun i ↦ Tree.rate (P.count i.1))) (tapeLaw T)
      (Measure.pi P.law) := drawBlock_law e fun i ↦ Tree.rate_pos (P.pos i.1)

theorem privateBlock_mean [Fintype S] (P : Tree.Plan S k) (e : P.Axis ↪ Fin T)
    (g : (S → ℝ) → ℝ) (hg : ∀ p q, Tree.code p = Tree.code q → g p = g q) :
    (∫ ω, g (P.price (drawBlock e (fun i ↦ Tree.rate (P.count i.1)) ω)) ∂tapeLaw T) =
      P.lottery.mean g := by
  rw [Tree.Plan.lottery,Tree.mean_orderLaw _ _ _ hg]
  exact drawBlock_integral e (b := fun i ↦ Tree.rate (P.count i.1))
    (fun i ↦ Tree.rate_pos (P.pos i.1)) (Tree.measurable_order P.measurable_price g hg)

end OnlineMetricMatching.RunningTime
