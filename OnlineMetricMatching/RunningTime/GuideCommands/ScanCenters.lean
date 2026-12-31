module

public import OnlineMetricMatching.RunningTime.GuideCommands.WinnerLoop
public import OnlineMetricMatching.RunningTime.UniformCoins.Simultaneous

/-!
# Winning scores and deterministic minimizers

Read colors from the rectangular cache at the palette's true rate.
The selected row attains the minimum, is nearest among all minimizers,
and has least row index among the remaining ties. Only identifying that
row with the library's arbitrary final choice uses almost-sure uniqueness.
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

variable {A : Row} {a : ℕ → X} {s : State} {ω : Tape t}

lemma Row.Models.painted (ha : A.Models k u σ N j x a) (hv : Valid k u σ N)
    (hj : j ∈ levels k) (i : ℕ) (hi : i < A.len) :
    A.color i < (N j (group k u σ j x)).count := by
  rw [ha.color i hi]
  apply hv.painted j (Nat.le_of_lt_succ (mem_range.mp hj))
  rw [← ha.image]
  exact mem_image_of_mem a (mem_range.mpr hi)

lemma Row.Models.positive (ha : A.Models k u σ N j x a) (hv : Valid k u σ N)
    (hj : j ∈ levels k) : 0 < A.len := by
  have hm := winner_mem hv (fun _ _ _ ↦ 0) (Nat.le_of_lt_succ (mem_range.mp hj)) x
  rw [← ha.image] at hm
  obtain ⟨i,hi,_⟩ := mem_image.mp hm
  exact Nat.zero_lt_of_lt (mem_range.mp hi)

lemma cached_score (hk : 1 ≤ k) (hv : Valid k u σ N) (hj : j ∈ levels k)
    (hc : Cached ω ((k+1)^29) s) (ha : A.Models k u σ N j x a)
    (hp : ∀ g : Groups k, count N g ≤ k) (e : Coord k N (Private k) ↪ Fin t)
    (he : ∀ d, (e d).val = Layout.guideIndex d) (i : ℕ) (hi : i < A.len) :
    s.real (colorBase k j A.tag + A.color i) ∈ Set.Icc (0:ℝ) 1 ∧
    cacheScore A s (rate k (N j (group k u σ j x)).count) (colorBase k j A.tag) i =
      raw N (colors (drawBlock e rates ω)) j (group k u σ j x) x (a i) := by
  let g := family u σ hj x
  let c : Fin (count N g) := ⟨A.color i,ha.painted hv hj i hi⟩
  let d := axis (Private k) N g c
  have hh : (e d).val < (k+1)^29 := by
    rw [he]
    apply lt_of_lt_of_le _ (Layout.space_needed hk)
    have := (Layout.guide_bounds hk hp d).2
    omega
  have hd : colorBase k j A.tag + A.color i = 256 + (e d).val := by
    rw [he,ha.tag]
    change 256 + (2 + (j * Layout.stride k + groupNumber (group k u σ j x)) * Layout.stride k) + A.color i =
      256 + (2 + (j * Layout.stride k + groupNumber (group k u σ j x)) * Layout.stride k + A.color i)
    omega
  have hf : s.real (colorBase k j A.tag + A.color i) = clamp (ω (e d)) := hd.symm ▸ hc _ hh
  refine ⟨hf.symm ▸ clamp_bounds _,?_⟩
  unfold cacheScore raw
  rw [ha.gap i hi,hf,uniformToCoin_clamp,← ha.color i hi]
  have hz := color_val (drawBlock e rates ω) g c
  exact congrArg (fun z ↦ dist x (a i) / R j - clamp z) hz.symm

theorem run_winningCenter (ports : Ports k t) (s : State) (hk : 1 ≤ k)
    (hv : Valid k u σ N) (hj : j ∈ levels k)
    (hc : Cached ω ((k+1)^29) s) (hr : A.Read s (s.nat 97)) (ha : A.Models k u σ N j x a)
    (hp : ∀ g : Groups k, count N g ≤ k) (e : Coord k N (Private k) ↪ Fin t)
    (he : ∀ d, (e d).val = Layout.guideIndex d)
    (h₁ : s.nat 3 = 1) (h₀ : s.nat 4 = 0) (hK : s.nat 164 = 10 + bits k)
    (hb : s.nat 5 = 256) (hw : s.nat 8 = k+1)
    (hs : s.nat 96 = j) (hn : s.nat 98 = (N j (group k u σ j x)).count) :
    Exec ports winningCenter s (winningTicks k) (fun z ↦
      let w := colors (drawBlock e rates ω)
      z.real 100 = F k u σ N w j x ∧
      rankedWinner k u σ N w j x a A.len (z.nat 100) ∧ Keeps s z 96 111) := by
  have hh := cached_score hk hv hj hc ha hp e he
  have hl : A.tag < Layout.stride k := by
    rw [ha.tag]
    exact Layout.groupTag_lt hk (family u σ hj x).2
  have hle := (hv.colors j (Nat.le_of_lt_succ (mem_range.mp hj)) (group k u σ j x)).1
  have hg (i) (hi : i < A.len) : A.color i ≤ k :=
    (ha.painted hv hj i hi).le.trans (hp (family u σ hj x))
  apply (run_winnerLoop ports s h₁ h₀ hK hle hn hr hb hw hs
    (lt_trans (Nat.lt_succ_self j) (Layout.level_lt hk ⟨j,hj⟩)) hl
    (fun i hi ↦ (hh i hi).1) hg ha.len (ha.positive hv hj)).post
  rintro z ⟨hz,ht,hf⟩
  have hw' := winner_of_wins ha (fun i hi ↦ (hh i hi).2) hz
  exact ⟨ht.trans (((hh _ hz.1).2).trans hw'.2.1),hw',hf⟩

end RAM

end OnlineMetricMatching.RunningTime
