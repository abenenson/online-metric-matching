module

public import OnlineMetricMatching.RunningTime.Replay.LiveService
public import OnlineMetricMatching.DistanceReduction.Rescaling

/-!
# Component simulations at realized budgets

A policy family describes potential simulations at each input-determined
budget. Only its marginal cost bound at the realized budget is needed.
The joint lottery below witnesses existence for the cost theorem, without
requiring the implementation to materialize a table over all histories.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.Doubling
open Finset Function

open Local Slice
open scoped Classical

variable {X S : Type} [MetricSpace X] [Fintype S] {v : S → X} {C : ℝ} {n : ℕ}

def Budgets (v : S → X) : Set ℝ :=
  Set.range (fun t : Σ n : Fin (Fintype.card S + 1), Fin n.val → X ↦ budget v t.2)

def current (v : S → X) (x : Fin n → X) (h : n ≤ Fintype.card S) : Budgets v :=
  ⟨budget v x, ⟨⟨⟨n, Nat.lt_succ_of_le h⟩, x⟩, rfl⟩⟩

lemma current_nonneg (b : Budgets v) : 0 ≤ b.val := by
  obtain ⟨_, ⟨⟨n,x⟩,rfl⟩⟩ := b
  have h := Nat.le_of_lt_succ n.isLt
  exact (opt_nonneg h).trans (le_budget v x h)

abbrev Family (v : S → X) := ∀ b : Budgets v, Policies v b.val

lemma same_phase (p : Family v) (x : Fin n → X) (y : X) (h : n+1 ≤ Fintype.card S)
    (i j : Budgets v) (hx : opt v x ≤ i.val) (hy : opt v (push y x) ≤ j.val) (he : i = j) :
    Fin.tail (play (p j) (push y x) h hy) = play (p i) x (Nat.le_of_succ_le h) hx := by
  subst j
  exact past _ _ _ _ _ _

def replay (p : Family v) : Simulation v where
  play x h := play (p (current v x h)) x h (le_budget v x h)
  legal _ _ := legal _ _ _
  stable x y h he := same_phase p x y h _ _ _ _ (Subtype.ext he)

lemma zero_local [Fintype X] (p : Family v) (x : Fin n → X) (h : n ≤ Fintype.card S)
    (hz : budget v x = 0) (r : Fin n) : v ((replay p).play x h r) = x r := by
  let B := budget v x
  let c := label B (x r)
  obtain ⟨u,hu⟩ := (occurs c (label B ∘ x) r).mpr rfl
  have he : label B (v ((replay p).play x h r)) = c := by
    let q : Policies v B := p (current v x h)
    have hu' := play_eq q h (le_budget v x h) c u
    change (rows x c).atPos u = r at hu
    rw [hu] at hu'
    change label B (v (play q x h (le_budget v x h) r)) = c
    rw [hu']
    exact ((q c).run (input S x c) (fits h (le_budget v x h) c) u).property
  have hd := component_diameter (B := B) (by exact hz.ge) he
  rw [show B = 0 from hz,mul_zero] at hd
  exact dist_eq_zero.mp (le_antisymm hd dist_nonneg)

def PolicyBound (p : Lottery (Family v)) (C : ℝ) :=
  ∀ b : Budgets v, ∀ {n : ℕ} (x : Fin n → X) (h : n ≤ Fintype.card S)
    (hb : opt v x ≤ b.val),
    p.mean (fun f ↦ cost v x (play (f b) x h hb)) ≤ 2 * C * b.val

theorem policy_reduction [DecidableEq S] (p : Lottery (Family v)) (hc : 0 ≤ C)
    (hp : PolicyBound p C) :
    Competitive v ((p.map replay).map Simulation.rule) (12 * C) := by
  apply phase_reduction _ hc
  intro n x h
  exact hp (current v x h) x h (le_budget v x h)

theorem policies [Finite X] (hv : Surjective v) (hs : SmallAspect (Fintype.card S) C)
    (hc : 0 ≤ C) : ∃ p : Lottery (Family v), PolicyBound p C := by
  let _ := Fintype.ofFinite X
  have : Finite (Budgets v) := by unfold Budgets; infer_instance
  let _ := Fintype.ofFinite (Budgets v)
  have ht (b : Budgets v) :
      ∃ p : Lottery (Policies v b.val), ∀ {n : ℕ} (x : Fin n → X)
        (h : n ≤ Fintype.card S) (hb : opt v x ≤ b.val),
        p.mean (fun r ↦ cost v x (play r x h hb)) ≤ 2 * C * b.val := by
    let _ := Fintype.ofFinite (Part X b.val)
    exact simulation hv hs hc (current_nonneg b)
  choose q hq using ht
  refine ⟨Lottery.joint q,?_⟩
  intro i n x h hb
  rw [Lottery.marginal q i (fun f ↦ cost v x (play f x h hb))]
  exact hq i x h hb

end OnlineMetricMatching.RunningTime.Doubling
