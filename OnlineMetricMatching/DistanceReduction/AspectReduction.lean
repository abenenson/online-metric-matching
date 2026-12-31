module

public import OnlineMetricMatching.DistanceReduction.BoundedAspect
public import Mathlib.Data.Fintype.Sigma

/-!
# Reduction to small aspect

After projection to the occupied sites, a fixed placement gives only finitely
many possible dyadic budgets.
Pre-sampling one lottery per budget makes the independence from the input explicit.
Normalization applies this reduction before choosing the metric scale.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching
open Function
open scoped Classical

variable {X S : Type} [MetricSpace X] [Fintype S] {v : S → X} {C : ℝ} {n : ℕ}

namespace Local

def levels (v : S → X) : Set ℝ :=
  Set.range (fun t : Σ n : Fin (Fintype.card S + 1), Fin n.val → X ↦ budget (opt v t.2))

def level (v : S → X) (x : Fin n → X) (h : n ≤ Fintype.card S) : levels v :=
  ⟨budget (opt v x), ⟨⟨⟨n, Nat.lt_succ_of_le h⟩, x⟩, rfl⟩⟩

theorem level_nonneg (b : levels v) : 0 ≤ b.val := by
  obtain ⟨_, ⟨⟨n, x⟩, rfl⟩⟩ := b
  exact (opt_nonneg (x := x) (v := v) (Nat.le_of_lt_succ n.isLt)).trans (le_budget _)

abbrev Family (v : S → X) := ∀ b : levels v, Policies v b.val

theorem same (p : Family v) (x : Fin n → X) (y : X) (h : n + 1 ≤ Fintype.card S)
    (i j : levels v) (hx : opt v x ≤ i.val) (hy : opt v (push y x) ≤ j.val) (he : i = j) :
    Fin.tail (play (p j) (push y x) h hy) = play (p i) x (Nat.le_of_succ_le h) hx := by
  subst j
  exact past _ _ _ _ _ _

def replay (p : Family v) : Replay v where
  play x h := play (p (level v x h)) x h (le_budget _)
  legal _ _ := legal _ _ _
  stable x y h he := same p x y h _ _ _ _ (Subtype.ext he)

theorem reduce_occupied [Finite X] [DecidableEq S] (hv : Surjective v)
    (hs : SmallAspect (Fintype.card S) C) (hc : 0 ≤ C) :
    ∃ p : Algorithm X S, Competitive v p (12 * C) := by
  let := Fintype.ofFinite X
  have : Finite (levels v) := by unfold levels; infer_instance
  let := Fintype.ofFinite (levels v)
  have ht (b : levels v) :
      ∃ p : Lottery (Policies v b.val), ∀ {n : ℕ} (x : Fin n → X)
        (h : n ≤ Fintype.card S) (hb : opt v x ≤ b.val),
        p.mean (fun r ↦ cost v x (play r x h hb)) ≤ 2 * C * b.val := by
    let := Fintype.ofFinite (Part X b.val)
    exact simulation hv hs hc (level_nonneg b)
  choose q hq using ht
  let p := (Lottery.joint q).map replay
  refine ⟨_, phase_reduction p hc ?_⟩
  intro n x h
  let i := level v x h
  let f := fun r : Policies v i.val ↦ cost v x (play r x h (le_budget _))
  change (Lottery.joint q).mean (fun r ↦ f (r i)) ≤ _
  rw [Lottery.marginal]
  exact hq i x h (le_budget _)

end Local

/-- A uniform small-aspect guarantee suffices for every nonempty finite family
of servers. The ambient metric may be infinite.
The returned rule handles arbitrary short sequences and repeated requests. -/
theorem aspect_reduction [Nonempty S] (v : S → X)
    (hs : SmallAspect (Fintype.card S) C) (hc : 1 ≤ C) :
    ∃ p : Algorithm X S, Competitive v p (1 + 24 * C) := by
  have hv : Surjective (sites v) := by
    rintro ⟨_, i, rfl⟩
    exact ⟨i, rfl⟩
  obtain ⟨p, hp⟩ := Local.reduce_occupied hv hs (by linarith)
  rw [show 1 + 24 * C = 1 + 2 * (12 * C) by ring]
  exact ⟨_, project_reduction v p (by linarith) hp⟩

end OnlineMetricMatching
