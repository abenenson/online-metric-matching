module

public import OnlineMetricMatching.RunningTime.Assembly.Marginals
public import OnlineMetricMatching.RunningTime.Commands.Polynomial
public import OnlineMetricMatching.Redirection.PeriodBound

/-!
# From component commands to a single time and cost guarantee

The driver runs the same setup and response syntax on every placement.
A single polynomial dominates both the tape block and the total number
of ticks. For costs, the actual replay law of the ordered component rules
gives the projection factor, followed by the explicit logarithmic bound.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.Doubling

open Finset Function Local RAM MeasureTheory
open scoped Classical

variable {k T n : ℕ} {X S : Type} [MetricSpace X]

def Response (k T : ℕ) (policy : Cmd) (B W : ℕ) : Prop :=
  ∀ {Y : Type} [MetricSpace Y] [Finite Y] (v : Fin k → Y) (hk : 1 ≤ k)
    (f : Family (sites v)) (p : Ports k T) (y : Y),
    (∀ i j, p.sites i j = dist (v i) (v j)) →
    p.current = some (fun i ↦ dist y (v i)) → PolicySpec p policy f 29 40 B →
    ∀ {n} (x : Fin n → Y) (h : n+1 ≤ Fintype.card (Fin k)) s,
      Persistent v hk f 29 40 p.tape x (Nat.le_of_succ_le h) s → s.remaining = k →
      Exec p (respondCmd policy) s W (fun t ↦
        Persistent v hk f 29 40 p.tape (push y x) h t ∧
        t.nat 0 = (((replay (ordered f)).rule.pull (nearest v hk)).run (push y x) h 0).val)

variable {policy : Cmd} {B W : ℕ}

theorem solve [Finite X] (v : Fin k → X) (hk : 1 ≤ k) (ht : (k+1)^29 ≤ T)
    (hw : total k 29 40 W ≤ T) (h : Kernel k T policy B) (hr : Response k T policy B W) :
    Solves (driver 29 40 (respondCmd policy)) v T (1 + 24 * normalizedRatio k) := by
  obtain ⟨F,hm,hb,hp⟩ := h.family hk v
  apply replay_solves v hk (normalized_nonneg k) hm.ordered hb.ordered
  intro ω
  apply driver_realizes v ω _ _ ht hw (fun x hn ↦ Persistent v hk (F ω) 29 40 ω x hn)
  · intro x _ s hs
    exact Persistent.init hk (F ω) (fun _ _ ↦ rfl) hs x
  · intro n x y hn s hs
    have e := hr v hk (F ω) (request v ω y) y (fun _ _ ↦ rfl) rfl (hp _) x hn _ hs.receive rfl
    exact e.post fun _ q ↦ ⟨q.1.tick,q.2⟩

lemma explicit_ratio (hk : 1 ≤ k) :
    1 + 24 * normalizedRatio k ≤
      10 ^ 57 * (10 + Real.log k) ^ (4/3 : ℝ) * (1 + Real.log (10 + Real.log k)) ^ 11 := by
  have hc : SegmentGuides.Online.quadratic k (SegmentGuides.derivativeLoss k) := by
    unfold SegmentGuides.Online.quadratic SegmentGuides.derivativeLoss
    exact ⟨by positivity,mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)⟩
  have he : SegmentGuides.Online.quadratic k (SegmentGuides.distanceLoss k) := by
    unfold SegmentGuides.Online.quadratic SegmentGuides.distanceLoss
    exact ⟨by positivity,mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)⟩
  apply le_trans _ (SegmentGuides.Online.ratio_bound hk hc he)
  unfold normalizedRatio factor
  linarith

theorem assemble (policy : Cmd) (B W : ℕ → ℕ) (hp : Poly W)
    (kernel : ∀ k T, 1 ≤ k → (k+1)^29 ≤ T → Kernel k T policy (B k))
    (response : ∀ k T, 1 ≤ k → (k+1)^29 ≤ T → Response k T policy (B k) (W k)) :
    PolynomialMatchingBound := by
  obtain ⟨A,d,hd⟩ := driver_budget hp 29 40
  refine ⟨driver 29 40 (respondCmd policy),A,d,10^57,by positivity,?_⟩
  intro Y _ _ k hk v
  obtain ⟨ht,hw⟩ := hd k
  obtain ⟨R,hr,hc⟩ := solve v hk ht hw (kernel k _ hk ht) (response k _ hk ht)
  refine ⟨R,hr,?_⟩
  intro n x hx
  obtain ⟨hm,hi,he⟩ := hc x hx
  exact ⟨hm,hi,he.trans (mul_le_mul_of_nonneg_right (explicit_ratio hk) (opt_nonneg hx))⟩

end OnlineMetricMatching.RunningTime.Doubling
