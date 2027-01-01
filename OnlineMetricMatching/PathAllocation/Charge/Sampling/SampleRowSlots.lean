module

public import OnlineMetricMatching.PathAllocation.Charge.Sampling.SampleRowData

/-!
# Offers on occupied and padded slots

`newOffers_slot` identifies the menu on the incoming edge of a vertex.
`padded` records all zero probabilities away from that height. In particular
a padded offer can retain its positive weight while having no capacity.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.SampleRow

open Finset
open scoped Classical BigOperators
open SampleTree (H)
open SampleMenu (B Choice bins lo)
open ReferenceCost (names mem_names)

variable {X : Type} [Fintype X] [MetricSpace X] {n : ℕ}
    (D : SiteMetric X) (ω : Tape X (n+1)) (k J : ℕ) (x : X) (R : ℝ)

omit [MetricSpace X] in
private theorem miss (i : Fin (n+1)) (v : (H D ω).Vertex) (h : (H D ω).ht v ≠ i.val)
    (y : X) : (H D ω).node i.val y ≠ v :=
  fun he ↦ h (he ▸ (H D ω).ht_node i.val y i.isLt.le)

private theorem zero_ref (i : Fin (n+1)) (v : (H D ω).Vertex)
    (h : (H D ω).ht v ≠ i.val) :
    RowCharge.referenceLaw (hit D ω x R i) (last k) v = 0 := by
  have hm (j : ℕ) : v ∉ hit D ω x R i j := by
    intro hv
    simp only [hit, names, mem_image] at hv
    obtain ⟨y,_,hy⟩ := hv
    exact miss D ω i v h y hy
  have hu (j : ℕ) : RowCharge.uniform (hit D ω x R i j) v = 0 := by
    rw [RowCharge.uniform, ite_eq_right (hm j)]
  have hg (j m : ℕ) : RowCharge.geometric (hit D ω x R i) j m v = 0 := by
    induction m generalizing j with
    | zero => exact hu _
    | succ m ih => simp [RowCharge.geometric, hu, ih]
  simp [RowCharge.referenceLaw, hu, hg]

variable [Nonempty X]
    (hd : ∀ a b, dist a b = (D.dist a b : ℝ)) (hb : ∀ a b, D.dist a b ≤ k^2)
    (hk : 1 ≤ k) (hR : 1 / (k : ℝ) ≤ R) (S : Finset X) (hS : S.Nonempty)
    (f : (H D ω).Vertex → ℝ) (hf : PriceLip (H D ω).dist f) (ρ : ℝ)
    (hρ : 1 / 4 ≤ ρ ∧ ρ ≤ 1)

local notation "b₀" => row D ω k J x R hd hb hk hR S hS f hf ρ hρ

theorem prices : (b₀).P = (H D ω).rowPrices S hS x f hf ρ hρ := rfl

theorem level (i : Fin (n+1)) :
    (b₀).lev i = SampleMenu.lev D ω k J x i hd hb (ref D ω k x R hd hb hk hR i) := rfl

theorem distance (y : X) :
    ∑ e : Fin (n+1) × (H D ω).Vertex, (b₀).P.r e *
      RowCharge.crossing (((b₀).lev e.1).cell x) (((b₀).lev e.1).cell y) e.2 =
        (H D ω).dist ((H D ω).leaf x) ((H D ω).leaf y) :=
  (H D ω).row_distance x y

/-- The vertex at its own height sees the level's entire offer record. -/
theorem newOffers_slot (μ : RowCharge.Law X) (v : (H D ω).Vertex)
    (hv : (H D ω).ht v < n+1) :
    (b₀).newOffers μ ((H D ω).slot v) =
      (SampleMenu.lev D ω k J x ⟨_,hv⟩ hd hb (ref D ω k x R hd hb hk hR ⟨_,hv⟩)).offers μ v := by
  have he : (H D ω).slot v = (⟨_,hv⟩,v) := Prod.ext (Fin.ext ((H D ω).slot_height hv)) rfl
  rw [he]
  rfl

/-- Compatibility with the event table for each local index. -/
theorem newOffers_prob (μ : RowCharge.Law X) (v : (H D ω).Vertex)
    (hv : (H D ω).ht v < n+1) (o : SampleMenu.Local n k) :
    ((b₀).newOffers μ ((H D ω).slot v)).prob o =
      ∑ y, μ.mass y * mark (SampleMenu.event D ω k x v o y) := by
  rw [newOffers_slot D ω k J x R hd hb hk hR S hS f hf ρ hρ μ v hv]
  exact (SampleMenu.event_probability D ω k J x v hv hd hb μ _ o).symm

/-- Offer weights, budgets and full capacities agree with the local coverage menu. -/
theorem menu_slot {T : Type} (xs : T → X) (r : T) (hr : xs r = x)
    (μ : T → RowCharge.Law X) (v : (H D ω).Vertex)
    (hv : (H D ω).ht v < n+1) (o : SampleMenu.Local n k) :
    let F := SampleMenu.treeOffers D ω k J xs μ
    let A := (b₀).newOffers (μ r) ((H D ω).slot v)
    F.weight v (r,o) = A.weight o ∧
    (SampleMenu.offers D ω k J xs v hv).budget (r,o) = A.budget o ∧
    F.cap v (r,o) = 2 * A.weight o * A.prob o := by
  subst x
  dsimp only
  rw [newOffers_slot D ω k J (xs r) R hd hb hk hR S hS f hf ρ hρ _ v hv,
    SampleMenu.tree_weight D ω k J xs v hv]
  exact ⟨rfl, rfl, SampleMenu.level_cap D ω k J xs v hv hd hb μ
    (ref D ω k (xs r) R hd hb hk hR ⟨_,hv⟩) (r,o)⟩

/-- All off-height slots have zero membership and zero reference mass.
Their crossing and joint bin probabilities vanish as well. -/
theorem padded (μ : RowCharge.Law X) (e : Fin (n+1) × (H D ω).Vertex)
    (he : (H D ω).ht e.2 ≠ e.1.val) :
    (∀ y, (b₀).P.visit e y = 0) ∧ (b₀).u μ e = 0 ∧ ((b₀).lev e.1).ref e.2 = 0 ∧
    ∀ o, ((b₀).newOffers μ e).prob o = 0 := by
  have hm := miss D ω e.1 e.2 he
  have hv (y : X) : (b₀).P.visit e y = 0 := by
    rw [(b₀).visits]
    exact ite_eq_right (hm y)
  refine ⟨hv, ?_, zero_ref D ω k x R e.1 e.2 he, ?_⟩
  · simp [RowCharge.Row.u, RowCharge.Law.avg, hv]
  have hn : ∀ y, ((b₀).lev e.1).cell y ≠ e.2 := hm
  have hx := Ne.symm (hn (b₀).P.x)
  rintro (_|⟨a,c⟩)
  · change ((b₀).lev e.1).cross μ e.2 = 0
    simp [RowCharge.Level.cross, hx, RowCharge.Law.prob, RowCharge.Law.avg, hn]
  · change ((b₀).lev e.1).event μ e.2 a = 0
    simp [RowCharge.Level.event, hx, RowCharge.Law.prob, RowCharge.Law.avg, hn]

/-- The rectangular padding contributes neither capacity nor bill, including at the root. -/
theorem padded_cost (μ : RowCharge.Law X) (e : Fin (n+1) × (H D ω).Vertex)
    (he : (H D ω).ht e.2 ≠ e.1.val) :
    let A := (b₀).newOffers μ e
    (∀ o, 2 * A.weight o * A.prob o = 0) ∧ A.bill ((b₀).P.r e) = 0 := by
  have hp := (padded D ω k J x R hd hb hk hR S hS f hf ρ hρ μ e he).2.2.2
  simp [RowCharge.Offers.bill, hp]

/-- At a single occupied slot only the law supplied at that vertex matters. -/
theorem menu_slotBy {T : Type} (xs : T → X) (r : T) (hr : xs r = x)
    (μ : (H D ω).Vertex → T → RowCharge.Law X) (v : (H D ω).Vertex)
    (hv : (H D ω).ht v < n+1) (o : SampleMenu.Local n k) :
    let F := SampleMenu.treeOffersBy D ω k J xs μ
    let A := (b₀).newOffers (μ v r) ((H D ω).slot v)
    F.weight v (r,o) = A.weight o ∧
    (SampleMenu.offers D ω k J xs v hv).budget (r,o) = A.budget o ∧
    F.cap v (r,o) = 2 * A.weight o * A.prob o :=
  menu_slot D ω k J x R hd hb hk hR S hS f hf ρ hρ xs r hr (μ v) v hv o

end OnlineMetricMatching.PathAllocation.SampleRow
