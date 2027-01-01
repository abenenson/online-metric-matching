module

public import OnlineMetricMatching.PathAllocation.Hierarchy.SampleTreeCell

/-! Inside one occupied cell, two sites have the same ancestor at a finer
level exactly when their raw words agree down through that level. -/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.SampleTree
open Finset
open scoped Classical BigOperators
open OfferBudget (level level_pos dyad dyad_pos below)

variable {X : Type} [Fintype X] {n : ℕ} (D : SiteMetric X)

variable (ω : Tape X (n+1)) (k J : ℕ) (v : (H D ω).Vertex) (hv : (H D ω).ht v < n+1)

private theorem step_level {j : ℕ} (hj : j < (H D ω).ht v) :
    (H D ω).len v / 4^(j+1) = level (⟨(H D ω).ht v - (j+1), by omega⟩ : Fin (n+1)) := by
  unfold level RouteTree.len
  rw [div_eq_iff (by positivity), ← pow_add, Nat.sub_add_cancel hj]

/-- Finer scales in route order, truncated at the leaves. -/
theorem Q_eq :
    (cellData D ω k J v hv).Q = (range (min J ((H D ω).ht v))).image
      (fun j => (H D ω).len v / 4^(j+1)) := by
  ext q
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    have hm := (mem_filter.mp hi).2
    change i.val < (H D ω).ht v ∧ (H D ω).ht v ≤ i.val + J at hm
    let j := (H D ω).ht v - (i.val+1)
    have hj : j < min J ((H D ω).ht v) := by unfold j; omega
    refine mem_image.mpr ⟨j, mem_range.mpr hj, ?_⟩
    rw [step_level D ω v hv (lt_min_iff.mp hj).2]
    exact congrArg level (Fin.ext (by dsimp [j]; omega))
  · intro h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    have hm := lt_min_iff.mp (mem_range.mp hj)
    rw [step_level D ω v hv hm.2, mem_Q]
    dsimp
    omega

theorem node_iff_word {i : Fin (n+1)} (hi : level i ∈ (cellData D ω k J v hv).Q)
    {x y : X} (hx : (H D ω).cell v x) (hy : (H D ω).cell v y) :
    (H D ω).node i.val x = (H D ω).node i.val y ↔
      (cellData D ω k J v hv).word x (level i) = (cellData D ω k J v hv).word y (level i) := by
  rw [RouteTree.node_eq _ i.isLt]
  change D.refined ω i x = D.refined ω i y ↔ _
  rw [D.refined_eq_iff]
  constructor
  · intro he
    funext p
    obtain ⟨hp,hle⟩ := (CellData.mem_through _).mp p.property
    obtain ⟨j,_,hj⟩ := mem_image.mp hp
    rw [← hj] at hle
    change (cellData D ω k J v hv).raw p.val x = (cellData D ω k J v hv).raw p.val y
    rw [← hj, cellData_raw]
    exact funext fun _ => he j (level_strict.le_iff_le.mp hle)
  · intro he j hij
    by_cases hj : (H D ω).ht v ≤ j.val
    · have h := ((cell_iff D ω v hv x).mp hx).trans ((cell_iff D ω v hv y).mp hy).symm
      exact (D.refined_eq_iff ω _ x y).mp h j hj
    have hm := (mem_Q D ω k J v hv).mp hi
    have hq : level j ∈ (cellData D ω k J v hv).Q :=
      (mem_Q D ω k J v hv).mpr ⟨lt_of_not_ge hj, hm.2.trans (Nat.add_le_add hij le_rfl)⟩
    have hp := congrFun he ⟨level j, (CellData.mem_through _).mpr
      ⟨hq, level_strict.monotone hij⟩⟩
    change (cellData D ω k J v hv).raw (level j) x = (cellData D ω k J v hv).raw (level j) y at hp
    rw [cellData_raw] at hp
    exact congrFun hp j

theorem node_eq_of_word_eq {j : ℕ} (hj : j < min J ((H D ω).ht v))
    {x y : X} (hx : (H D ω).cell v x) (hy : (H D ω).cell v y)
    (he : (cellData D ω k J v hv).word x ((H D ω).len v / 4^(j+1)) =
      (cellData D ω k J v hv).word y ((H D ω).len v / 4^(j+1))) :
    (H D ω).node ((H D ω).ht v - (j+1)) x = (H D ω).node ((H D ω).ht v - (j+1)) y := by
  have hq : (H D ω).len v / 4^(j+1) ∈ (cellData D ω k J v hv).Q := by
    rw [Q_eq]
    exact mem_image_of_mem (fun j => (H D ω).len v / 4^(j+1)) (mem_range.mpr hj)
  rw [step_level D ω v hv (lt_min_iff.mp hj).2] at hq he
  exact (node_iff_word D ω k J v hv hq hx hy).mpr he

/-- Only occupied ancestors of sites in v are used as prefix indices. -/
def prefixCells (q : ℝ) :=
  (univ.filter ((H D ω).cell v)).image ((H D ω).node (index n q).val)

theorem prefix_card (q : ℝ) : (prefixCells D ω v q).card ≤ Fintype.card X :=
  card_image_le.trans (card_le_univ _)

theorem prefix_spec (i : Fin (n+1)) (hi : i.val ≤ (H D ω).ht v)
    (w : prefixCells D ω v (level i)) :
    (H D ω).cell v ((H D ω).site w) ∧ (H D ω).node i.val ((H D ω).site w) = w := by
  obtain ⟨x,hx,he⟩ := mem_image.mp w.property
  rw [index_level] at he
  have hs := (H D ω).site_at x i.isLt.le le_rfl
  rw [he] at hs
  refine ⟨?_, hs⟩
  rw [RouteTree.cell, RouteTree.above_leaf]
  exact ((H D ω).coarser hi (hs.trans he.symm)).trans
    (((H D ω).above_leaf v x).mp (mem_filter.mp hx).2)

def names (q : ℝ) (w : prefixCells D ω v q) : (cellData D ω k J v hv).Word q :=
  (cellData D ω k J v hv).word ((H D ω).site w) q

theorem names_injective (q : ℝ) (hq : q ∈ (cellData D ω k J v hv).Q) :
    Function.Injective (names D ω k J v hv q) := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
  intro u w he
  obtain ⟨hu,eu⟩ := prefix_spec D ω v i (mem_Q D ω k J v hv |>.mp hq).1.le u
  obtain ⟨hw,ew⟩ := prefix_spec D ω v i (mem_Q D ω k J v hv |>.mp hq).1.le w
  exact Subtype.ext (eu.symm.trans (((node_iff_word D ω k J v hv
    (mem_image_of_mem _ hi) hu hw).mpr he).trans ew))

def route (t : (H D ω).terminals J v) (q : ℝ) : prefixCells D ω v q :=
  ⟨(H D ω).node (index n q).val ((H D ω).site t), mem_image_of_mem _
    (mem_filter.mpr ⟨mem_univ _, (H D ω).above_trans
      ((H D ω).mem_terminals.mp t.property).1
      (((H D ω).above_leaf t _).mpr ((H D ω).node_site t))⟩)⟩

theorem route_word (t : (H D ω).terminals J v) (z : X) (hz : (H D ω).cell t z)
    (q : ℝ) (hq : q ∈ (cellData D ω k J v hv).Q) :
    names D ω k J v hv q (route D ω J v t q) = (cellData D ω k J v hv).word z q := by
  obtain ⟨ha,ht⟩ := (H D ω).mem_terminals.mp t.property
  have hz' := (H D ω).above_trans ha hz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
  have hm := (mem_filter.mp hi).2
  change i.val < (H D ω).ht v ∧ (H D ω).ht v ≤ i.val + J at hm
  obtain ⟨hw,ew⟩ := prefix_spec D ω v i hm.1.le (route D ω J v t (level i))
  apply (node_iff_word D ω k J v hv (mem_image_of_mem _ hi) hw hz').mp
  rw [ew]
  change (H D ω).node (index n (level i)).val ((H D ω).site t) = _
  rw [index_level]
  exact (H D ω).coarser (show (H D ω).ht t ≤ i.val by omega)
    (((H D ω).node_site t).trans (((H D ω).above_leaf t z).mp hz).symm)

/-- One code serves all eligible occupied terminals. Eligibility need only give
a witness in the terminal itself, with no separate prefix assumptions. -/
theorem terminal_code [MetricSpace X] (hd : ∀ x y, dist x y = (D.dist x y : ℝ))
    (x : X) (B : ℝ) (eligible : (H D ω).terminals J v → Prop)
    (witness : ∀ t, eligible t → ∃ z r,
      (cellData D ω k J v hv).Witness x z r B ∧ (H D ω).cell t z) :
    ∃ P : ∀ q, prefixCells D ω v q → ℝ,
      (∀ q ∈ (cellData D ω k J v hv).Q, (∀ i, 0 ≤ P q i) ∧ ∑ i, P q i ≤ 1) ∧
      ∀ t, eligible t →
        (∀ q ∈ (cellData D ω k J v hv).Q, 0 < P q (route D ω J v t q)) ∧
        (H D ω).len v + ∑ q ∈ (cellData D ω k J v hv).Q,
          q * (1 + Real.log (1 / P q (route D ω J v t q))) ≤
          (2 + Real.log (cellData D ω k J v hv).radii.card +
            4 * (cellData D ω k J v hv).Q.card) * B := by
  refine (cellData D ω k J v hv).terminal_code (scales D ω k J v hv hd)
    ((H D ω).len_pos v).le x B eligible (fun q => ↥(prefixCells D ω v q))
    (route D ω J v) (names D ω k J v hv) (names_injective D ω k J v hv) ?_
  intro t ht
  obtain ⟨z,r,hw,hz⟩ := witness t ht
  exact ⟨z,r,hw,route_word D ω k J v hv t z hz⟩

end OnlineMetricMatching.PathAllocation.SampleTree
