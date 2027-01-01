module

public import OnlineMetricMatching.PathAllocation.Hierarchy.SampleTreeBudget
public import OnlineMetricMatching.PathAllocation.Routes.RouteTree
public import OnlineMetricMatching.PathAllocation.Routes.Code
public import Mathlib.Algebra.Order.Archimedean.Basic

/-! Occupied vertices of the sampled tree, the scales at each vertex and the
uniform dyadic mesh used by both bins and path witnesses. -/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.SampleTree
open Finset
open scoped Classical BigOperators
open OfferBudget (level level_pos dyad dyad_pos below)

variable {X : Type} [Fintype X] [DecidableEq X] {N n : ℕ} (D : SiteMetric X)

def H (ω : Tape X (n+1)) : RouteTree X (Fin (n+1) → X) (n+1) where
  pos := Nat.succ_pos _
  name := D.refined ω
  nested _ _ h _ _ he := D.nested ω h he
  single := fun x y => (D.singleton_level ω x y).mp

variable (ω : Tape X (n+1))

omit [DecidableEq X] in
theorem cell_iff (v : (H D ω).Vertex) (hv : (H D ω).ht v < n+1) (x : X) :
    (H D ω).cell v x ↔
      D.refined ω ⟨_,hv⟩ x = D.refined ω ⟨_,hv⟩ ((H D ω).site v) := by
  rw [RouteTree.cell, RouteTree.above_leaf]
  simpa only [RouteTree.node_site] using! (H D ω).node_eq hv x ((H D ω).site v)

theorem leaf_distance (x y : X) :
    (H D ω).dist ((H D ω).leaf x) ((H D ω).leaf y) = D.treeDist ω x y := by
  rw [RouteTree.dist_leaf, SiteMetric.treeDist]
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases h : D.refined ω i x = D.refined ω i y <;> simp [H, SiteMetric.edgeCost, h]

theorem leaf_bounds [MetricSpace X] (hd : ∀ x y, dist x y = (D.dist x y : ℝ))
    {k : ℕ} (hk : 0 < k) (w : Tape X (topLevel k+1)) (x y : X)
    (hb : D.dist x y ≤ k^2) :
    dist x y ≤ 2 * (H D w).dist ((H D w).leaf x) ((H D w).leaf y) ∧
    (H D w).dist ((H D w).leaf x) ((H D w).leaf y) ≤ 64/3 * (k : ℝ)^2 := by
  rw [leaf_distance, hd]
  exact D.normalized_bounds hk w x y hb

omit [DecidableEq X]

theorem level_strict : StrictMono (level : Fin N → ℝ) :=
  fun i _ hij => lt_of_lt_of_le (by linarith [level_pos i]) (OfferBudget.level_gap hij)

theorem level_step {i j : Fin N} (h : i < j) : 4 * level i ≤ level j := by
  unfold level
  rw [mul_comm, ← pow_succ]
  exact pow_le_pow_right₀ (by norm_num) h

def index (n : ℕ) : ℝ → Fin (n+1) := Function.invFun level

@[simp] theorem index_level (i : Fin (n+1)) : index n (level i) = i :=
  Function.leftInverse_invFun level_strict.injective i

variable (k J : ℕ) (v : (H D ω).Vertex) (hv : (H D ω).ht v < n+1)

/-- The incoming edge at a nonroot vertex fixes the parent scale of the menu. -/
def cellData : CellData X (Fin (n+1) → X) where
  v := (H D ω).cell v
  cell := D.refined ω ⟨_,hv⟩
  separate := fun z y hz hy he =>
    hy ((cell_iff D ω v hv y).mpr (he.symm.trans ((cell_iff D ω v hv z).mp hz)))
  r := (H D ω).len v
  K := K k
  Q := (below J (⟨_,hv⟩ : Fin (n+1))).image level
  radii := (exponents k).image dyad
  raw q := (budgetTape D (n+1)).raw ω (index n q)
  positive := by
    intro q hq
    obtain ⟨i,_,rfl⟩ := mem_image.mp hq
    exact level_pos i

@[simp] theorem cellData_raw (i : Fin (n+1)) :
    (cellData D ω k J v hv).raw (level i) = (budgetTape D (n+1)).raw ω i := by
  simp only [cellData, index_level]

theorem mem_Q {i : Fin (n+1)} :
    level i ∈ (cellData D ω k J v hv).Q ↔
      i.val < (H D ω).ht v ∧ (H D ω).ht v ≤ i.val + J := by
  change level i ∈ (below J (⟨_,hv⟩ : Fin (n+1))).image level ↔ _
  constructor
  · intro h
    obtain ⟨j,hj,he⟩ := mem_image.mp h
    obtain rfl := level_strict.injective he
    exact (mem_filter.mp hj).2
  · intro h
    exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, h⟩)

theorem scales [MetricSpace X] (hd : ∀ x y, dist x y = (D.dist x y : ℝ)) :
    (cellData D ω k J v hv).Scales where
  diam z y hz hy := by
    have he := ((cell_iff D ω v hv z).mp hz).trans ((cell_iff D ω v hv y).mp hy).symm
    rw [hd]
    change (D.dist z y : ℝ) ≤ (4:ℝ)^((H D ω).ht v)
    exact_mod_cast D.cell_diameter ω _ he
  top q hq := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
    have h := level_step (mem_filter.mp hi).2.1
    change level i ≤ level (⟨_,hv⟩ : Fin (n+1)) / 4
    linarith
  next q hq hlt := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
    obtain ⟨_,hi,hj⟩ := mem_filter.mp hi
    let j : Fin (n+1) := ⟨i.val+1, by omega⟩
    have he : 4*level i = level j := by simp [j, level, pow_succ, mul_comm]
    rw [he, mem_Q]
    have h : j < (⟨_,hv⟩ : Fin (n+1)) := by
      apply level_strict.lt_iff_lt.mp
      change level i < level (⟨_,hv⟩ : Fin (n+1)) / 4 at hlt
      linarith
    exact ⟨h, hj.trans (Nat.add_le_add (Nat.le_succ _) le_rfl)⟩
  gap q hq p hp h := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hq
    obtain ⟨j,_,rfl⟩ := mem_image.mp hp
    exact level_step (level_strict.lt_iff_lt.mp h)

theorem dyad_top : 16*(k : ℝ)^12 ≤ dyad (top k) := by
  unfold dyad top
  exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (16*k^12)

/-- Every required positive distance has a bin from the same fixed list. -/
theorem bin {d : ℝ} (hd : 1 ≤ d) (hu : d ≤ 16*(k : ℝ)^12) :
    ∃ h ∈ exponents k, dyad h ≤ d ∧ d < 2*dyad h := by
  obtain ⟨h, hl, hh⟩ := exists_nat_pow_near hd (by norm_num : (1:ℝ) < 2)
  have he : h ≤ top k := (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
    (hl.trans (hu.trans (dyad_top k)))
  exact ⟨h, mem_range.mpr (Nat.lt_succ_of_le he), hl, by simpa [dyad, pow_succ, mul_comm] using hh⟩

theorem radius_cover {d : ℝ} (hd : 1 ≤ d) (hu : d ≤ 16*(k : ℝ)^12) :
    ∃ r ∈ (exponents k).image dyad, r/2 < d ∧ d ≤ r := by
  obtain ⟨h,hh,hl,hr⟩ := bin k hd hu
  rcases hl.eq_or_lt with he | he
  · exact ⟨_, mem_image_of_mem _ hh, by linarith, he.ge⟩
  have ht : h < top k := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
    (he.trans_le (hu.trans (dyad_top k)))
  have hm : h+1 ∈ exponents k := mem_range.mpr (Nat.succ_lt_succ ht)
  refine ⟨_, mem_image_of_mem _ hm, ?_⟩
  rw [show dyad (h+1) = 2*dyad h by simp [dyad, pow_succ, mul_comm]]
  constructor <;> linarith

theorem mesh [MetricSpace X] [Nonempty X] (hd : ∀ x y, dist x y = (D.dist x y : ℝ))
    (hb : ∀ x y, D.dist x y ≤ k^2) (hk : Fintype.card X ≤ k)
    {R : Type} [Fintype R] (hr : Fintype.card R ≤ k^10) :
    (cellData D ω k J v hv).Mesh R ((k:ℝ)^2) := by
  have hx : 1 ≤ (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos (α := X)
  have h : (Fintype.card X : ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro z y hne
    rw [hd]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mt (D.sep z y) hne)
  · intro z y
    rw [hd]
    exact_mod_cast hb z y
  · intro d hl hu
    apply radius_cover k hl
    refine hu.trans ?_
    rw [Fintype.card_sum, Nat.cast_add]
    have hc : (Fintype.card R : ℝ) ≤ (k:ℝ)^10 := by exact_mod_cast hr
    have hmul := mul_le_mul_of_nonneg_right hc (sq_nonneg (k:ℝ))
    linarith [show 0 ≤ (k:ℝ)^12 by positivity]
  · change 1 ≤ 10 + bits k
    linarith [Real.log_nonneg (hx.trans h), log_bits (hx.trans h)]
  · change _ ≤ 10 + bits k
    linarith [bits_mono (one_pos.trans_le hx) h]

end OnlineMetricMatching.PathAllocation.SampleTree
