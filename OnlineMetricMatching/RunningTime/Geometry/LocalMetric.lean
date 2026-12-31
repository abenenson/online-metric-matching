module

public import OnlineMetricMatching.RunningTime.Geometry.Formula
public import OnlineMetricMatching.RunningTime.SiteRanks

/-!
# The local metric and its row indices

Replay supplies one row per server copy. Compute the first copy at each
site using the zero entries of that matrix. All later tables use these
first labels, so repeated copies never increase ball masses.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM.Geometry

open Cmd Function Real
local infixr:60 " ;; " => Cmd.seq
variable {k T : ℕ}

open Expr SegmentGuides
open Scales (L)
open scoped Classical
variable {X S : Type} [MetricSpace X] [Fintype X] [Fintype S]

structure Input (k : ℕ) (X S : Type) [MetricSpace X] [Fintype X] [Fintype S] where
  v : S → X
  onto : Surjective v
  order : S ≃ Fin (Fintype.card S)
  space : Scales.Space k X
  size : Fintype.card S ≤ k
  u : ℝ
  unit : u ∈ Set.Icc (0:ℝ) 1
  σ : Offset k

variable (D : Input k X S) {s t : State}

abbrev Input.rank (x : X) := siteRank D.onto D.order x
abbrev Input.label (i : S) := (D.order i).val
def Input.row (x : X) (j : ℕ) := D.rank x * (L k + 1) + j

lemma Input.rank_lt (x : X) : D.rank x < Fintype.card S :=
  siteRank_lt D.onto D.order x

lemma Input.rank_spec (x : X) : ∃ i, D.v i = x ∧ D.label i = D.rank x :=
  siteRank_spec D.onto D.order x

lemma Input.atLabel {n : ℕ} (hn : n < Fintype.card S) : ∃ i, D.label i = n :=
  ⟨D.order.symm ⟨n,hn⟩,congrArg Fin.val (D.order.apply_symm_apply _)⟩

lemma packed_lt {i n j b : ℕ} (hi : i < n) (hj : j < b) : i*b+j < n*b := by
  have := Nat.mul_le_mul_right b hi
  rw [Nat.succ_mul] at this
  omega

def dim (k : ℕ) := (k+1)^12

lemma dim_large (hk : 1 ≤ k) : 2048 * (k+1) ≤ dim k := by
  rw [dim,show 12 = 11+1 by rfl,pow_succ]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (show 2 ≤ k+1 by omega) 11)

lemma dim_cube (k : ℕ) : dim k * dim k * dim k ≤ stride k := by
  unfold dim stride
  rw [← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by omega) (by decide)

lemma dim_square (k : ℕ) : dim k * dim k ≤ stride k := by
  unfold dim stride
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by omega) (by decide)

lemma dim_le (k : ℕ) : dim k ≤ stride k :=
  Nat.pow_le_pow_right (by omega) (by decide)

lemma linear_le (hk : 1 ≤ k) : 2048 * (k+1) ≤ stride k :=
  (dim_large hk).trans (dim_le k)

include D in
lemma Input.bounds : k + 2 ≤ dim k ∧ L k + 1 ≤ dim k := by
  have := dim_large D.space.positive
  have hl := (scales_le D.space.positive).2.1
  unfold scaleLimit at hl
  omega

include D in
lemma Input.copies : Fintype.card S ≤ stride k :=
  D.size.trans ((by have := D.bounds; omega : k ≤ dim k).trans (dim_le k))

lemma Input.row_lt (x : X) {j : ℕ} (hj : j ≤ L k) : D.row x j < dim k * dim k := by
  have h := packed_lt (D.rank_lt x) (Nat.lt_succ_of_le hj)
  exact h.trans_le (Nat.mul_le_mul (D.size.trans (by have := D.bounds; omega)) D.bounds.2)

lemma Input.row_small (x : X) {j : ℕ} (hj : j ≤ L k) : D.row x j < stride k :=
  (D.row_lt x hj).trans_le (dim_square k)

structure Loaded (s : State) extends Setup k s where
  k_eq : s.nat 2 = k
  b_eq : s.nat 81 = Fintype.card S
  m_eq : s.nat 161 = period k
  q_eq : s.nat 162 = q k
  w_eq : s.nat 165 = L k + 1
  offset : s.nat 11 = D.σ.val
  threshold : s.real 10 = D.u
  dist_eq : ∀ i j, s.real (addr k 0 (D.label i * Fintype.card S + D.label j)) =
    dist (D.v i) (D.v j)

variable {D}

lemma Loaded.bound (h : Loaded D s) (d : ℕ) (hd : 172 ≤ d) (hu : d+1 < 200)
    (i : ℕ) (x : ℝ) : Loaded D (bindPair s d i x) := by
  refine ⟨⟨h.zero,h.one,h.width,h.limit,h.base,h.metric⟩,h.k_eq,h.b_eq,h.m_eq,h.q_eq,h.w_eq,h.offset,?_,?_⟩
  · rw [bind_other (by omega),h.threshold]
  intro a b
  rw [bind_other (.inr (hu.trans_le (le_trans (by decide) (addr_large _ _ _)))),h.dist_eq]

lemma Loaded.pass (h : Loaded D s) {r : ℕ} {w : Kind} (hp : Pass k r w s t) (hr : r ≠ 0) :
    Loaded D t := by
  refine ⟨hp.setup h.toSetup,(hp.low _ (by decide)).trans h.k_eq,
    (hp.low _ (by decide)).trans h.b_eq,(hp.low _ (by decide)).trans h.m_eq,
    (hp.low _ (by decide)).trans h.q_eq,(hp.low _ (by decide)).trans h.w_eq,
    (hp.low _ (by decide)).trans h.offset,
    (hp.real _ (by decide) (.inr (outside_low (by decide) _ _))).trans h.threshold,?_⟩
  intro a b
  have hm := packed_lt (D.order a).isLt (D.order b).isLt
  have hb : Fintype.card S ≤ dim k := D.size.trans (by have := D.bounds; omega)
  have hh := hm.trans_le ((Nat.mul_le_mul hb hb).trans (dim_square k))
  rw [hp.real _ (.inr (le_trans (by decide) (addr_large _ _ _)))
    (.inr (outside_slot hr.symm hh)), h.dist_eq]

lemma Loaded.count (h : Loaded D s) : min (s.nat 9) (s.nat 81) = Fintype.card S := by
  rw [h.width,h.b_eq,min_eq_right D.copies]

def distance (a b : Expr) := getR 0 (a * nat 81 + b)

lemma val_distance (h : Loaded D s) {a b : Expr} {i j : S}
    (ha : a.val s = D.label i) (hb : b.val s = D.label j) :
    (distance a b).val s = dist (D.v i) (D.v j) := by
  have hm := packed_lt (D.order i).isLt (D.order j).isLt
  have hl : Fintype.card S ≤ dim k := D.size.trans (by have := D.bounds; omega)
  refine (val_getR h.toSetup 0 ?_ (hm.le.trans ((Nat.mul_le_mul hl hl).trans
    (dim_square k)))).trans (h.dist_eq i j)
  simp [ha,hb,h.b_eq,Input.label]

def firstLabel := scan 81 173 (select
  (Expr.le (distance (reg 172) (reg 173)) (fixed 0) * Expr.le (reg 174) (fixed 0))
  (reg 173 + fixed 1) (reg 174)) - fixed 1

lemma val_firstLabel (h : Loaded D s) {i : S} (he : s.real 172 = D.label i) :
    firstLabel.val s = D.rank (D.v i) := by
  let r := D.rank (D.v i)
  have hr : r < Fintype.card S := D.rank_lt _
  unfold firstLabel
  rw [val_sub,val_fixed]
  suffices ∀ a : ℝ, (a = if r < Fintype.card S then (r:ℝ)+1 else 0) →
      a - (↑(1:ℕ) : ℝ) = r by
    apply this
    refine scan_inv _ h.count (fun j x ↦ x = if r < j then (r:ℝ)+1 else 0) (by simp) ?_
    intro j hj x hx
    obtain ⟨l,rfl⟩ := D.atLabel hj
    have hb := h.bound 173 (by decide) (by decide) (D.label l) x
    have hd := val_distance (a := reg 172) (b := reg 173) (i := i) (j := l) hb
      (by rw [val_reg,bind_other (by decide),he]) (by simp)
    have ha : (bindPair s 173 (D.label l) x).real 174 = x := bind_acc 173 _ _
    have hd' : dist (D.v i) (D.v l) ≤ 0 ↔ D.v i = D.v l := by
      exact ⟨fun e ↦ dist_eq_zero.mp (le_antisymm e dist_nonneg),fun e ↦ (dist_eq_zero.mpr e).le⟩
    have hl : D.v i = D.v l → r ≤ D.label l := fun e ↦ by
      unfold r
      rw [e]
      exact siteRank_le D.onto D.order l
    have heq : r = D.label l → D.v i = D.v l := by
      intro e
      obtain ⟨z,hz,hez⟩ := D.rank_spec (D.v i)
      exact hz.symm.trans (congrArg D.v (D.order.injective (Fin.ext (hez.trans e))))
    simp only [select,val_add,val_sub,val_mul,val_le,val_fixed,val_reg,hd,ha,
      bind_index,Nat.cast_zero,Nat.cast_one,hd']
    rw [hx]
    rcases lt_trichotomy r (D.label l) with hl'|hl'|hl'
    · simp [hl',show r < D.label l+1 by omega,show ¬ (r:ℝ)+1 ≤ 0 by exact not_le.mpr (by positivity)]
    · simp [heq hl',hl']
    · simp [show D.v i ≠ D.v l from fun e ↦ hl'.not_ge (hl e),
        show ¬ r < D.label l+1 by omega,hl'.not_gt]
  intro a ha
  simp [ha,hr]

def Ranked (D : Input k X S) (s : State) :=
  ∀ i, s.nat (addr k 169 (D.label i)) = D.rank (D.v i)

lemma Ranked.bound (h : Ranked D s) (d i : ℕ) (x : ℝ) : Ranked D (bindPair s d i x) :=
  fun j ↦ h j

lemma Ranked.pass (h : Ranked D s) {r : ℕ} {w : Kind} (hp : Pass k r w s t) (hr : r ≠ 169) :
    Ranked D t := by
  intro i
  exact (hp.nat _ (.inr (le_trans (by decide) (addr_large _ _ _)))
    (.inr (outside_slot hr.symm ((D.order i).isLt.trans_le D.copies)))).trans (h i)

theorem ranks_spec (p : Ports k T) (h : Loaded D s) :
    Exec p (fill 169 .number firstLabel) s (fillCost 169 firstLabel k)
      (fun t ↦ Pass k 169 .number s t ∧ Ranked D t) := by
  let P := fun l n ↦ ∀ i, l = D.label i → n = D.rank (D.v i)
  have step : ∀ i < stride k, ∀ t, Pass k 169 .number s t →
      Filled k 169 (fun l n _ ↦ P l n) i t → t.real 172 = i →
      P i (min (stride k) ⌈firstLabel.val t⌉₊) := by
    rintro _ _ t ht _ he j rfl
    exact clip_eq (val_firstLabel (h.pass ht (by decide)) he)
      ((D.rank_lt _).le.trans D.copies)
  refine (fill_number p s h.toSetup 169 firstLabel (by decide) P step).post ?_
  rintro t ⟨ht,hf⟩
  exact ⟨ht, fun i ↦ hf _ ((D.order i).isLt.trans_le D.copies) i rfl⟩

end OnlineMetricMatching.RunningTime.RAM.Geometry
