module

public import OnlineMetricMatching.DistanceReduction.ReplayPermutation
public import OnlineMetricMatching.PathAllocation.Rounding.EnsembleOrder

/-!
# Balanced integral rows

A cell is named by a representative leaf. Equal names at height h identify
the same cell. Heights above the last split may repeat the common root.
The scale bounds the diameter at that split and is at most twice the
distance across it. For edge lengths 4^h one may take scale h = 4 * 4^h.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation
open Finset Function
open scoped Classical

variable {X : Type} [Fintype X] [MetricSpace X] {D : ℕ}

/-- Successive coarsenings, including levels where nothing changes. -/
structure Levels (X : Type) [MetricSpace X] where
  cell : ℕ → X → X
  repr : ∀ h x, cell h (cell h x) = cell h x
  zero : ∀ x, cell 0 x = x
  up : ∀ h x, cell (h+1) (cell h x) = cell (h+1) x
  top : ℕ
  root : ∀ x y, cell top x = cell top y
  scale : ℕ → ℝ
  pos : ∀ h, 0 ≤ scale h
  grow : ∀ h, 4 * scale h ≤ scale (h+1)
  diam : ∀ h x y, cell (h+1) x = cell (h+1) y → dist x y ≤ scale h
  sep : ∀ h x y, cell h x ≠ cell h y → scale h ≤ 2 * dist x y

abbrev Rows (D : ℕ) (X : Type) := Fin D → X → ℤ

def unitAt {α : Type} (a x : α) : ℤ := if x = a then 1 else 0

def move (R : Rows D X) (i : Fin D) (a b : X) : Rows D X :=
  fun j x ↦ R j x + if j = i then unitAt b x - unitAt a x else 0

def charge (i : Fin D) (d : ℝ) : Fin D → ℝ := fun j ↦ if j = i then d else 0

@[simp] theorem sum_charge (i : Fin D) (d : ℝ) : ∑ j, charge i d j = d := by
  simp [charge]

/-- Witness of actual movement. Each elementary instruction consumes a live token. -/
inductive Walk : Rows D X → Rows D X → (Fin D → ℝ) → ℕ → Type
  | stay (R) : Walk R R 0 0
  | step (R) (i : Fin D) (a b : X) (live : 0 < R i a) :
      Walk R (move R i a b) (charge i (dist a b)) 1
  | join {R S T c d m n} : Walk R S c m → Walk S T d n → Walk R T (c + d) (m+n)
  | relax {R S c m n} : Walk R S c m → m ≤ n → Walk R S c n

/-- Each row conserves its size through all movements, even before
the arrival has finished. -/
theorem Walk.conserve {R S : Rows D X} {c : Fin D → ℝ} {fuel : ℕ} (w : Walk R S c fuel)
    (i : Fin D) : ∑ x, S i x = ∑ x, R i x := by
  induction w with
  | stay => rfl
  | step R j a b _ =>
    by_cases e : i = j
    · simp [move, e, unitAt, sum_add_distrib, sum_sub_distrib]
    · simp [move, e]
  | join _ _ ih ih' => exact ih'.trans ih
  | relax _ _ ih => exact ih

def mass (R : Rows D X) (x : X) : ℤ := ∑ i, R i x

omit [Fintype X] [MetricSpace X] in
theorem mass_move (R : Rows D X) (i : Fin D) (a b x : X) :
    mass (move R i a b) x = mass R x + (unitAt b x - unitAt a x) := by
  simp [mass, move, sum_add_distrib]

/-- A computed ensemble with its row charges and a correctness certificate. -/
structure Result (R : Rows D X) (fuel : ℕ) (spec : Rows D X → (Fin D → ℝ) → Prop) where
  rows : Rows D X
  charges : Fin D → ℝ
  walk : Walk R rows charges fuel
  valid : spec rows charges

namespace Levels

variable (H : Levels X) {R : Rows D X} {h k : ℕ} {a b : X} {i j : Fin D}

omit [Fintype X] in
theorem coarse (hk : k ≤ h) (e : H.cell k a = H.cell k b) : H.cell h a = H.cell h b := by
  induction hk with
  | refl => exact e
  | step _ ih => rw [← H.up _ a, ih, H.up]

def count (R : Rows D X) (h : ℕ) (a : X) (i : Fin D) : ℤ :=
  ∑ x, if H.cell h x = H.cell h a then R i x else 0

theorem same (e : H.cell h a = H.cell h b) : H.count R h a = H.count R h b := by
  unfold count
  rw [e]

@[simp] theorem bottom (R : Rows D X) (a : X) (i : Fin D) : H.count R 0 a i = R i a := by
  simp [count, H.zero]

structure Good (R : Rows D X) : Prop where
  live : ∀ i x, 0 ≤ R i x
  range : ∀ h a i j, H.count R h a i ≤ H.count R h a j + 1

theorem count_move (R : Rows D X) (i : Fin D) (a b : X) (k : ℕ) (z : X) (l : Fin D) :
    H.count (move R i a b) k z l = H.count R k z l +
      if l = i then (if H.cell k b = H.cell k z then 1 else 0) -
        (if H.cell k a = H.cell k z then 1 else 0) else 0 := by
  unfold count move
  by_cases e : l = i
  · have sub (p : Prop) [Decidable p] (x y : ℤ) :
        (if p then x-y else 0) = (if p then x else 0) - (if p then y else 0) := by
      split <;> simp
    simp only [e, ↓reduceIte, ite_add_zero, sum_add_distrib, sub, sum_sub_distrib]
    have aux (y : X) : (∑ x, if H.cell k x = H.cell k z then unitAt y x else 0) =
        if H.cell k y = H.cell k z then 1 else 0 := by
      rw [sum_eq_single y]
      · simp [unitAt]
      · intro x _ hx
        simp [unitAt, hx]
      · simp
    rw [aux, aux]
  · simp [e]

/-- A sum over child representatives. Nonrepresentatives contribute zero. -/
def part (R : Rows D X) (h : ℕ) (a : X) (i : Fin D) (x : X) : ℤ :=
  if H.cell h x = x ∧ H.cell (h+1) x = H.cell (h+1) a then H.count R h x i else 0

theorem parts (R : Rows D X) (h : ℕ) (a : X) (i : Fin D) :
    ∑ x, H.part R h a i x = H.count R (h+1) a i := by
  unfold part count
  have aux (p : Prop) [Decidable p] (f : X → ℤ) :
      (if p then ∑ y, f y else 0) = ∑ y, if p then f y else 0 := by
    split <;> simp_all
  simp_rw [aux]
  rw [sum_comm]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [sum_eq_single (H.cell h x)]
  · simp [H.repr, H.up]
  · intro y _ hy
    split
    next he => simp [he.1, Ne.symm hy]
    · rfl
  · simp

theorem child (hs : H.count R (h+1) a j < H.count R (h+1) a i) :
    ∃ x, H.cell (h+1) x = H.cell (h+1) a ∧ H.count R h x j < H.count R h x i := by
  rw [← H.parts, ← H.parts] at hs
  by_contra! hn
  apply hs.not_ge
  apply sum_le_sum
  intro x _
  unfold part
  split
  next he => exact hn x he.2
  · exact le_rfl

/-- Follow a surplus to a single leaf, retaining strict surplus on the whole path. -/
theorem descend (hs : H.count R h a j < H.count R h a i) :
    ∃ x, H.cell h x = H.cell h a ∧ ∀ k ≤ h, H.count R k x j < H.count R k x i := by
  induction h generalizing a with
  | zero => exact ⟨a, rfl, fun k hk ↦ by simpa [Nat.eq_zero_of_le_zero hk] using hs⟩
  | succ h ih =>
    obtain ⟨y, hy⟩ := H.child hs
    obtain ⟨x, ex, hx⟩ := ih hy.2
    have e := (H.coarse (Nat.le_succ h) ex).trans hy.1
    refine ⟨x, e, fun k hk ↦ ?_⟩
    rcases Nat.eq_or_lt_of_le hk with rfl | lt
    · rwa [H.same e]
    · exact hx k (Nat.le_of_lt_succ lt)

/-- If a child pays one unit, find a sibling with the opposite sign.
A second, distinct paying child allows one unit of parent slack. -/
theorem sibling (hb : H.count R h b j < H.count R h b i)
    (hp : H.count R (h+1) b i ≤ H.count R (h+1) b j ∨
      (H.count R (h+1) b i ≤ H.count R (h+1) b j + 1 ∧
      ∃ a, H.cell (h+1) a = H.cell (h+1) b ∧ H.cell h a ≠ H.cell h b ∧
        H.count R h a j < H.count R h a i)) :
    ∃ x, H.cell (h+1) x = H.cell (h+1) b ∧ H.count R h x i < H.count R h x j := by
  by_contra! hn
  let f := fun x ↦ H.part R h b i x - H.part R h b j x
  have nn (x : X) (_ : x ∈ univ) : 0 ≤ f x := by
    unfold f part
    split
    next he => exact sub_nonneg.mpr (hn x he.2)
    · simp
  have val (x : X) (he : H.cell (h+1) x = H.cell (h+1) b)
      (hlt : H.count R h x j < H.count R h x i) : 0 < f (H.cell h x) := by
    simpa only [f, part, H.repr, H.up, he, and_self, ↓reduceIte, H.same (R := R) (H.repr h x),
      sub_pos] using hlt
  have tot : ∑ x, f x = H.count R (h+1) b i - H.count R (h+1) b j := by
    simp only [f, sum_sub_distrib, H.parts]
  have v := val b rfl hb
  rcases hp with hp | ⟨hp, a, e, ne, lt⟩
  · have := single_le_sum nn (mem_univ (H.cell h b))
    omega
  · have l := sum_le_sum_of_subset_of_nonneg
      (subset_univ ({H.cell h a, H.cell h b} : Finset X)) (fun x hx _ ↦ nn x hx)
    rw [sum_pair ne] at l
    have := val a e lt
    omega

omit [Fintype X] [MetricSpace X] in
theorem move_live (hr : ∀ i x, 0 ≤ R i x) (hi : 0 < R i a) (b : X) :
    ∀ l x, 0 ≤ move R i a b l x := by
  intro l x
  unfold move unitAt
  have := hr l x
  split_ifs <;> subst_vars <;> omega

/-- Certified rearrangement with a budget summed over the rows. -/
structure Rearrange (R S : Rows D X) (c : Fin D → ℝ) (u : ℝ) : Prop where
  good : H.Good S
  total : mass S = mass R
  bound : ∑ l, c l ≤ u

/-- Swap on two opposite surplus paths. Only those paths can change.
Every changed count is exactly the other row's previous count. -/
def swap [ScanOrder X] (hr : H.Good R) (hp : H.cell (h+1) a = H.cell (h+1) b)
    (ha : H.count R h a j < H.count R h a i)
    (hb : H.count R h b i < H.count R h b j) :
    Result R 2 fun S c ↦ H.Rearrange R S c (2 * H.scale h) ∧
      H.count S h a = H.count R h a ∘ Equiv.swap i j ∧
      ∀ k z, (h < k ∨ (H.cell h z ≠ H.cell h a ∧ H.cell h z ≠ H.cell h b)) →
        H.count S k z = H.count R k z := by
  obtain ⟨x, ex, hx⟩ := pick (H.descend ha)
  obtain ⟨y, ey, hy⟩ := pick (H.descend hb)
  have ij : i ≠ j := by rintro rfl; exact lt_irrefl _ ha
  have ne : H.cell h a ≠ H.cell h b := by
    intro e
    rw [H.same e] at ha
    exact ha.not_ge hb.le
  have ep := (H.coarse (Nat.le_succ h) ex).trans (hp.trans (H.coarse (Nat.le_succ h) ey).symm)
  have lx : 0 < R i x := (hr.live j x).trans_lt (by simpa using hx 0 (Nat.zero_le _))
  have ly : 0 < R j y := (hr.live i y).trans_lt (by simpa using hy 0 (Nat.zero_le _))
  let T := move R i x y
  have lt : 0 < T j y := by simp [T, move, Ne.symm ij, ly]
  let S := move T j y x
  have keep (k : ℕ) (z : X) (e : H.cell k x = H.cell k z ↔ H.cell k y = H.cell k z) :
      H.count S k z = H.count R k z := by
    funext l
    simp [S, T, H.count_move, e]
  have flip (k : ℕ) (z : X) (hk : k ≤ h)
      (hit : H.cell k x = H.cell k z ∨ H.cell k y = H.cell k z) :
      H.count S k z = H.count R k z ∘ Equiv.swap i j := by
    have dis : H.cell k x ≠ H.cell k y := fun e ↦ ne (ex.symm.trans ((H.coarse hk e).trans ey))
    have delta :
        (if H.cell k x = H.cell k z then (1 : ℤ) else 0) -
        (if H.cell k y = H.cell k z then 1 else 0) = H.count R k z i - H.count R k z j := by
      rcases hit with e | e
      · rw [← H.same e, ← e, ite_eq_left rfl, ite_eq_right (Ne.symm dis)]
        have := hr.range k x i j
        have := hx k hk
        omega
      · rw [← H.same e, ← e, ite_eq_right dis, ite_eq_left rfl]
        have := hr.range k y j i
        have := hy k hk
        omega
    funext l
    simp only [S, T, H.count_move, comp_apply]
    by_cases li : l = i
    · simp only [li, ij, ↓reduceIte, Equiv.swap_apply_left]
      omega
    by_cases lj : l = j
    · simp only [lj, Ne.symm ij, ↓reduceIte, Equiv.swap_apply_right]
      omega
    simp [li, lj, Equiv.swap_apply_of_ne_of_ne li lj]
  have above (k : ℕ) (z : X) (hk : h < k) : H.count S k z = H.count R k z :=
    keep k z (by rw [H.coarse hk ep])
  refine ⟨S, _, .join (.step R i x y lx) (.step T j y x lt),
    ⟨⟨move_live (move_live hr.live lx y) lt x, ?_⟩, ?_, ?_⟩, flip h a le_rfl (.inl ex), ?_⟩
  · intro k z l m
    by_cases hk : h < k
    · rw [above k z hk]; exact hr.range _ _ _ _
    by_cases hit : H.cell k x = H.cell k z ∨ H.cell k y = H.cell k z
    · rw [flip k z (le_of_not_gt hk) hit]; exact hr.range _ _ _ _
    rw [keep k z (by tauto)]
    exact hr.range _ _ _ _
  · funext z
    simp only [S, T, mass_move]
    omega
  · simp only [Pi.add_apply, sum_add_distrib, sum_charge, dist_comm y x]
    linarith [H.diam h x y ep]
  · intro k z hz
    by_cases hk : h < k
    · exact above k z hk
    obtain ⟨za, zb⟩ := hz.resolve_left hk
    apply keep
    exact ⟨fun e ↦ (za ((H.coarse (le_of_not_gt hk) e.symm).trans ex)).elim,
      fun e ↦ (zb ((H.coarse (le_of_not_gt hk) e.symm).trans ey)).elim⟩

end Levels
end OnlineMetricMatching.PathAllocation
