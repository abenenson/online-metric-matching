module

public import OnlineMetricMatching.RunningTime.Geometry.CutTables
public import OnlineMetricMatching.SplitCompetition.GroupNets

/-!
# Greedy centers in first-label order

One integer records both acceptance and color. Zero means the site was
covered by an earlier center. A positive integer is one plus the least
color absent from the earlier centers of the same group within sixteen
radii. All choices are functions of the local data and the two draws.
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
variable (D : Input k X S) {s t : State}

open Finset

lemma missing_exists (A : Finset ℕ) : ∃ n, n ∉ A := by
  obtain ⟨n,_,h⟩ := exists_mem_notMem_of_card_lt_card
    (show A.card < (range (A.card+1)).card by simp)
  exact ⟨n,h⟩

def missing (A : Finset ℕ) := Nat.find (missing_exists A)

lemma missing_notMem (A : Finset ℕ) : missing A ∉ A := Nat.find_spec (missing_exists A)

lemma missing_le (A : Finset ℕ) : missing A ≤ A.card := by
  obtain ⟨n,hn,h⟩ := exists_mem_notMem_of_card_lt_card
    (show A.card < (range (A.card+1)).card by simp)
  exact (Nat.find_min' (missing_exists A) h).trans (Nat.le_of_lt_succ (mem_range.mp hn))

lemma mem_of_lt_missing {n : ℕ} {A : Finset ℕ} (h : n < missing A) : n ∈ A :=
  by_contra fun hn ↦ h.not_ge (Nat.find_min' (missing_exists A) hn)

def close (j : ℕ) (x : X) (r : ℝ) (f : X → ℕ) :=
  univ.filter fun y ↦ D.key y j = D.key x j ∧ dist x y ≤ r ∧ 0 < f y

def used (j : ℕ) (x : X) (f : X → ℕ) :=
  (close D j x (16 * R j) f).image (fun y ↦ f y - 1)

def chooseMark (j : ℕ) (x : X) (f : X → ℕ) :=
  if (close D j x (R j / 8) f).Nonempty then 0 else missing (used D j x f) + 1

def mark (j : ℕ) (x : X) : ℕ :=
  chooseMark D j x fun y ↦ if _h : D.rank y < D.rank x then mark j y else 0
termination_by D.rank x

def previous (j : ℕ) (x y : X) := if D.rank y < D.rank x then mark D j y else 0
def prior (j : ℕ) (x : X) (r : ℝ) := close D j x r (previous D j x)
def forbidden (j : ℕ) (x : X) := used D j x (previous D j x)

lemma mark_eq (j : ℕ) (x : X) : mark D j x =
    if (prior D j x (R j / 8)).Nonempty then 0 else missing (forbidden D j x) + 1 := by
  rw [mark]
  change chooseMark D j x _ = chooseMark D j x (previous D j x)
  congr 1

lemma mem_prior {j : ℕ} {x y : X} {r : ℝ} :
    y ∈ prior D j x r ↔ D.key y j = D.key x j ∧ dist x y ≤ r ∧
      D.rank y < D.rank x ∧ 0 < mark D j y := by
  rw [prior,close,mem_filter]
  by_cases h : D.rank y < D.rank x <;> simp [previous,h]

lemma mem_forbidden {j c : ℕ} {x : X} :
    c ∈ forbidden D j x ↔ ∃ y ∈ prior D j x (16 * R j), mark D j y = c+1 := by
  rw [forbidden,used,mem_image]
  change (∃ y ∈ prior D j x _, previous D j x y - 1 = c) ↔ _
  constructor
  · rintro ⟨y,hy,he⟩
    obtain ⟨_,_,hl,hp⟩ := (mem_prior D).mp hy
    rw [previous,ite_eq_left hl] at he
    exact ⟨y,hy,by omega⟩
  rintro ⟨y,hy,he⟩
  exact ⟨y,hy,by rw [previous,ite_eq_left ((mem_prior D).mp hy).2.2.1,he,Nat.add_sub_cancel]⟩

lemma forbidden_lt (j : ℕ) (x : X) : (forbidden D j x).card < k := by
  have h : prior D j x (16 * R j) ⊂ univ := by
    refine ⟨subset_univ _,fun e ↦ ?_⟩
    exact (lt_irrefl _ ((mem_prior D).mp (e (mem_univ x))).2.2.1)
  exact card_image_le.trans_lt ((card_lt_card h).trans_le (by simpa using D.space.size))

lemma missing_lt (j : ℕ) (x : X) : missing (forbidden D j x) < k :=
  (missing_le _).trans_lt (forbidden_lt D j x)

lemma mark_le (j : ℕ) (x : X) : mark D j x ≤ k := by
  rw [mark_eq]
  split
  · exact Nat.zero_le _
  exact missing_lt D j x

def centers (j : ℕ) (g : Key) := univ.filter fun x ↦ D.key x j = g ∧ 0 < mark D j x

lemma mem_centers {j : ℕ} {g : Key} {x : X} :
    x ∈ centers D j g ↔ D.key x j = g ∧ 0 < mark D j x := by
  simp [centers]

lemma centers_inside (j : ℕ) (g : Key) : centers D j g ⊆ SegmentGuides.sites k D.u D.σ j g :=
  fun _ hx ↦ mem_filter.mpr ⟨mem_univ _,((mem_centers D).mp hx).1⟩

lemma centers_cover (j : ℕ) (g : Key) (x : X) (hx : x ∈ SegmentGuides.sites k D.u D.σ j g) :
    Scales.near x (centers D j g) (R j / 8) := by
  have hg : D.key x j = g := (mem_filter.mp hx).2
  by_cases h : (prior D j x (R j / 8)).Nonempty
  · obtain ⟨y,hy⟩ := h
    obtain ⟨he,hd,_,hp⟩ := (mem_prior D).mp hy
    exact ⟨y,(mem_centers D).mpr ⟨he.trans hg,hp⟩,hd⟩
  refine ⟨x,(mem_centers D).mpr ⟨hg,by rw [mark_eq,ite_eq_right h]; omega⟩,?_⟩
  rw [dist_self]
  exact div_nonneg (R_pos j).le (by norm_num)

lemma accepted {j : ℕ} {x : X} (h : 0 < mark D j x) :
    ¬ (prior D j x (R j / 8)).Nonempty ∧ mark D j x = missing (forbidden D j x) + 1 := by
  rw [mark_eq] at h ⊢
  split <;> simp_all

lemma center_pair {j : ℕ} {g : Key} {x y : X}
    (hx : x ∈ centers D j g) (hy : y ∈ centers D j g) (hl : D.rank y < D.rank x) :
    R j / 8 ≤ dist x y ∧
    (dist x y ≤ 16 * R j → mark D j x - 1 ≠ mark D j y - 1) := by
  obtain ⟨hx',hp⟩ := (mem_centers D).mp hx
  obtain ⟨hy',hp'⟩ := (mem_centers D).mp hy
  obtain ⟨ha,hc⟩ := accepted D hp
  have hm (r) (h : dist x y ≤ r) : y ∈ prior D j x r :=
    (mem_prior D).mpr ⟨hy'.trans hx'.symm,h,hl,hp'⟩
  exact ⟨le_of_not_gt (fun e ↦ ha ⟨y,hm _ e.le⟩), fun e he ↦
    missing_notMem _ ((mem_forbidden D).mpr ⟨y,hm _ e,by omega⟩)⟩

lemma center_properties {j : ℕ} {g : Key} {x y : X}
    (hx : x ∈ centers D j g) (hy : y ∈ centers D j g) (hne : x ≠ y) :
    R j / 8 ≤ dist x y ∧
    (dist x y ≤ 16 * R j → mark D j x - 1 ≠ mark D j y - 1) := by
  rcases ((siteRank_injective D.onto D.order).ne hne).lt_or_gt with h|h
  · rw [dist_comm]
    exact ⟨(center_pair D hy hx h).1,fun e ↦ ((center_pair D hy hx h).2 e).symm⟩
  exact center_pair D hx hy h

lemma centers_separated (j : ℕ) (g : Key) : Separated j (centers D j g) :=
  fun _ hx _ hy h ↦ (center_properties D hx hy h).1

end OnlineMetricMatching.RunningTime.RAM.Geometry
