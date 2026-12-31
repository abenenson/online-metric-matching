module

public import OnlineMetricMatching.RunningTime.Geometry.SiteSums
public import OnlineMetricMatching.GrowthAndCuts.ProtectedPositions

/-!
# Growth from two closed balls

The larger and smaller radii use the same power of two at a row. The
small radius can have a negative exponent, even at level zero. Count
distinct sites on the closed boundary and round both logarithms upward.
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
variable {D : Input k X S} {s t : State}

open Scales (ball)
variable {x : X} {j : ℕ}

def ballCount (radius : Expr) :=
  siteSum 173 (Expr.le (distance (siteOf (reg 172)) (reg 173)) radius)

lemma val_ballCount (h : Loaded D s) (hr : Ranked D s)
    (he : s.real 172 = D.row x j) (hj : j ≤ L k) (radius : Expr) (l : ℤ)
    (ha : ∀ y z, radius.val (bindPair s 173 (D.rank y) z) = (2:ℝ)^l) :
    (ballCount radius).val s = (ball l x).card := by
  apply val_siteCount h hr
  intro y z
  have hb := h.bound 173 (by decide) (by decide) (D.rank y) z
  have hs := val_siteOf (a := reg 172) hb
    (by rw [val_reg,bind_other (by decide),he]) hj
  rw [val_test,site_distance hb hs (b := reg 173) (y := y) (by simp),ha]
  simp [ball]

def bitLength (a : Expr) := Expr.map Expr.ceil (Expr.map ln a / Expr.map ln (fixed 2))

lemma val_bitLength {a : Expr} (h : Loaded D s) {n : ℕ} (ha : a.val s = n)
    (hn : 1 ≤ n) (hn' : n ≤ k) : (bitLength a).val s = bits n := by
  have hb := (scales_le D.space.positive).1
  unfold scaleLimit at hb
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  apply val_ceil h.toSetup _ (x := log (n:ℝ) / log 2)
  · change (if 0 < a.val s then log (a.val s) else 0) /
      (if (0:ℝ) < (2:ℕ) then log (2:ℕ) else 0) = _
    norm_num [ha,hn0]
  exact (bits_mono hn hn').trans (by have := linear_le D.space.positive; omega)

def growth (x : X) (j : ℕ) :=
  12 + bits (ball ((j:ℤ)+6) x).card - bits (ball ((j:ℤ)-6) x).card

lemma growth_eq (x : X) (j : ℕ) : (growth x j : ℝ) = G 6 j x := by
  have he : G 6 j x = 12 + (bits (ball ((j:ℤ)+6) x).card : ℝ) -
      bits (ball ((j:ℤ)-6) x).card := by
    unfold G M
    push_cast
    ring
  have hl := G_lower 6 j x
  have hn : (bits (ball ((j:ℤ)-6) x).card : ℝ) ≤ 12 + bits (ball ((j:ℤ)+6) x).card := by
    linarith
  rw [growth,Nat.cast_sub (by exact_mod_cast hn),he]
  push_cast
  rfl

lemma growth_small (D : Input k X S) (x : X) (j : ℕ) : growth x j ≤ stride k := by
  have hb := (scales_le D.space.positive).1
  unfold scaleLimit at hb
  have hu : (growth x j : ℝ) ≤ 12 + bits k := by
    rw [growth_eq]
    have h := G_upper D.space 6 j x
    norm_num at h
    exact h
  have h' : growth x j ≤ 12 + bits k := by exact_mod_cast hu
  have := linear_le D.space.positive
  omega

def radiusAt := power (levelOf (reg 172))
def measureGrowth :=
  fixed 12 + bitLength (ballCount (radiusAt * fixed 64)) -
    bitLength (ballCount (radiusAt / fixed 64))

lemma val_radiusAt (h : Loaded D s) (he : s.real 172 = D.row x j) (hj : j ≤ L k) :
    radiusAt.val s = R j :=
  val_power (val_levelOf (a := reg 172) h he hj)

lemma val_growth (h : Loaded D s) (hr : Ranked D s)
    (he : s.real 172 = D.row x j) (hj : j ≤ L k) :
    measureGrowth.val s = growth x j := by
  have hb (y : X) (z : ℝ) : radiusAt.val (bindPair s 173 (D.rank y) z) = R j :=
    val_radiusAt (h.bound _ (by decide) (by decide) _ _)
      (by rw [bind_other (by decide),he]) hj
  have hh (l : ℤ) : 1 ≤ (ball l x).card :=
    Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      rw [dist_self]; positivity⟩⟩
  have hu (l : ℤ) : (ball l x).card ≤ k :=
    (Finset.card_le_univ _).trans D.space.size
  have ha := val_ballCount h hr he hj (radiusAt * fixed 64) ((j:ℤ)+6) (by
    intro y z
    rw [val_mul,hb,val_fixed,zpow_add₀ (by norm_num),zpow_natCast,R]
    norm_num)
  have hc := val_ballCount h hr he hj (radiusAt / fixed 64) ((j:ℤ)-6) (by
    intro y z
    rw [val_div,hb,val_fixed,zpow_sub₀ (by norm_num),zpow_natCast,R]
    norm_num)
  rw [measureGrowth,val_sub,val_add,val_fixed,val_bitLength h ha (hh _) (hu _),
    val_bitLength h hc (hh _) (hu _),growth_eq,G,M,M]
  push_cast
  ring

theorem growth_spec (p : Ports k T) (h : Loaded D s) (hr : Ranked D s) :
    Exec p (fill 178 .number measureGrowth) s (fillCost 178 measureGrowth k)
      (fun t ↦ Pass k 178 .number s t ∧ Rows D 178 growth t) := by
  refine fill_rows p h _ (by decide) _ (by decide) _ (fun y l _ ↦ growth_small D y l) ?_
  intro t ht hb _ y l hl he
  exact val_growth hb (hr.pass ht (by decide)) he hl

end OnlineMetricMatching.RunningTime.RAM.Geometry
