module

public import OnlineMetricMatching.RunningTime.Geometry.GreedyCenters

/-!
# Bounding the deterministic palettes

Every earlier color below a chosen color is witnessed by a nearby
center. Packing therefore bounds the actual palette used by the greedy
rule. An unused group receives one color and needs no special coin law.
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

def paintOf (j : ℕ) (x : X) := mark D j x - 1
def paletteTop (j : ℕ) (g : Key) := (centers D j g).sup (paintOf D j)
def nets : Nets X := fun j g ↦ ⟨centers D j g,paintOf D j,paletteTop D j g + 1⟩

lemma painted_le (j : ℕ) (g : Key) (x : X) (hx : x ∈ centers D j g) :
    paintOf D j x ≤ paletteTop D j g :=
  le_sup (f := paintOf D j) hx

lemma palette_le (j : ℕ) (g : Key) : (nets D j g).count ≤ k := by
  have hk := D.space.positive
  have he : paletteTop D j g ≤ k - 1 :=
    Finset.sup_le fun x _ ↦ Nat.sub_le_sub_right (mark_le D j x) 1
  change paletteTop D j g + 1 ≤ k
  omega

lemma paint_bound (j : ℕ) (g : Key) (x : X) (hx : x ∈ centers D j g) :
    (paintOf D j x : ℝ) ≤ exp (2 * (2:ℝ)^g.1) := by
  obtain ⟨he,hp⟩ := (mem_centers D).mp hx
  have hs : prior D j x (16 * R j) ⊆ centers D j g := by
    intro y hy
    obtain ⟨hy',_,_,hp'⟩ := (mem_prior D).mp hy
    exact (mem_centers D).mpr ⟨hy'.trans he,hp'⟩
  have hb := nearby_card D.space (hs.trans (centers_inside D j g))
    (fun y hy z hz ↦ centers_separated D j g y (hs hy) z (hs hz)) x
    (fun y hy ↦ ((mem_prior D).mp hy).2.1)
  rw [paintOf,(accepted D hp).2,Nat.add_sub_cancel]
  exact le_trans (Nat.cast_le.mpr ((missing_le _).trans card_image_le)) hb

lemma palette_log (j : ℕ) (g : Key) :
    log ((nets D j g).count : ℝ) ≤ 4 * (2:ℝ)^g.1 := by
  let v := (2:ℝ)^g.1
  have hv : 1 ≤ v := one_le_pow₀ (by norm_num)
  have ht : (paletteTop D j g : ℝ) ≤ exp (2*v) := by
    by_cases h : (centers D j g).Nonempty
    · obtain ⟨x,hx,he⟩ := exists_mem_eq_sup _ h (paintOf D j)
      rw [paletteTop,he]
      exact paint_bound D j g x hx
    simp [paletteTop,not_nonempty_iff_eq_empty.mp h,(exp_pos _).le]
  change log (↑(paletteTop D j g + 1) : ℝ) ≤ 4 * v
  push_cast
  apply (log_le_iff_le_exp (by positivity)).mpr
  rw [show 4*v = 2*v + 2*v by ring,exp_add]
  have hs : 2 ≤ exp (2*v) := by linarith [add_one_le_exp (2*v)]
  linarith [mul_le_mul_of_nonneg_right hs (exp_pos (2*v)).le]

theorem nets_valid : Valid k D.u D.σ (nets D) where
  inside j _ g := centers_inside D j g
  cover j _ g := centers_cover D j g
  spaced j _ g := centers_separated D j g
  painted j _ g x hx := Nat.lt_succ_of_le (painted_le D j g x hx)
  colors j _ g := ⟨Nat.succ_pos _,palette_log D j g⟩
  distinct _ _ _ _ hx _ hy hne := (center_properties D hx hy hne).2

lemma group_nonempty (x : X) (j : ℕ) : (centers D j (D.key x j)).Nonempty := by
  obtain ⟨y,hy,_⟩ := centers_cover D j (D.key x j) x (mem_filter.mpr ⟨mem_univ x,rfl⟩)
  exact ⟨y,hy⟩

end OnlineMetricMatching.RunningTime.RAM.Geometry
