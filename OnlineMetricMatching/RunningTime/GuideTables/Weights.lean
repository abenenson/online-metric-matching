module

public import OnlineMetricMatching.RunningTime.GuideTables.Turns

/-!
# The exact slope of the winning color

The endpoint loop scans all levels and masks out those outside the
window. Its length is independent of both the number of cuts and the
metric aspect ratio. The scale ratio uses two positive powers of two.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM.Tables
open Finset Cmd
open SegmentGuides
open Scales (Space levels L ind)
open Tree.Plan (clamp)
open scoped Classical

variable {X : Type} [MetricSpace X] [Fintype X] {k T a d i j c : ℕ}
  {p₀ : Ports k T} {s t : State} {g : Guide k X} {x : X}

def inWindow (j c : ℕ) := prodR (leBit (reg c) (reg j))
  (leBit (reg j) (plus (reg c) (reg 162)))
def contribution (j c : ℕ) := prodR (inWindow j c)
  (prodR (ratio (dyadic (reg c)) (dyadic (reg j))) (incident c))
def basic (j : ℕ) := sumR (ratio (cast (lit 1)) (cast (reg 161)))
  (prodR (cast (reg 161)) (serves j))
def slope (d j : ℕ) := prodR (dyadic (load (cell 161 j)))
  (sumR (basic j) (prodR squarePeriod (total (contribution j) (d+1+1+1))))

def piece (g : Guide k X) (x : X) (j c : ℕ) :=
  (ind (c ≤ j) * ind (j ≤ c + q k)) * (R c / R j * I k g.u g.σ g.r c x)

lemma sum_piece (g : Guide k X) (x : X) (j : ℕ) :
    (∑ c ∈ window k j, R c / R j * I k g.u g.σ g.r c x) =
      ∑ c ∈ levels k, piece g x j c := by
  have he : window k j = (levels k).filter fun c ↦ 0 < c ∧ c ≤ j ∧ j ≤ c + q k := by
    ext c
    simp only [window,positions,levels,mem_filter,mem_Icc,mem_range]
    omega
  rw [he,sum_filter]
  apply sum_congr rfl
  intro c _
  by_cases h : 0 < c
  · simp only [h,true_and,piece,ind]
    split_ifs <;> simp_all
  · have hn : ¬cut k g.u g.σ c x := fun z ↦ h (mem_Icc.mp (mem_filter.mp z.1).1).1
    simp [piece,I,endpoint,ind,h,hn]

lemma window_ok (h : Row g x s) (ha : 106 ≤ a) (hl : a ≤ d) (hd : d+3 ≤ 159)
    (hj : Safe a j) (hc : Safe a c) :
    Gives p₀ g.bound a s d (inWindow j c) V
      (ind (s.nat c ≤ s.nat j) * ind (s.nat j ≤ s.nat c + q k)) := by
  have hb := h.bounds
  have hind (u v : ℕ) : ind (u ≤ v) = if u ≤ v then 1 else 0 := by simp [ind]
  rw [← h.window,hind,hind]
  apply prodR_ok _ _ hl (by omega) (by omega)
  · exact leBit_ok (reg_ok (by omega) hc) (reg_ok (by omega) hj)
      hl (by omega) (by omega) ha h.one h.zero
  · exact leBit_ok (reg_ok (by omega) hj)
      (plus_ok (reg_ok (by omega) hc) (reg_ok (i := 162) (by omega) (by unfold Safe; omega))
        (by omega) (by omega) (by omega) (by rw [h.window]; omega))
      (by omega) (by omega) (by omega) ha h.one h.zero

lemma contribution_ok (h : Row g x s) (ha : 106 ≤ a) (hl : a ≤ d) (hd : d+8 ≤ 159)
    (hj : s.nat j ∈ levels k) (hs : Safe a j) (hc : s.nat c ∈ levels k) (ht : Safe a c) :
    Gives p₀ g.bound a s d (contribution j c) V (piece g x (s.nat j) (s.nat c)) := by
  exact prodR_ok (window_ok h ha hl (by omega) hs ht)
    (prodR_ok (ratio_ok (radius_ok h ha (by omega) (by omega) hc ht)
      (radius_ok h ha (by omega) (by omega) hj hs)
      (by omega) (by omega) (by omega) (R_pos _).ne')
      (incident_ok h ha (by omega) (by omega) hc ht) (by omega) (by omega) (by omega))
    hl (by omega) (by omega)

lemma basic_ok (h : Row g x s) (ha : 106 ≤ a) (hl : a ≤ d) (hd : d+7 ≤ 159)
    (hj : s.nat j ∈ levels k) (hs : Safe a j) :
    Gives p₀ g.bound a s d (basic j) V
      ((m k)⁻¹ + m k * ind (ordinal k g.u g.σ (s.nat j) x = g.r.val)) := by
  have he : (m k)⁻¹ = ((1 : ℕ) : ℝ) / m k := by simp
  rw [he]
  exact sumR_ok (ratio_ok (cast_ok (lit_ok (by omega) (by decide)) hl (by omega))
    (period_ok h ha (by omega) (by omega)) hl (by omega) (by omega) (m_pos k).ne')
    (prodR_ok (period_ok h ha (by omega) (by omega))
      (serves_ok h ha (by omega) (by omega) hj hs) (by omega) (by omega) (by omega))
    hl (by omega) (by omega)

lemma class_ok (h : Row g x s) (ha : 106 ≤ a) (hl : a ≤ d) (hd : d+3 ≤ 159)
    (hj : s.nat j ∈ levels k) (hs : Safe a j) :
    Gives p₀ g.bound a s d (dyadic (load (cell 161 j))) V
      (SegmentGuides.a k g.u (s.nat j) x) := by
  have hb := h.bounds
  have ht := (Layout.dimensions h.space.positive).2.1
  have hc := mem_range.mp (index_class k g.u (s.nat j) x)
  rw [classes,card_range] at ht
  apply dyadic_ok _ hl ha (by omega) (by omega) h.one
  rw [← h.exponent _ hj]
  exact load_ok (cell_ok h ha hl hd (by decide) hj hs) hl (by omega)
    (by have := h.highSlot 161 (pos g x (s.nat j)); unfold Safe; omega)

lemma slope_ok (h : Row g x s) (ha : 106 ≤ a) (hl : a ≤ d) (hd : d+12 ≤ 159)
    (hj : s.nat j ∈ levels k) (hs : Safe a j) :
    Gives p₀ g.bound a s d (slope d j) V (p k g.u g.σ g.r (s.nat j) x) := by
  have hb := h.bounds
  unfold p w
  rw [sum_piece]
  apply prodR_ok (class_ok h ha hl (by omega) hj hs) _ hl (by omega) (by omega)
  apply sumR_ok (basic_ok h ha (by omega) (by omega) hj hs) _ (by omega) (by omega) (by omega)
  apply prodR_ok (square_ok h ha (by omega) (by omega)) _ (by omega) (by omega) (by omega)
  apply total_ok (f := piece g x (s.nat j)) (by omega) ha (by omega) h.zero h.count (by omega)
  intro i hi t ht he
  have hr := h.move ht ha
  have hh := ht.nat _ hs
  rw [← he] at hi ⊢
  rw [← hh] at hj ⊢
  exact contribution_ok hr (by omega) le_rfl (by omega) hj
    (by unfold Safe at *; omega) (mem_range.mpr hi) (by unfold Safe; omega)

end OnlineMetricMatching.RunningTime.RAM.Tables
