module

public import OnlineMetricMatching.PathAllocation.Coverage.CoverageGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Three kinds of offers suffice -/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation
open Finset
open scoped Classical

variable {X C R O W I : Type} [MetricSpace X] [Fintype X]

/-- The data at one cell. Raw names may be chosen in any common alphabet. -/
structure CellData (X C : Type) where
  v : X → Prop
  cell : X → C
  separate : ∀ z y, v z → ¬v y → cell z ≠ cell y
  r : ℝ
  K : ℝ
  Q : Finset ℝ
  radii : Finset ℝ
  raw : ℝ → X → C
  positive : ∀ q ∈ Q, 0 < q

namespace CellData
variable (D : CellData X C)

def price (z : X) (H q : ℝ) :=
  if q ≤ 64*H then q * growth (D.raw q) z q
  else q * bits (count (D.raw q) z (4*H))

def Fits (z : X) (H B : ℝ) := D.r ≤ B ∧ ∀ q ∈ D.Q, D.price z H q ≤ B

theorem winner (z : X) (H : ℝ) :
    D.Fits z H D.r ∨ ∃ q ∈ D.Q, D.Fits z H (D.price z H q) := by
  let s := insert D.r (D.Q.image (D.price z H))
  obtain ⟨b, hb, h⟩ := exists_max_image s id (by simp [s])
  have hf : D.Fits z H b :=
    ⟨h D.r (mem_insert_self ..), fun q hq => h _ (mem_insert_of_mem (mem_image_of_mem _ hq))⟩
  rcases mem_insert.mp hb with rfl | hb
  · exact .inl hf
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hb
  exact .inr ⟨q,hq,hf⟩

theorem Fits.mono {D : CellData X C} {z H B B'} (h : D.Fits z H B) (hb : B ≤ B') :
    D.Fits z H B' := ⟨h.1.trans hb, fun q hq => (h.2 q hq).trans hb⟩

/-- The eligibility witness common to the code and the packing. -/
def Witness (x z : X) (H B : ℝ) :=
  D.v z ∧ H ∈ D.radii ∧ dist z x ≤ H ∧ D.Fits z H B

variable (tag : X → W → Prop) (x : R → X) (F : Offers X R O W)

/-- A listed offer fires at destination y and accepts qualifying witnesses
at H. The last kind needs this guarantee only at the specified radius. -/
def Listed (i : R) (y : X) (H B u : ℝ) :=
  ∃ o, F.row o = i ∧ F.event o y ∧ u ≤ F.weight o ∧ B ≤ F.budget o ∧
    ∀ z w, tag z w → D.Witness (x i) z H (F.budget o) → F.ok o w

/-- Pointwise lower requirements on the menu. The bin endpoint is chosen
before inspecting q or H. No path or allocation enters these requirements. -/
structure Menu : Prop where
  terminal : ∀ z, D.v z → ∃ w, tag z w
  cross : ∀ i y H, H ∈ D.radii → ¬(D.v (x i) ↔ D.v y) →
    D.Listed tag x F i y H D.r 1
  bins : ∀ i y, (D.v (x i) ∨ D.v y) → 0 < dist (x i) y →
    ∃ a : ℝ, a ≤ dist (x i) y ∧ dist (x i) y < 2*a ∧
    ∀ q ∈ D.Q, ∀ H ∈ D.radii,
      (D.r ≤ nearBudget (D.raw q) D.K q a (x i) →
        D.Listed tag x F i y H (nearBudget (D.raw q) D.K q a (x i)) (min 1 (512*a/q))) ∧
      (a ≤ H → H < q/64 → 1 < count D.cell (x i) (2*H) →
        D.r ≤ q * bits (count (D.raw q) (x i) (8*H)) →
        D.Listed tag x F i y H (q * bits (count (D.raw q) (x i) (8*H))) (min 1 (4*a/H)))

variable [Fintype O] (A B : R → X)

def site : X ⊕ R → X := Sum.elim id x

def rowOf : R ⊕ R → R := Sum.elim id id

def dest : R ⊕ R → X := Sum.elim A B

private theorem credit_le (e : R ⊕ R) {w z H b u} (hw : tag z w)
    (hl : D.Listed tag x F (rowOf e) (dest A B e) H b u)
    (hz : D.Witness (x (rowOf e)) z H b) :
    u ≤ available F.ok (F.charge A B) e w := by
  obtain ⟨o, ho, he, hu, hb, hk⟩ := hl
  have ok := hk z w hw ⟨hz.1,hz.2.1,hz.2.2.1,hz.2.2.2.mono hb⟩
  refine le_trans ?_ (single_le_sum (f := fun i => if F.ok i w then F.charge A B e i else 0)
    (fun i _ => by split; exact F.charge_nonneg A B e i; exact le_rfl) (mem_univ o))
  rw [ite_eq_left ok]
  cases e <;> simp [Offers.charge, Offers.credit, ho, rowOf, dest] at he ⊢ <;>
    simpa [he] using hu

omit [Fintype X] in
private theorem stepFacts (e : R ⊕ R) (hi : (arcs D.v x A B).inside ((arcs D.v x A B).src e)) :
    (D.v (x (rowOf e)) ∨ D.v (dest A B e)) ∧
    (arcs D.v x A B).len (site x) e = dist (x (rowOf e)) (dest A B e) ∧
    dist (site x ((arcs D.v x A B).src e)) (x (rowOf e)) ≤ (arcs D.v x A B).len (site x) e ∧
    (¬(arcs D.v x A B).inside ((arcs D.v x A B).dst e) →
      ¬(D.v (x (rowOf e)) ↔ D.v (dest A B e))) := by
  cases e <;> simp [arcs, rowOf, dest, Network.len, site, dist_comm, dist_nonneg] at hi ⊢ <;>
    simp [hi]

private theorem split_count {x z y : X} {H : ℝ} (hz : D.v z) (hy : ¬D.v y)
    (hx : dist z x ≤ H) (hd : dist z y ≤ H) : 1 < count D.cell x (2*H) := by
  have h : 1 < ((ball x (2*H)).image D.cell).card := by
    apply one_lt_card.mpr
    refine ⟨_, mem_image_of_mem _ (show z ∈ ball x (2*H) by
      rw [mem_ball, dist_comm]; linarith [dist_nonneg (x := z) (y := x)]),
      _, mem_image_of_mem _ (show y ∈ ball x (2*H) by
        rw [mem_ball]; linarith [dist_triangle x z y, dist_comm x z]), D.separate z y hz hy⟩
  unfold count
  exact_mod_cast h

/-- Numerical inputs for the dyadic mesh. Its upper endpoint only has
to handle two half-edges per row. -/
structure Mesh (D : CellData X C) (R : Type) [Fintype R] (diam : ℝ) : Prop where
  unit : ∀ z y : X, z ≠ y → 1 ≤ dist z y
  bound : ∀ z y : X, dist z y ≤ diam
  cover : ∀ d : ℝ, 1 ≤ d → d ≤ (Fintype.card (R ⊕ R) : ℝ) * diam →
    ∃ H ∈ D.radii, H/2 < d ∧ d ≤ H
  K_one : 1 ≤ D.K
  K_card : bits (Fintype.card X) ≤ D.K

variable [Fintype R] {diam : ℝ}

theorem pays (menu : D.Menu tag x F) (mesh : D.Mesh R diam) :
    F.Pays D.v tag x A B := by
  intro z p b hz tr
  let G := arcs D.v x A B
  let d := G.len (site x)
  obtain ⟨w,hw⟩ := menu.terminal z hz
  let c e := available F.ok (F.charge A B) e w
  have cn (e) : 0 ≤ c e := sum_nonneg fun i _ => by
    split
    · exact F.charge_nonneg A B e i
    exact le_rfl
  refine ⟨w,hw,?_⟩
  change 1 ≤ ∑ e ∈ p, c e
  have out : ¬D.v (site x b) := by cases b <;> exact tr.out
  have hdist : dist z (site x b) ≤ ∑ e ∈ p, d e := (tr.bounds (site x)).1
  have lo := (mesh.unit z (site x b) (by rintro h; exact out (h ▸ hz))).trans hdist
  have hi : ∑ e ∈ p, d e ≤ (Fintype.card (R ⊕ R) : ℝ) * diam := by
    refine (sum_le_univ_sum_of_nonneg (fun e => show 0 ≤ d e from dist_nonneg)).trans ?_
    exact (sum_le_sum (fun e _ => show d e ≤ diam from mesh.bound _ _)).trans_eq (by simp)
  obtain ⟨H,hH,hl,hu⟩ := mesh.cover _ lo hi
  have pos : 0 < H := by linarith
  have facts (e) (he : e ∈ p) := D.stepFacts x A B e (tr.sources e he)
  have near (e) (he : e ∈ p) : dist z (x (rowOf e)) ≤ H ∧ d e ≤ H := by
    have h : dist z (site x (G.src e)) + d e ≤ H :=
      ((tr.bounds (site x)).2 e he).trans hu
    exact ⟨(dist_triangle _ (site x (G.src e)) _).trans
      ((add_le_add le_rfl (facts e he).2.2.1).trans h),
      (le_add_of_nonneg_left dist_nonneg).trans h⟩
  rcases D.winner z H with h | ⟨q,hq,h⟩
  · have last : ∃ e ∈ p, ¬G.inside (G.dst e) := by
      by_contra! allin
      have hzero : G.excess p = 0 := sum_eq_zero fun e he => by
        simp [tr.sources e he, allin e he, G]
      have ht := tr.telescope fun a => mark (G.inside a)
      have hstart : G.inside (.inl z) := hz
      have hend : ¬G.inside b := tr.out
      change G.excess p = _ at ht
      simp [hzero, hstart, hend] at ht
    obtain ⟨e,he,ho⟩ := last
    exact (D.credit_le tag x F A B e hw
      (menu.cross _ _ _ hH ((facts e he).2.2.2 ho))
      ⟨hz, hH, (near e he).1, h⟩).trans (single_le_sum (fun i _ => cn i) he)
  have qp := D.positive q hq
  have bin (e) (he : e ∈ p) (hd : 0 < d e) :=
    menu.bins _ _ (facts e he).1 (hd.trans_eq (facts e he).2.1)
  unfold price at h
  split at h
  · apply tr.collect (site x) z (q/256) c cn (by positivity) _ rfl (by change q/256 ≤ ∑ e ∈ p, d e; linarith)
    intro e he hpre
    change min _ (d e) ≤ _
    by_cases hd : 0 < d e
    · obtain ⟨a,_,ha,hbin⟩ := bin e he hd
      have ha' : d e < 2*a := lt_of_eq_of_lt (facts e he).2.1 ha
      have dx : dist z (x (rowOf e)) < q/256 + 2*a :=
        (dist_triangle _ (site x (G.src e)) _).trans_lt
          (add_lt_add hpre ((facts e he).2.2.1.trans_lt ha'))
      have dom := near_dominates (D.raw q) qp mesh.K_one mesh.K_card dx
      have hc := D.credit_le tag x F A B e hw ((hbin q hq H hH).1 (h.1.trans dom))
        ⟨hz,hH,(near e he).1,h.mono dom⟩
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hc (show 0 ≤ q/256 by positivity))
      rw [mul_min_of_nonneg _ _ (show 0 ≤ q/256 by positivity), mul_one]
      apply min_le_min le_rfl
      convert ha'.le using 1
      field_simp
      ring
    exact (min_le_right ..).trans ((le_of_not_gt hd).trans (mul_nonneg (by positivity) (cn e)))
  · apply tr.collect (site x) z (H/2) c cn (by positivity) _ rfl hl.le
    intro e he _
    change min _ (d e) ≤ _
    by_cases hd : 0 < d e
    · obtain ⟨a,ha,ha',hbin⟩ := bin e he hd
      rw [← (facts e he).2.1] at ha ha'
      have dx := (near e he).1
      have split := D.split_count hz out dx (hdist.trans hu)
      have dom : q * bits (count (D.raw q) z (4*H)) ≤
          q * bits (count (D.raw q) (x (rowOf e)) (8*H)) := by
        refine mul_le_mul_of_nonneg_left (bits_mono ?_ (count_le _ ?_)) qp.le
        · linarith [count_one (D.raw q) z (show 0 ≤ 4*H by positivity)]
        linarith [dist_comm z (x (rowOf e))]
      have hc := D.credit_le tag x F A B e hw ((hbin q hq H hH).2
        (ha.trans (near e he).2) (by linarith) split (h.1.trans dom))
        ⟨hz,hH,dx,h.mono dom⟩
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hc (show 0 ≤ H/2 by positivity))
      rw [mul_min_of_nonneg _ _ (show 0 ≤ H/2 by positivity), mul_one]
      apply min_le_min le_rfl
      convert ha'.le using 1
      field_simp
      ring
    exact (min_le_right ..).trans ((le_of_not_gt hd).trans (mul_nonneg (by positivity) (cn e)))

/-- Coverage at a fixed cell from its law of feasible assignments. -/
theorem coverage [Fintype W] [Fintype I] (menu : D.Menu tag x F) (mesh : D.Mesh R diam)
    (cap : X → ℝ) (P : Law I) (Y : I → R → X) (feas : ∀ i z, occ (Y i) z ≤ cap z) :
    ∃ y, CoverageFeasible F.ok
      (fun o => 2 * F.weight o * P.avg (fun i => mark (F.event o (Y i (F.row o)))))
      (fun w => P.avg fun i => room tag cap (Y i) w) y ∧
      P.variation (fun i => remaining D.v cap (Y i)) ≤ ∑ o, ∑ w, y o w :=
  F.coverage D.v tag x cap P Y feas fun i j => D.pays tag x F (Y i) (Y j) menu mesh

end CellData

end OnlineMetricMatching.PathAllocation
