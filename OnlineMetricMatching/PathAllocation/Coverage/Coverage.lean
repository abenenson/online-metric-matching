module

public import OnlineMetricMatching.PathAllocation.Coverage.HalfArc
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Packing first-exit trails and averaging two assignments -/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation
open Finset
open scoped Classical

variable {E V O W : Type} [Fintype O] [Fintype W]

structure CoverageFeasible (ok : O → W → Prop) (supply : O → ℝ) (room : W → ℝ)
    (y : O → W → ℝ) : Prop where
  nonneg : ∀ o w, 0 ≤ y o w
  support : ∀ o w, ¬ok o w → y o w = 0
  row : ∀ o, ∑ w, y o w ≤ supply o
  col : ∀ w, ∑ o, y o w ≤ room w

def available (ok : O → W → Prop) (c : E → O → ℝ) (e : E) (w : W) :=
  ∑ o, if ok o w then c e o else 0

omit [Fintype W] in
private theorem normalize (ok : O → W → Prop) (c : E → O → ℝ)
    (hc : ∀ e o, 0 ≤ c e o) (p : Finset E) (w : W)
    (hp : 1 ≤ ∑ e ∈ p, available ok c e w) :
    ∃ u : O → ℝ, (∀ o, 0 ≤ u o) ∧ (∀ o, ¬ok o w → u o = 0) ∧
      (∀ o, u o ≤ ∑ e ∈ p, c e o) ∧ ∑ o, u o = 1 := by
  let t o := ∑ e ∈ p, if ok o w then c e o else 0
  have ht : 1 ≤ ∑ o, t o := by
    unfold available at hp
    rwa [sum_comm] at hp
  have pos : 0 < ∑ o, t o := lt_of_lt_of_le zero_lt_one ht
  have hn (o) : 0 ≤ t o := sum_nonneg fun e _ => by split <;> simp [hc]
  refine ⟨fun o => t o / ∑ i, t i, fun o => div_nonneg (hn o) pos.le,
    fun o h => by simp [t, h], fun o => ?_, ?_⟩
  · refine (div_le_self (hn o) ht).trans (sum_le_sum fun e _ => ?_)
    split <;> simp [hc]
  simp only [div_eq_mul_inv, ← sum_mul, mul_inv_cancel₀ pos.ne']

/-- Pack directly by removing trails. The slack of an inside vertex bounds
its residual divergence. Vertices without a terminal have zero slack. -/
theorem Network.pack [Fintype V] (G : Network E V) (ok : O → W → Prop)
    (c : E → O → ℝ) (hc : ∀ e o, 0 ≤ c e o) (tag : V → W → ℝ)
    (ht : ∀ x w, 0 ≤ tag x w) (valid : V → Prop)
    (pay : ∀ a p b, G.inside a → valid a → G.Trail a p b →
      ∃ w, tag a w = 1 ∧ 1 ≤ ∑ e ∈ p, available ok c e w)
    (s : Finset E) (slack : V → ℝ) (hn : ∀ x, 0 ≤ slack x)
    (hd : ∀ x, G.inside x → G.div s x ≤ slack x)
    (hv : ∀ x, 1 ≤ slack x → valid x) :
    ∃ y, CoverageFeasible ok (fun o => ∑ e ∈ s, c e o)
      (fun w => ∑ x, slack x * tag x w) y ∧ max (G.excess s) 0 ≤ ∑ o, ∑ w, y o w := by
  induction s using Finset.strongInductionOn generalizing slack with
  | _ s ih =>
    by_cases hs : 0 < G.excess s
    · obtain ⟨a,p,b,ha,hda,hp,tr⟩ := G.extract s hs
      have sa := hda.trans (hd a ha)
      obtain ⟨w, hw, hw'⟩ := pay a p b ha (hv a sa) tr
      obtain ⟨u, hu, hu0, huc, hu1⟩ := normalize ok c hc p w hw'
      have he : G.excess (s \ p) = G.excess s - 1 := by
        simpa [excess, ha, tr.out] using tr.residual hp (fun x => mark (G.inside x))
      have sub : s \ p ⊂ s := by
        refine ⟨sdiff_subset, fun h => ?_⟩
        rw [Subset.antisymm sdiff_subset h] at he
        linarith
      let r (x : V) := slack x - mark (x = a)
      have rn (x) : 0 ≤ r x := by
        by_cases h : x = a
        · simpa [r, h] using sa
        simpa [r, h] using hn x
      have rd (x) (hx : G.inside x) : G.div (s \ p) x ≤ r x := by
        have hb : b ≠ x := by rintro rfl; exact tr.out hx
        unfold div
        rw [tr.residual hp]
        simpa [div, r, hb, eq_comm] using
          sub_le_sub (hd x hx) (le_refl (mark (x = a)))
      have rv (x) (hx : 1 ≤ r x) : valid x := by
        apply hv x
        exact hx.trans (sub_le_self _ (by unfold mark; split <;> norm_num))
      obtain ⟨y, hy, hy'⟩ := ih _ sub r rn rd rv
      refine ⟨fun o t => y o t + if w = t then u o else 0,
        ⟨fun o t => add_nonneg (hy.nonneg o t) (by split <;> simp [hu]), ?_, ?_, ?_⟩, ?_⟩
      · intro o t h
        rw [hy.support o t h, zero_add]
        split
        · subst t; exact hu0 o h
        rfl
      · intro o
        rw [sum_add_distrib]
        simp only [sum_ite_eq, mem_univ, ite_true]
        exact (add_le_add (hy.row o) (huc o)).trans_eq (sum_sdiff hp)
      · intro t
        have h := hy.col t
        simp only [r, sub_mul, sum_sub_distrib, mark, ite_mul, one_mul, zero_mul,
          sum_ite_eq', mem_univ, ite_true] at h
        rw [sum_add_distrib]
        by_cases hwt : w = t
        · subst t; simp only [ite_true, hu1]; rw [hw] at h; linarith
        simp only [ite_eq_right hwt, sum_const_zero, add_zero]
        exact h.trans (sub_le_self _ (ht a t))
      simp only [sum_add_distrib, sum_ite_eq, mem_univ, ite_true, hu1, max_eq_left hs.le]
      linarith [le_max_left (G.excess (s \ p)) 0]
    refine ⟨fun _ _ => 0, ⟨fun _ _ => le_rfl, fun _ _ _ => rfl, ?_, ?_⟩, ?_⟩
    · intro o; simp only [sum_const_zero]; exact sum_nonneg fun e _ => hc e o
    · intro w; simp only [sum_const_zero]; exact sum_nonneg fun x _ => mul_nonneg (hn x) (ht x w)
    simp [le_of_not_gt hs]

variable {X R : Type} [Fintype X] [Fintype R]

/-- A vertex is a site or a request occurrence. The edge name remembers
which of the two samples supplied it, even for identical assignments. -/
def arcs (v : X → Prop) (x A B : R → X) : Network (R ⊕ R) (X ⊕ R) where
  src := Sum.elim (fun i => .inl (A i)) Sum.inr
  dst := Sum.elim Sum.inr (fun i => .inl (B i))
  inside := Sum.elim v (fun i => v (x i))

def occ (A : R → X) (z : X) := ∑ i, mark (A i = z)

def remaining (v : X → Prop) (cap : X → ℝ) (A : R → X) :=
  ∑ z, (cap z - occ A z) * mark (v z)

def room (tag : X → W → Prop) (cap : X → ℝ) (A : R → X) (w : W) :=
  ∑ z, (cap z - occ A z) * mark (tag z w)

/-- Only the row named by an offer can supply its capacity. -/
structure Offers (X R O W : Type) where
  row : O → R
  weight : O → ℝ
  nonneg : ∀ o, 0 ≤ weight o
  budget : O → ℝ
  event : O → X → Prop
  ok : O → W → Prop

namespace Offers
variable (F : Offers X R O W)

def credit (A : R → X) (o : O) := F.weight o * mark (F.event o (A (F.row o)))

def charge (A B : R → X) (e : R ⊕ R) (o : O) :=
  Sum.elim (fun i => if i = F.row o then F.credit A o else 0)
    (fun i => if i = F.row o then F.credit B o else 0) e

omit [Fintype X] [Fintype R] [Fintype O] [Fintype W] in
theorem charge_nonneg (A B : R → X) (e : R ⊕ R) (o : O) : 0 ≤ F.charge A B e o := by
  have hn (Y : R → X) : 0 ≤ F.credit Y o :=
    mul_nonneg (F.nonneg o) (by unfold mark; split <;> norm_num)
  cases e <;> simp only [charge, Sum.elim_inl, Sum.elim_inr] <;> split <;> simp [hn]

/-- Local contract discharged by the three budget cases. -/
def Pays (v : X → Prop) (tag : X → W → Prop) (x A B : R → X) :=
  ∀ z p b, v z → (arcs v x A B).Trail (.inl z) p b →
    ∃ w, tag z w ∧ 1 ≤ ∑ e ∈ p, available F.ok (F.charge A B) e w

theorem deterministic (v : X → Prop) (tag : X → W → Prop) (x A B : R → X)
    (cap : X → ℝ) (ha : ∀ z, occ A z ≤ cap z) (hb : ∀ z, occ B z ≤ cap z)
    (pay : F.Pays v tag x A B) :
    ∃ y, CoverageFeasible F.ok (fun o => F.credit A o + F.credit B o) (room tag cap B) y ∧
      max (remaining v cap B - remaining v cap A) 0 ≤ ∑ o, ∑ w, y o w := by
  let G := arcs v x A B
  have flux (f : X ⊕ R → ℝ) :
      G.flux univ f = (∑ i, f (.inl (A i))) - ∑ i, f (.inl (B i)) := by
    simp [G, Network.flux, arcs, Fintype.sum_sum_type]
    ring
  have rem (Y : R → X) :
      remaining v cap Y = (∑ z, cap z * mark (v z)) - ∑ i, mark (v (Y i)) := by
    simp only [remaining, occ, sub_mul, sum_sub_distrib, sum_mul]
    congr 1
    rw [sum_comm]
    simp only [mark, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  have diff : remaining v cap B - remaining v cap A = G.excess univ := by
    rw [rem, rem, Network.excess, flux]
    simp [G, arcs]
  let t : X ⊕ R → W → ℝ := Sum.elim (fun z w => mark (tag z w)) (fun _ _ => 0)
  let r : X ⊕ R → ℝ := Sum.elim (fun z => cap z - occ B z) (fun _ => 0)
  have ht (a w) : 0 ≤ t a w := by
    cases a <;> simp [t, mark]
    split <;> norm_num
  have hd (a) (_ : G.inside a) : G.div univ a ≤ r a := by
    rw [Network.div, flux]
    cases a with
    | inl z => simpa [r, occ] using ha z
    | inr i => simp [r, mark]
  have hr (a) : 0 ≤ r a := by cases a <;> simp [r, hb]
  have hv (a) (h : 1 ≤ r a) : ∃ z, a = Sum.inl z := by
    cases a <;> simp_all only [r, Sum.elim_inr, Sum.inl.injEq, exists_eq', zero_lt_one.not_ge]
  obtain ⟨y, hy, hy'⟩ := G.pack F.ok _ (F.charge_nonneg A B) t ht _ (by
    rintro _ p b hi ⟨z, rfl⟩ tr
    obtain ⟨w, hw, hu⟩ := pay z p b hi tr
    exact ⟨w, mark_true hw, hu⟩) univ r hr hd hv
  rw [diff]
  exact ⟨y, by simp [Fintype.sum_sum_type, charge, t, r] at hy; exact hy, hy'⟩

end Offers

variable {I : Type} [Fintype I]

/-- A finite probability table. For a single cell we only need its own law. -/
structure Law (I : Type) [Fintype I] where
  p : I → ℝ
  nn : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1

namespace Law
variable (P : Law I)

def avg (f : I → ℝ) := ∑ i, P.p i * f i

theorem const (a : ℝ) : P.avg (fun _ => a) = a := by
  simp [avg, ← sum_mul, P.total]

theorem add (f g : I → ℝ) :
    P.avg (fun i => f i + g i) = P.avg f + P.avg g := by
  simp [avg, mul_add, sum_add_distrib]

theorem scale (a : ℝ) (f : I → ℝ) :
    P.avg (fun i => a * f i) = a * P.avg f := by
  simp only [avg, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm ..

theorem commute {T : Type} [Fintype T] (f : I → T → ℝ) :
    P.avg (fun i => ∑ t, f i t) = ∑ t, P.avg (fun i => f i t) := by
  simp only [avg, mul_sum]
  rw [sum_comm]

theorem mono {f g : I → ℝ} (h : ∀ i, f i ≤ g i) : P.avg f ≤ P.avg g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (P.nn i)

def variation (N : I → ℝ) := (P.avg fun i => P.avg fun j => |N j - N i|) / 2

theorem positiveGap (N : I → ℝ) :
    (P.avg fun i => P.avg fun j => max (N j - N i) 0) = P.variation N := by
  have h (i j) : max (N j - N i) 0 =
      (2 : ℝ)⁻¹ * (|N j - N i| + (N j + (-1) * N i)) := by
    rcases le_total (N i) (N j) with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_left (sub_nonneg.mpr h)]; ring
    rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_right (sub_nonpos.mpr h)]; ring
  simp only [variation, h, scale, add, const]
  ring

theorem mix (ok : O → W → Prop) (s : I → O → ℝ) (r : I → W → ℝ) (g : I → ℝ)
    (h : ∀ i, ∃ y, CoverageFeasible ok (s i) (r i) y ∧ g i ≤ ∑ o, ∑ w, y o w) :
    ∃ y, CoverageFeasible ok (fun o => P.avg fun i => s i o) (fun w => P.avg fun i => r i w) y ∧
       P.avg g ≤ ∑ o, ∑ w, y o w := by
  choose y hy hg using h
  refine ⟨fun o w => P.avg fun i => y i o w, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro o w
    exact sum_nonneg fun i _ => mul_nonneg (P.nn i) ((hy i).nonneg o w)
  · intro o w hw
    simp only [fun i => (hy i).support o w hw, const]
  · intro o
    simpa only [commute] using P.mono (fun i => (hy i).row o)
  · intro w
    simpa only [commute] using P.mono (fun i => (hy i).col w)
  simpa only [commute] using P.mono hg

end Law

/-- The assignment of each sample obeys leaf capacities. The mean of
a row event only uses that row's marginal. Terminal room similarly only
uses the mean occupations. -/
theorem Offers.coverage (F : Offers X R O W) (v : X → Prop) (tag : X → W → Prop)
    (x : R → X) (cap : X → ℝ) (P : Law I) (A : I → R → X)
    (ha : ∀ i z, occ (A i) z ≤ cap z)
    (pay : ∀ i j, F.Pays v tag x (A i) (A j)) :
    ∃ y, CoverageFeasible F.ok
      (fun o => 2 * F.weight o * P.avg (fun i => mark (F.event o (A i (F.row o)))))
      (fun w => P.avg fun i => room tag cap (A i) w) y ∧
      P.variation (fun i => remaining v cap (A i)) ≤ ∑ o, ∑ w, y o w := by
  let N i := remaining v cap (A i)
  have h (i) := P.mix F.ok (fun j o => F.credit (A i) o + F.credit (A j) o)
    (fun j => room tag cap (A j)) (fun j => max (N j - N i) 0)
    (fun j => F.deterministic v tag x _ _ cap (ha i) (ha j) (pay i j))
  have d := P.mix F.ok _ _ _ h
  simp only [Law.add, Law.const, credit, Law.scale, Law.positiveGap] at d
  simp_rw [mul_assoc, two_mul]
  exact d

end OnlineMetricMatching.PathAllocation
