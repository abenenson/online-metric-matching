module

public import OnlineMetricMatching.GrowthAndCuts.DyadicClasses
public import OnlineMetricMatching.SplitCompetition.ColorCoins
import Mathlib.Data.Nat.ModEq

/-!
# Segment numbers and incident cuts

The quotient increments precisely when the free rank hits the chosen residue.
Consequently each segment is an interval, and labels strictly above a node
determine its segment number.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.SegmentGuides
open Finset Real
open Scales (Space levels L ball near ind Net Mean)
open Tree.Plan (clamp)
open scoped Classical

variable {X : Type} [MetricSpace X] [Fintype X]
variable {k b i j r c l : ℕ} {x y : X} {u : ℝ} {σ : Offset k}

lemma count_mono (h : i ≤ j) : count k u j x ≤ count k u i x :=
  card_le_card fun _ ht ↦ mem_filter.mpr ⟨(mem_filter.mp ht).1,h.trans_lt (mem_filter.mp ht).2⟩

lemma ordinal_mono (h : i ≤ j) : ordinal k u σ j x ≤ ordinal k u σ i x :=
  Nat.add_le_add_left (Nat.div_le_div_right (Nat.add_le_add_right (count_mono h) _)) _

lemma ordinal_mem (σ : Offset k) (u : ℝ) (j : ℕ) (x : X) :
    ordinal k u σ j x ∈ guides k := by
  have hp := period_pos k
  have hc : count k u j x ≤ L k :=
    (card_filter_le _ _).trans ((card_filter_le _ _).trans (by simp [positions]))
  have ht : shift k σ < period k := Nat.mod_lt _ hp
  have hu : L k ≤ ⌈(L k : ℝ) / m k⌉₊ * period k := by
    have hh := (div_le_iff₀ (m_pos k)).mp (Nat.le_ceil ((L k : ℝ) / m k))
    unfold m at hh
    exact_mod_cast hh
  refine mem_Icc.mpr ⟨Nat.le_add_right _ _, Nat.add_le_add_left ?_ _⟩
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul hp,Nat.succ_mul]
  omega

lemma shift_dvd (σ : Offset k) (n : ℕ) :
    period k ∣ n + shift k σ ↔ n % period k = σ.val := by
  have he : Nat.ModEq (period k) (σ.val + shift k σ) 0 := by
    unfold Nat.ModEq shift
    rw [Nat.add_mod_mod,Nat.add_sub_of_le σ.isLt.le,Nat.mod_self,Nat.zero_mod]
  rw [← Nat.modEq_zero_iff_dvd]
  constructor
  · intro h
    simpa [Nat.ModEq,Nat.mod_eq_of_lt σ.isLt] using
      Nat.ModEq.add_right_cancel' (shift k σ) (h.trans he.symm)
  intro h
  have hh : Nat.ModEq (period k) n σ.val := by rwa [Nat.ModEq,Nat.mod_eq_of_lt σ.isLt]
  exact (hh.add_right _).trans he

lemma count_step (hc : 0 < c) (u : ℝ) (x : X) :
    count k u (c-1) x = count k u c x + if c ∈ free k u x then 1 else 0 := by
  unfold count
  by_cases h : c ∈ free k u x
  · have he : (free k u x).filter (c-1 < ·) = insert c ((free k u x).filter (c < ·)) := by
      ext i
      simp only [mem_filter,mem_insert]
      by_cases hi : i = c
      · subst i; simp [h,show c-1 < c by omega]
      exact ⟨fun ⟨hu,ht⟩ ↦ .inr ⟨hu,by omega⟩,fun t ↦
        ⟨(t.resolve_left hi).1,by have := (t.resolve_left hi).2; omega⟩⟩
    rw [he,card_insert_of_notMem (by simp),ite_eq_left h]
  rw [ite_eq_right h,add_zero]
  congr 1
  ext i
  simp only [mem_filter]
  by_cases hi : i = c
  · simp [hi,h]
  rw [show c-1 < i ↔ c < i by omega]

lemma ordinal_step (hc : 0 < c) (u : ℝ) (σ : Offset k) (x : X) :
    ordinal k u σ (c-1) x = ordinal k u σ c x + if cut k u σ c x then 1 else 0 := by
  unfold ordinal cut
  rw [count_step hc]
  by_cases h : c ∈ free k u x
  · simp only [h,ite_true,true_and,← shift_dvd]
    rw [Nat.add_right_comm (count k u c x) 1,Nat.succ_div,Nat.add_assoc]
    rw [Nat.add_assoc 1]
  simp [h]

lemma cut_iff (hc : 0 < c) :
    cut k u σ c x ↔ ordinal k u σ c x ≠ ordinal k u σ (c-1) x := by
  rw [ordinal_step hc]
  split <;> simp_all

lemma cut_sum (u : ℝ) (c : ℕ) (x : X) :
    (∑ σ : Offset k, ind (cut k u σ c x)) = ind (c ∈ free k u x) := by
  let t : Offset k := ⟨count k u (c-1) x % period k,Nat.mod_lt _ (period_pos k)⟩
  rw [sum_eq_single_of_mem t (mem_univ _)]
  · simp [ind,cut,t]
  intro σ _ hs
  have hn : count k u (c-1) x % period k ≠ σ.val := fun h ↦ hs (Fin.ext h.symm)
  simp [ind,cut,hn]

lemma cut_mean (u : ℝ) (c : ℕ) (x : X) :
    offsetMean k (fun σ ↦ ind (cut k u σ c x)) = ind (c ∈ free k u x) / m k := by
  rw [offsetMean,cut_sum]

lemma segment_mem : j ∈ segment k u σ r x ↔ j ≤ L k ∧ ordinal k u σ j x = r := by
  simp [segment,levels]

lemma U_mem (h : present k u σ r x) : U k u σ r x ∈ segment k u σ r x := by
  rw [U,dite_eq_left h]; exact max'_mem _ _

lemma D_mem (h : present k u σ r x) : D k u σ r x ∈ segment k u σ r x := by
  rw [D,dite_eq_left h]; exact min'_mem _ _

lemma le_U (h : j ∈ segment k u σ r x) : j ≤ U k u σ r x := by
  rw [U,dite_eq_left (show present k u σ r x from ⟨_,h⟩)]; exact le_max' _ _ h

lemma D_le (h : j ∈ segment k u σ r x) : D k u σ r x ≤ j := by
  rw [D,dite_eq_left (show present k u σ r x from ⟨_,h⟩)]; exact min'_le _ _ h

lemma segment_interval (h : present k u σ r x) (hl : D k u σ r x ≤ j)
    (hu : j ≤ U k u σ r x) : j ∈ segment k u σ r x := by
  obtain ⟨ht,he⟩ := segment_mem.mp (U_mem h)
  exact segment_mem.mpr ⟨hu.trans ht,le_antisymm
    ((ordinal_mono hl).trans (segment_mem.mp (D_mem h)).2.le)
    (he.ge.trans (ordinal_mono hu))⟩

lemma upper_cut (h : present k u σ r x) (ht : U k u σ r x < L k) :
    cut k u σ (U k u σ r x+1) x := by
  rw [cut_iff (by omega),Nat.add_sub_cancel]
  intro he
  have := le_U (segment_mem.mpr ⟨ht,he.trans (segment_mem.mp (U_mem h)).2⟩)
  omega

lemma lower_cut (h : present k u σ r x) (ht : 0 < D k u σ r x) :
    cut k u σ (D k u σ r x) x := by
  rw [cut_iff ht]
  intro he
  obtain ⟨hu,hr⟩ := segment_mem.mp (D_mem h)
  have := D_le (segment_mem.mpr ⟨by omega,he.symm.trans hr⟩)
  omega

lemma D_characterization (hc : 0 < c) :
    (present k u σ r x ∧ D k u σ r x = c) ↔
      cut k u σ c x ∧ ordinal k u σ c x = r := by
  constructor
  · rintro ⟨h,rfl⟩
    exact ⟨lower_cut h hc,(segment_mem.mp (D_mem h)).2⟩
  rintro ⟨hb,hr⟩
  have ht := (mem_Icc.mp (mem_filter.mp hb.1).1).2
  have hm := segment_mem.mpr ⟨ht,hr⟩
  have hp : present k u σ r x := ⟨_,hm⟩
  refine ⟨hp,le_antisymm (D_le hm) (le_of_not_gt ?_)⟩
  intro h
  have hu := le_U hm
  have hn := segment_interval hp (j := c-1) (by omega) (by omega)
  exact (cut_iff hc).mp hb (hr.trans (segment_mem.mp hn).2.symm)

lemma U_characterization (hc : 0 < c) (ht : c ≤ L k) :
    (present k u σ r x ∧ U k u σ r x + 1 = c) ↔
      cut k u σ c x ∧ ordinal k u σ (c-1) x = r := by
  constructor
  · rintro ⟨h,rfl⟩
    rw [Nat.add_sub_cancel]
    exact ⟨upper_cut h ht,(segment_mem.mp (U_mem h)).2⟩
  rintro ⟨hb,hr⟩
  have hm := segment_mem.mpr ⟨show c-1 ≤ L k by omega,hr⟩
  have hp : present k u σ r x := ⟨_,hm⟩
  have hu := le_U hm
  refine ⟨hp,le_antisymm (le_of_not_gt ?_) (by omega)⟩
  intro h
  have hl := D_le hm
  have hn := segment_interval hp (j := c) (by omega) (by omega)
  exact (cut_iff hc).mp hb ((segment_mem.mp hn).2.trans hr.symm)

lemma endpoint_iff (hc : c ∈ positions k) :
    endpoint k u σ r c x ↔
      present k u σ r x ∧ (D k u σ r x = c ∨ U k u σ r x + 1 = c) := by
  obtain ⟨hp,ht⟩ := mem_Icc.mp hc
  rw [and_or_left,D_characterization hp,U_characterization hp ht,← and_or_left]
  rfl

lemma incident_labels (h : cut k u σ c x) :
    ordinal k u σ (c-1) x = ordinal k u σ c x + 1 ∧
    endpoint k u σ (ordinal k u σ c x) c x ∧
    endpoint k u σ (ordinal k u σ (c-1) x) c x := by
  rw [ordinal_step (mem_Icc.mp (mem_filter.mp h.1).1).1,ite_eq_left h]
  exact ⟨rfl,⟨h,.inl rfl⟩,h,.inr (by rw [ordinal_step
    (mem_Icc.mp (mem_filter.mp h.1).1).1,ite_eq_left h])⟩

variable {N : Nets X} {z : Colors}

lemma group_eq (h : label k u σ N z j x = label k u σ N z j y) :
    group k u σ j x = group k u σ j y := congrArg Prod.fst h

lemma cut_eq (h : group k u σ j x = group k u σ j y) :
    cut k u σ j x ↔ cut k u σ j y := by
  simpa [group] using congrArg Prod.snd h

lemma count_zero (hj : L k ≤ j) (u : ℝ) (x : X) : count k u j x = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro c hc
  obtain ⟨hf,hl⟩ := mem_filter.mp hc
  exact hl.not_ge ((mem_Icc.mp (mem_filter.mp hf).1).2.trans hj)

lemma ordinal_eq (h : together k u σ N z j x y) :
    ordinal k u σ j x = ordinal k u σ j y := by
  suffices ∀ n j : ℕ, L k ≤ j+n → together k u σ N z j x y →
      ordinal k u σ j x = ordinal k u σ j y from this (L k) j (by omega) h
  intro n
  induction n with
  | zero =>
    intro t ht _
    simp [ordinal, count_zero (k := k) (j := t) (by omega)]
  | succ n ih =>
    intro t ht he
    by_cases hl : L k ≤ t
    · simp [ordinal, count_zero hl]
    have hc := cut_eq (group_eq (he (t+1) (by simp [levels]; omega) (by omega)))
    have hi := ih (t+1) (by omega) fun a ha hlt ↦ he a ha (by omega)
    have hx := ordinal_step (k := k) (c := t+1) (by omega) u σ x
    have hy := ordinal_step (k := k) (c := t+1) (by omega) u σ y
    simp only [Nat.add_sub_cancel] at hx hy
    rw [hx, hy, hi, hc]

end OnlineMetricMatching.SegmentGuides
