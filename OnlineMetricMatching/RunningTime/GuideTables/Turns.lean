module

public import OnlineMetricMatching.RunningTime.GuideTables.Rows

/-!
# Reading a turn and its two possible endpoint incidences

A cut changes the ordinal just below it. At a cut c the two incident
ordinals are therefore exactly the integers in [ordinal c, ordinal c + 1].
Its smaller ordinal pays the stop charge. This also handles absent turns.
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

def turnAt (c : ℕ) := load (cell 163 c)
def cutAt (c : ℕ) := cast (load (cell 162 c))
def serves (c : ℕ) :=
  prodR (leBit (turnAt c) (reg 230)) (leBit (reg 230) (turnAt c))
def incident (c : ℕ) := prodR (cutAt c)
  (prodR (leBit (turnAt c) (reg 230)) (leBit (reg 230) (plus (turnAt c) (lit 1))))
def stopPart (c : ℕ) := prodR (prodR (cutAt c) (serves c)) (dyadic (reg c))
def squarePeriod := prodR (cast (reg 161)) (cast (reg 161))
def stopWeight (d : ℕ) := prodR squarePeriod (total stopPart (d+1))

lemma turn_ok (h : Row g x s) (ha : 106 ≤ a) (hl : a ≤ d) (hd : d+3 ≤ 159)
    (hc : s.nat c ∈ levels k) (hs : Safe a c) :
    Gives p₀ g.bound a s d (turnAt c) N (ordinal k g.u g.σ (s.nat c) x) := by
  rw [← h.turn _ hc]
  exact load_ok (cell_ok h ha hl hd (by decide) hc hs) hl (by omega)
    (by have := h.highSlot 163 (pos g x (s.nat c)); unfold Safe; omega)

lemma cut_ok (h : Row g x s) (ha : 106 ≤ a) (hl : a ≤ d) (hd : d+3 ≤ 159)
    (hc : s.nat c ∈ levels k) (hs : Safe a c) :
    Gives p₀ g.bound a s d (cutAt c) V (ind (cut k g.u g.σ (s.nat c) x)) := by
  have he : (s.nat (slot g 162 + pos g x (s.nat c)) : ℝ) =
      ind (cut k g.u g.σ (s.nat c) x) := by rw [h.bit _ hc]; simp [ind]
  rw [← he]
  exact cast_ok (load_ok (cell_ok h ha hl hd (by decide) hc hs) hl (by omega)
    (by have := h.highSlot 162 (pos g x (s.nat c)); unfold Safe; omega)) hl (by omega)

lemma serves_ok (h : Row g x s) (ha : 106 ≤ a) (hl : a ≤ d) (hd : d+5 ≤ 159)
    (hc : s.nat c ∈ levels k) (hs : Safe a c) :
    Gives p₀ g.bound a s d (serves c) V (ind (ordinal k g.u g.σ (s.nat c) x = g.r.val)) := by
  have he (i r : ℕ) : ind (i = r) =
      (if i ≤ r then 1 else 0) * (if r ≤ i then 1 else 0) := by
    unfold ind
    split_ifs <;> first | omega | norm_num
  rw [he,← h.guide]
  apply prodR_ok _ _ hl (by omega) (by omega)
  · exact leBit_ok (turn_ok h ha hl (by omega) hc hs)
      (reg_ok (by omega) (by unfold Safe; omega)) hl (by omega) (by omega) ha h.one h.zero
  · exact leBit_ok (reg_ok (by omega) (by unfold Safe; omega))
      (turn_ok h ha (by omega) (by omega) hc hs) (by omega) (by omega) (by omega) ha h.one h.zero

lemma incident_eq (g : Guide k X) (x : X) (c : ℕ) :
    I k g.u g.σ g.r c x = ind (cut k g.u g.σ c x) *
      ((if ordinal k g.u g.σ c x ≤ g.r.val then 1 else 0) *
       (if g.r.val ≤ ordinal k g.u g.σ c x + 1 then 1 else 0)) := by
  by_cases h : cut k g.u g.σ c x
  · have hc := (mem_Icc.mp (mem_filter.mp h.1).1).1
    simp only [I,endpoint,ordinal_step hc,h,ite_true,ind,true_and,one_mul]
    split_ifs <;> first | omega | norm_num
  · simp [I,endpoint,ind,h]

lemma incident_ok (h : Row g x s) (ha : 106 ≤ a) (hl : a ≤ d) (hd : d+6 ≤ 159)
    (hc : s.nat c ∈ levels k) (hs : Safe a c) :
    Gives p₀ g.bound a s d (incident c) V (I k g.u g.σ g.r (s.nat c) x) := by
  rw [incident_eq,← h.guide]
  apply prodR_ok (cut_ok h ha hl (by omega) hc hs) _ hl (by omega) (by omega)
  apply prodR_ok _ _ (by omega) (by omega) (by omega)
  · exact leBit_ok (turn_ok h ha (by omega) (by omega) hc hs)
      (reg_ok (by omega) (by unfold Safe; omega)) (by omega) (by omega) (by omega) ha h.one h.zero
  · have hb := h.bounds
    exact leBit_ok (reg_ok (by omega) (by unfold Safe; omega))
      (plus_ok (turn_ok h ha (by omega) (by omega) hc hs) (lit_ok (by omega) (by decide))
        (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega)
      ha h.one h.zero

lemma radius_ok (h : Row g x s) (ha : 106 ≤ a) (hl : a ≤ d) (hd : d ≤ 159)
    (hc : s.nat c ∈ levels k) (hs : Safe a c) :
    Gives p₀ g.bound a s d (dyadic (reg c)) V (R (s.nat c)) := by
  have hb := h.bounds
  have ht := mem_range.mp hc
  exact dyadic_ok (reg_ok hd hs) hl ha hd (by omega) h.one

lemma period_ok (h : Row g x s) (_ha : 106 ≤ a) (hl : a ≤ d) (hd : d ≤ 159) :
    Gives p₀ g.bound a s d (cast (reg 161)) V (m k) := by
  unfold m
  rw [← h.period]
  exact cast_ok (reg_ok hd (by unfold Safe; omega)) hl hd

lemma square_ok (h : Row g x s) (ha : 106 ≤ a) (hl : a ≤ d) (hd : d+1 ≤ 159) :
    Gives p₀ g.bound a s d squarePeriod V (m k^2) := by
  rw [sq]
  exact prodR_ok (period_ok h ha hl (by omega)) (period_ok h ha (by omega) hd)
    hl (by omega) (by omega)

def stopTerm (g : Guide k X) (x : X) (c : ℕ) :=
  ind (cut k g.u g.σ c x) * ind (ordinal k g.u g.σ c x = g.r.val) * R c

lemma stopSum (g : Guide k X) (x : X) :
    Z k g.u g.σ g.r x = m k ^ 2 * ∑ c ∈ levels k, stopTerm g x c := by
  have he (c : ℕ) : stopTerm g x c =
      if D k g.u g.σ g.r x = c ∧ 0 < c then R c else 0 := by
    by_cases hc : 0 < c
    · have hp : D k g.u g.σ g.r x = c →
          present k g.u g.σ g.r x := by
        intro hd
        by_contra h
        simp [D,h] at hd
        omega
      have hh : D k g.u g.σ g.r x = c ↔
          cut k g.u g.σ c x ∧ ordinal k g.u g.σ c x = g.r.val :=
        (show D k g.u g.σ g.r x = c ↔ present k g.u g.σ g.r x ∧ D k g.u g.σ g.r x = c
          from ⟨fun h ↦ ⟨hp h,h⟩,And.right⟩).trans (D_characterization hc)
      simp only [stopTerm,ind,hh,hc,and_true]
      split_ifs <;> simp_all
    · have hn : ¬cut k g.u g.σ c x := fun h ↦ hc (mem_Icc.mp (mem_filter.mp h.1).1).1
      simp [stopTerm,ind,hn,hc]
  have hm : D k g.u g.σ g.r x ∈ levels k := by
    by_cases h : present k g.u g.σ g.r x
    · exact (mem_filter.mp (D_mem h)).1
    simp [D,h,levels]
  simp_rw [he,ite_and]
  simp [Z,hm,apply_ite (fun y : ℝ ↦ m k ^ 2 * y)]

lemma stop_ok (h : Row g x s) (ha : 106 ≤ a) (hl : a ≤ d) (hd : d+8 ≤ 159) :
    Gives p₀ g.bound a s d (stopWeight d) V (Z k g.u g.σ g.r x) := by
  rw [stopSum]
  have hb := h.bounds
  apply prodR_ok (square_ok h ha hl (by omega)) _ hl (by omega) (by omega)
  apply total_ok (f := stopTerm g x) (by omega) ha (by omega) h.zero h.count (by omega)
  intro i hi t ht he
  have hr := h.move ht ha
  rw [← he] at hi ⊢
  have hi : t.nat (d+1) ∈ levels k := mem_range.mpr hi
  have hs : Safe (d+1+1) (d+1) := by unfold Safe; omega
  exact prodR_ok (prodR_ok (cut_ok hr (by omega) le_rfl (by omega) hi hs)
    (serves_ok hr (by omega) (by omega) (by omega) hi hs) le_rfl (by omega) (by omega))
    (radius_ok hr (by omega) (by omega) (by omega) hi hs) le_rfl (by omega) (by omega)

end OnlineMetricMatching.RunningTime.RAM.Tables
