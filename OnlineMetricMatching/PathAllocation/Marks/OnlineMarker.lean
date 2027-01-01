module

public import OnlineMetricMatching.PathAllocation.Transfer.TwoPass
public import OnlineMetricMatching.PathAllocation.Marks.OnlineMarks
import OnlineMetricMatching.PathAllocation.OfflineBlocks
import OnlineMetricMatching.PathAllocation.OfflineRearrange

/-!
# Online marks on numbered copies

`onlineMarker` receives the auxiliary assignments in newest-first order. It uses
the given numbering of labels and the integer `markParameter`. The spending scan
runs in chronological order, with the exact translation in `onlineMarker_chronological`.
`onlineMarker_markBounds` supplies the two estimates for this marker.
-/

@[expose] public section
namespace OnlineMetricMatching.PathAllocation.TwoPass

open Finset Function

/-- The integer used for the scale of the marking procedure. -/
def markParameter (k : ℕ) : ℕ := 10 + Nat.clog 2 (k ^ 2)

/-- The real scale in the two-pass estimates is an exact integer calculation. -/
theorem K₀_eq_clog (k : ℕ) : K₀ k = 10 + (Nat.clog 2 (k ^ 2) : ℝ) := by
  have h := Real.natCeil_logb_natCast 2 (k ^ 2)
  rw [Nat.cast_pow, Real.logb_pow, Nat.cast_ofNat] at h
  unfold K₀
  rw [h]

/-- Casting the integer parameter gives the analytic scale. -/
theorem markParameter_cast (k : ℕ) : (markParameter k : ℝ) = K₀ k := by
  rw [K₀_eq_clog, markParameter, Nat.cast_add, Nat.cast_ofNat]

variable {X S : Type} [MetricSpace X] {n k : ℕ} {C : ℝ}

/-- Reversal changes neither the comparison cost nor the auxiliary cost. -/
theorem cost_rev (v : S → X) (x : Fin n → X) (a : Fin n → S) :
    cost v (x ∘ Fin.rev) (a ∘ Fin.rev) = cost v x a :=
  Equiv.sum_comp Fin.revPerm (lengths v x a)

/-- The heavy filter reverses together with its lengths and thresholds. -/
theorem exceptional_rev (k : ℕ) (d r : Fin n → ℝ) :
    exceptional k (d ∘ Fin.rev) (r ∘ Fin.rev) = exceptional k d r := by
  unfold exceptional
  rw [sum_filter, sum_filter]
  exact Equiv.sum_comp Fin.revPerm (fun i ↦ if K₀ k ^ 18 * r i < d i then d i else 0)

variable [Fintype S] [Nonempty X]

/-- Compute the marks from a numbering of the auxiliary labels. Each label is
converted to its index before the scan, and sites are read by inverse indexing. -/
noncomputable def onlineMarker (k : ℕ) (v : S → X) (f : S ≃ Fin (Fintype.card S)) :
    Marker X S where
  marks x a := newestScale k (markParameter k) (markTop k) (v ∘ f.symm) x (f ∘ a)
  past x y a _ := onlineScale_past k (markParameter k) (markTop k)
    (v ∘ f.symm) x (f ∘ Fin.tail a) y (f ∘ a) rfl

/-- The newest-first vector supplied to service, with the real scale restored. -/
theorem onlineMarker_marks (k : ℕ) (v : S → X) (f : S ≃ Fin (Fintype.card S))
    (x : Fin n → X) (a : Fin n → S) :
    (onlineMarker k v f).marks x a =
      newestScale k (K₀ k) (markTop k) (v ∘ f.symm) x (f ∘ a) := by
  simp only [onlineMarker, markParameter_cast]

/-- Reading the marker output in chronological order recovers the online scan. -/
theorem onlineMarker_chronological (k : ℕ) (v : S → X) (f : S ≃ Fin (Fintype.card S))
    (x : Fin n → X) (a : Fin n → S) :
    (onlineMarker k v f).marks x a ∘ Fin.rev =
      onlineScale k (K₀ k) (markTop k) (v ∘ f.symm) (x ∘ Fin.rev) (f ∘ a ∘ Fin.rev) := by
  rw [onlineMarker_marks]
  funext i
  simp [newestScale, comp_assoc]

-- Full injections enumerate the same labels, so the comparison is a
-- permutation of the auxiliary assignment even at repeated sites.
omit [Nonempty X] in
private theorem comparison (v : S → X) (hm : 1 ≤ Fintype.card S)
    (hmk : Fintype.card S ≤ k) (g : Geometry X k) (hC : 4 ≤ C)
    (x : Fin (Fintype.card S) → X) (a b : Fin (Fintype.card S) → S)
    (ha : Injective a) (hb : Injective b)
    {B : Fin (markTop k + 1) → Fin (Fintype.card S) → Finset (Fin (Fintype.card S))}
    {r : Fin (Fintype.card S) → ℝ}
    (marks : OnlineMarks x (lengths v x a) k (K₀ k) (markTop k) B r) :
    ∃ c, Injective c ∧ cost v x c ≤ C * cost v x b ∧
      exceptional k (lengths v x c) r ≤ C / K₀ k ^ 3 * cost v x b := by
  let A := Equiv.ofBijective a ((Fintype.bijective_iff_injective_and_card a).mpr
    ⟨ha, Fintype.card_fin _⟩)
  let E := Equiv.ofBijective b ((Fintype.bijective_iff_injective_and_card b).mpr
    ⟨hb, Fintype.card_fin _⟩)
  let π := E.trans A.symm
  have hπ (i) : a (π i) = b i := A.apply_symm_apply (E i)
  have hl : ∀ i, lengths v x a i = dist (x i) ((v ∘ a) i) := fun _ ↦ rfl
  obtain ⟨cert⟩ := OfflineMarks.certificate_exists π marks hmk hl g le_rfl
  have hK : 3 ≤ K₀ k := by
    rw [K₀_eq_clog]
    linarith [Nat.cast_nonneg (α := ℝ) (Nat.clog 2 (k ^ 2))]
  have hD : (markTop k + 2 : ℝ) ≤ 8 * K₀ k := by
    linarith [markTop_count k (K₀ k) (hm.trans hmk) (K₀_eq_clog k).ge]
  obtain ⟨q, total, heavy⟩ := cert.rearrange marks hK hD hl
  have hc : (∑ i, dist (x i) ((v ∘ a) (π i))) = cost v x b := by
    simp only [comp_apply, hπ, cost]
  rw [hc] at total heavy
  refine ⟨a ∘ q, ha.comp q.injective, total.trans (mul_le_mul_of_nonneg_right hC cost_nonneg),
    heavy.trans ?_⟩
  rw [inv_pow, ← div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hC (by positivity)) cost_nonneg

/-- On a nonempty normalized component, the numbered online marker satisfies
both service estimates for every common constant at least four. -/
theorem onlineMarker_markBounds (v : S → X) (f : S ≃ Fin (Fintype.card S))
    (hm : 1 ≤ Fintype.card S) (hmk : Fintype.card S ≤ k)
    (g : Geometry X k) (hC : 4 ≤ C) :
    MarkBounds k C v (onlineMarker k v f) := by
  intro x a ha
  let r := (onlineMarker k v f).marks x a
  have upper (u w : X) : dist u w ≤ (k : ℝ) ^ 2 := by
    obtain e | ne := eq_or_ne u w
    · rw [e, dist_self]
      positivity
    exact (g u w ne).2
  obtain ⟨marks, total⟩ := onlineMarks_bound k (K₀ k) (v ∘ f.symm) (x ∘ Fin.rev)
    (f ∘ a ∘ Fin.rev) hm hmk le_rfl (K₀_eq_clog k).ge upper
  rw [← onlineMarker_chronological] at marks total
  have hl : auxLengths (v ∘ f.symm) (x ∘ Fin.rev) (f ∘ a ∘ Fin.rev) =
      lengths v (x ∘ Fin.rev) (a ∘ Fin.rev) := by
    funext i
    simp [auxLengths, lengths]
  rw [hl] at marks
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have lo := marks.floor i.rev
    have hi := marks.upper i.rev
    simpa only [comp_apply, Fin.rev_rev, one_div] using And.intro lo hi
  · have hc : (∑ i, dist ((x ∘ Fin.rev) i) ((v ∘ f.symm) ((f ∘ a ∘ Fin.rev) i))) =
        cost v x a := by
      simpa only [cost, comp_apply, Equiv.symm_apply_apply] using cost_rev v x a
    have hr : (∑ i, (r ∘ Fin.rev) i) = ∑ i, r i := Equiv.sum_comp Fin.revPerm r
    rw [hr, hc, inv_pow, ← div_eq_mul_inv] at total
    have hk : 0 < K₀ k := by rw [K₀_eq_clog]; positivity
    exact total.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by linarith : (2 : ℝ) ≤ C) (by positivity)) cost_nonneg))
  · intro b hb
    obtain ⟨c, inj, bound, heavy⟩ := comparison v hm hmk g hC (x ∘ Fin.rev) (a ∘ Fin.rev)
      (b ∘ Fin.rev) (ha.comp Fin.rev_injective) (hb.comp Fin.rev_injective) marks
    rw [cost_rev v x b] at bound heavy
    have revc : (c ∘ Fin.rev) ∘ Fin.rev = c := by funext i; simp
    refine ⟨c ∘ Fin.rev, inj.comp Fin.rev_injective, ?_, ?_⟩
    · rw [← cost_rev v x (c ∘ Fin.rev), revc]
      exact bound
    · rw [← exceptional_rev]
      change exceptional k (lengths v (x ∘ Fin.rev) ((c ∘ Fin.rev) ∘ Fin.rev))
        (r ∘ Fin.rev) ≤ _
      rw [revc]
      exact heavy

end OnlineMetricMatching.PathAllocation.TwoPass
