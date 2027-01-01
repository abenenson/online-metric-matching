module

public import OnlineMetricMatching.PathAllocation.Audit.History.BitGrid
public import OnlineMetricMatching.PathAllocation.Audit.Driver.BitServiceData

/-!
# Checking the scaling instructions on one phase grid

`BitGrid.Grid.scaleOK` checks the two divisions once at matrix entry. Each
iteration then recovers the two global indices of the distance in register 91.
Only the multiplication arm of `normalizeCmd` uses the product certificate.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.BitGrid.Grid

open Function RunningTime RunningTime.Doubling RunningTime.Doubling.Code Local
open RunningTime.RAM Cmd Paths.Code BitAudit
open scoped Classical

attribute [local simp] Heap.set Heap.put Heap.real Heap.store

variable {k T q L M W : ℕ} {p : Ports k T} {A : Layout} {h : Heap}
variable {X : Type} [MetricSpace X] {v : Fin k → X} {H : ℝ}
variable {c : Local.Part X H} {e : Numbering v c}
variable (g : Grid p q L M W) (phase : PhaseGrid q L v H)

include phase

/-- The distance test and flooring arms require no assumption on the sign of H. -/
theorem normalize (a : Factors h k H) (hd : ∃ i j, h.r 91 = dist (v i) (v j)) :
    g.spec.Runs A normalizeCmd h 3 (fun t ↦ Frame h t (· = 91) noArray ∧
      t.n 91 = h.n 91 ∧ t.r 91 = scaled k H (h.r 91)) := by
  unfold normalizeCmd
  change g.spec.Runs A _ _ (1+(1+1)) _
  apply Spec.Runs.ifR (by decide) (by decide)
  · intro he
    rw [a.zero] at he
    exact (Spec.Step.nop.done ⟨Frame.refl _, rfl, by simp [scaled, he]⟩).weaken (by decide)
  intro he
  rw [a.zero] at he
  apply Spec.Runs.ifR (by decide) (by decide)
  · intro hl
    rw [a.unit] at hl
    refine Spec.Step.done (Spec.Step.copyR (by decide) (by decide))
      ⟨Frame.real (Frame.refl _) (by rfl) _, rfl, by simp [scaled, he, hl, a.one]⟩
  intro hl
  rw [a.unit] at hl
  obtain ⟨i, j, hij⟩ := hd
  have hx : OnGrid q L (h.r 91 * h.r 92) := by
    rw [hij, a.mult]
    exact phase.scaled i j
  refine Spec.Step.done (g.mul (by decide) (by decide) (by decide) hx)
    ⟨Frame.real (Frame.refl _) (by rfl) _, rfl, by simp [scaled, he, hl, a.mult]⟩

/-- Read a global distance, normalize it and store the resulting local cost. -/
theorem entry (a : Vecs A k h) (hw : k*k ≤ A.width) (hm : Global h v)
    (hc : Copies h e) (hf : Factors h k H) (i j : LocalId v c)
    (hi : h.n 89 = i.val) (hj : h.n 90 = j.val) (hg : h.n 91 = (globalNum e i).val) :
    g.spec.Runs A scaleEntry h (scaleTime A)
      (fun t ↦ Frame h t scaleReg (Single 87) ∧ Factors t k H ∧ t.n 91 = h.n 91 ∧
        t.R 87 = update (h.R 87) (offset i j) (localCost e i j)) := by
  let u := h.set 92 (globalNum e j).val
  let y := h.R 70 (offset (globalNum e i) (globalNum e j))
  let r := u.real 91 y
  have f : Frame h u scaleReg (Single 87) := (Frame.refl _).set (Or.inr rfl) _
  have fr : Frame h r scaleReg (Single 87) := f.real (Or.inl rfl) _
  have d := a.narrow f (by unfold scaleReg loopReg; intros; omega)
  have hr : Factors r k H := by
    constructor <;> simp [r, u, hf.mult, hf.unit, hf.one, hf.zero]
  have hd : ∃ l m, r.r 91 = dist (v l) (v m) :=
    ⟨globalNum e i, globalNum e j, by
      simpa [r, y, offset] using hm (globalNum e i) (globalNum e j)⟩
  have hl := j.isLt.trans_le (size_le v c)
  unfold scaleEntry scaleTime
  refine Spec.Step.seq (Spec.Step.get (by decide) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
      ⟨a.active _ (by unfold uses; omega), a.base _ (by unfold uses; omega), a.zero,
        hj, hl.trans_le a.space⟩ (hc.2 j).1) <|
    Spec.Step.seq (Spec.Step.readR (by decide) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
      (d.matrix hw (i := globalNum e i) (j := globalNum e j) (by simp [u, hg]) (by simp [u]))) <|
    Spec.Runs.seq (g.normalize phase hr hd) ?_
  rintro t ⟨ft, ht, he⟩
  have fg := fr.trans (ft.widen (fun _ h ↦ Or.inl h) (fun _ h ↦ h.elim))
  have b := a.narrow fg (by unfold scaleReg loopReg; intros; omega)
  have ha : Access A t 87 81 89 90 (offset i j) := by
    refine ⟨b.active _ (by unfold uses; omega), b.base _ (by unfold uses; omega), ?_, ?_, ?_⟩
    · rw [fg.n 89 (by unfold scaleReg; omega), fg.n 90 (by unfold scaleReg; omega),
        fg.n 81 (by unfold scaleReg; omega), hi, hj, hc.1]; rfl
    · rw [fg.n 89 (by unfold scaleReg; omega), hi]
      exact (i.isLt.trans_le (size_le v c)).le.trans a.space
    exact (offset_lt i j).trans_le ((Nat.mul_le_mul (size_le v c) (size_le v c)).trans hw)
  refine Spec.Step.done (Spec.Step.writeR (by decide) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ha) ?_
  have hv : t.r 91 = localCost e i j := by simpa [r, y, offset, hm _ _, localCost] using he
  refine ⟨fg.store (by rfl) _ _, ?_, ht.trans (by simp), ?_⟩
  · exact ⟨(ft.r 92 (by decide)).trans hr.mult, (ft.r 93 (by decide)).trans hr.unit,
      (ft.r 94 (by decide)).trans hr.one, (ft.r 95 (by decide)).trans hr.zero⟩
  simp [hv, ft.R 87 id]

/-- Fill the current row while preserving all earlier rows and the scale factors. -/
theorem row (a : Vecs A k h) (hw : k*k ≤ A.width) (hm : Global h v)
    (hc : Copies h e) (hf : Factors h k H) (i : LocalId v c)
    (hi : h.n 89 = i.val) :
    g.spec.Runs A (seq (Paths.Code.get 91 83 89) (each 90 81 scaleEntry)) h (rowCharge A k)
      (fun t ↦ Frame h t subReg (Single 87) ∧ Factors t k H ∧
        (∀ j, t.R 87 (offset i j) = localCost e i j) ∧
        ∀ l : LocalId v c, l < i → ∀ j, t.R 87 (offset l j) = h.R 87 (offset l j)) := by
  let I := fun z t ↦ Frame h t subReg (Single 87) ∧ Factors t k H ∧
    t.n 90 = z ∧ t.n 91 = (globalNum e i).val ∧
    (∀ j : LocalId v c, j.val < z → t.R 87 (offset i j) = localCost e i j) ∧
    ∀ l : LocalId v c, l < i → ∀ j, t.R 87 (offset l j) = h.R 87 (offset l j)
  unfold rowCharge
  refine Spec.Step.seq (Spec.Step.get (by decide) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    (a.at89 (by unfold uses; omega) hi (i.isLt.trans_le (size_le v c))) (hc.2 i).1) ?_
  apply Spec.Runs.weaken _ (eachTime_mono (size_le v c) le_rfl)
  apply Spec.Runs.eachBound I _ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)
    (by simp [hc.1])
  · refine ⟨Frame.set (Frame.set (Frame.refl _) (by unfold subReg; omega) _)
      (by unfold subReg; omega) _, ⟨hf.mult, hf.unit, hf.one, hf.zero⟩,
      by simp, by simp, by simp, fun _ _ _ ↦ rfl⟩
  · rintro z hz r ⟨f, fr, hr, hg, he, hp⟩
    have d := a.narrow f (by unfold subReg loopReg; intros; omega)
    have m : Global r v := fun u l ↦ by rw [f.R _ (by unfold Single; omega), hm]
    let j : LocalId v c := ⟨z, hz⟩
    apply (g.entry phase d hw m (hc.narrow f (by unfold subReg; omega))
      fr i j ((f.n _ (by unfold subReg; omega)).trans hi) hr hg).post
    rintro t ⟨fg, ft, ht, hu⟩
    have f' := f.trans (fg.widen (by unfold scaleReg subReg; intros; omega) (fun _ h ↦ h))
    refine ⟨f'.set (by unfold subReg; omega) _, ⟨ft.mult, ft.unit, ft.one, ft.zero⟩,
      by simp [fg.n 90 (by unfold scaleReg; omega), hr], by simp [ht, hg], ?_, ?_⟩
    · intro u hl
      change t.R 87 _ = _
      rw [hu]
      by_cases hh : u = j
      · rw [hh, update_self]
      have hn : u.val ≠ z := fun eq ↦ hh (Fin.ext eq)
      have hu' : offset i u ≠ offset i j := fun h ↦ hn (Nat.add_left_cancel h)
      rw [update_of_ne hu', he u (by omega)]
    intro l hl u
    change t.R 87 _ = _
    rw [hu, update_of_ne (offset_order hl j u).ne, hp l hl]
  rintro t ⟨f, ft, _, _, he, hp⟩
  exact ⟨f, ft, fun j ↦ he j j.isLt, hp⟩

/-- A single phase grid suffices for the complete positive-budget scaling command. -/
theorem scaleOK : ScaleOK g.spec v H := by
  intro A h c e a hw hm hc hh hH hk h1 h0
  have hn : (k : ℝ) ≠ 0 := by positivity
  let t := (((h.real 94 (h.n 3)).real 92 (h.n 2)).real 93 (h.r 64 / h.n 2)).real 92
    (h.n 2 / h.r 64)
  have f : Frame h t loopReg (Single 87) := by
    refine Frame.real (Frame.real (Frame.real (Frame.real (Frame.refl _) ?_ _) ?_ _) ?_ _) ?_ _
    all_goals unfold loopReg; omega
  have u : Factors t k H := by constructor <;> simp [t, a.size, hh, h1, h0]
  let I := fun z r ↦ Frame h r loopReg (Single 87) ∧ Factors r k H ∧ r.n 89 = z ∧
    ∀ i : LocalId v c, i.val < z → ∀ j, r.R 87 (offset i j) = localCost e i j
  unfold scaleMatrix matrixTime
  refine Spec.Step.seq (Spec.Step.cast (by decide) ⟨by decide, by decide⟩) <|
    Spec.Step.seq (Spec.Step.cast (by decide) ⟨by decide, by decide⟩) <|
    Spec.Step.seq (g.div (by decide) (by decide) (by decide) (by simp [a.size, hn])
      (by simpa [a.size, hh] using phase.divK)) <|
    Spec.Step.seq (g.div (by decide) (by decide) (by decide) (by simp [hh, hH.ne'])
      (by simpa [a.size, hh] using phase.scale)) ?_
  apply Spec.Runs.weaken _ (eachTime_mono (size_le v c) le_rfl)
  apply Spec.Runs.eachBound I _ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)
    (show t.n 81 = _ from hc.1)
  · exact ⟨f.set (by unfold loopReg; omega) _, ⟨u.mult, u.unit, u.one, u.zero⟩, by simp, by simp⟩
  · rintro z hz r ⟨frow, fr, hr, he⟩
    have m : Global r v := fun i j ↦ by rw [frow.R _ (by unfold Single; omega), hm]
    let i : LocalId v c := ⟨z, hz⟩
    apply (g.row phase (a.move frow) hw m
      (hc.narrow frow (by unfold loopReg; omega)) fr i hr).post
    rintro w ⟨fw, ft, hv, hp⟩
    refine ⟨(frow.trans (fw.widen (by unfold subReg loopReg; intros; omega) (fun _ hh ↦ hh))).set
      (by unfold loopReg; omega) _, ⟨ft.mult, ft.unit, ft.one, ft.zero⟩,
      by simp [fw.n 89 (by unfold subReg; omega), hr], ?_⟩
    intro l hl j
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hl) with h'|h'
    · rw [show l = i from Fin.ext h']
      exact hv j
    exact (hp l h' j).trans (he l h' j)
  rintro t ⟨ft, _, _, ht⟩
  exact ⟨ft, fun i ↦ ht i i.isLt⟩

end OnlineMetricMatching.PathAllocation.BitGrid.Grid
