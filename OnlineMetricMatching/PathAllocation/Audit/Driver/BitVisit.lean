module

public import OnlineMetricMatching.PathAllocation.Audit.Driver.BitService
public import OnlineMetricMatching.RunningTime.ReplayCommands.Replay

/-!
# Checked component replay

`serve_spec` checks the local tables before dispatch. `visit_spec` checks the
representative test, including skipped copies. `replay_loop` visits every copy,
and `components_spec` includes label propagation at the current budget.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.BitVisit

open Function RunningTime RunningTime.RAM RunningTime.Doubling RunningTime.Doubling.Code
open Paths.Code Local BitAudit
open scoped Classical

attribute [local simp] Heap.set

variable {k n T : ℕ} {p : Ports k T} {C : Spec p} {h : Heap}
    {X : Type} [MetricSpace X] {v : Fin k → X}
    {d a B : ℕ} {s₀ : State} {policy : Cmd} {f : Doubling.Family v}
    {b : Budgets v} {x : Fin n → X}

private lemma copies_plain : BitTrace.AllOps Plain localCopies := by decide

private lemma requests_plain : BitTrace.AllOps Plain localRequests := by decide

private lemma labels_plain : BitTrace.AllOps Plain labelCopies := by decide

private lemma equal_spec {i j : ℕ} {L : Layout} {body : Cmd} {Q : Heap → Prop}
    (hi : Reg i) (hj : Reg j) (hb : 1 ≤ B)
    (yes : h.n i = h.n j → C.Runs L body h B Q) (no : h.n i ≠ h.n j → Q h) :
    C.Runs L (Doubling.Code.equal i j body) h (1+(1+B)) Q := by
  apply Spec.Runs.ifN hi.lt hi.ne hj.lt hj.ne
  · intro h1
    apply Spec.Runs.ifN hj.lt hj.ne hi.lt hi.ne
    · exact fun h2 ↦ yes (le_antisymm h1 h2)
    intro h2
    exact (Spec.Step.nop.done (no (by omega))).weaken hb
  intro h1
  exact (Spec.Step.nop.done (no (by omega))).weaken (by omega)

/-- Fill both local buffers, then audit the dispatch at the representative. -/
lemma serve_spec [Finite X] (va : Vecs (blocks k d a s₀) k h) (hw : k*k ≤ (k+1)^a)
    (boot : Boot k d a p.tape s₀ h) (hv : Surjective v) (hm : Global h v)
    (hx : Projected h v x) (hn : n ≤ Fintype.card (Fin k)) (hb : opt v x ≤ b.val)
    (hp : PolicySpec p policy f d a B) (hf : ZeroOrder f)
    (hh : h.r 64 = b.val) (hl : h.n 68 = n) (hroot : Names h (root v b.val))
    (j : Fin k) (hj : h.n 80 = j.val) (he : root v b.val j = j)
    (ha : PolicyOK C v policy d a) (hs : ScaleOK C v b.val) :
    C.Runs (blocks k d a s₀) (serveComponent policy) h (serveTime (blocks k d a s₀) k B)
      (fun t ↦ Frame h t visitReg visitSlot ∧ Served h t x b j (play (f b) x hn hb)) := by
  have hk : n ≤ k := by simpa using hn
  let c := label b.val (v j)
  let e : Numbering v c := (monoEquivOfFin (Index v c) rfl).symm
  have hpos : 0 < Fintype.card (Index v c) := Fintype.card_pos_iff.mpr ⟨⟨j, rfl⟩⟩
  have hlen := fits hn hb c
  have hH := current_nonneg b
  unfold serveComponent serveTime
  apply Spec.Runs.seq (Spec.Runs.of_plain (localCopies_spec va hv hH hroot j hj he e) copies_plain)
  rintro r ⟨fr, hc⟩
  have vr := va.count fr (Or.inl rfl)
  have hr : Names r (root v b.val) := fun i ↦ by rw [fr.N _ (by unfold copySlots; omega), hroot]
  have hxr : Projected r v x := by
    intro i
    rw [fr.N 69 (by unfold copySlots; omega)]
    exact hx i
  apply Spec.Runs.seq (Spec.Runs.of_plain (localRequests_spec vr hv hH hr j
    ((fr.n _ (by unfold countReg loopReg; omega)).trans hj)
    he e hc hxr ((fr.n _ (by unfold countReg loopReg; omega)).trans hl) hk
    (hlen.trans (size_le v c))) requests_plain)
  rintro t ⟨ft, ht⟩
  have vt := vr.count ft (Or.inr rfl)
  have ct := hc.move ft (by unfold countReg loopReg; omega)
    (by unfold requestSlots; omega) (by unfold requestSlots; omega)
  have g : Frame h t visitReg (fun i ↦ 83 ≤ i ∧ i ≤ 86) := by
    refine (fr.widen ?_ ?_).trans (ft.widen ?_ ?_)
    all_goals
      simp only [countReg, visitReg, callReg, loopReg, policyReg, copySlots, requestSlots]
      intros
      omega
  have bt := boot.move g (by unfold visitReg callReg loopReg policyReg; intros; omega)
    (by unfold visitReg callReg loopReg policyReg; omega)
  have mt : Global t v := fun i l ↦ by rw [g.R _ (by omega), hm]
  have hh' := (g.r 64 (by unfold visitReg callReg loopReg policyReg; omega)).trans hh
  apply (BitService.dispatch_spec vt hw bt mt ct ht hp hf hpos hlen hh' hk ha hs).post
  rintro w ⟨fw, out⟩
  refine ⟨(g.widen (fun _ e ↦ e) (by unfold visitSlot; intros; omega)).trans fw, ?_,
    fun i hi ↦ (out.outside i hi).trans (congrFun (g.N 73 (by omega)) _)⟩
  intro i hi
  obtain ⟨l, hl⟩ := (Slice.occurs c (label b.val ∘ x) i).mpr hi
  change (rows x c).atPos l = i at hl
  rw [← hl, play_eq]
  exact out.inside l

/-- Advance the finished prefix by one, calling service exactly at roots. -/
lemma visit_spec [Finite X] (va : Vecs (blocks k d a s₀) k h) (hw : k*k ≤ (k+1)^a)
    (boot : Boot k d a p.tape s₀ h) (hv : Surjective v) (hm : Global h v)
    (hx : Projected h v x) (hn : n ≤ Fintype.card (Fin k)) (hb : opt v x ≤ b.val)
    (hp : PolicySpec p policy f d a B) (hf : ZeroOrder f)
    (hh : h.r 64 = b.val) (hl : h.n 68 = n) (hroot : Names h (root v b.val))
    (j : Fin k) (hj : h.n 80 = j.val) (hprev : Finished x b (play (f b) x hn hb) j.val h)
    (ha : PolicyOK C v policy d a) (hs : ScaleOK C v b.val) :
    C.Runs (blocks k d a s₀) (visitComponent policy) h (visitTime (blocks k d a s₀) k B)
      (fun t ↦ Frame h t visitReg visitSlot ∧ Finished x b (play (f b) x hn hb) (j.val+1) t) := by
  let r := h.set 89 (root v b.val j).val
  have fr : Frame h r visitReg visitSlot :=
    (Frame.refl _).set (Or.inl (Or.inr (by unfold loopReg; omega))) _
  have vr : Vecs (blocks k d a s₀) k r :=
    va.frame fr (by unfold visitReg callReg loopReg policyReg; omega)
      (by unfold visitReg callReg loopReg policyReg; omega)
      (by unfold visitReg callReg loopReg policyReg uses; intros; omega)
  have br := boot.move fr (by unfold visitReg callReg loopReg policyReg; intros; omega)
    (by unfold visitReg callReg loopReg policyReg; omega)
  have h80 : r.n 80 = j.val := by simp [r, hj]
  have h89 : r.n 89 = (root v b.val j).val := by simp [r]
  have hH := current_nonneg b
  unfold visitComponent visitTime
  refine Spec.Step.seq (Spec.Step.get (by decide) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    ⟨va.active _ (by unfold uses; omega), va.base _ (by unfold uses; omega), va.zero,
      hj, j.isLt.trans_le va.space⟩ (hroot j)) ?_
  apply BitVisit.equal_spec ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    (by unfold serveTime; omega)
  · intro hyes
    have hself : root v b.val j = j := Fin.ext (h89.symm.trans (hyes.trans h80))
    apply (BitVisit.serve_spec vr hw br hv hm hx hn hb hp hf hh (by simp [r, hl]) hroot j h80
      hself ha hs).post
    rintro t ⟨ft, ht⟩
    refine ⟨fr.trans ft, ?_⟩
    intro i l he hlt
    by_cases hmem : label b.val (x i) = label b.val (v j)
    · exact ht.here i hmem
    have hd : (root v b.val l).val ≠ j.val := by
      intro h
      apply hmem
      rw [← he, ← root_eq hv hH, hself]
      exact Fin.ext h
    exact (ht.other i hmem).trans (hprev i l he (by omega))
  intro hno
  refine ⟨fr, ?_⟩
  intro i l he hlt
  have hd : (root v b.val l).val ≠ j.val := by
    intro hu
    have e : root v b.val l = j := Fin.ext hu
    have eq : root v b.val j = root v b.val l :=
      (root_eq hv hH _ _).mpr (by rw [← e]; exact root_in v b.val l)
    exact hno (h89.trans ((congrArg Fin.val (eq.trans e)).trans h80.symm))
  exact hprev i l he (by omega)

/-- Check the representative loop while retaining the replay frame and answer vector. -/
lemma replay_loop [Finite X] (va : Vecs (blocks k d a s₀) k h) (hw : k*k ≤ (k+1)^a)
    (boot : Boot k d a p.tape s₀ h) (hv : Surjective v) (hm : Global h v)
    (hx : Projected h v x) (hn : n ≤ Fintype.card (Fin k)) (hb : opt v x ≤ b.val)
    (hp : PolicySpec p policy f d a B) (hf : ZeroOrder f)
    (hh : h.r 64 = b.val) (hl : h.n 68 = n) (hroot : Names h (root v b.val))
    (ha : PolicyOK C v policy d a) (hs : ScaleOK C v b.val) :
    C.Runs (blocks k d a s₀) (each 80 2 (visitComponent policy)) h
      (eachTime k (visitTime (blocks k d a s₀) k B))
      (fun t ↦ Frame h t replayReg visitSlot ∧ Holds t 73 (play (f b) x hn hb)) := by
  let I := fun z r ↦ Frame h r replayReg visitSlot ∧ r.n 80 = z ∧
    Finished x b (play (f b) x hn hb) z r
  apply Spec.Runs.eachBound I _ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide) va.size
  · exact ⟨(Frame.refl _).set (Or.inl rfl) _, by simp, fun _ _ _ h ↦ (Nat.not_lt_zero _ h).elim⟩
  · rintro z hz r ⟨fr, hr, he⟩
    have clean (i : ℕ) (hi : 2 ≤ i) (hj : i ≤ 9 ∨ 31 ≤ i ∧ i < 80 ∨ 83 ≤ i ∧ i ≤ 88) :
        ¬replayReg i := by unfold replayReg visitReg callReg loopReg policyReg; omega
    have vr := va.frame fr (clean 2 (by decide) (by omega)) (clean 4 (by decide) (by omega))
      (by intro i hi; unfold uses at hi; apply clean <;> omega)
    have br := boot.move fr (fun j hi hj ↦ clean j hi (Or.inl hj)) (clean 31 (by decide) (by omega))
    have mr : Global r v := fun i l ↦ by rw [fr.R _ (by unfold visitSlot; omega), hm]
    have xr : Projected r v x := by
      intro i
      rw [fr.N 69 (by unfold visitSlot; omega)]
      exact hx i
    have rr : Names r (root v b.val) := fun i ↦ by rw [fr.N _ (by unfold visitSlot; omega), hroot]
    apply (BitVisit.visit_spec vr hw br hv mr xr hn hb hp hf
      ((fr.r 64 (clean _ (by decide) (by omega))).trans hh)
      ((fr.n 68 (clean _ (by decide) (by omega))).trans hl) rr ⟨z, hz⟩ hr he ha hs).post
    rintro t ⟨ft, ht⟩
    refine ⟨(fr.trans (ft.widen (fun _ h ↦ Or.inr h) (fun _ h ↦ h))).set (Or.inl rfl) _,
      by simp [ft.n 80 (by unfold visitReg callReg policyReg loopReg; omega), hr], ht⟩
  rintro t ⟨ft, _, ht⟩
  refine ⟨ft, ?_⟩
  intro i
  obtain ⟨l, he⟩ := hv (x i)
  exact ht i l he (root v b.val l).isLt

/-- Audit component replay with the scale contract at the current budget alone. -/
theorem components_spec [Finite X] (va : Vecs (blocks k d a s₀) k h) (hw : k*k ≤ (k+1)^a)
    (boot : Boot k d a p.tape s₀ h) (hv : Surjective v) (hm : Global h v)
    (hx : Projected h v x) (hn : n ≤ Fintype.card (Fin k))
    (hp : PolicySpec p policy f d a B) (hh : h.r 64 = Doubling.budget v x) (hl : h.n 68 = n)
    (ha : PolicyOK C v policy d a) (hs : ScaleOK C v (Doubling.budget v x)) :
    C.Runs (blocks k d a s₀) (componentsCmd policy) h (componentsTime (blocks k d a s₀) k B)
      (fun t ↦ Frame h t replayReg replaySlot ∧ Holds t 73 ((replay (ordered f)).play x hn)) := by
  unfold componentsCmd componentsTime
  apply Spec.Runs.seq (Spec.Runs.of_plain (labels_spec va hw hm hh) labels_plain)
  rintro r ⟨fr, hr⟩
  have br := boot.move fr (by unfold loopReg; intros; omega) (by unfold loopReg; omega)
  have mr : Global r v := fun i l ↦ by rw [fr.R _ (by unfold nameReg; omega), hm]
  have xr : Projected r v x := by
    intro i
    rw [fr.N 69 (by unfold nameReg; omega)]
    exact hx i
  apply (BitVisit.replay_loop (b := Doubling.current v x hn) (va.move fr) hw br hv mr xr hn
    (Doubling.le_budget v x hn) hp.ordered (zeroOrder_ordered f)
    ((fr.r 64 (by unfold loopReg; omega)).trans hh)
    ((fr.n 68 (by unfold loopReg; omega)).trans hl) hr ha hs).post
  rintro t ⟨ft, ht⟩
  refine ⟨?_, ht⟩
  exact (fr.widen (fun _ e ↦ Or.inr (Or.inl (Or.inr e))) (fun _ e ↦ Or.inl e)).trans
    (ft.widen (fun _ e ↦ e) (fun _ e ↦ Or.inr e))

end OnlineMetricMatching.PathAllocation.BitVisit
