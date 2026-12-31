module

public import OnlineMetricMatching.RunningTime.ReplayCommands.Service

/-!
# One representative visit

The loop visits each copy, calling the policy only at the least
label of a component. Each visit establishes the replay answers for
all rows whose representative has been visited and preserves earlier
components. This proof uses the original local rule without a tie
agreement hypothesis.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.Doubling
open Finset Function

open RAM Cmd Paths.Code
variable {k n T : ℕ} {p : Ports k T} {L : Layout} {h g : Heap}
open Code
attribute [local simp] Heap.set Heap.put Heap.real Heap.store
variable {X : Type} [MetricSpace X] {v : Fin k → X}
    {d a B : ℕ} {s₀ s t : State} {ω : Tape T} {policy : Cmd} {f : Family v}
    {b : Budgets v} {c : Local.Part X b.val} {e : Numbering v c} {x : Fin n → X}
open Local
open scoped Classical

def serveTime (L : Layout) (k B : ℕ) :=
  1+localCopyTime L k+(1+requestTime L k+dispatchTime L k B)

structure Served (h t : Heap) (x : Fin n → X) (b : Budgets v) (j : Fin k)
    (answers : Fin n → Fin k) : Prop where
  here : ∀ i, label b.val (x i) = label b.val (v j) → t.N 73 i.rev.val = (answers i).val
  other : ∀ i, label b.val (x i) ≠ label b.val (v j) → t.N 73 i.rev.val = h.N 73 i.rev.val

lemma serve_spec [Finite X] (va : Vecs (blocks k d a s₀) k h) (hw : k*k ≤ (k+1)^a)
    (boot : Boot k d a p.tape s₀ h) (hv : Surjective v) (hm : Global h v)
    (hx : Projected h v x) (hn : n ≤ Fintype.card (Fin k)) (hb : opt v x ≤ b.val)
    (hp : PolicySpec p policy f d a B) (hf : ZeroOrder f)
    (hh : h.r 64 = b.val) (hl : h.n 68 = n) (hroot : Names h (root v b.val))
    (j : Fin k) (hj : h.n 80 = j.val) (he : root v b.val j = j) :
    Runs p (blocks k d a s₀) (serveComponent policy) h (serveTime (blocks k d a s₀) k B)
      (fun t ↦ Frame h t visitReg visitSlot ∧ Served h t x b j (play (f b) x hn hb)) := by
  have hk : n ≤ k := by simpa using hn
  let c := label b.val (v j)
  let e : Numbering v c := (monoEquivOfFin (Index v c) rfl).symm
  have hpos : 0 < Fintype.card (Index v c) := Fintype.card_pos_iff.mpr ⟨⟨j,rfl⟩⟩
  have hlen := fits hn hb c
  have hH := current_nonneg b
  unfold serveComponent serveTime
  apply (localCopies_spec va hv hH hroot j hj he e).seq
  rintro r ⟨fr,hc⟩
  have vr := va.count fr (Or.inl rfl)
  have hr : Names r (root v b.val) := fun i ↦ by rw [fr.N _ (by unfold copySlots; omega),hroot]
  have hxr : Projected r v x := by
    intro i
    rw [fr.N 69 (by unfold copySlots; omega)]
    exact hx i
  apply (localRequests_spec vr hv hH hr j ((fr.n _ (by unfold countReg loopReg; omega)).trans hj)
    he e hc hxr ((fr.n _ (by unfold countReg loopReg; omega)).trans hl) hk
    (hlen.trans (size_le v c))).seq
  rintro t ⟨ft,ht⟩
  have vt := vr.count ft (Or.inr rfl)
  have ct := hc.move ft (by unfold countReg loopReg; omega)
    (by unfold requestSlots; omega) (by unfold requestSlots; omega)
  have g : Frame h t visitReg (fun i ↦ 83 ≤ i ∧ i ≤ 86) := by
    refine (fr.widen ?_ ?_).trans (ft.widen ?_ ?_)
    all_goals simp only [countReg,visitReg,callReg,loopReg,policyReg,copySlots,requestSlots]; intros; omega
  have bt := boot.move g (by unfold visitReg callReg loopReg policyReg; intros; omega)
    (by unfold visitReg callReg loopReg policyReg; omega)
  have mt : Global t v := fun i l ↦ by rw [g.R _ (by omega),hm]
  have hh' := (g.r 64 (by unfold visitReg callReg loopReg policyReg; omega)).trans hh
  apply (dispatch_spec vt hw bt mt ct ht hp hf hpos hlen hh' hk).post
  rintro w ⟨fw,hs⟩
  refine ⟨(g.widen (fun _ e ↦ e) (by unfold visitSlot; intros; omega)).trans fw,?_,
    fun i hi ↦ (hs.outside i hi).trans (congrFun (g.N 73 (by omega)) _)⟩
  intro i hi
  obtain ⟨l,hl⟩ := (Slice.occurs c (label b.val ∘ x) i).mpr hi
  change (rows x c).atPos l = i at hl
  rw [← hl,play_eq]
  exact hs.inside l

def Finished (x : Fin n → X) (b : Budgets v) (answers : Fin n → Fin k) (z : ℕ) (t : Heap) :=
  ∀ (i : Fin n) (l : Fin k), v l = x i → (root v b.val l).val < z →
    t.N 73 i.rev.val = (answers i).val

def visitTime (L : Layout) (k B : ℕ) := 1+L.charge+(1+(1+serveTime L k B))

lemma visit_spec [Finite X] (va : Vecs (blocks k d a s₀) k h) (hw : k*k ≤ (k+1)^a)
    (boot : Boot k d a p.tape s₀ h) (hv : Surjective v) (hm : Global h v)
    (hx : Projected h v x) (hn : n ≤ Fintype.card (Fin k)) (hb : opt v x ≤ b.val)
    (hp : PolicySpec p policy f d a B) (hf : ZeroOrder f)
    (hh : h.r 64 = b.val) (hl : h.n 68 = n) (hroot : Names h (root v b.val))
    (j : Fin k) (hj : h.n 80 = j.val) (hprev : Finished x b (play (f b) x hn hb) j.val h) :
    Runs p (blocks k d a s₀) (visitComponent policy) h (visitTime (blocks k d a s₀) k B)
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
  have h80 : r.n 80 = j.val := by simp [r,hj]
  have h89 : r.n 89 = (root v b.val j).val := by simp [r]
  have hH := current_nonneg b
  unfold visitComponent visitTime
  refine Step.seq (Step.get (by decide) ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
    ⟨va.active _ (by unfold uses; omega),va.base _ (by unfold uses; omega),va.zero,
      hj,j.isLt.trans_le va.space⟩ (hroot j)) ?_
  apply equal_spec ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ (by unfold serveTime; omega)
  · intro hyes
    have hself : root v b.val j = j := Fin.ext (h89.symm.trans (hyes.trans h80))
    apply (serve_spec vr hw br hv hm hx hn hb hp hf hh (by simp [r,hl]) hroot j h80 hself).post
    rintro t ⟨ft,ht⟩
    refine ⟨fr.trans ft,?_⟩
    intro i l he hlt
    by_cases hmem : label b.val (x i) = label b.val (v j)
    · exact ht.here i hmem
    have hd : (root v b.val l).val ≠ j.val := by
      intro h
      apply hmem
      rw [← he,← root_eq hv hH,hself]
      exact Fin.ext h
    exact (ht.other i hmem).trans (hprev i l he (by omega))
  intro hno
  refine ⟨fr,?_⟩
  intro i l he hlt
  have hd : (root v b.val l).val ≠ j.val := by
    intro hu
    have e : root v b.val l = j := Fin.ext hu
    have eq : root v b.val j = root v b.val l :=
      (root_eq hv hH _ _).mpr (by rw [← e]; exact root_in v b.val l)
    exact hno (h89.trans ((congrArg Fin.val (eq.trans e)).trans h80.symm))
  exact hprev i l he (by omega)

end OnlineMetricMatching.RunningTime.Doubling
