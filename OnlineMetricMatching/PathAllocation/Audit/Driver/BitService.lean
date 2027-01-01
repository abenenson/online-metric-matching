module

public import OnlineMetricMatching.PathAllocation.Audit.Driver.BitServiceData

/-!
# Checked service of one component

`call_spec` checks the policy at the state furnished by the heap representation.
`service_spec` uses the two local contracts only on the positive branch.
`dispatch_spec` also checks the initial cast and the scatter back to global labels.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.BitService

open RunningTime RunningTime.RAM RunningTime.Doubling RunningTime.Doubling.Code
open Local BitAudit
open scoped Classical

variable {k n T : ℕ} {p : Ports k T} {C : Spec p} {h : Heap}
    {X : Type} [MetricSpace X] {v : Fin k → X}
    {d a B : ℕ} {s₀ : State} {policy : Cmd} {f : Doubling.Family v}
    {b : Budgets v} {c : Local.Part X b.val} {e : Numbering v c} {x : Fin n → X}

/-- The ordinary call and its audit use the same physical policy input. -/
lemma call_spec (va : Vecs (blocks k d a s₀) k h) (hw : k*k ≤ (k+1)^a)
    (boot : Boot k d a p.tape s₀ h) (hb : 0 < b.val) (hc : Copies h e)
    (hr : Requests h e x) (hm : Doubling.Matrix h e) (hp : PolicySpec p policy f d a B)
    (hpos : 0 < Fintype.card (Index v c)) (hn : (rows x c).len ≤ Fintype.card (Index v c))
    (ha : PolicyOK C v policy d a) :
    C.Runs (blocks k d a s₀) policy h B (fun t ↦ Frame h t policyReg (Single 88) ∧
      Answered t e ((f b c).run (input (Fin k) x c) hn)) := by
  apply Spec.Runs.of_audit (Doubling.call_spec va hw boot hb hc hr hm hp hpos hn)
  intro s r
  exact ha b hb c e hpos _ hn s (policy_input va hw boot hb hc hr hm (hn.trans (size_le v c)) r)

/-- Enumerate the answers at zero budget, or scale the matrix and call the policy. -/
lemma service_spec (va : Vecs (blocks k d a s₀) k h) (hw : k*k ≤ (k+1)^a)
    (boot : Boot k d a p.tape s₀ h) (hm : Global h v) (hc : Copies h e)
    (hr : Requests h e x) (hp : PolicySpec p policy f d a B) (hf : ZeroOrder f)
    (hpos : 0 < Fintype.card (Index v c)) (hn : (rows x c).len ≤ Fintype.card (Index v c))
    (hh : h.r 64 = b.val) (hz : h.r 95 = 0)
    (ha : PolicyOK C v policy d a) (hs : ScaleOK C v b.val) :
    C.Runs (blocks k d a s₀) (service policy) h (serviceTime (blocks k d a s₀) k B)
      (fun t ↦ Frame h t callReg callSlot ∧ Answered t e ((f b c).run (input (Fin k) x c) hn)) := by
  unfold serviceTime service
  apply Spec.Runs.ifR (by decide) (by decide)
  · intro hb
    rw [hh, hz] at hb
    apply Spec.Runs.weaken _ (Nat.le_add_right _ _)
    exact Spec.Runs.of_plain (zero_service va hr hf (le_antisymm hb (current_nonneg b)) hn)
      (by decide)
  intro hb
  rw [hh, hz] at hb
  have hH := lt_of_not_ge hb
  have h1 := (boot.low 3 (by decide) (by decide)).trans boot.start.one
  apply Spec.Runs.weaken _ (Nat.le_add_left _ _)
  apply (hs va hw hm hc hh hH (hpos.trans_le (size_le v c)) h1 hz).seq
  rintro r ⟨fr, hrr⟩
  have br := boot.move fr (by unfold loopReg; intros; omega) (by unfold loopReg; omega)
  have cr := hc.narrow fr (by unfold loopReg; omega)
  have rr := hr.move fr (by unfold loopReg; omega)
    (by unfold Single; omega) (by unfold Single; omega)
  apply (call_spec (va.move fr) hw br hH cr rr hrr hp hpos hn ha).post
  rintro t ⟨ft, ht⟩
  refine ⟨?_, ht⟩
  exact (fr.widen (fun _ e ↦ Or.inr e) (fun _ e ↦ Or.inl e)).trans
    (ft.widen (fun _ e ↦ Or.inl e) (fun _ e ↦ Or.inr e))

/-- Dispatch preserves the visit frame and scatters the local answers at the original cost. -/
lemma dispatch_spec (va : Vecs (blocks k d a s₀) k h) (hw : k*k ≤ (k+1)^a)
    (boot : Boot k d a p.tape s₀ h) (hm : Global h v) (hc : Copies h e)
    (hr : Requests h e x) (hp : PolicySpec p policy f d a B) (hf : ZeroOrder f)
    (hpos : 0 < Fintype.card (Index v c)) (hn : (rows x c).len ≤ Fintype.card (Index v c))
    (hh : h.r 64 = b.val) (hk : n ≤ k)
    (ha : PolicyOK C v policy d a) (hs : ScaleOK C v b.val) :
    C.Runs (blocks k d a s₀) (dispatch policy) h (dispatchTime (blocks k d a s₀) k B)
      (fun t ↦ Frame h t visitReg visitSlot ∧
        Scattered h t x c ((f b c).run (input (Fin k) x c) hn)) := by
  let r := h.real 95 (h.n 4)
  have fr : Frame h r loopReg (Single 87) := (Frame.refl _).real (by unfold loopReg; omega) _
  have br := boot.move fr (by unfold loopReg; intros; omega) (by unfold loopReg; omega)
  have cr := hc.narrow fr (by unfold loopReg; omega)
  have rr := hr.move fr (by unfold loopReg; omega)
    (by unfold Single; omega) (by unfold Single; omega)
  unfold dispatch dispatchTime
  refine Spec.Step.seq (Spec.Step.cast (by decide) ⟨by decide, by decide⟩) ?_
  apply (service_spec (va.move fr) hw br (show Global r v from hm) cr rr hp hf hpos hn
    (by simp [r, Heap.real, hh]) (by simp [r, Heap.real, va.zero]) ha hs).seq
  rintro t ⟨ft, ht⟩
  have g : Frame h t callReg callSlot :=
    (fr.widen (fun _ e ↦ Or.inr e) (fun _ e ↦ Or.inl e)).trans ft
  have vt := va.frame g (by unfold callReg policyReg loopReg; omega)
    (by unfold callReg policyReg loopReg; omega)
    (by unfold uses callReg policyReg loopReg; intros; omega)
  have ct := hc.move g (by unfold callReg policyReg loopReg; omega)
    (by unfold callSlot; omega) (by unfold callSlot; omega)
  have rt := hr.move g (by unfold callReg policyReg loopReg; omega)
    (by unfold callSlot; omega) (by unfold callSlot; omega)
  apply Spec.Runs.post (Spec.Runs.of_plain (scatter_spec vt ct rt ht hk (hn.trans (size_le v c)))
    (by decide))
  rintro w ⟨fw, hout⟩
  refine ⟨?_, hout.inside, fun j hj ↦ (hout.outside j hj).trans
    (congrFun (g.N 73 (by unfold callSlot; omega)) _)⟩
  apply Frame.trans (g.widen (fun _ hh ↦ Or.inl hh) (by unfold callSlot visitSlot; intros; omega))
  exact fw.widen (fun _ hh ↦ Or.inl (Or.inr hh)) (fun _ hh ↦ Or.inl hh)

end OnlineMetricMatching.PathAllocation.BitService
