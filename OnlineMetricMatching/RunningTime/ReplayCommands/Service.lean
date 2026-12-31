module

public import OnlineMetricMatching.RunningTime.ReplayCommands.Scatter

/-!
# Two branches for a component service

At zero budget enumerate the local answers directly. Otherwise build
the normalized distance table and invoke the fixed policy. Both paths
return the same type of ordered answers. Only the positive branch
uses division or invokes the policy.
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

def callReg (j : ℕ) := policyReg j ∨ loopReg j
def callSlot (j : ℕ) := j = 87 ∨ j = 88

def service (policy : Cmd) := branch (.realLE 64 95) (each 89 82 (put 89 88 89))
    (seq scaleMatrix policy)

def serviceTime (L : Layout) (k B : ℕ) := 1+(eachTime k L.charge+(1+matrixTime L k+B))

lemma zero_service (va : Vecs L k h) (hr : Requests h e x)
    (hf : ZeroOrder f) (hb : b.val = 0) (hn : (rows x c).len ≤ Fintype.card (Index v c)) :
    Runs p L (each 89 82 (put 89 88 89)) h (eachTime k L.charge)
      (fun t ↦ Frame h t callReg callSlot ∧ Answered t e ((f b c).run (input (Fin k) x c) hn)) := by
  have hk := hn.trans (size_le v c)
  have step (i : Fin (rows x c).len) (r : Heap) (fr : Frame h r loopReg (Single 88))
      (hi : r.n 89 = i.val) :
      Runs p L (put 89 88 89) r L.charge (Writes r 88 i.val i.val) := by
    refine Step.done (Step.put ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
      ((va.move fr).at89 (by unfold uses; omega) hi (i.isLt.trans_le hk)) hi) ?_
    exact ⟨Frame.put (Frame.refl _) (by rfl) _ _,rfl,by simp⟩
  apply (fill ⟨by decide,by decide⟩ (by decide) hr.1 Fin.val step).mono (eachTime_mono hk le_rfl)
  rintro t ⟨ft,ht⟩
  refine ⟨ft.widen (fun _ e ↦ Or.inr e) (fun _ e ↦ Or.inr e),?_⟩
  intro i
  rw [hf b hb c e]
  exact ht i.rev

lemma service_spec (va : Vecs (blocks k d a s₀) k h) (hw : k*k ≤ (k+1)^a)
    (boot : Boot k d a p.tape s₀ h) (hm : Global h v) (hc : Copies h e)
    (hr : Requests h e x) (hp : PolicySpec p policy f d a B) (hf : ZeroOrder f)
    (hpos : 0 < Fintype.card (Index v c)) (hn : (rows x c).len ≤ Fintype.card (Index v c))
    (hh : h.r 64 = b.val) (hz : h.r 95 = 0) :
    Runs p (blocks k d a s₀) (service policy) h (serviceTime (blocks k d a s₀) k B)
      (fun t ↦ Frame h t callReg callSlot ∧ Answered t e ((f b c).run (input (Fin k) x c) hn)) := by
  unfold serviceTime service
  apply Runs.ifR (by decide) (by decide)
  · intro hb
    rw [hh,hz] at hb
    exact (zero_service va hr hf (le_antisymm hb (current_nonneg b)) hn).weaken (Nat.le_add_right _ _)
  intro hb
  rw [hh,hz] at hb
  have hH := lt_of_not_ge hb
  have h1 := (boot.low 3 (by decide) (by decide)).trans boot.start.one
  apply Runs.weaken _ (Nat.le_add_left _ _)
  apply (scaleMatrix_spec va hw hm hc hh hH (hpos.trans_le (size_le v c)) h1 hz).seq
  rintro r ⟨fr,hrr⟩
  have br := boot.move fr (by unfold loopReg; intros; omega) (by unfold loopReg; omega)
  have cr := hc.narrow fr (by unfold loopReg; omega)
  have rr := hr.move fr (by unfold loopReg; omega) (by unfold Single; omega) (by unfold Single; omega)
  apply (call_spec (va.move fr) hw br hH cr rr hrr hp hpos hn).post
  rintro t ⟨ft,ht⟩
  refine ⟨?_,ht⟩
  exact (fr.widen (fun _ e ↦ Or.inr e) (fun _ e ↦ Or.inl e)).trans
    (ft.widen (fun _ e ↦ Or.inl e) (fun _ e ↦ Or.inr e))

def visitReg (j : ℕ) := callReg j ∨ j = 81 ∨ j = 82
def visitSlot (j : ℕ) := j = 73 ∨ 83 ≤ j ∧ j ≤ 88

def dispatch (policy : Cmd) := seq (op (.cast 95 4)) (seq (service policy) scatter)
def dispatchTime (L : Layout) (k B : ℕ) := 1+1+(1+serviceTime L k B+eachTime k (scatterTime L))

lemma dispatch_spec (va : Vecs (blocks k d a s₀) k h) (hw : k*k ≤ (k+1)^a)
    (boot : Boot k d a p.tape s₀ h) (hm : Global h v) (hc : Copies h e)
    (hr : Requests h e x) (hp : PolicySpec p policy f d a B) (hf : ZeroOrder f)
    (hpos : 0 < Fintype.card (Index v c)) (hn : (rows x c).len ≤ Fintype.card (Index v c))
    (hh : h.r 64 = b.val) (hk : n ≤ k) :
    Runs p (blocks k d a s₀) (dispatch policy) h (dispatchTime (blocks k d a s₀) k B)
      (fun t ↦ Frame h t visitReg visitSlot ∧ Scattered h t x c ((f b c).run (input (Fin k) x c) hn)) := by
  let r := h.real 95 (h.n 4)
  have fr : Frame h r loopReg (Single 87) := (Frame.refl _).real (by unfold loopReg; omega) _
  have br := boot.move fr (by unfold loopReg; intros; omega) (by unfold loopReg; omega)
  have cr := hc.narrow fr (by unfold loopReg; omega)
  have rr := hr.move fr (by unfold loopReg; omega) (by unfold Single; omega) (by unfold Single; omega)
  unfold dispatch dispatchTime
  refine Step.seq (Step.cast (by decide) ⟨by decide,by decide⟩) ?_
  apply (service_spec (va.move fr) hw br (show Global r v from hm) cr rr hp hf hpos hn
    (by simp [r,hh]) (by simp [r,va.zero])).seq
  rintro t ⟨ft,ht⟩
  have g : Frame h t callReg callSlot :=
    (fr.widen (fun _ e ↦ Or.inr e) (fun _ e ↦ Or.inl e)).trans ft
  have vt := va.frame g (by unfold callReg policyReg loopReg; omega)
    (by unfold callReg policyReg loopReg; omega) (by unfold uses callReg policyReg loopReg; intros; omega)
  have ct := hc.move g (by unfold callReg policyReg loopReg; omega)
    (by unfold callSlot; omega) (by unfold callSlot; omega)
  have rt := hr.move g (by unfold callReg policyReg loopReg; omega)
    (by unfold callSlot; omega) (by unfold callSlot; omega)
  apply (scatter_spec vt ct rt ht hk (hn.trans (size_le v c))).post
  rintro w ⟨fw,hout⟩
  refine ⟨?_,hout.inside,fun j hj ↦ (hout.outside j hj).trans
    (congrFun (g.N 73 (by unfold callSlot; omega)) _)⟩
  apply Frame.trans (g.widen (fun _ hh ↦ Or.inl hh) (by unfold callSlot visitSlot; intros; omega))
  exact fw.widen (fun _ hh ↦ Or.inl (Or.inr hh)) (fun _ hh ↦ Or.inl hh)

end OnlineMetricMatching.RunningTime.Doubling
