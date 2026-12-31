module

public import OnlineMetricMatching.RunningTime.ReplayCommands.PolicyMemory

/-!
# Calling the fixed-tape component policy

Translate the heap invariants into the physical input convention.
The normalized matrix is indexed by increasing local copy number and
the same saved tape supplies all component calls. The returned answers
are expressed in those local labels.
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

def Answered {H : ℝ} {c : Local.Part X H} (h : Heap) (e : Numbering v c) (y : Fin n → Index v c) :=
  ∀ r, h.N 88 r.rev.val = (e (y r)).val

lemma policy_input (va : Vecs (blocks k d a s₀) k h) (hw : k*k ≤ (k+1)^a)
    (boot : Boot k d a ω s₀ h) (hb : 0 < b.val) (hc : Copies h e) (hr : Requests h e x)
    (hm : Matrix h e) (hlen : (rows x c).len ≤ k) (r : Rep (blocks k d a s₀) h s) :
    PolicyInput d a ω e (input (Fin k) x c) s := by
  have ptr (j : ℕ) (hj : j = 85 ∨ j = 87 ∨ j = 88) : s.nat j = slot k d a j :=
    (r.n j (by omega) (by omega)).trans (va.base _ (by unfold uses; omega))
  refine ⟨boot.ready r,(r.n _ (by decide) (by decide)).trans boot.scratch,
    (r.n _ (by decide) (by decide)).trans hc.1,(r.n _ (by decide) (by decide)).trans hr.1,
    ptr,?_,?_⟩
  · intro i
    obtain ⟨_,l,hx',hl⟩ := hr.2 i.rev
    rw [Fin.rev_rev] at hx'
    refine ⟨l,hx',?_⟩
    rw [ptr 85 (by omega)]
    exact (r.N 85 i.rev.val (show uses 85 by unfold uses; omega)
      ((i.rev.isLt.trans_le hlen).trans_le va.space)).trans hl
  intro i j
  rw [ptr 87 (by omega),Nat.add_assoc]
  have ht := (offset_lt (e i) (e j)).trans_le
    ((Nat.mul_le_mul (size_le v c) (size_le v c)).trans hw)
  refine (r.R 87 _ (show uses 87 by unfold uses; omega) ht).trans ?_
  rw [hm (e i) (e j)]
  simpa only [localCost,globalNum,OrderIso.symm_apply_apply] using scaled_eq hb i j

lemma call_spec (va : Vecs (blocks k d a s₀) k h) (hw : k*k ≤ (k+1)^a)
    (boot : Boot k d a p.tape s₀ h) (hb : 0 < b.val) (hc : Copies h e)
    (hr : Requests h e x) (hm : Matrix h e) (hp : PolicySpec p policy f d a B)
    (hpos : 0 < Fintype.card (Index v c)) (hn : (rows x c).len ≤ Fintype.card (Index v c)) :
    Runs p (blocks k d a s₀) policy h B (fun t ↦ Frame h t policyReg (Single 88) ∧
      Answered t e ((f b c).run (input (Fin k) x c) hn)) := by
  intro s r
  have hs := policy_input va hw boot hb hc hr hm (hn.trans (size_le v c)) r
  apply (hp b hb c e hpos _ hn s hs).post
  rintro t ⟨hf,ht⟩
  have h88 := hs.pointers 88 (by omega)
  refine ⟨_,policy_rep r hf hs.scratch h88,returned_frame h t,?_⟩
  intro i
  simpa [returned,h88] using ht i

end OnlineMetricMatching.RunningTime.Doubling
