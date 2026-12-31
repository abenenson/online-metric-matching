module

public import OnlineMetricMatching.RunningTime.ReplayCommands.Visit

/-!
# The full component replay

After propagating names, the representative loop fills the entire
answer vector. The bound charges k worst-case component calls. The
result is the concrete chronological storage of the mathematical
replay on the supplied fixed tape.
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

def replayReg (j : ℕ) := j = 80 ∨ visitReg j
def replaySlot (j : ℕ) := nameReg j ∨ visitSlot j
def componentsTime (L : Layout) (k B : ℕ) := 1+labelsTime L k+eachTime k (visitTime L k B)

lemma replay_loop [Finite X] (va : Vecs (blocks k d a s₀) k h) (hw : k*k ≤ (k+1)^a)
    (boot : Boot k d a p.tape s₀ h) (hv : Surjective v) (hm : Global h v)
    (hx : Projected h v x) (hn : n ≤ Fintype.card (Fin k)) (hb : opt v x ≤ b.val)
    (hp : PolicySpec p policy f d a B) (hf : ZeroOrder f)
    (hh : h.r 64 = b.val) (hl : h.n 68 = n) (hroot : Names h (root v b.val)) :
    Runs p (blocks k d a s₀) (each 80 2 (visitComponent policy)) h
      (eachTime k (visitTime (blocks k d a s₀) k B))
      (fun t ↦ Frame h t replayReg visitSlot ∧ Holds t 73 (play (f b) x hn hb)) := by
  let I := fun z r ↦ Frame h r replayReg visitSlot ∧ r.n 80 = z ∧
    Finished x b (play (f b) x hn hb) z r
  apply Runs.eachBound I _ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ (by decide) va.size
  · exact ⟨(Frame.refl _).set (Or.inl rfl) _,by simp,fun _ _ _ h ↦ (Nat.not_lt_zero _ h).elim⟩
  · rintro z hz r ⟨fr,hr,he⟩
    have clean (i : ℕ) (hi : 2 ≤ i) (hj : i ≤ 9 ∨ 31 ≤ i ∧ i < 80 ∨ 83 ≤ i ∧ i ≤ 88) :
        ¬replayReg i := by unfold replayReg visitReg callReg loopReg policyReg; omega
    have vr := va.frame fr (clean 2 (by decide) (by omega)) (clean 4 (by decide) (by omega))
      (by intro i hi; unfold uses at hi; apply clean <;> omega)
    have br := boot.move fr (fun j hi hj ↦ clean j hi (Or.inl hj)) (clean 31 (by decide) (by omega))
    have mr : Global r v := fun i l ↦ by rw [fr.R _ (by unfold visitSlot; omega),hm]
    have xr : Projected r v x := by
      intro i
      rw [fr.N 69 (by unfold visitSlot; omega)]
      exact hx i
    have rr : Names r (root v b.val) := fun i ↦ by rw [fr.N _ (by unfold visitSlot; omega),hroot]
    apply (visit_spec vr hw br hv mr xr hn hb hp hf
      ((fr.r 64 (clean _ (by decide) (by omega))).trans hh)
      ((fr.n 68 (clean _ (by decide) (by omega))).trans hl) rr ⟨z,hz⟩ hr he).post
    rintro t ⟨ft,ht⟩
    refine ⟨(fr.trans (ft.widen (fun _ h ↦ Or.inr h) (fun _ h ↦ h))).set (Or.inl rfl) _,
      by simp [ft.n 80 (by unfold visitReg callReg policyReg loopReg; omega),hr],ht⟩
  rintro t ⟨ft,_,ht⟩
  refine ⟨ft,?_⟩
  intro i
  obtain ⟨l,he⟩ := hv (x i)
  exact ht i l he (root v b.val l).isLt

theorem components_spec [Finite X] (va : Vecs (blocks k d a s₀) k h) (hw : k*k ≤ (k+1)^a)
    (boot : Boot k d a p.tape s₀ h) (hv : Surjective v) (hm : Global h v)
    (hx : Projected h v x) (hn : n ≤ Fintype.card (Fin k))
    (hp : PolicySpec p policy f d a B) (hh : h.r 64 = budget v x) (hl : h.n 68 = n) :
    Runs p (blocks k d a s₀) (componentsCmd policy) h (componentsTime (blocks k d a s₀) k B)
      (fun t ↦ Frame h t replayReg replaySlot ∧ Holds t 73 ((replay (ordered f)).play x hn)) := by
  unfold componentsCmd componentsTime
  apply (labels_spec va hw hm hh).seq
  rintro r ⟨fr,hr⟩
  have br := boot.move fr (by unfold loopReg; intros; omega) (by unfold loopReg; omega)
  have mr : Global r v := fun i l ↦ by rw [fr.R _ (by unfold nameReg; omega),hm]
  have xr : Projected r v x := by
    intro i
    rw [fr.N 69 (by unfold nameReg; omega)]
    exact hx i
  apply (replay_loop (b := current v x hn) (va.move fr) hw br hv mr xr hn (le_budget v x hn)
    hp.ordered (zeroOrder_ordered f) ((fr.r 64 (by unfold loopReg; omega)).trans hh)
    ((fr.n 68 (by unfold loopReg; omega)).trans hl) hr).post
  rintro t ⟨ft,ht⟩
  refine ⟨?_,ht⟩
  exact (fr.widen (fun _ e ↦ Or.inr (Or.inl (Or.inr e))) (fun _ e ↦ Or.inl e)).trans
    (ft.widen (fun _ e ↦ e) (fun _ e ↦ Or.inr e))

end OnlineMetricMatching.RunningTime.Doubling
