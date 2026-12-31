module

public import OnlineMetricMatching.RunningTime.ReplayCommands.Replay
public import OnlineMetricMatching.RunningTime.PathCommands.Publish

/-!
# Append the projected request and its cost row

Projection has already selected a copy. Copy the corresponding row
of the global site matrix into the chronological cost matrix and
record that copy in the projected history. Neither operation makes
another request query.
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

variable {y : X} {hn : n ≤ Fintype.card (Fin k)}

def CostRows (h : Heap) (v : Fin k → X) (x : Fin n → X) :=
  ∀ (i : Fin n) (j : Fin k), h.R 34 (i.rev.val*k+j.val) = dist (x i) (v j)

def appendSlot (j : ℕ) := j = 69 ∨ j = 34

def appendTime (L : Layout) (k : ℕ) := 1+L.charge+eachTime k (1+L.charge+L.charge)

omit [MetricSpace X] in
lemma projected_push (hx : Projected h v x) (l : Fin k) (he : v l = y) :
    Projected (h.put 69 n l.val) v (push y x) := by
  intro i
  cases i using Fin.cases with
  | zero => exact ⟨l,by simp,he⟩
  | succ i =>
    obtain ⟨j,hj,hv⟩ := hx i
    refine ⟨j,?_,hv⟩
    simp only [Heap.put,update_self,Fin.rev_succ,Fin.val_castSucc]
    rw [update_of_ne i.rev.isLt.ne,hj]

lemma append_spec (va : Vecs L k h) (env : Paths.Env L k n h)
    (hm : Global h v) (hx : Projected h v x) (hc : CostRows h v x)
    (l : Fin k) (hl : h.n 67 = l.val) (he : v l = y) :
    Runs p L appendCmd h (appendTime L k)
      (fun t ↦ Frame h t loopReg appendSlot ∧ Projected t v (push y x) ∧
        Paths.Costs t (Paths.ordinary v ∘ x) (Paths.ordinary v y)) := by
  let I := fun z t ↦ Frame h t loopReg appendSlot ∧ t.n 89 = z ∧
    Projected t v (push y x) ∧ CostRows t v x ∧
    ∀ j : Fin k, j.val < z → t.R 34 (n*k+j.val) = dist y (v j)
  unfold appendCmd appendTime
  refine Step.seq (Step.put ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
    ⟨va.active _ (by unfold uses; omega),va.base _ (by unfold uses; omega),va.zero,
      env.rows,env.count.trans_le va.space⟩ hl) ?_
  apply Runs.eachBound I _ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ (by decide) (by simp [va.size])
  · exact ⟨Frame.set (Frame.put (Frame.refl _) (Or.inl rfl) _ _) (by unfold loopReg; omega) _,
      by simp,projected_push hx l he,hc,by simp⟩
  · rintro z hz r ⟨f,hr,hrx,hrc,hw⟩
    let i : Fin k := ⟨z,hz⟩
    have d := va.move f
    have hv := (f.n 67 (by unfold loopReg; omega)).trans hl
    let u := r.real 90 (r.R 70 (l.val*k+z))
    have fu : Frame h u loopReg appendSlot := f.real (by unfold loopReg; omega) _
    have ha : Access L u 34 32 33 89 (n*k+z) := by
      refine ⟨d.active _ (by unfold uses; omega),d.base _ (by unfold uses; omega),
        ?_,?_,env.flat env.count hz⟩
      · rw [fu.n 33 (by unfold loopReg; omega),fu.n 32 (by unfold loopReg; omega),
          env.rows,env.copies]; simp [u,hr]
      rw [fu.n 33 (by unfold loopReg; omega),env.rows]
      exact env.count.le.trans va.space
    have hy : u.r 90 = dist y (v i) := by
      have hu : r.R 70 (l.val*k+z) = dist (v l) (v i) :=
        (congrFun (f.R _ (by unfold appendSlot; omega)) _).trans (hm l i)
      simp [u,hu,he]
    refine Step.seq (Step.readR (by decide) ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
      (d.matrix env.fits (i := l) (j := i) hv hr)) <|
      Step.done (Step.writeR (by decide) ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ ha) ?_
    refine ⟨(fu.store (Or.inr rfl) _ _).set (by unfold loopReg; omega) _,by simp [hr],hrx,?_,?_⟩
    · intro m j
      have hs := Nat.mul_le_mul_right k m.rev.isLt
      rw [Nat.succ_mul] at hs
      have hne : m.rev.val*k+j.val ≠ n*k+z := by have := j.isLt; omega
      simp only [Heap.set,Heap.store,update_self,update_of_ne hne]
      exact hrc m j
    intro j hj
    change (u.store 34 (n*k+z) (u.r 90)).R 34 (n*k+j.val) = _
    simp only [Heap.store,update_self]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with hh|hh
    · rw [show j = i from Fin.ext hh,hy]
      exact update_self _ _ _
    rw [update_of_ne (show n*k+j.val ≠ n*k+z by omega)]
    exact hw j hh
  rintro t ⟨f,_,ht,htc,htw⟩
  exact ⟨f,ht,htc,fun i ↦ htw i i.isLt⟩

lemma costRows_push (hc : Paths.Costs h (Paths.ordinary v ∘ x) (Paths.ordinary v y)) :
    CostRows h v (push y x) := by
  intro i j
  cases i using Fin.cases with
  | zero => simpa [push,Paths.ordinary] using hc.new j
  | succ i => simpa [push,Fin.rev_succ,Paths.ordinary] using hc.old i j

end OnlineMetricMatching.RunningTime.Doubling
