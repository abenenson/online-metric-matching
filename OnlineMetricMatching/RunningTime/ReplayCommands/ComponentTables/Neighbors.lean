module

public import OnlineMetricMatching.RunningTime.ReplayCommands.ComponentTables.Minima

/-!
# Scanning the affordable neighbors

Read one entry of the original site table per comparison. Within the
inner scan, the output row counter and both generations of labels
remain unchanged. The temporary minimum includes the current copy.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.Doubling
open Finset Function

open RAM Cmd Paths.Code
variable {k n T : ℕ} {p : Ports k T} {L : Layout} {h g : Heap}
open Code
attribute [local simp] Heap.set Heap.put Heap.real Heap.store
open Local
open scoped Classical
variable {X : Type} [MetricSpace X] {v : Fin k → X} {H : ℝ}

def Global (h : Heap) (v : Fin k → X) :=
  ∀ i j : Fin k, h.R 70 (i.val*k+j.val) = dist (v i) (v j)

def Names (h : Heap) (r : Fin k → Fin k) := VectorIs h 78 (fun i ↦ (r i).val)

def subReg (i : ℕ) := 90 ≤ i ∧ i ≤ 95
def noArray (_ : ℕ) := False

lemma Vecs.narrow {u w : ℕ → Prop} (a : Vecs L k h) (f : Frame h g u w)
    (hu : ∀ i, u i → loopReg i) : Vecs L k g :=
  a.move (f.widen hu (fun _ hh ↦ hh))

lemma Vecs.matrix (a : Vecs L k h) (hw : k*k ≤ L.width) {i j : Fin k} {u w : ℕ}
    (hi : h.n u = i.val) (hj : h.n w = j.val) : Access L h 70 2 u w (i.val*k+j.val) := by
  refine ⟨a.active _ (by unfold uses; omega),a.base _ (by unfold uses; omega),
    by rw [hi,hj,a.size],by rw [hi]; exact i.isLt.le.trans a.space,?_⟩
  have m := Nat.mul_le_mul_right k i.isLt
  rw [Nat.succ_mul] at m
  exact (Nat.add_lt_add_left j.isLt _).trans_le (m.trans hw)

def neighborTime (L : Layout) := 1+L.charge+(1+(1+L.charge+(1+1)))

lemma neighbor_spec (a : Vecs L k h) (hw : k*k ≤ L.width) (hm : Global h v)
    (hh : h.r 64 = H) {r : Fin k → Fin k} (hr : Names h r) (i j : Fin k)
    (hi : h.n 89 = i.val) (hj : h.n 90 = j.val) (hl : h.n 91 = (across v H r i j.val).val) :
    Runs p L neighbor h (neighborTime L)
      (fun t ↦ Frame h t subReg noArray ∧ t.n 90 = j.val ∧
        t.n 91 = (across v H r i (j.val+1)).val) := by
  let u := h.real 90 (h.R 70 (i.val*k+j.val))
  have f : Frame h u subReg noArray := (Frame.refl _).real (by unfold subReg; omega) _
  have d := a.narrow f (by unfold subReg loopReg; intros; omega)
  unfold neighbor neighborTime
  rw [across,dite_eq_left j.isLt]
  refine Step.seq (Step.readR (by decide) ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ (a.matrix hw hi hj)) ?_
  apply Runs.ifR (by decide) (by decide)
  · intro hle
    have he : dist (v i) (v j) ≤ H := by simpa [hm i j,hh] using hle
    rw [ite_eq_left he]
    refine Step.seq (Step.get (by decide) ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
      ⟨d.active _ (by unfold uses; omega),d.base _ (by unfold uses; omega),d.zero,
        show u.n 90 = j.val from hj,j.isLt.trans_le d.space⟩ (show u.N 78 j.val = (r j).val from hr j)) ?_
    have g := f.set (d := 92) (by unfold subReg; omega) (r j).val
    apply Runs.ifN (by decide) (by decide) (by decide) (by decide)
    · intro hx
      have hle' : r j ≤ across v H r i j.val := by
        change (r j).val ≤ _
        simpa [u,hl] using hx
      rw [min_eq_right hle']
      refine Step.done (Step.copyN (by decide) ⟨by decide,by decide⟩) ⟨g.set (by unfold subReg; omega) _,?_,?_⟩
      · simp [u,hj]
      simp
    intro hx
    have hle' : ¬ r j ≤ across v H r i j.val := by
      change ¬ (r j).val ≤ _
      simpa [u,hl] using hx
    rw [min_eq_left (le_of_not_ge hle')]
    exact Step.nop.done ⟨g,by simp [u,hj],by simp [u,hl]⟩
  intro hle
  have he : ¬ dist (v i) (v j) ≤ H := by simpa [hm i j,hh] using hle
  rw [ite_eq_right he]
  exact (Step.nop.done ⟨f,hj,hl⟩).weaken (by omega)

lemma across_spec (a : Vecs L k h) (hw : k*k ≤ L.width) (hm : Global h v)
    (hh : h.r 64 = H) {r : Fin k → Fin k} (hr : Names h r) (i : Fin k)
    (hi : h.n 89 = i.val) (hl : h.n 91 = (r i).val) :
    Runs p L (each 90 2 neighbor) h (eachTime k (neighborTime L))
      (fun t ↦ Frame h t subReg noArray ∧ t.n 91 = (across v H r i k).val) := by
  let I := fun j t ↦ Frame h t subReg noArray ∧ t.n 90 = j ∧ t.n 91 = (across v H r i j).val
  apply Runs.eachBound I _ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ (by decide) a.size
  · exact ⟨(Frame.refl _).set (by unfold subReg; omega) _,by simp,by simp [across,hl]⟩
  · rintro j hj t ⟨f,ht,he⟩
    have d := a.narrow f (by unfold subReg loopReg; intros; omega)
    apply (neighbor_spec d hw (v := v) (fun i j ↦ by rw [f.R 70 id,hm])
      ((f.r _ (by unfold subReg; omega)).trans hh) (r := r)
      (fun i ↦ by rw [f.N 78 id,hr]) i ⟨j,hj⟩
      ((f.n _ (by unfold subReg; omega)).trans hi) ht he).post
    rintro u ⟨g,hu,hw'⟩
    refine ⟨(f.trans g).set (by unfold subReg; omega) _,by simp [hu],by simpa using hw'⟩
  exact fun _ he ↦ ⟨he.1,he.2.2⟩

end OnlineMetricMatching.RunningTime.Doubling
