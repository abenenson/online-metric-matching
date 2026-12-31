module

public import OnlineMetricMatching.RunningTime.ReplayCommands.ComponentTables.Neighbors

/-!
# Propagating representative labels on the machine

Two arrays separate the read and write generations. After each
complete neighbor sweep, copy the new names back to the current
array. Both the number of sweeps and the number of neighbors come
from the global copy count.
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

def nameReg (i : ℕ) := i = 78 ∨ i = 79

def propagateTime (L : Layout) (k : ℕ) :=
  1+eachTime k (1+L.charge+(1+eachTime k (neighborTime L)+L.charge))+
    eachTime k (1+L.charge+L.charge)

lemma propagate_spec (a : Vecs L k h) (hw : k*k ≤ L.width) (hm : Global h v)
    (hh : h.r 64 = H) {z : ℕ} (hr : Names h (spread v H z)) :
    Runs p L propagate h (propagateTime L k)
      (fun t ↦ Frame h t loopReg nameReg ∧ Names t (spread v H (z+1))) := by
  let r := spread v H z
  let body := seq (Paths.Code.get 91 78 89) (seq (each 90 2 neighbor) (put 91 79 89))
  have step (i : Fin k) (t : Heap) (f : Frame h t loopReg (Single 79)) (hi : t.n 89 = i.val) :
      Runs p L body t (1+L.charge+(1+eachTime k (neighborTime L)+L.charge))
        (Writes t 79 i.val (spread v H (z+1) i).val) := by
    have d := a.move f
    let u := t.set 91 (r i).val
    have fu : Frame t u subReg noArray := (Frame.refl _).set (by unfold subReg; omega) _
    have g : Frame h u loopReg (Single 79) := f.set (by unfold loopReg; omega) _
    have hx : t.N 78 i.val = (r i).val := by rw [f.N 78 (by unfold Single; omega),hr]
    have hv : Names u r := fun l ↦ by rw [g.N 78 (by unfold Single; omega),hr]
    have he : u.n 89 = i.val := by simp [u,hi]
    refine Step.seq (Step.get (by decide) ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
      (d.at89 (by unfold uses; omega) hi i.isLt) hx) ?_
    apply (across_spec (a.move g) hw (v := v) (fun l j ↦ by rw [g.R _ (by unfold Single; omega),hm])
      ((g.r _ (by unfold loopReg; omega)).trans hh) hv i he (by simp [u])).seq
    rintro w ⟨fw,hw'⟩
    have ft := fu.trans fw
    have ew := d.narrow ft (by unfold subReg loopReg; intros; omega)
    have hw89 := ft.n 89 (by unfold subReg; omega)
    refine Step.done (Step.put ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
      (ew.at89 (by unfold uses; omega) (hw89.trans hi) i.isLt) hw') ?_
    refine ⟨?_,hw89,?_⟩
    · refine Frame.put ?_ (by rfl) _ _
      exact ft.widen (by unfold subReg loopReg; intros; omega) (fun _ e ↦ e.elim)
    simp [ft.N _ id,spread,r]
  unfold propagate propagateTime
  apply (fill ⟨by decide,by decide⟩ (by decide) a.size (fun i ↦ (spread v H (z+1) i).val) step).seq
  rintro t ⟨ft,ht⟩
  have d := a.move ft
  apply (copy_spec (dst := 78) d ⟨by decide,by decide⟩ (by decide) d.size le_rfl (by unfold uses; omega)
    (by unfold uses; omega) (by decide) _ ht).post
  rintro u ⟨fu,hu⟩
  exact ⟨(ft.widen (fun _ e ↦ e) (fun _ e ↦ Or.inr e)).trans
    (fu.widen (fun _ e ↦ e) (fun _ e ↦ Or.inl e)),hu⟩

def labelsTime (L : Layout) (k : ℕ) := 1+eachTime k L.charge+(1+k+k*propagateTime L k)

theorem labels_spec (a : Vecs L k h) (hw : k*k ≤ L.width) (hm : Global h v)
    (hh : h.r 64 = H) :
    Runs p L labelCopies h (labelsTime L k)
      (fun t ↦ Frame h t loopReg nameReg ∧ Names t (root v H)) := by
  have step (i : Fin k) (t : Heap) (f : Frame h t loopReg (Single 78)) (hi : t.n 89 = i.val) :
      Runs p L (put 89 78 89) t L.charge (Writes t 78 i.val i.val) := by
    refine Step.done (Step.put ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
      ((a.move f).at89 (by unfold uses; omega) hi i.isLt) hi) ?_
    exact ⟨Frame.put (Frame.refl _) (by rfl) _ _,rfl,by simp⟩
  unfold labelCopies labelsTime
  apply (fill ⟨by decide,by decide⟩ (by decide) a.size Fin.val step).seq
  rintro r ⟨fr,hr⟩
  let I := fun z t ↦ Frame h t loopReg nameReg ∧ Names t (spread v H z)
  apply Runs.loop I _ (by decide) (by decide) (a.move fr).size
    ⟨fr.widen (fun _ e ↦ e) (fun _ e ↦ Or.inl e),hr⟩
  rintro z _ t ⟨ft,ht⟩
  apply (propagate_spec (a.move ft) hw (v := v) (fun i j ↦ by rw [ft.R _ (by unfold nameReg; omega),hm])
    ((ft.r _ (by unfold loopReg; omega)).trans hh) ht).post
  exact fun _ e ↦ ⟨ft.trans e.1,e.2⟩

end OnlineMetricMatching.RunningTime.Doubling
