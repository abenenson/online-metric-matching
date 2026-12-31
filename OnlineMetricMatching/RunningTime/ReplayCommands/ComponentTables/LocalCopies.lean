module

public import OnlineMetricMatching.RunningTime.ReplayCommands.ComponentTables.Compaction

/-!
# Enumerate all copies in a component

The two local copy tables are inverse on the current component. Rank
uses the global copy label order, including separate labels for
coincident sites. Every write lies inside its assigned slot.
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

variable {c : Local.Part X H} {e : Numbering v c}

def copySlots (j : ℕ) := j = 83 ∨ j = 84

def CopyAt (e : Numbering v c) (i : Fin (Fintype.card (Index v c))) (t : Heap) :=
  t.N 83 i.val = (globalNum e i).val ∧ t.N 84 (globalNum e i).val = i.val

def Copies (h : Heap) (e : Numbering v c) :=
  h.n 81 = Fintype.card (Index v c) ∧ ∀ i, CopyAt e i h

def localCopyTime (L : Layout) (k : ℕ) :=
  packTime k (1+L.charge+(1+(1+(1+L.charge+(1+L.charge+1)))))

lemma make_copy (a : Vecs L k h) (i : Fin (Fintype.card (Index v c)))
    (b : PackInv h (globalNum e) 81 copySlots (CopyAt e) (globalNum e i).val g) :
    Runs p L (seq (put 89 83 81) (seq (put 81 84 89) (inc 81))) g
      (1+L.charge+(1+L.charge+1))
      (PackStep h (globalNum e) 81 copySlots (CopyAt e) (globalNum e i)) := by
  obtain ⟨f,hj,hi,hp⟩ := b
  rw [before_at (global_strict e)] at hi
  have d := a.count f (Or.inl rfl)
  have hl := i.isLt.trans_le (size_le v c)
  let r := g.put 83 i.val (globalNum e i).val
  have fr : Frame h r (countReg 81) copySlots := f.put (Or.inl rfl) _ _
  have dr := a.count fr (Or.inl rfl)
  refine Step.seq (Step.put ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
    ⟨d.active _ (by unfold uses; omega),d.base _ (by unfold uses; omega),d.zero,hi,
      hl.trans_le d.space⟩ hj) <|
    Step.seq (Step.put ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
      (dr.at89 (by unfold uses; omega) (show r.n 89 = _ from hj) (globalNum e i).isLt)
      (show r.n 81 = _ from hi)) <|
    Step.done (Step.succ (by decide) ⟨by decide,by decide⟩) ?_
  refine ⟨((fr.put (Or.inr rfl) _ _).set (Or.inl rfl) _).set (by unfold countReg loopReg; omega) _,
    by simp [r,hj],by simp [r,hi,before_add (global_strict e)],?_⟩
  intro l hle
  by_cases he : l = i
  · simp [CopyAt,r,he]
  have hlt := earlier (global_strict e) hle he
  have hne : (globalNum e l).val ≠ (globalNum e i).val := mt Fin.ext ((global_strict e).injective.ne he)
  simpa [CopyAt,r,hne,show l.val ≠ i.val from mt Fin.ext he] using hp l ((global_strict e) hlt)

lemma localCopies_spec [Finite X] (a : Vecs L k h) (hv : Surjective v) (hH : 0 ≤ H)
    (hn : Names h (root v H)) (j : Fin k) (hj : h.n 80 = j.val) (he : root v H j = j)
    (e : Numbering v (label H (v j))) :
    Runs p L localCopies h (localCopyTime L k)
      (fun t ↦ Frame h t (countReg 81) copySlots ∧ Copies t e) := by
  apply compact (Or.inl rfl) ⟨by decide,by decide⟩ (by decide) (by decide) a.size (globalNum e) (CopyAt e)
  rintro u r ⟨f,hr,hc,hp⟩
  have d := a.count f (Or.inl rfl)
  have hz : r.N 78 u.val = (root v H u).val := by rw [f.N _ (by unfold copySlots; omega),hn]
  let t := r.set 90 (root v H u).val
  have ft : Frame h t (countReg 81) copySlots := f.set (by unfold countReg loopReg; omega) _
  have ht : t.n 90 = t.n 80 ↔ u ∈ Set.range (globalNum e) := by
    rw [global_range,← root_eq hv hH,he,ft.n 80 (by unfold countReg loopReg; omega),hj]
    simp [t,Fin.ext_iff]
  refine Step.seq (Step.get (by decide) ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
    (d.at89 (by unfold uses; omega) hr u.isLt) hz) ?_
  apply equal_spec ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ (by omega)
  · intro hh
    obtain ⟨i,rfl⟩ := ht.mp hh
    exact make_copy a i ⟨ft,by simp [hr],by simp [hc],fun l hlt ↦ hp l hlt⟩
  intro hh
  exact skipped (Or.inl rfl) u (mt ht.mpr hh) ft (by simp [hr]) (by simp [hc])
    (fun l hlt ↦ hp l hlt)

end OnlineMetricMatching.RunningTime.Doubling
