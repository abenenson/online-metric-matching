module

public import OnlineMetricMatching.RunningTime.ReplayCommands.ComponentTables.ScaleEntry

/-!
# Scaling the component matrix

Use the two counted local loops to materialize all normalized
distances. Only positive budgets reach the two division instructions.
The row and column bounds come from the global number of copies.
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
variable {c : Local.Part X H} {e : Numbering v c} {x : Fin n → X}

def Matrix (h : Heap) (e : Numbering v c) :=
  ∀ i j, h.R 87 (offset i j) = localCost e i j

lemma Copies.move {u w : ℕ → Prop} (hc : Copies h e) (f : Frame h g u w)
    (h81 : ¬u 81) (h83 : ¬w 83) (h84 : ¬w 84) : Copies g e :=
  ⟨(f.n _ h81).trans hc.1,fun i ↦
    ⟨(congrFun (f.N _ h83) _).trans (hc.2 i).1,(congrFun (f.N _ h84) _).trans (hc.2 i).2⟩⟩

lemma Copies.narrow (hc : Copies h e) {u : ℕ → Prop} (f : Frame h g u (Single 87))
    (hu : ¬u 81) : Copies g e :=
  hc.move f hu (by unfold Single; omega) (by unfold Single; omega)

def rowCharge (L : Layout) (k : ℕ) := 1+L.charge+eachTime k (scaleTime L)

lemma scaleRow_spec (a : Vecs L k h) (hw : k*k ≤ L.width) (hm : Global h v)
    (hc : Copies h e) (hf : Factors h k H) (i : LocalId v c)
    (hi : h.n 89 = i.val) :
    Runs p L (seq (Paths.Code.get 91 83 89) (each 90 81 scaleEntry)) h (rowCharge L k)
      (fun t ↦ Frame h t subReg (Single 87) ∧ Factors t k H ∧
        (∀ j, t.R 87 (offset i j) = localCost e i j) ∧
        ∀ l : LocalId v c, l < i → ∀ j, t.R 87 (offset l j) = h.R 87 (offset l j)) := by
  let I := fun z t ↦ Frame h t subReg (Single 87) ∧ Factors t k H ∧
    t.n 90 = z ∧ t.n 91 = (globalNum e i).val ∧
    (∀ j : LocalId v c, j.val < z → t.R 87 (offset i j) = localCost e i j) ∧
    ∀ l : LocalId v c, l < i → ∀ j, t.R 87 (offset l j) = h.R 87 (offset l j)
  unfold rowCharge
  refine Step.seq (Step.get (by decide) ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
    (a.at89 (by unfold uses; omega) hi (i.isLt.trans_le (size_le v c))) (hc.2 i).1) ?_
  apply Runs.weaken _ (eachTime_mono (size_le v c) le_rfl)
  apply Runs.eachBound I _ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ (by decide) (by simp [hc.1])
  · refine ⟨Frame.set (Frame.set (Frame.refl _) (by unfold subReg; omega) _)
      (by unfold subReg; omega) _,⟨hf.mult,hf.unit,hf.one,hf.zero⟩,
      by simp,by simp,by simp,fun _ _ _ ↦ rfl⟩
  · rintro z hz r ⟨f,fr,hr,hg,he,hp⟩
    have d := a.narrow f (by unfold subReg loopReg; intros; omega)
    have m : Global r v := fun u l ↦ by rw [f.R _ (by unfold Single; omega),hm]
    let j : LocalId v c := ⟨z,hz⟩
    apply (scaleEntry_spec d hw m (hc.narrow f (by unfold subReg; omega))
      fr i j ((f.n _ (by unfold subReg; omega)).trans hi) hr hg).post
    rintro t ⟨g,ft,ht,hu⟩
    have f' := f.trans (g.widen (by unfold scaleReg subReg; intros; omega) (fun _ h ↦ h))
    refine ⟨f'.set (by unfold subReg; omega) _,⟨ft.mult,ft.unit,ft.one,ft.zero⟩,
      by simp [g.n 90 (by unfold scaleReg; omega),hr],by simp [ht,hg],?_,?_⟩
    · intro u hl
      change t.R 87 _ = _
      rw [hu]
      by_cases hh : u = j
      · rw [hh,update_self]
      have hn : u.val ≠ z := fun eq ↦ hh (Fin.ext eq)
      have hu' : offset i u ≠ offset i j := fun h ↦ hn (Nat.add_left_cancel h)
      rw [update_of_ne hu',he u (by omega)]
    intro l hl u
    change t.R 87 _ = _
    rw [hu,update_of_ne (offset_order hl j u).ne,hp l hl]
  rintro t ⟨f,ft,_,_,he,hp⟩
  exact ⟨f,ft,fun j ↦ he j j.isLt,hp⟩

def matrixTime (L : Layout) (k : ℕ) := 1+1+(1+1+(1+1+(1+1+eachTime k (rowCharge L k))))

lemma scaleMatrix_spec (a : Vecs L k h) (hw : k*k ≤ L.width) (hm : Global h v)
    (hc : Copies h e) (hh : h.r 64 = H) (hH : 0 < H) (hk : 1 ≤ k)
    (h1 : h.n 3 = 1) (h0 : h.r 95 = 0) :
    Runs p L scaleMatrix h (matrixTime L k)
      (fun t ↦ Frame h t loopReg (Single 87) ∧ Matrix t e) := by
  have hn : (k : ℝ) ≠ 0 := by positivity
  let t := (((h.real 94 (h.n 3)).real 92 (h.n 2)).real 93 (h.r 64 / h.n 2)).real 92
    (h.n 2 / h.r 64)
  have f : Frame h t loopReg (Single 87) := by
    refine Frame.real (Frame.real (Frame.real (Frame.real (Frame.refl _) ?_ _) ?_ _) ?_ _) ?_ _
    all_goals unfold loopReg; omega
  have u : Factors t k H := by constructor <;> simp [t,a.size,hh,h1,h0]
  let I := fun z r ↦ Frame h r loopReg (Single 87) ∧ Factors r k H ∧ r.n 89 = z ∧
    ∀ i : LocalId v c, i.val < z → ∀ j, r.R 87 (offset i j) = localCost e i j
  unfold scaleMatrix matrixTime
  refine Step.seq (Step.cast (by decide) ⟨by decide,by decide⟩) <|
    Step.seq (Step.cast (by decide) ⟨by decide,by decide⟩) <|
    Step.seq (Step.div (by decide) (by decide) (by decide) (by simp [a.size,hn])) <|
    Step.seq (Step.div (by decide) (by decide) (by decide) (by simp [hh,hH.ne'])) ?_
  apply Runs.weaken _ (eachTime_mono (size_le v c) le_rfl)
  apply Runs.eachBound I _ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ (by decide) (show t.n 81 = _ from hc.1)
  · exact ⟨f.set (by unfold loopReg; omega) _,⟨u.mult,u.unit,u.one,u.zero⟩,by simp,by simp⟩
  · rintro z hz r ⟨g,fr,hr,he⟩
    have m : Global r v := fun i j ↦ by rw [g.R _ (by unfold Single; omega),hm]
    let i : LocalId v c := ⟨z,hz⟩
    apply (scaleRow_spec (a.move g) hw m (hc.narrow g (by unfold loopReg; omega)) fr i hr).post
    rintro w ⟨fw,ft,hv,hp⟩
    refine ⟨(g.trans (fw.widen (by unfold subReg loopReg; intros; omega) (fun _ hh ↦ hh))).set
      (by unfold loopReg; omega) _,⟨ft.mult,ft.unit,ft.one,ft.zero⟩,
      by simp [fw.n 89 (by unfold subReg; omega),hr],?_⟩
    intro l hl j
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hl) with h'|h'
    · rw [show l = i from Fin.ext h']
      exact hv j
    exact (hp l h' j).trans (he l h' j)
  rintro t ⟨ft,_,_,ht⟩
  exact ⟨ft,fun i ↦ ht i i.isLt⟩

end OnlineMetricMatching.RunningTime.Doubling
