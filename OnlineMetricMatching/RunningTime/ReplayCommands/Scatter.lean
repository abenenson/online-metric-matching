module

public import OnlineMetricMatching.RunningTime.ReplayCommands.PolicyCall

/-!
# Scatter component answers into the full replay

Translate each local answer through the copy table and store it at
the retained chronological position. Distinct positions do not alias.
Rows belonging to other components are unchanged, including those
already served in this replay.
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

def scatterTime (L : Layout) := 1+L.charge+(1+L.charge+(1+L.charge+L.charge))

def scatterBody := seq (Paths.Code.get 90 88 89) <| seq (Paths.Code.get 91 83 90) <|
  seq (Paths.Code.get 92 86 89) (put 91 73 92)

variable {y : Fin (rows x c).len → Index v c}

lemma scatter_step (a : Vecs L k h) (hc : Copies h e) (hr : Requests h e x)
    (hy : Answered h e y) (hn : n ≤ k) (hl : (rows x c).len ≤ k)
    (i : Fin (rows x c).len) (hi : h.n 89 = i.val) :
    Runs p L scatterBody h (scatterTime L)
      (fun t ↦ Frame h t loopReg (Single 73) ∧ t.n 89 = h.n 89 ∧
        t.N 73 = update (h.N 73) (position x c i).val (y i.rev).val.val) := by
  let z := y i.rev
  have h88 : h.N 88 i.val = (e z).val := by simpa [z] using hy i.rev
  have h83 : h.N 83 (e z).val = z.val.val := by simpa [globalNum] using (hc.2 (e z)).1
  have h86 := (hr.2 i).1
  have hw := (i.isLt.trans_le hl).trans_le a.space
  unfold scatterBody scatterTime
  refine Step.seq (Step.get (by decide) ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
    (a.at89 (by unfold uses; omega) hi (i.isLt.trans_le hl)) h88) <|
    Step.seq (Step.get (by decide) ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
      (x := (e z).val) (y := z.val.val)
      ⟨a.active _ (by unfold uses; omega),by simpa using a.base 83 (by unfold uses; omega),
        by simp [a.zero],by simp,((e z).isLt.trans_le (size_le v c)).trans_le a.space⟩
      (by simpa using h83)) <|
    Step.seq (Step.get (by decide) ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
      (x := i.val) (y := (position x c i).val)
      ⟨a.active _ (by unfold uses; omega),by simpa using a.base 86 (by unfold uses; omega),
        by simp [a.zero],by simp [hi],hw⟩ (by simpa using h86)) <|
    Step.done (Step.put ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
      (x := (position x c i).val) (y := z.val.val)
      ⟨a.active _ (by unfold uses; omega),by simpa using a.base 73 (by unfold uses; omega),
        by simp [a.zero],by simp,((position x c i).isLt.trans_le hn).trans_le a.space⟩
      (by simp)) ?_
  refine ⟨?_,by simp,by simp [z]⟩
  refine Frame.put (Frame.set (Frame.set (Frame.set (Frame.refl _) ?_ _) ?_ _) ?_ _) (by rfl) _ _
  all_goals unfold loopReg; omega

lemma Requests.move {u w : ℕ → Prop} (hr : Requests h e x) (f : Frame h g u w)
    (h82 : ¬u 82) (h85 : ¬w 85) (h86 : ¬w 86) : Requests g e x := by
  refine ⟨(f.n _ h82).trans hr.1,?_⟩
  intro i
  obtain ⟨he,l,hl,hv⟩ := hr.2 i
  exact ⟨(congrFun (f.N _ h86) _).trans he,l,hl,(congrFun (f.N _ h85) _).trans hv⟩

structure Scattered (h t : Heap) (x : Fin n → X) (c : Local.Part X H)
    (y : Fin (rows x c).len → Index v c) : Prop where
  inside : ∀ i, t.N 73 ((rows x c).atPos i).rev.val = (y i).val.val
  outside : ∀ j, label H (x j) ≠ c → t.N 73 j.rev.val = h.N 73 j.rev.val

lemma scatter_spec (a : Vecs L k h) (hc : Copies h e) (hr : Requests h e x)
    (hy : Answered h e y) (hn : n ≤ k) (hl : (rows x c).len ≤ k) :
    Runs p L scatter h (eachTime k (scatterTime L))
      (fun t ↦ Frame h t loopReg (Single 73) ∧ Scattered h t x c y) := by
  let I := fun z t ↦ Frame h t loopReg (Single 73) ∧ t.n 89 = z ∧
    (∀ i : Fin (rows x c).len, i.val < z →
      t.N 73 (position x c i).val = (y i.rev).val.val) ∧
    ∀ j : Fin n, j ∉ Set.range (position x c) → t.N 73 j.val = h.N 73 j.val
  apply Runs.weaken _ (eachTime_mono hl le_rfl)
  apply Runs.eachBound I _ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ (by decide) hr.1
  · exact ⟨(Frame.refl _).set (by unfold loopReg; omega) _,by simp,by simp,fun _ _ ↦ rfl⟩
  · rintro z hz r ⟨f,hz',hi,ho⟩
    let i : Fin (rows x c).len := ⟨z,hz⟩
    have hcr := hc.move f (by unfold loopReg; omega) (by unfold Single; omega) (by unfold Single; omega)
    have hrr := hr.move f (by unfold loopReg; omega) (by unfold Single; omega) (by unfold Single; omega)
    have hyr : Answered r e y := fun j ↦ by rw [f.N _ (by unfold Single; omega),hy]
    apply (scatter_step (a.move f) hcr hrr hyr hn hl i hz').post
    rintro t ⟨ft,ht,he⟩
    refine ⟨(f.trans ft).set (by unfold loopReg; omega) _,by simp [ht,hz'],?_,?_⟩
    · intro j hj
      change t.N 73 _ = _
      rw [he]
      by_cases he' : j = i
      · rw [he',update_self]
      have hne := (position_strict x c).injective.ne he'
      have hlt : j.val ≠ z := fun e ↦ he' (Fin.ext e)
      rw [update_of_ne (mt Fin.ext hne),hi _ (by omega)]
    intro j hj
    change t.N 73 _ = _
    have hne : j ≠ position x c i := fun h ↦ hj ⟨i,h.symm⟩
    rw [he,update_of_ne (mt Fin.ext hne),ho _ hj]
  rintro t ⟨f,_,he,ho⟩
  refine ⟨f,?_,?_⟩
  · intro i
    simpa [position] using he i.rev i.rev.isLt
  intro j hj
  exact ho j.rev (by rw [position_range,Fin.rev_rev]; exact hj)

end OnlineMetricMatching.RunningTime.Doubling
