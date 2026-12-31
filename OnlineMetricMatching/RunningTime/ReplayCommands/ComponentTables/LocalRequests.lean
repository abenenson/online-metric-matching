module

public import OnlineMetricMatching.RunningTime.ReplayCommands.ComponentTables.LocalCopies

/-!
# Pack projected requests in chronological order

Each projected request has a global copy witness. Look up its local
rank only after the component test, retaining its original row number
for scattering the answer. The request seen by the component rule is
exactly the point supplied at that rank.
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

def Projected (h : Heap) (v : Fin k → X) (x : Fin n → X) :=
  ∀ i : Fin n, ∃ j : Fin k, h.N 69 i.rev.val = j.val ∧ v j = x i

def requestSlots (i : ℕ) := i = 85 ∨ i = 86

def RequestAt (e : Numbering v c) (x : Fin n → X) (i : Fin (rows x c).len) (t : Heap) :=
  t.N 86 i.val = (position x c i).val ∧ ∃ l : Index v c,
    supply v c l = input (Fin k) x c i.rev ∧ t.N 85 i.val = (e l).val

def Requests (h : Heap) (e : Numbering v c) (x : Fin n → X) :=
  h.n 82 = (rows x c).len ∧ ∀ i, RequestAt e x i h

def writeRequest := seq (Paths.Code.get 92 84 91) <| seq (put 92 85 82) (seq (put 89 86 82) (inc 82))
def writeTime (L : Layout) := 1+L.charge+(1+L.charge+(1+L.charge+1))
def requestTime (L : Layout) (k : ℕ) :=
  packTime k (1+L.charge+(1+L.charge+(1+(1+writeTime L))))

lemma make_request (a : Vecs L k h) (hc : Copies h e) (hlen : (rows x c).len ≤ k)
    (i : Fin (rows x c).len) (l : Fin k) (hl : g.n 91 = l.val)
    (hx : v l = x (position x c i).rev)
    (b : PackInv h (position x c) 82 requestSlots (RequestAt e x) (position x c i).val g) :
    Runs p L writeRequest g (writeTime L)
      (PackStep h (position x c) 82 requestSlots (RequestAt e x) (position x c i)) := by
  obtain ⟨f,hj,hi,hp⟩ := b
  rw [before_at (position_strict x c)] at hi
  have hh : v l = x ((rows x c).atPos i.rev) := by simpa [position] using hx
  let z : Index v c := ⟨l,by rw [hh]; exact Slice.color c (label H ∘ x) i.rev⟩
  have he : g.N 84 l.val = (e z).val := by
    rw [f.N 84 (by unfold requestSlots; omega)]
    simpa [globalNum,z] using (hc.2 (e z)).2
  have d := a.count f (Or.inr rfl)
  let r := g.set 92 (e z).val
  have fr : Frame h r (countReg 82) requestSlots := f.set (by unfold countReg loopReg; omega) _
  have dr := a.count fr (Or.inr rfl)
  let u := r.put 85 i.val (e z).val
  have fu : Frame h u (countReg 82) requestSlots := fr.put (Or.inl rfl) _ _
  have du := a.count fu (Or.inr rfl)
  have hw := (i.isLt.trans_le hlen).trans_le a.space
  unfold writeRequest writeTime
  refine Step.seq (Step.get (by decide) ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
    ⟨d.active _ (by unfold uses; omega),d.base _ (by unfold uses; omega),d.zero,hl,
      l.isLt.trans_le d.space⟩ he) <|
    Step.seq (Step.put ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
      ⟨dr.active _ (by unfold uses; omega),dr.base _ (by unfold uses; omega),dr.zero,
        show r.n 82 = _ by simp [r,hi],hw⟩ (show r.n 92 = (e z).val by simp [r])) <|
    Step.seq (Step.put ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
      ⟨du.active _ (by unfold uses; omega),du.base _ (by unfold uses; omega),du.zero,
        show u.n 82 = _ by simp [u,r,hi],hw⟩ (show u.n 89 = (position x c i).val by simp [u,r,hj])) <|
    Step.done (Step.succ (by decide) ⟨by decide,by decide⟩) ?_
  refine ⟨((fu.put (Or.inr rfl) _ _).set (Or.inl rfl) _).set (by unfold countReg loopReg; omega) _,
    by simp [r,u,hj],by simp [r,u,hi,before_add (position_strict x c)],?_⟩
  intro j hle
  by_cases hj' : j = i
  · subst j
    exact ⟨by simp,z,Cell.ext_point hh,by simp [u]⟩
  have hlt := earlier (position_strict x c) hle hj'
  simpa [RequestAt,r,u,show j.val ≠ i.val from mt Fin.ext hj'] using hp j ((position_strict x c) hlt)

lemma localRequests_spec [Finite X] (a : Vecs L k h) (hv : Surjective v) (hH : 0 ≤ H)
    (hn : Names h (root v H)) (j : Fin k) (hj : h.n 80 = j.val) (he : root v H j = j)
    (e : Numbering v (label H (v j))) (hc : Copies h e) (hx : Projected h v x)
    (hm : h.n 68 = n) (hk : n ≤ k) (hlen : (rows x (label H (v j))).len ≤ k) :
    Runs p L localRequests h (requestTime L k)
      (fun t ↦ Frame h t (countReg 82) requestSlots ∧ Requests t e x) := by
  let c := label H (v j)
  unfold requestTime packTime
  apply Runs.weaken _ (Nat.add_le_add_left (eachTime_mono hk le_rfl) _)
  apply compact (Or.inr rfl) ⟨by decide,by decide⟩ (by decide) (by decide) hm (position x c) (RequestAt e x)
  rintro u r ⟨f,hr,ht,hp⟩
  have d := a.count f (Or.inr rfl)
  obtain ⟨l,hl,hx'⟩ := hx u.rev
  rw [Fin.rev_rev] at hl
  have hz : r.N 69 u.val = l.val := by rw [f.N _ (by unfold requestSlots; omega),hl]
  let t := r.set 91 l.val
  let w := t.set 90 (root v H l).val
  have ft : Frame h t (countReg 82) requestSlots := f.set (by unfold countReg loopReg; omega) _
  have fw : Frame h w (countReg 82) requestSlots := ft.set (by unfold countReg loopReg; omega) _
  have dt := a.count ft (Or.inr rfl)
  have h91 : t.n 91 = l.val := by simp [t]
  have h78 : t.N 78 l.val = (root v H l).val := by rw [ft.N _ (by unfold requestSlots; omega),hn]
  have iff' : w.n 90 = w.n 80 ↔ u ∈ Set.range (position x c) := by
    rw [position_range,← hx',fw.n 80 (by unfold countReg loopReg; omega),hj]
    unfold c
    rw [← root_eq hv hH,he]
    simp [w,Fin.ext_iff]
  refine Step.seq (Step.get (by decide) ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
    (d.at89 (by unfold uses; omega) hr (u.isLt.trans_le hk)) hz) <|
    Step.seq (Step.get (by decide) ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
      ⟨dt.active _ (by unfold uses; omega),dt.base _ (by unfold uses; omega),dt.zero,
        h91,l.isLt.trans_le dt.space⟩ h78) ?_
  apply equal_spec ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ (by unfold writeTime; omega)
  · intro hh
    obtain ⟨i,rfl⟩ := iff'.mp hh
    exact make_request a hc hlen i l (by simp [t]) hx'
      ⟨fw,by simp [t,hr,c],by simp [t,ht,c],fun o hm ↦ hp o hm⟩
  intro hh
  exact skipped (Or.inr rfl) u (mt iff'.mpr hh) fw (by simp [t,hr]) (by simp [t,ht])
    (fun l hlt ↦ hp l hlt)

end OnlineMetricMatching.RunningTime.Doubling
