module

public import OnlineMetricMatching.RunningTime.PathCommands.Relax

/-!
# Comparing complete augmenting paths

The final edge from the arriving row turns a residual label into a
complete candidate. Saving such a candidate appends its starting copy
after the rerouted chronological rows and retains the free terminal
as the recommendation.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.Paths
open Finset Function

open RAM Cmd Code
variable {k T b n : ℕ} {p : Ports k T} {L : Layout} {h g t : Heap}
attribute [local simp] Heap.set Heap.put Heap.real Heap.store

def queryReg (j : ℕ) := j = 37 ∨ temp j

lemma Env.query {arrays : ℕ → Prop} (e : Env L b n h) (f : Frame h t queryReg arrays) :
    Env L b n t := by
  have he (i : ℕ) (hi : i < 48) (hi' : i ≠ 37) : t.n i = h.n i :=
    f.n i (by unfold queryReg temp; omega)
  refine ⟨(he _ (by decide) (by decide)).trans e.one,(he _ (by decide) (by decide)).trans e.zero,
    (he _ (by decide) (by decide)).trans e.copies,(he _ (by decide) (by decide)).trans e.rows,e.count,
    e.fits,e.active,fun d hd ↦ (he _ ?_ ?_).trans (e.ptr d hd)⟩
  all_goals unfold buffer at hd; omega

abbrev Answer (n b : ℕ) := Option (Entry (Output n b))

def Best (h : Heap) : Answer n b → Prop
  | none => h.n 55 = 0
  | some q => h.n 55 = 1 ∧ h.r 48 = q.key ∧ h.n 37 = q.data.fresh.val ∧
      Stored h 44 q.data.best

def Checked (h : Heap) (q : Answer n b) (t : Heap) :=
  Frame h t queryReg (onlySlot 44) ∧ t.n 49 = h.n 49 ∧ Best t q

variable {s : Fin b} {C : Fin n → Fin b → ℝ} {w : Fin b → ℝ}
    {q : Answer n b} {z : Option (Label n b)} {D : Table n b}

lemma store_push {a : Fin n → Fin b} {d : ℕ} (ha : Assigned h d (0*b) a) (s : Fin b) :
    Stored (h.put d n s.val) d (push s a) := by
  intro i
  cases i using Fin.cases with
  | zero => simp [push]
  | succ i =>
    simp only [Heap.put,update_self,Fin.rev_succ,Fin.val_castSucc]
    rw [update_of_ne i.rev.isLt.ne]
    simpa [push] using ha i

def saveTime (L : Layout) (n : ℕ) := 1+1+(1+1+(1+L.charge+(1+rowTime L n+L.charge)))

lemma save_spec (e : Env L b n h) (hs : h.n 49 = s.val) {l : Label n b}
    (hl : LabelAt h 38 s (some l)) (hc : h.r 50 = (finish w s l).key) :
    Runs p L save h (saveTime L n) (Checked h (some (finish w s l))) := by
  let r := ((h.set 55 (h.n 3)).real 48 (h.r 50)).set 37 l.data.1.val
  have f : Frame h r queryReg (onlySlot 44) := by
    refine Frame.set (Frame.real (Frame.set (Frame.refl _) ?_ _) ?_ _) ?_ _
    all_goals unfold queryReg temp; omega
  have d := e.query f
  have hr : Assigned r 40 (s.val*b) l.data.2 := hl.2.2.2
  unfold save saveTime
  refine Step.seq (Step.copyN (by decide) ⟨by decide,by decide⟩) <|
    Step.seq (Step.copyR (by decide) (by decide)) <|
    Step.seq (Step.get (by decide) ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
      (x := s.val) (y := l.data.1.val) ⟨e.active _ (by unfold buffer; omega),
        by simpa using e.ptr 39 (by unfold buffer; omega),by simp [e.zero],by simp [hs],
        s.isLt.trans_le e.space⟩ (by exact hl.2.2.1)) <|
    Runs.seq (copyRow_spec (src := 40) (dst := 44) (i := 49) (j := 4)
      d (by unfold buffer; omega) (by unfold buffer; omega) (by decide) ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
      (by unfold copyTemp; omega) (by unfold copyTemp; omega)
      (by simp [r,hs]) d.zero s.isLt (Nat.zero_lt_of_lt e.count) hr) ?_
  intro t ht
  have ft := f.trans (ht.frame.widen (by unfold queryReg temp copyTemp; intros; omega)
    (fun _ hh ↦ hh))
  have et := e.query ft
  have h49 : t.n 49 = h.n 49 := by rw [ht.frame.n _ (by unfold copyTemp; omega)]; simp [r]
  refine Step.done (Step.put ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
    (et.vec (by unfold buffer; omega) et.rows et.count) (h49.trans hs)) ?_
  refine ⟨ft.put rfl _ _,h49,?_,?_,?_,store_push ht.value s⟩
  · change t.n 55 = _
    rw [ht.frame.n _ (by unfold copyTemp; omega)]; simp [r,e.one]
  · change t.r 48 = _
    rw [ht.frame.r _ (by unfold copyTemp; omega)]; simpa [r] using hc
  change t.n 37 = _
  rw [ht.frame.n _ (by unfold copyTemp; omega)]
  simp [r,finish]

def firstTime (L : Layout) (n : ℕ) :=
  1+L.charge+(1+(1+L.charge+(1+L.charge+(1+1+(1+(1+saveTime L n))))))

def firstStep := seq (Paths.Code.get 53 38 49) <|
  branch (.natLE 53 4) nop <| seq (getCost 49 38 49) <|
  seq (readR 50 34 32 33 49) <| seq (op (.add 50 50 49)) (compareCmd 55 48 save)

lemma first_spec (e : Env L b n h) (hs : h.n 49 = s.val) (hc : Costs h C w)
    (hq : Best h q) (hl : LabelAt h 38 s z) :
    Runs p L firstStep h (firstTime L n) (Checked h (prefer q (z.map (finish w s)))) := by
  let r := h.set 53 (h.N 38 s.val)
  have f : Frame h r queryReg (onlySlot 44) :=
    (Frame.refl _).set (by unfold queryReg temp; omega) _
  have hr : r.n 53 = h.N 38 s.val := by simp [r]
  have d := e.query f
  unfold firstStep firstTime
  refine Step.seq (Step.get (by decide) ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
    (e.vec (by unfold buffer; omega) hs s.isLt) rfl) ?_
  apply Runs.ifN (by decide) (by decide) (by decide) (by decide)
  · intro hz
    rw [hr,d.zero,Nat.le_zero] at hz
    cases z with
    | some l => exact (show (0 : ℕ) ≠ 1 by decide) (hz.symm.trans hl.1) |>.elim
    | none =>
      simp only [Option.map_none,prefer_empty]
      refine Runs.weaken (Step.nop.done ⟨f,by simp,?_⟩) (by omega)
      cases q <;> simpa [Best,Stored] using hq
  intro hz
  rw [hr,d.zero,Nat.le_zero] at hz
  cases z with
  | none => exact (hz hl).elim
  | some l =>
    let x := h.R 34 (n*b+s.val)
    let t := ((r.real 49 l.key).real 50 x).real 50 (x+l.key)
    have ft : Frame h t queryReg (onlySlot 44) := by
      refine Frame.real (Frame.real (Frame.real f ?_ _) ?_ _) ?_ _
      all_goals unfold queryReg temp; omega
    have ht : t.n 49 = h.n 49 := by simp [t,r]
    have he : t.r 50 = (finish w s l).key := by simp [t,x,hc.new,finish]
    have hq' : Best t q := by cases q <;> simpa [t,r,Best,Stored] using hq
    have hk : Keyed t 55 48 q := by
      cases q with
      | none => exact hq'
      | some l => exact ⟨hq'.1,hq'.2.1⟩
    have hlt := hl.move (same_frame ft (by unfold region onlySlot; intros; omega)) e.count
    have hw := save_spec (p := p) (e.query ft) (ht.trans hs) hlt he
    have hw' : Runs p L save t (saveTime L n) (Checked h (some (finish w s l))) :=
      hw.post fun _ hg ↦ ⟨ft.trans hg.1,hg.2.1.trans ht,hg.2.2⟩
    have dr : Env L b n (r.real 49 l.key) :=
      e.query (f.real (by unfold queryReg temp; omega) _)
    refine Step.seq (Step.getCost (by decide) ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
      (d.vec (by unfold buffer; omega) (by simp [r,hs]) s.isLt) (y := l.key) (by exact hl.2.1)) <|
      Step.seq (Step.readR (by decide) ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
        (dr.mat (by unfold buffer; omega) dr.rows (by simp [r,hs]) e.count s.isLt)) <|
      Step.seq (Step.add (by decide) (by decide) (by decide)) ?_
    exact compare_spec ⟨by decide,by decide⟩ (by decide) (e.query ft).zero
      (by unfold saveTime; omega) hk he ⟨ft,ht,hq'⟩ hw'

lemma firstEdge_spec (e : Env L b n h) (hc : Costs h C w)
    (hq : Best h q) (hd : Full h 38 D) :
    Runs p L firstEdge h (eachTime b (firstTime L n))
      (fun t ↦ Frame h t queryReg (onlySlot 44) ∧ Best t (prefer q (lastScan w D))) := by
  let f := fun s ↦ (D.get s).map (finish w s)
  let I := fun j t ↦ Frame h t queryReg (onlySlot 44) ∧ t.n 49 = j ∧
    Best t (prefer q (partialScan f j))
  apply Runs.eachBound I _ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ (by decide) e.copies
  · refine ⟨(Frame.refl _).set (by unfold queryReg temp; omega) _,by simp,?_⟩
    rw [partialScan,prefer_empty]
    cases q <;> simpa [Best,Stored] using hq
  · rintro j hj r ⟨fr,hr,hw⟩
    have hcr : Costs r C w := by
      have er := fr.R 34 (by unfold onlySlot; omega)
      exact ⟨fun i j ↦ by rw [er,hc.old],fun j ↦ by rw [er,hc.new]⟩
    let u : Fin b := ⟨j,hj⟩
    have hl := (hd u).move (same_frame fr (by unfold region onlySlot; intros; omega)) e.count
    apply (first_spec (e.query fr) (s := u) hr hcr hw hl).post
    rintro t ⟨ft,ht,ho⟩
    refine ⟨(fr.trans ft).set (by unfold queryReg temp; omega) _,by simp [ht,hr],?_⟩
    rw [partial_succ _ hj,← prefer_assoc]
    generalize he : prefer (prefer q (partialScan f j)) (f ⟨j,hj⟩) = o
    have ht' : Best t o := he ▸ ho
    cases o <;> simpa [Best,Stored] using ht'
  rintro t ⟨ft,_,ht⟩
  rw [partial_full] at ht
  exact ⟨ft,ht⟩

end OnlineMetricMatching.RunningTime.Paths
