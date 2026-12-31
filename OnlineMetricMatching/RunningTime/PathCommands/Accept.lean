module

public import OnlineMetricMatching.RunningTime.PathCommands.Transfer

/-!
# Strict improvement and rerouting one row

Both path scans compare an optional incumbent with a present candidate.
The common branch rule keeps ties. When a residual edge wins, copy the
suffix and change precisely the row displaced by the target copy.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.Paths
open Finset Function

open RAM Cmd Code
variable {k T b n : ℕ} {p : Ports k T} {L : Layout} {h g t : Heap}
attribute [local simp] Heap.set Heap.put Heap.real Heap.store

def compareCmd (flag key : ℕ) (yes : Cmd) :=
  branch (.natLE flag 4) yes (branch (.realLE key 50) nop yes)

def Keyed {α : Type} (h : Heap) (flag key : ℕ) : Option (Entry α) → Prop
  | none => h.n flag = 0
  | some e => h.n flag = 1 ∧ h.r key = e.key

lemma compare_spec {α : Type} {q : Option (Entry α)} {z : Entry α}
    {Q : Option (Entry α) → Heap → Prop} {flag key A : ℕ} {yes : Cmd}
    (hf : Reg flag) (hk : key < 256) (hz : h.n 4 = 0) (hp : 1 ≤ A)
    (hq : Keyed h flag key q) (hv : h.r 50 = z.key) (ho : Q q h)
    (hw : Runs p L yes h A (Q (some z))) :
    Runs p L (compareCmd flag key yes) h (1+(1+A)) (Q (prefer q (some z))) := by
  apply Runs.ifN hf.lt hf.ne (by decide) (by decide)
  · intro he
    cases q with
    | none => exact hw.weaken (by omega)
    | some e =>
      rw [hz,hq.1] at he
      omega
  intro he
  cases q with
  | none => rw [hz,show h.n flag = 0 from hq] at he; omega
  | some e =>
    apply Runs.ifR hk (by decide)
    · intro hl
      rw [hq.2,hv] at hl
      rw [prefer,ite_eq_right (not_lt.mpr hl)]
      exact (Step.nop.done ho).weaken hp
    intro hl
    rw [hq.2,hv] at hl
    rw [prefer,ite_eq_left (lt_of_not_ge hl)]
    exact hw

variable {s u : Fin b} {i : Fin n} {a : Fin n → Fin b} {C : Fin n → Fin b → ℝ}
    {l : Label n b}

structure Tried (h : Heap) (s : Fin b) (q : Option (Label n b)) (t : Heap) : Prop where
  modif : Modified h t 41 s
  next : t.n 50 = h.n 50
  owner : t.n 52 = h.n 52
  cost : t.r 51 = h.r 51
  choice : Choice t 54 41 s q

def acceptTime (L : Layout) (n : ℕ) := 1+1+(1+1+(1+L.charge+(1+rowTime L n+L.charge)))

lemma overwrite_row {d off : ℕ} {x : Fin n → Fin b} (ha : Assigned h d off x)
    (i : Fin n) (u : Fin b) :
    Assigned (h.put d (off+i.rev.val) u.val) d off (update x i u) := by
  intro j
  simp only [Heap.put,update_self]
  by_cases he : j = i
  · rw [he,update_self,update_self]
  have hn : j.rev.val ≠ i.rev.val := mt Fin.ext (Fin.rev_injective.ne he)
  rw [update_of_ne (by omega : off+j.rev.val ≠ off+i.rev.val),update_of_ne he,ha]

lemma Modified.entry (m : Modified h t 41 s)
    (i : Fin n) (hn : n < b) (x : ℕ) :
    Modified h (t.put 43 (s.val*b+i.rev.val) x) 41 s := by
  refine ⟨m.frame.put (by unfold region; decide) _ _,m.counter,?_⟩
  intro j hj
  apply (m.other j hj).trans
  refine ⟨rfl,rfl,rfl,?_⟩
  intro z hz
  have := different_rows (i.rev.isLt.trans hn) hz (mt Fin.ext hj)
  exact update_of_ne (by omega : j.val*b+z ≠ s.val*b+i.rev.val) _ _

lemma accept_spec (e : Env L b n h) (hs : h.n 49 = s.val) (hu : h.n 50 = u.val)
    (hi : h.n 52 = i.rev.val) (hl : LabelAt h 38 u (some l))
    (hc : h.r 50 = (Paths.advance C a i u l).key) :
    Runs p L accept h (acceptTime L n) (Tried h s (some (Paths.advance C a i u l))) := by
  let r := ((h.set 54 (h.n 3)).real 49 (h.r 50)).set 58 l.data.1.val
  have m : Modified h r 41 s := (((Modified.refl _).set
    (by unfold sweep inside; omega) (by decide) _).real (Or.inl rfl) _).set
      (by unfold sweep inside; omega) (by decide) _
  have y : r.n 50 = u.val := by simp [r,hu]
  have hr : Assigned r 40 (u.val*b) l.data.2 := hl.2.2.2
  unfold accept acceptTime
  refine Step.seq (Step.copyN (by decide) ⟨by decide,by decide⟩) <|
    Step.seq (Step.copyR (by decide) (by decide)) <|
    Step.seq (Step.get (by decide) ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
      (x := u.val) (y := l.data.1.val) ⟨e.active _ (by unfold buffer; omega),
        by simpa using e.ptr 39 (by unfold buffer; omega),by simp [e.zero],by simp [hu],
        u.isLt.trans_le e.space⟩ (by exact hl.2.2.1)) <|
    Runs.seq (copyRow_spec (src := 40) (dst := 43) (i := 50) (j := 49)
      (m.env e) (by unfold buffer; omega) (by unfold buffer; omega) (by decide) ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
      (by unfold copyTemp; omega) (by unfold copyTemp; omega)
      y (m.counter.trans hs) u.isLt s.isLt hr) ?_
  intro t w
  have mt := m.copied w e.count
  have h49 := mt.counter.trans hs
  have h50 : t.n 50 = h.n 50 := by rw [w.frame.n _ (by unfold copyTemp; omega)]; simp [r]
  have h52 : t.n 52 = h.n 52 := by rw [w.frame.n _ (by unfold copyTemp; omega)]; simp [r]
  refine Step.done (Step.writeN ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
    ((mt.env e).mat (by unfold buffer; omega) h49 (h52.trans hi) s.isLt
      (i.rev.isLt.trans e.count))) ?_
  rw [show t.n 50 = u.val from h50.trans hu]
  refine ⟨mt.entry i e.count _,h50,h52,?_,?_,?_,?_,overwrite_row w.value i u⟩
  · change t.r 51 = _
    rw [w.frame.r _ (by unfold copyTemp; omega)]; simp [r]
  · change t.n 54 = _
    rw [w.frame.n _ (by unfold copyTemp; omega)]; simp [r,e.one]
  · change t.r 49 = _
    rw [w.frame.r _ (by unfold copyTemp; omega)]; simpa [r] using hc
  change t.n 58 = _
  rw [w.frame.n _ (by unfold copyTemp; omega)]
  simp [r,Paths.advance]

end OnlineMetricMatching.RunningTime.Paths
