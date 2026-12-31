module

public import OnlineMetricMatching.RunningTime.PathCommands.Seed

/-!
# Transfer one generation of path labels

Copying a label either clears one flag or copies its full data.
In the forward direction the scalar registers hold the incumbent
for the relaxation scan. The reverse sweep restores the current table.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.Paths
open Finset Function

open RAM Cmd Code
variable {k T b n : ℕ} {p : Ports k T} {L : Layout} {h g t : Heap}
attribute [local simp] Heap.set Heap.put Heap.real Heap.store

variable {s : Fin b} {c d : ℕ}

def transferCost (L : Layout) (n : ℕ) :=
  1+L.charge+(1+L.charge+(1+L.charge+(1+L.charge+rowTime L n)))

def labelCost (L : Layout) (n : ℕ) := 1+L.charge+(1+L.charge+(1+transferCost L n))

def transfer (c d : ℕ) := seq (getCost 49 c 49) <|
  seq (putCost 49 d 49) <| seq (Paths.Code.get 58 (c+1) 49) <|
  seq (put 58 (d+1) 49) (copyRow (c+2) 49 (d+2) 49)

lemma transfer_spec (e : Env L b n h) (hs : h.n 49 = s.val)
    (hd : c = 38 ∧ d = 41 ∨ c = 41 ∧ d = 38)
    {l : Label n b} (a : LabelAt h c s (some l)) (hf : h.N d s.val = 1) (hr : h.n 53 = 1) :
    Runs p L (transfer c d) h (transferCost L n)
      (fun t ↦ Placed h d s (some l) t ∧ Choice t 53 d s (some l)) := by
  obtain ⟨_,hk,hj,ha⟩ := a
  let u := (((h.real 49 l.key).store d s.val l.key).set 58 l.data.1.val).put (d+1) s.val l.data.1.val
  have m : Modified h u d s :=
    ((((Modified.refl h).real (Or.inl rfl) _).price _).set
      (by unfold sweep inside; omega) (by decide) _).fresh _
  have ht : Assigned u (c+2) (s.val*b) l.data.2 :=
    fun i ↦ by rw [m.frame.N _ (by unfold region; omega),ha]
  unfold transfer transferCost
  refine Step.seq (Step.getCost (by decide) ⟨by omega,by omega⟩ ⟨by decide,by decide⟩
      (x := s.val) (y := l.key)
      ⟨e.active _ (by unfold buffer; omega),by simpa using e.ptr c (by unfold buffer; omega),
        by simp [e.zero],by simp [hs],s.isLt.trans_le e.space⟩
      (by simp [hk])) <|
    Step.seq (Step.putCost (by decide) ⟨by omega,by omega⟩ ⟨by decide,by decide⟩
      (x := s.val) (y := l.key)
      ⟨e.active _ (by unfold buffer; omega),by simpa using e.ptr d (by unfold buffer; omega),
        by simp [e.zero],by simp [hs],s.isLt.trans_le e.space⟩
      (by simp)) <|
    Step.seq (Step.get (by decide) ⟨by omega,by omega⟩ ⟨by decide,by decide⟩
      (x := s.val) (y := l.data.1.val)
      ⟨e.active _ (by unfold buffer; omega),by simpa using e.ptr (c+1) (by unfold buffer; omega),
        by simp [e.zero],by simp [hs],s.isLt.trans_le e.space⟩
      (by simp [hj])) <|
    Step.seq (Step.put ⟨by decide,by decide⟩ ⟨by omega,by omega⟩ ⟨by decide,by decide⟩
      (x := s.val) (y := l.data.1.val)
      ⟨e.active _ (by unfold buffer; omega),by simpa [show d+1 ≠ 58 by omega] using e.ptr (d+1) (by unfold buffer; omega),
        by simp [e.zero],by simp [hs],s.isLt.trans_le e.space⟩
      (by simp)) <|
    Runs.post (copyRow_spec (src := c+2) (dst := d+2) (i := 49) (j := 49)
      (m.env e) (by unfold buffer; omega) (by unfold buffer; omega) (by omega) ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
      (by unfold copyTemp; omega) (by unfold copyTemp; omega)
      (m.counter.trans hs) (m.counter.trans hs) s.isLt s.isLt ht) ?_
  intro t w
  have hf' : t.N d s.val = 1 := by rw [w.frame.N _ (by omega)]; simp [u,hf]
  have hk' : t.R d s.val = l.key := by rw [w.reals]; simp [u]
  have hj' : t.N (d+1) s.val = l.data.1.val := by rw [w.frame.N _ (by omega)]; simp [u]
  refine ⟨⟨m.copied w e.count,hf',hk',hj',w.value⟩,?_,?_,?_,w.value⟩
  · rw [w.frame.n _ (by unfold copyTemp; omega)]; simp [u,hr]
  · rw [w.frame.r _ (by unfold copyTemp; omega)]; simp [u]
  rw [w.frame.n _ (by unfold copyTemp; omega)]; simp [u]

lemma copyLabel_spec (e : Env L b n h) (hs : h.n 49 = s.val)
    (hd : c = 38 ∧ d = 41 ∨ c = 41 ∧ d = 38)
    {q : Option (Label n b)} (a : LabelAt h c s q) :
    Runs p L (copyLabel c (c+1) (c+2) d (d+1) (d+2)) h (labelCost L n)
      (fun t ↦ Placed h d s q t ∧ Choice t 53 d s q) := by
  let x := h.N c s.val
  let u := (h.set 53 x).put d s.val x
  have m : Modified h u d s :=
    ((Modified.refl _).set (by unfold sweep inside; omega) (by decide) _).flag _
  have he : u.n 53 = x := by simp [u]
  have hf : u.N d s.val = x := by simp [u]
  have ht := m.env e
  unfold copyLabel labelCost
  refine Step.seq (Step.get (by decide) ⟨by omega,by omega⟩ ⟨by decide,by decide⟩
    (e.vec (by unfold buffer; omega) hs s.isLt) (y := x) rfl) <|
    Step.seq (Step.put ⟨by decide,by decide⟩ ⟨by omega,by omega⟩ ⟨by decide,by decide⟩
      (x := s.val) (y := x) ⟨e.active _ (by unfold buffer; omega),
        by simpa [show d ≠ 53 by omega] using e.ptr d (by unfold buffer; omega),
        by simp [e.zero],by simp [hs],s.isLt.trans_le e.space⟩ (by simp)) ?_
  apply Runs.ifN (by decide) (by decide) (by decide) (by decide)
  · intro hz
    change u.n 53 ≤ u.n 4 at hz
    rw [he,ht.zero,Nat.le_zero] at hz
    cases q with
    | none =>
      refine Runs.weaken (Step.nop.done ⟨⟨m,hf.trans hz⟩,he.trans hz⟩) ?_
      unfold transferCost
      omega
    | some l => exact (show (0 : ℕ) ≠ 1 by decide) (hz.symm.trans a.1) |>.elim
  intro hz
  change ¬u.n 53 ≤ u.n 4 at hz
  rw [he,ht.zero,Nat.le_zero] at hz
  cases q with
  | none => exact (hz a).elim
  | some l =>
    have ha := a.move (same_frame m.frame (by unfold region; intros; omega)) e.count
    apply (transfer_spec ht (m.counter.trans hs) hd ha (hf.trans a.1) (he.trans a.1)).post
    exact fun _ hw ↦ ⟨⟨m.trans hw.1.1,hw.1.2⟩,hw.2⟩

end OnlineMetricMatching.RunningTime.Paths
