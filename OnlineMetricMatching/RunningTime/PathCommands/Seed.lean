module

public import OnlineMetricMatching.RunningTime.PathCommands.Labels

/-!
# Initialize free terminal labels

Occupied copies have no zero-edge route to a free copy. At a free
terminal the initialized key is zero and the old optimum is copied
without changing any assignment. The scan does not touch the input.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.Paths
open Finset Function

open RAM Cmd Code
variable {k T b n : ℕ} {p : Ports k T} {L : Layout} {h g t : Heap}
attribute [local simp] Heap.set Heap.put Heap.real Heap.store

variable {a : Fin n → Fin b} {s : Fin b}

def seedBranch := seq (put 3 38 49) <| seq (put 49 39 49) <|
  seq (op (.cast 49 4)) <| seq (putCost 49 38 49) (copyRow 35 4 40 49)

def seedCost (L : Layout) (n : ℕ) :=
  1+L.charge+(1+L.charge+(1+1+(1+L.charge+rowTime L n)))

lemma seed_free (e : Env L b n h) (hs : h.n 49 = s.val) (ha : Stored h 35 a) :
    Runs p L seedBranch h (seedCost L n) (Placed h 38 s (some ⟨0,s,a⟩)) := by
  let u := (((h.put 38 s.val 1).put 39 s.val s.val).real 49 (h.n 4 : ℝ)).store 38 s.val 0
  have m : Modified h u 38 s :=
    ((((Modified.refl h).flag 1).fresh _).real (Or.inl rfl) _).price _
  have d := m.env e
  have hr : Assigned u 35 (0*b) a := by
    intro i
    simpa [u] using ha i
  unfold seedBranch seedCost
  refine Step.seq (Step.put ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
      (x := s.val) (y := 1)
      ⟨e.active _ (by unfold buffer; omega),by simpa using e.ptr 38 (by unfold buffer; omega),
        by simp [e.zero],by simp [hs],s.isLt.trans_le e.space⟩
      (by simp [e.one])) <|
    Step.seq (Step.put ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
      (x := s.val) (y := s.val)
      ⟨e.active _ (by unfold buffer; omega),by simpa using e.ptr 39 (by unfold buffer; omega),
        by simp [e.zero],by simp [hs],s.isLt.trans_le e.space⟩
      (by simp [hs])) <|
    Step.seq (Step.cast (by decide) ⟨by decide,by decide⟩) <|
    Step.seq (Step.putCost (by decide) ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
      (x := s.val) (y := 0)
      ⟨e.active _ (by unfold buffer; omega),by simpa using e.ptr 38 (by unfold buffer; omega),
        by simp [e.zero],by simp [hs],s.isLt.trans_le e.space⟩
      (by simp [e.zero])) <|
    Runs.post (copyRow_spec (src := 35) (dst := 40) (i := 4) (j := 49) (v := s.val)
      d (by unfold buffer; omega) (by unfold buffer; omega) (by decide) ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
      (by unfold copyTemp; omega) (by unfold copyTemp; omega) d.zero (m.counter.trans hs)
      (Nat.zero_lt_of_lt e.count) s.isLt hr) ?_
  intro t ht
  refine ⟨m.copied ht e.count,?_,?_,?_,ht.value⟩
  · rw [ht.frame.N 38 (by decide)]; simp [u]
  · rw [ht.reals]; simp [u]
  rw [ht.frame.N 39 (by decide)]; simp [u]

lemma seed_spec (e : Env L b n h) (ha : Stored h 35 a) (ho : Owners h a)
    (C : Fin n → Fin b → ℝ) :
    Runs p L seed h (eachTime b (1+L.charge+(1+seedCost L n)))
      (fun t ↦ Frame h t sweep (region 38) ∧ Full t 38 (table C a 0)) := by
  apply full_sweep e
  intro s r f hs
  rw [table_zero,initial]
  have d := e.move f (by unfold sweep inside temp; intros; omega)
  let z := r.N 45 s.val
  have h52 : Modified r (r.set 52 z) 38 s :=
    (Modified.refl _).set (by unfold sweep inside; omega) (by decide) _
  have u := h52.env d
  have hz : (r.set 52 z).n 52 = z := by simp
  have hr : (r.set 52 z).n 49 = s.val := h52.counter.trans hs
  refine Step.seq (Step.get (by decide) ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
    (d.vec (by unfold buffer; omega) hs s.isLt) (y := z) rfl) ?_
  apply Runs.ifN (by decide) (by decide) (by decide) (by decide)
  · intro hb
    rw [u.copies,hz] at hb
    cases he : owner a s with
    | none =>
      have hi : Stored (r.set 52 z) 35 a := fun i ↦ by
        change r.N 35 _ = _
        rw [f.N _ (by unfold region; omega),ha]
      apply (seed_free u hr hi).post
      exact fun _ ht ↦ ⟨h52.trans ht.1,ht.2⟩
    | some l =>
      have ht : z = l.data.rev.val := by
        unfold z
        rw [f.N _ (by unfold region; omega),← owner_some he,ho.busy]
      exact (not_lt_of_ge hb (ht.trans_lt (l.data.rev.isLt.trans e.count))).elim
  intro hb
  rw [u.copies,hz] at hb
  cases he : owner a s with
  | none =>
    have ht : z = b := (congrFun (f.N 45 (by unfold region; omega)) _).trans (ho.free s he)
    exact (hb ht.ge).elim
  | some l =>
    apply Runs.weaken (Step.done (Step.put ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
      (u.vec (by unfold buffer; omega) hr s.isLt) u.zero) ?_)
    · unfold seedCost; omega
    exact ⟨h52.flag _,by simp [LabelAt]⟩

end OnlineMetricMatching.RunningTime.Paths
