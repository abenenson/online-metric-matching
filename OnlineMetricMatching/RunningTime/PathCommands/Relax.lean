module

public import OnlineMetricMatching.RunningTime.PathCommands.Edges

/-!
# Relaxing one occupied copy

A free target retains its existing label. An occupied target reads
the unique displaced row, scans possible continuations, and writes the
selected key, terminal label and flag. All reads of earlier paths use
the previous generation.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.Paths
open Finset Function

open RAM Cmd Code
variable {k T b n : ℕ} {p : Ports k T} {L : Layout} {h g t : Heap}
attribute [local simp] Heap.set Heap.put Heap.real Heap.store

variable {s : Fin b} {i : Fin n} {a : Fin n → Fin b} {C : Fin n → Fin b → ℝ}
    {w : Fin b → ℝ} {q : Option (Label n b)} {D : Table n b}

def saveChoice := seq (put 54 41 49) <|
  branch (.natLE 54 4) nop (seq (putCost 49 41 49) (put 58 42 49))

def saveChoiceTime (L : Layout) := 1+L.charge+(1+(1+L.charge+L.charge))

lemma saveChoice_spec (e : Env L b n h) (hs : h.n 49 = s.val) (hq : Choice h 54 41 s q) :
    Runs p L saveChoice h (saveChoiceTime L) (Placed h 41 s q) := by
  have m : Modified h (h.put 41 s.val (h.n 54)) 41 s := (Modified.refl _).flag _
  unfold saveChoice saveChoiceTime
  refine Step.seq (Step.put ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
    (e.vec (by unfold buffer; omega) hs s.isLt) rfl) ?_
  apply Runs.ifN (by decide) (by decide) (by decide) (by decide)
  · intro hz
    simp [e.zero] at hz
    cases q with
    | none =>
      exact (Step.nop.done ⟨m,by simp [LabelAt,hz]⟩).weaken (by omega)
    | some l => rw [hq.1] at hz; contradiction
  intro hz
  simp [e.zero] at hz
  cases q with
  | none => exact (hz hq).elim
  | some l =>
    obtain ⟨hf,hk,hj,hr⟩ := hq
    refine Step.seq (Step.putCost (by decide) ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
      (x := s.val) (y := l.key)
      ⟨e.active _ (by unfold buffer; omega),by simpa using e.ptr 41 (by unfold buffer; omega),
        by simp [e.zero],by simp [hs],s.isLt.trans_le e.space⟩
      (by simp [hk])) <|
      Step.done (Step.put ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
      (x := s.val) (y := l.data.1.val)
      ⟨e.active _ (by unfold buffer; omega),by simpa using e.ptr 42 (by unfold buffer; omega),
        by simp [e.zero],by simp [hs],s.isLt.trans_le e.space⟩
      (by simp [hj])) ?_
    exact ⟨(m.price _).fresh _,by simp [hf],by simp,by simp,hr⟩

def occupiedCmd := seq (op (.copyN 54 53)) <|
  seq (readR 51 34 32 52 49) <| seq (each 50 32 tryEdge) saveChoice

def occupiedTime (L : Layout) (n b : ℕ) :=
  1+1+(1+L.charge+(1+scanTime L n b+saveChoiceTime L))

lemma occupied_spec (e : Env L b n h) (hs : h.n 49 = s.val) (hi : h.n 52 = i.rev.val)
    (he : a i = s) (hc : Costs h C w) (hq : Choice h 53 41 s q) (hd : Full h 38 D) :
    Runs p L occupiedCmd h (occupiedTime L n b) (Placed h 41 s (prefer q (row C a D i))) := by
  let r := h.set 54 (h.n 53)
  let u := r.real 51 (r.R 34 (i.rev.val*b+s.val))
  have m : Modified h r 41 s :=
    (Modified.refl _).set (by unfold sweep inside; omega) (by decide) _
  have mu : Modified h u 41 s := m.real (by unfold sweep inside; omega) _
  have hv : u.r 51 = C i (a i) := by rw [he]; simpa [u,r] using hc.old i s
  have hq' : Choice u 54 41 s q := by cases q <;> simpa [u,r,Choice,Assigned] using hq
  have hdu : Full u 38 D := fun j ↦
    (hd j).move (same_frame mu.frame (by unfold region; intros; omega)) e.count
  unfold occupiedCmd occupiedTime
  refine Step.seq (Step.copyN (by decide) ⟨by decide,by decide⟩) <|
    Step.seq (Step.readR (by decide) ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
      ((m.env e).mat (by unfold buffer; omega) (by simp [r,hi]) (m.counter.trans hs)
        (i.rev.isLt.trans e.count) s.isLt)) <|
    Runs.seq (edges_spec (mu.env e) (mu.counter.trans hs) (by simp [hi]) hv
      ⟨hc.old,hc.new⟩ hq' hdu) ?_
  rintro t ⟨m',ht⟩
  have z := mu.trans m'
  apply (saveChoice_spec (z.env e) (z.counter.trans hs) ht).post
  exact fun _ hw ↦ ⟨z.trans hw.1,hw.2⟩

def relaxTime (L : Layout) (n b : ℕ) :=
  1+labelCost L n+(1+L.charge+(1+occupiedTime L n b))

lemma relax_spec (e : Env L b n h) (hs : h.n 49 = s.val) (ho : Owners h a)
    (hc : Costs h C w) (hd : Full h 38 D) :
    Runs p L relaxCopy h (relaxTime L n b) (Placed h 41 s (relax C a D s)) := by
  unfold relaxCopy relaxTime
  apply (copyLabel_spec (c := 38) (d := 41) e hs (by omega) (hd s)).seq
  rintro r ⟨⟨m,hr⟩,hq⟩
  let u := r.set 52 (r.N 45 s.val)
  have mu : Modified h u 41 s := m.set (by unfold sweep inside; omega) (by decide) _
  have d := mu.env e
  have he : u.n 52 = h.N 45 s.val := by simp [u,m.frame.N 45 (by unfold region; omega)]
  refine Step.seq (Step.get (by decide) ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
    ((m.env e).vec (by unfold buffer; omega) (m.counter.trans hs) s.isLt) rfl) ?_
  apply Runs.ifN (by decide) (by decide) (by decide) (by decide)
  · intro hz
    change u.n 32 ≤ u.n 52 at hz
    rw [d.copies,he] at hz
    cases ha : owner a s with
    | none =>
      rw [relax,ha]
      refine Runs.weaken (Step.nop.done ⟨mu,?_⟩) (by unfold occupiedTime; omega)
      exact hr.move ⟨rfl,rfl,rfl,fun _ _ ↦ rfl⟩ e.count
    | some l =>
      have hv := ho.busy l.data
      rw [owner_some ha] at hv
      rw [hv] at hz
      exact (not_lt_of_ge hz (l.data.rev.isLt.trans e.count)).elim
  intro hz
  change ¬u.n 32 ≤ u.n 52 at hz
  rw [d.copies,he] at hz
  cases ha : owner a s with
  | none => exact (hz (ho.free s ha).ge).elim
  | some l =>
    have hv := ho.busy l.data
    rw [owner_some ha] at hv
    have hdu : Full u 38 D := fun j ↦
      (hd j).move (same_frame mu.frame (by unfold region; intros; omega)) e.count
    have hcu : Costs u C w := by
      have er := mu.frame.R 34 (by unfold region; omega)
      exact ⟨fun i j ↦ by rw [er,hc.old],fun j ↦ by rw [er,hc.new]⟩
    have hqu : Choice u 53 41 s (D.get s) := by
      generalize D.get s = z at hq ⊢
      cases z <;> simpa [u,Choice,Assigned] using hq
    rw [relax,ha]
    apply (occupied_spec d (mu.counter.trans hs) (he.trans hv) (owner_some ha) hcu hqu hdu).post
    exact fun _ hw ↦ ⟨mu.trans hw.1,hw.2⟩

lemma relax_all (e : Env L b n h) (ho : Owners h a) (hc : Costs h C w) {z : ℕ}
    (hd : Full h 38 (table C a z)) :
    Runs p L (each 49 32 relaxCopy) h (eachTime b (relaxTime L n b))
      (fun t ↦ Frame h t sweep (region 41) ∧ Full t 41 (table C a (z+1))) := by
  apply full_sweep e
  intro s r f hs
  rw [table_next]
  have d := e.move f (by unfold sweep inside temp; intros; omega)
  have hdu : Full r 38 (table C a z) := fun j ↦
    (hd j).move (same_frame f (by unfold region; intros; omega)) e.count
  have hcu : Costs r C w := by
    have er := f.R 34 (by unfold region; omega)
    exact ⟨fun i j ↦ by rw [er,hc.old],fun j ↦ by rw [er,hc.new]⟩
  have hu : Owners r a := by
    have er := f.N 45 (by unfold region; omega)
    exact ⟨fun i hi ↦ by rw [er,ho.free i hi],fun j ↦ by rw [er,ho.busy]⟩
  exact relax_spec d hs hu hcu hdu

lemma restore_all (e : Env L b n h) (hd : Full h 41 D) :
    Runs p L (each 49 32 (copyLabel 41 42 43 38 39 40)) h (eachTime b (labelCost L n))
      (fun t ↦ Frame h t sweep (region 38) ∧ Full t 38 D) := by
  apply full_sweep e
  intro s r f hs
  have d := e.move f (by unfold sweep inside temp; intros; omega)
  have hu := (hd s).move (same_frame f (by unfold region; intros; omega)) e.count
  exact (copyLabel_spec (c := 41) (d := 38) d hs (by omega) hu).post fun _ h' ↦ h'.1

end OnlineMetricMatching.RunningTime.Paths
