module

public import OnlineMetricMatching.RunningTime.PathCommands.Accept

/-!
# Costed scan of the residual edges

An occupied copy can displace its row to any copy with a finite
suffix distance. The running incumbent includes the original label
and wins all ties. The actual scan therefore agrees with the
left-associated prefix minimum, including absent candidates.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.Paths
open Finset Function

open RAM Cmd Code
variable {k T b n : ℕ} {p : Ports k T} {L : Layout} {h g t : Heap}
attribute [local simp] Heap.set Heap.put Heap.real Heap.store

variable {s u : Fin b} {i : Fin n} {a : Fin n → Fin b} {C : Fin n → Fin b → ℝ}
    {w : Fin b → ℝ} {q z : Option (Label n b)} {D : Table n b}

def edgeTime (L : Layout) (n : ℕ) := 1+L.charge+
  (1+(1+L.charge+(1+1+(1+L.charge+(1+1+(1+(1+acceptTime L n)))))))

lemma edge_spec (e : Env L b n h) (hs : h.n 49 = s.val) (hu : h.n 50 = u.val)
    (hi : h.n 52 = i.rev.val) (hv : h.r 51 = C i (a i)) (hc : Costs h C w)
    (hq : Choice h 54 41 s q) (hl : LabelAt h 38 u z) :
    Runs p L tryEdge h (edgeTime L n)
      (Tried h s (prefer q (z.map (Paths.advance C a i u)))) := by
  let r := h.set 53 (h.N 38 u.val)
  have m : Modified h r 41 s :=
    (Modified.refl _).set (by unfold sweep inside; omega) (by decide) _
  have hr : r.n 53 = h.N 38 u.val := by simp [r]
  have d := m.env e
  unfold tryEdge edgeTime
  refine Step.seq (Step.get (by decide) ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
    (e.vec (by unfold buffer; omega) hu u.isLt) rfl) ?_
  apply Runs.ifN (by decide) (by decide) (by decide) (by decide)
  · intro hz
    rw [hr,d.zero,Nat.le_zero] at hz
    cases z with
    | some l => exact (show (0 : ℕ) ≠ 1 by decide) (hz.symm.trans hl.1) |>.elim
    | none =>
      simp only [Option.map_none,prefer_empty]
      refine Runs.weaken (Step.nop.done ⟨m,by simp,by simp,rfl,?_⟩) (by omega)
      cases q <;> simpa [r,Choice,Assigned] using hq
  intro hz
  rw [hr,d.zero,Nat.le_zero] at hz
  cases z with
  | none => exact (hz hl).elim
  | some l =>
    let x := r.R 34 (i.rev.val*b+u.val)
    let t := (((r.real 50 x).real 50 (x-r.r 51)).real 52 l.key).real 50 (l.key+(x-r.r 51))
    have mt : Modified h t 41 s :=
      (((m.real (by unfold sweep inside; omega) _).real
        (by unfold sweep inside; omega) _).real
        (by unfold sweep inside; omega) _).real (by unfold sweep inside; omega) _
    have he : t.r 50 = (Paths.advance C a i u l).key := by
      have ha : x = C i u := hc.old i u
      simp [t,ha,r,hv,Paths.advance]
    have ht : t.n 50 = h.n 50 := by simp [t,r]
    have hi' : t.n 52 = h.n 52 := by simp [t,r]
    have hv' : t.r 51 = h.r 51 := by simp [t,r]
    have hq' : Choice t 54 41 s q := by cases q <;> simpa [t,r,Choice,Assigned] using hq
    have hk : Keyed t 54 49 q := by
      cases q with
      | none => exact hq'
      | some l => exact ⟨hq'.1,hq'.2.1⟩
    have hw := accept_spec (mt.env e) (mt.counter.trans hs) (ht.trans hu) (hi'.trans hi)
      (hl.move (same_frame mt.frame (by unfold region; intros; omega)) e.count) he (p := p)
    have hw' : Runs p L accept t (acceptTime L n) (Tried h s (some (Paths.advance C a i u l))) :=
      hw.post fun _ hg ↦ ⟨mt.trans hg.modif,hg.next.trans ht,hg.owner.trans hi',hg.cost.trans hv',hg.choice⟩
    refine Step.seq (Step.readR (by decide) ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
      (d.mat (by unfold buffer; omega) (by simp [r,hi]) (by simp [r,hu])
        (i.rev.isLt.trans e.count) u.isLt)) <|
      Step.seq (Step.sub (by decide) (by decide) (by decide)) <|
      Step.seq (Step.getCost (by decide) ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
        (x := u.val) (y := l.key) ⟨d.active _ (by unfold buffer; omega),
          by simpa using e.ptr 38 (by unfold buffer; omega),by simp [e.zero],by simp [hu],
          u.isLt.trans_le d.space⟩ (by exact hl.2.1)) <|
      Step.seq (Step.add (by decide) (by decide) (by decide)) ?_
    exact compare_spec ⟨by decide,by decide⟩ (by decide) (mt.env e).zero
      (by unfold acceptTime; omega) hk he ⟨mt,ht,hi',hv',hq'⟩ hw'

def scanTime (L : Layout) (n b : ℕ) := eachTime b (edgeTime L n)

lemma edges_spec (e : Env L b n h) (hs : h.n 49 = s.val) (hi : h.n 52 = i.rev.val)
    (hv : h.r 51 = C i (a i)) (hc : Costs h C w)
    (hq : Choice h 54 41 s q) (hd : Full h 38 D) :
    Runs p L (each 50 32 tryEdge) h (scanTime L n b)
      (fun t ↦ Modified h t 41 s ∧ Choice t 54 41 s (prefer q (row C a D i))) := by
  let f := fun u ↦ (D.get u).map (Paths.advance C a i u)
  let I := fun j t ↦ Modified h t 41 s ∧ t.n 50 = j ∧ t.n 52 = i.rev.val ∧
    t.r 51 = C i (a i) ∧ Choice t 54 41 s (prefer q (partialScan f j))
  apply Runs.eachBound I _ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ (by decide) e.copies
  · refine ⟨(Modified.refl _).set (by unfold sweep inside; omega) (by decide) _,
      by simp,by simpa using hi,hv,?_⟩
    rw [partialScan,prefer_empty]
    cases q <;> simpa [Choice,Assigned] using hq
  · rintro j hj r ⟨m,hr,hi',hv',hq'⟩
    have hcr : Costs r C w := by
      have er := m.frame.R 34 (by unfold region; omega)
      exact ⟨fun i j ↦ by rw [er,hc.old],fun j ↦ by rw [er,hc.new]⟩
    let u : Fin b := ⟨j,hj⟩
    have hl := (hd u).move (same_frame m.frame (by unfold region; intros; omega)) e.count
    apply (edge_spec (m.env e) (m.counter.trans hs) (u := u) hr hi' hv' hcr hq' hl).post
    intro t ht
    refine ⟨(m.trans ht.modif).set (by unfold sweep inside; omega) (by decide) _,
      by simp [ht.next,hr],by simpa using ht.owner.trans hi',ht.cost.trans hv',?_⟩
    rw [partial_succ _ hj,← prefer_assoc]
    generalize he : prefer (prefer q (partialScan f j)) (f ⟨j,hj⟩) = o
    have ht' : Choice t 54 41 s o := he ▸ ht.choice
    cases o <;> simpa [Choice,Assigned] using ht'
  rintro t ⟨m,_,_,_,ht⟩
  rw [partial_full] at ht
  exact ⟨m,ht⟩

end OnlineMetricMatching.RunningTime.Paths
