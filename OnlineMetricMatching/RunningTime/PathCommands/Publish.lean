module

public import OnlineMetricMatching.RunningTime.PathCommands.Rounds

/-!
# Publish a cheapest augmentation

After the bounded search, move the winning row to the optimum array,
append its free terminal to the irrevocable recommendations, and add
the signed increment. The exported command theorem covers arbitrary
real cost rows, including rows used by normalized local guides.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.Paths
open Finset Function

open RAM Cmd Code
variable {k T b n : ℕ} {p : Ports k T} {L : Layout} {h g t : Heap}
attribute [local simp] Heap.set Heap.put Heap.real Heap.store

open Work
variable {C : Fin n → Fin b → ℝ} {w : Fin b → ℝ}

def pathReg (j : ℕ) := j = 32 ∨ queryReg j
def pathSlot (j : ℕ) := j = 35 ∨ j = 36 ∨ scratch j

structure SnapshotAt (h : Heap) (s : Snapshot n b) : Prop where
  best : Stored h 35 s.best
  run : Stored h 36 s.run
  amount : h.r 32 = s.amount

def publishTime (L : Layout) (n : ℕ) :=
  1+rowTime L n+(1+L.charge+(1+L.charge+(1+L.charge+1)))

def augmentTime (L : Layout) (b : ℕ) := 1+searchTime L b b+publishTime L b

lemma tail_row {a : Fin (n+1) → Fin b} (h : Heap) (ha : Stored h 44 a) :
    Assigned h 44 (0*b) (Fin.tail a) := by
  intro i
  simpa [Fin.tail,Fin.rev_succ] using ha i.succ

lemma publish_spec (e : Env L b n h) {s : Snapshot n b} (hs : SnapshotAt h s)
    {z : Entry (Output n b)} (hz : Best h (some z)) :
    Runs p L publish h (publishTime L n)
      (fun t ↦ Frame h t pathReg pathSlot ∧ t.n 32 = b ∧ t.n 37 = z.data.fresh.val ∧
        SnapshotAt t (record s z)) := by
  obtain ⟨_,hk,hf,ha⟩ := hz
  unfold publish publishTime
  apply (copyRow_spec (src := 44) (dst := 35) (i := 4) (j := 4)
    e (by unfold buffer; omega) (by unfold buffer; omega) (by decide) ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
    (by unfold copyTemp; omega) (by unfold copyTemp; omega) e.zero e.zero
    (Nat.zero_lt_of_lt e.count) (Nat.zero_lt_of_lt e.count) (tail_row _ ha)).seq
  intro r w
  have d := e.move w.frame (by unfold copyTemp temp; intros; omega)
  have h0 : r.N 44 n = (z.data.best 0).val := by rw [w.frame.N _ (by decide)]; simpa using ha 0
  have hr : r.n 37 = z.data.fresh.val := (w.frame.n _ (by unfold copyTemp; omega)).trans hf
  have ht : r.r 48 = z.key := (w.frame.r _ (by unfold copyTemp; omega)).trans hk
  have hu : r.r 32 = s.amount := (w.frame.r _ (by unfold copyTemp; omega)).trans hs.amount
  let u := r.set 56 (z.data.best 0).val
  let v := u.put 35 n (z.data.best 0).val
  have du : Env L b n u := d.move (arrays := onlySlot 35)
    ((Frame.refl _).set (d := 56) (u := temp) (by unfold temp; omega) _) (fun _ hh ↦ hh)
  have dv : Env L b n v := du.move (arrays := onlySlot 35)
    ((Frame.refl _).put (d := 35) (u := temp) (by rfl) _ _) (fun _ hh ↦ hh)
  have hv : v.n 37 = z.data.fresh.val := by simp [v,u,hr]
  refine Step.seq (Step.get (by decide) ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
      (d.vec (by unfold buffer; omega) d.rows e.count) h0) <|
    Step.seq (Step.put ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
      (du.vec (by unfold buffer; omega) du.rows e.count) (y := (z.data.best 0).val) (by simp [u])) <|
    Step.seq (Step.put ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
      (dv.vec (by unfold buffer; omega) dv.rows e.count) hv) <|
    Step.done (Step.add (by decide) (by decide) (by decide)) ?_
  have hb : Stored v 35 z.data.best := by
    have hh : Assigned u 35 (0*b) (Fin.tail z.data.best) := w.value
    simpa only [push,Fin.cons_self_tail] using store_push hh (z.data.best 0)
  have hra : Assigned v 36 (0*b) s.run := by
    intro i
    simpa [v,u,w.frame.N 36 (by decide)] using hs.run i
  refine ⟨?_,dv.copies,hv,?_,store_push hra z.data.fresh,?_⟩
  · refine Frame.real (Frame.put (Frame.put (Frame.set ?_ ?_ _) ?_ _ _) ?_ _ _) ?_ _
    · exact w.frame.widen (by unfold pathReg queryReg temp copyTemp; intros; omega)
        (by unfold pathSlot; intros; omega)
    all_goals norm_num [pathReg,queryReg,temp,pathSlot,scratch]
  · intro i
    simpa [record,v,u] using hb i
  simp [record,v,u,hu,ht]

lemma time_le (L : Layout) (hn : n ≤ b) :
    1+searchTime L n b+publishTime L n ≤ augmentTime L b := by
  unfold augmentTime searchTime initTime cycleTime relaxTime labelCost transferCost
    occupiedTime scanTime edgeTime acceptTime firstTime saveTime seedCost publishTime rowTime eachTime
  gcongr

theorem augmentCmd_spec (e : Env L b n h) (hc : Costs h C w) (hn : n+1 ≤ b)
    (hs : SnapshotAt h (snapshot C (Nat.le_of_succ_le hn))) :
    Runs p L augmentCmd h (augmentTime L b)
      (fun t ↦ Frame h t pathReg pathSlot ∧ t.n 32 = b ∧
        t.n 37 = ((optimize (push w C) hn).run 0).val ∧ SnapshotAt t (snapshot (push w C) hn)) := by
  let r := optimize C (Nat.le_of_succ_le hn)
  let z := (solve C w r.best).get (solve_some C w r.best r.optimal hn)
  have he : solve C w r.best = some z := (Option.some_get _).symm
  have hu := (solve_correct C w r.best r.optimal he).increment
  have hv : record (snapshot C (Nat.le_of_succ_le hn)) z = snapshot (push w C) hn := by
    have hi : score C r.best + z.key = score (push w C) z.data.best := by rw [hu]; ring
    simp only [snapshot,optimize_push,record]
    change Snapshot.mk z.data.best (push z.data.fresh r.run) (score C r.best + z.key) = _
    rw [hi]
    rfl
  apply Runs.weaken _ (time_le _ e.count.le)
  apply (rounds_spec e hc r.optimal.1 hs.best).seq
  rintro t ⟨f,ht⟩
  rw [he] at ht
  have hs' : SnapshotAt t (snapshot C (Nat.le_of_succ_le hn)) :=
    ⟨fun i ↦ by rw [f.N _ (by unfold scratch; omega),hs.best],
      fun i ↦ by rw [f.N _ (by unfold scratch; omega),hs.run],
      (f.r _ (by unfold queryReg temp; omega)).trans hs.amount⟩
  apply (publish_spec (e.query f) hs' ht).post
  rintro u ⟨g,hb,hf,hv'⟩
  rw [hv] at hv'
  refine ⟨(f.widen (fun _ hh ↦ Or.inr hh) (fun _ hh ↦ Or.inr (Or.inr hh))).trans g,hb,?_,hv'⟩
  rw [optimize_push]
  exact hf

end OnlineMetricMatching.RunningTime.Paths
