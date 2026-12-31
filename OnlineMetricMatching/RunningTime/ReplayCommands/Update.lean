module

public import OnlineMetricMatching.RunningTime.ReplayCommands.Invariant

/-!
# Advance the matching and detect strict overflow

The new optimum is the score of the published injection. Increment
the matching and replay lengths, then compare that score with the
saved threshold. The command sets its reset bit exactly when the
mathematical replay changes budget.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.Doubling
open Finset Function

open RAM Cmd Paths.Code
variable {k n T : ℕ} {p : Ports k T} {L : Layout} {h g : Heap}
open Code
attribute [local simp] Heap.set Heap.put Heap.real Heap.store
variable {X : Type} [MetricSpace X] {v : Fin k → X}
    {d a B : ℕ} {s₀ s t : State} {ω : Tape T} {policy : Cmd} {f : Family v}
    {b : Budgets v} {c : Local.Part X b.val} {e : Numbering v c} {x : Fin n → X}
open Local
open scoped Classical

variable {y : X} {hn : n ≤ Fintype.card (Fin k)}

variable {sim : Simulation v}

def updateTime (L : Layout) (k : ℕ) :=
  1+appendTime L k+(1+Paths.augmentTime L k+(1+1+(1+1+4)))

lemma bump_spec (h : Heap) (hr : h.n 33 = n) (hl : h.n 68 = n)
    (hone : h.n 3 = 1) (ho : h.r 32 = opt v (push y x)) (hb : h.r 64 = budget v x)
    (hn : n + 1 ≤ Fintype.card (Fin k)) :
    Runs p L (seq (inc 33) (seq (inc 68) resetCmd)) h (1+1+(1+1+4))
      (fun t ↦ Frame h t (fun i ↦ i = 33 ∨ i = 68 ∨ i = 64) noArray ∧
        t.n 33 = n+1 ∧ t.n 68 = n+1 ∧ t.r 64 = budget v (push y x) ∧
        (t.n 64 = 0 ↔ budget v x = budget v (push y x))) := by
  refine Step.seq (Step.succ (by decide) ⟨by decide,by decide⟩) <|
    Step.seq (Step.succ (by decide) ⟨by decide,by decide⟩) ?_
  apply (reset_heap (h := (h.set 33 (h.n 33 + 1)).set 68 ((h.set 33 (h.n 33 + 1)).n 68 + 1))
    (by simp [hone]) ho hb hn).post
  rintro t ⟨f,ht,he⟩
  refine ⟨?_,by rw [f.n 33 (by decide)]; simp [hr],by rw [f.n 68 (by decide)]; simp [hl],ht,he⟩
  refine Frame.trans ?_ (f.widen (by intros; omega) (fun _ hh ↦ hh))
  exact Frame.set (Frame.set (Frame.refl _) (by omega) _) (by omega) _

lemma update_spec (hn : n+1 ≤ Fintype.card (Fin k))
    (q : Prefix k d a ω s₀ v x (Nat.le_of_succ_le hn) h)
    (r : Prior sim x (Nat.le_of_succ_le hn) h) (hb : h.r 64 = budget v x)
    (l : Fin k) (hl : h.n 67 = l.val) (he : v l = y) :
    Runs p (blocks k d a s₀) updateCmd h (updateTime (blocks k d a s₀) k)
      (fun t ↦ Prefix k d a ω s₀ v (push y x) hn t ∧
        Prior sim x (Nat.le_of_succ_le hn) t ∧ t.r 64 = budget v (push y x) ∧
        (t.n 64 = 0 ↔ budget v x = budget v (push y x))) := by
  have hk : n < k := by simpa using hn
  unfold updateCmd updateTime
  apply (append_spec q.fixed.va (q.env hk) q.fixed.metric q.projected q.costs l hl he).seq
  rintro u ⟨fu,pu,cu⟩
  have ru := r.move fu (by unfold loopReg; omega) (by unfold appendSlot; omega)
    (by unfold appendSlot; omega)
  have fixedU := q.fixed.move fu (by unfold stableReg uses loopReg; intros; omega)
    (by unfold appendSlot; omega)
  have envU : Paths.Env (blocks k d a s₀) k n u := by
    have e := q.env hk
    have hlow (i : ℕ) (hi : i < 89) : u.n i = h.n i := fu.n i (by unfold loopReg; omega)
    exact ⟨(hlow _ (by decide)).trans e.one,fixedU.va.zero,(hlow _ (by decide)).trans q.copies,
      (hlow _ (by decide)).trans q.rows,e.count,e.fits,e.active,fun j hj ↦
        (hlow _ (by unfold Paths.buffer at hj; omega)).trans (e.ptr _ hj)⟩
  have hs : Paths.SnapshotAt u (Paths.Work.snapshot (Paths.ordinary v ∘ x) (Nat.le_of_succ_le hk)) :=
    ⟨fun i ↦ by rw [fu.N 35 (by unfold appendSlot; omega),q.snapshot.best],
      fun i ↦ by rw [fu.N 36 (by unfold appendSlot; omega),q.snapshot.run],
      (fu.r 32 (by unfold loopReg; omega)).trans q.snapshot.amount⟩
  apply (Paths.augmentCmd_spec envU cu hk hs).seq
  rintro t ⟨ft,h32,_,hs'⟩
  have fixedT := fixedU.move ft
    (by unfold stableReg uses Paths.pathReg Paths.queryReg Paths.temp; intros; omega)
    (by unfold Paths.pathSlot Paths.scratch; omega)
  have rt := ru.move ft (by unfold Paths.pathReg Paths.queryReg Paths.temp; omega)
    (by unfold Paths.pathSlot Paths.scratch; omega) (by unfold Paths.pathSlot Paths.scratch; omega)
  have h33 := (ft.n 33 (by unfold Paths.pathReg Paths.queryReg Paths.temp; omega)).trans envU.rows
  have h68 := (ft.n 68 (by unfold Paths.pathReg Paths.queryReg Paths.temp; omega)).trans
    ((fu.n 68 (by unfold loopReg; omega)).trans q.len)
  have ht := (ft.r 64 (by unfold Paths.pathReg Paths.queryReg Paths.temp; omega)).trans
    ((fu.r 64 (by unfold loopReg; omega)).trans hb)
  have pt := pu.move ft (by unfold Paths.pathSlot Paths.scratch; omega)
  have ct := costRows_push (cu.move ft (by unfold Paths.pathSlot Paths.scratch; omega))
  rw [push,← Fin.comp_cons] at hs'
  have ho : t.r 32 = opt v (push y x) := hs'.amount.trans (Paths.prefixCost_eq v _ hn)
  apply (bump_spec t h33 h68 ((fixedT.boot.low 3 (by decide) (by decide)).trans
    fixedT.boot.start.one) ho ht hn).post
  rintro w ⟨fw,hw33,hw68,hw64,hw⟩
  refine ⟨⟨fixedT.move fw (by unfold stableReg uses; intros; omega) id,
    (fw.n _ (by omega)).trans h32,hw33,hw68,pt.move fw id,?_,?_⟩,
    rt.move fw (by omega) id id,hw64,hw⟩
  · exact fun i j ↦ by rw [fw.R 34 id,ct]
  exact ⟨fun i ↦ by rw [fw.N 35 id,hs'.best],fun i ↦ by rw [fw.N 36 id,hs'.run],
    (fw.r 32 (by omega)).trans hs'.amount⟩

end OnlineMetricMatching.RunningTime.Doubling
