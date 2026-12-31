module

public import OnlineMetricMatching.RunningTime.ReplayCommands.Append
public import OnlineMetricMatching.RunningTime.ReplayCommands.Rollover

/-!
# The two histories during a phase transition

The prefix matrices can already include the current row while the
old simulated assignment and live map still describe the shorter
prefix. Separate invariants let each command advance one side and
preserve the other until the live map has been reconciled.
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

def stableReg (i : ℕ) := 2 ≤ i ∧ i ≤ 9 ∨ i = 31 ∨ uses i
def coreReg (i : ℕ) := stableReg i ∨ i = 32 ∨ i = 33 ∨ i = 68
def coreSlot (i : ℕ) := 34 ≤ i ∧ i ≤ 36 ∨ i = 69 ∨ i = 70

structure Fixed (k d a : ℕ) (ω : Tape T) (s₀ : State) (v : Fin k → X) (h : Heap) : Prop where
  va : Vecs (blocks k d a s₀) k h
  size : k*k ≤ (k+1)^a
  boot : Boot k d a ω s₀ h
  metric : Global h v

structure Prefix (k d a : ℕ) (ω : Tape T) (s₀ : State) (v : Fin k → X)
    (x : Fin n → X) (hn : n ≤ Fintype.card (Fin k)) (h : Heap) : Prop where
  fixed : Fixed k d a ω s₀ v h
  copies : h.n 32 = k
  rows : h.n 33 = n
  len : h.n 68 = n
  projected : Projected h v x
  costs : CostRows h v x
  snapshot : Paths.SnapshotAt h
    (Paths.Work.snapshot (Paths.ordinary v ∘ x) (by simpa using hn))

structure Prior (sim : Simulation v) (x : Fin n → X) (hn : n ≤ Fintype.card (Fin k))
    (h : Heap) : Prop where
  len : h.n 71 = n
  play : Holds h 72 (sim.play x hn)
  live : VectorIs h 74 (fun i ↦ (sim.live x hn i).val)

variable {u w : ℕ → Prop} {sim : Simulation v}

lemma Fixed.move (q : Fixed k d a ω s₀ v h) (f : Frame h g u w)
    (hu : ∀ i, stableReg i → ¬ u i) (hw : ¬w 70) : Fixed k d a ω s₀ v g :=
  ⟨q.va.frame f (hu _ (by unfold stableReg; omega)) (hu _ (by unfold stableReg; omega))
      (fun i hi ↦ hu i (Or.inr (Or.inr hi))),q.size,
    q.boot.move f (fun i hi ht ↦ hu i (Or.inl ⟨hi,ht⟩)) (hu _ (Or.inr (Or.inl rfl))),
    fun i j ↦ by rw [f.R _ hw,q.metric]⟩

omit [MetricSpace X] in
lemma Projected.move (q : Projected h v x) (f : Frame h g u w) (hw : ¬w 69) :
    Projected g v x := by
  intro i
  rw [f.N _ hw]
  exact q i

lemma Prefix.move (q : Prefix k d a ω s₀ v x hn h) (f : Frame h g u w)
    (hu : ∀ i, coreReg i → ¬ u i) (hw : ∀ i, coreSlot i → ¬ w i) :
    Prefix k d a ω s₀ v x hn g := by
  have h32 := hu 32 (by unfold coreReg; omega)
  have h35 := hw 35 (by unfold coreSlot; omega)
  have h36 := hw 36 (by unfold coreSlot; omega)
  exact ⟨q.fixed.move f (fun i hi ↦ hu _ (Or.inl hi)) (hw _ (by unfold coreSlot; omega)),
    (f.n _ h32).trans q.copies,(f.n _ (hu _ (by unfold coreReg; omega))).trans q.rows,
    (f.n _ (hu _ (by unfold coreReg; omega))).trans q.len,
    q.projected.move f (hw _ (by unfold coreSlot; omega)),
    fun i j ↦ by rw [f.R 34 (hw _ (by unfold coreSlot; omega)),q.costs],
    fun i ↦ by rw [f.N _ h35,q.snapshot.best],
    fun i ↦ by rw [f.N _ h36,q.snapshot.run],(f.r _ h32).trans q.snapshot.amount⟩

lemma Prior.move (q : Prior sim x hn h) (f : Frame h g u w)
    (hu : ¬ u 71) (h72 : ¬w 72) (h74 : ¬w 74) : Prior sim x hn g :=
  ⟨(f.n _ hu).trans q.len,fun i ↦ by rw [f.N _ h72,q.play],fun i ↦ by rw [f.N _ h74,q.live]⟩

lemma Prefix.optimum (q : Prefix k d a ω s₀ v x hn h) : h.r 32 = opt v x :=
  q.snapshot.amount.trans (Paths.prefixCost_eq v x hn)

lemma Prefix.env (q : Prefix k d a ω s₀ v x hn h) (hk : n < k) :
    Paths.Env (blocks k d a s₀) k n h := by
  have hv := q.fixed.va
  have hb (i : ℕ) (hi : Paths.buffer i) : uses i := by
    unfold uses
    unfold Paths.buffer at hi
    omega
  exact ⟨(q.fixed.boot.low 3 (by decide) (by decide)).trans q.fixed.boot.start.one,
    hv.zero,q.copies,q.rows,hk,q.fixed.size,fun _ hi ↦ hv.active _ (hb _ hi),
    fun _ hi ↦ hv.base _ (hb _ hi)⟩

lemma reset_heap (hone : h.n 3 = 1) (ho : h.r 32 = opt v (push y x))
    (hb : h.r 64 = budget v x) (hn : n+1 ≤ Fintype.card (Fin k)) :
    Runs p L resetCmd h 4 (fun t ↦ Frame h t (· = 64) noArray ∧ t.r 64 = budget v (push y x) ∧
      (t.n 64 = 0 ↔ budget v x = budget v (push y x))) := by
  unfold resetCmd
  apply Runs.ifR (B := 3) (by decide) (by decide)
  · intro he
    rw [ho,hb] at he
    have he' : budget v (push y x) = budget v x := by rw [budget_push,reset,ite_eq_right he.not_gt]
    have hz : Step p L (.op (.zero 64)) h 1 (h.set 64 0) :=
      fun _ hr ↦ ⟨_,rfl,le_rfl,hr.tick.set (by decide) _⟩
    refine Runs.weaken (hz.done ⟨Frame.set (Frame.refl _) (by rfl) _,by simp [hb,he'],by simp [he']⟩)
      (by decide)
  intro he
  rw [ho,hb] at he
  have hl := lt_of_not_ge he
  have ht : budget v (push y x) = 2*opt v (push y x) := by rw [budget_push,reset,ite_eq_left hl]
  have hn' := opt_nonneg (v := v) (x := push y x) hn
  have hne : budget v x ≠ budget v (push y x) := by linarith
  refine Step.seq (Step.add (by decide) (by decide) (by decide)) <|
    Step.done (Step.copyN (by decide) ⟨by decide,by decide⟩) ?_
  exact ⟨Frame.set (Frame.real (Frame.refl _) (by rfl) _) (by rfl) _,
    by simp [ht,two_mul,ho],by simp [hone,hne]⟩

end OnlineMetricMatching.RunningTime.Doubling
