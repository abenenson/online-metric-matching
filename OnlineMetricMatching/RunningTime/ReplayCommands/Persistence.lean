module

public import OnlineMetricMatching.RunningTime.ReplayCommands.Transition
public import OnlineMetricMatching.RunningTime.ReplayCommands.Initialize

/-!
# Moving between physical states and replay tables

The nearest-copy scan supplies the initial heap. The physical memory
frame keeps all previously assigned rows, the live bijection and the
cache. On return a representation proof translates each table back to
the persistent invariant without requiring any scratch initialization.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.Doubling
open Finset Function

open RAM
variable {k n T d a B : ℕ} {X : Type} [MetricSpace X] {v : Fin k → X}
    {hk : 1 ≤ k} {f : Family (sites v)} {ω : Tape T} {s t s₀ : State}
    {x : Fin n → X} {hn : n ≤ Fintype.card (Fin k)} {h : Heap}

def entry (k d a : ℕ) (t : State) := Heap.ofState (blocks k d a t) t

lemma slot_high (k d a j : ℕ) : 256 ≤ slot k d a j := by unfold slot; omega

lemma slot_space (k : ℕ) (ha : 2 ≤ a) : k*k ≤ (k+1)^a := by
  calc
    _ ≤ (k+1)^2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    _ ≤ _ := Nat.pow_le_pow_right (by omega) ha

lemma Persistent.entry_data (q : Persistent v hk f d a ω x hn s) (ha : 2 ≤ a)
    (g : ProjectFrame s t) :
    Prefix k d a ω t (sites v) (nearest v hk ∘ x) hn (entry k d a t) ∧
    Prior (replay (ordered f)) (nearest v hk ∘ x) hn (entry k d a t) ∧
    t.real 64 = budget (sites v) (nearest v hk ∘ x) := by
  have low (i : ℕ) (hi : i < 65) := g.nat i (by omega) (by omega)
  have high (j i : ℕ) : t.nat (slot k d a j + i) = s.nat (slot k d a j + i) := by
    have := slot_high k d a j
    exact g.nat _ (by omega) (by omega)
  have cost (j i l : ℕ) : t.real (slot k d a j + i*k+l) = s.real (slot k d a j + i*k+l) := by
    have := slot_high k d a j
    exact g.real _ (by omega) (by omega)
  have ready : Ready k d a ω t := by
    refine ⟨(low _ (by decide)).trans q.size,(low _ (by decide)).trans q.one,
      (low _ (by decide)).trans q.zero,(low _ (by decide)).trans q.base,
      (low _ (by decide)).trans q.free,(low _ (by decide)).trans q.len,
      (low _ (by decide)).trans q.width,(low _ (by decide)).trans q.stride,
      g.draws.trans q.draws,fun i hi ↦ (g.real _ (by omega) (by omega)).trans (q.cache i hi)⟩
  have hw := slot_space k ha
  have hv : Vecs (blocks k d a t) k (entry k d a t) := by
    refine ⟨ready.size,ready.zero,?_,fun _ hj ↦ hj,?_⟩
    · exact (Nat.le_mul_of_pos_left k hk).trans hw
    intro j hj
    exact (g.nat _ (by unfold uses at hj; omega) (by unfold uses at hj; omega)).trans
      (q.pointers _ hj)
  have boot : Boot k d a ω t (entry k d a t) :=
    ⟨ready,fun _ _ _ ↦ rfl,(low _ (by decide)).trans q.scratch⟩
  have hm : Global (entry k d a t) (sites v) := by
    intro i j
    change t.real (slot k d a 70 + (i.val*k+j.val)) = _
    rw [← Nat.add_assoc,cost,q.metric]
    rfl
  have ho := ((g.real 32 (by decide) (by decide)).trans q.amount).trans
    (Paths.prefixCost_eq (sites v) (nearest v hk ∘ x) hn).symm
  refine ⟨⟨⟨hv,hw,boot,hm⟩,(low _ (by decide)).trans q.copies,
    (low _ (by decide)).trans q.rows,(g.nat 68 (by decide) (by decide)).trans q.length,
    ?_,?_,⟨fun i ↦ (high 35 _).trans (q.best i),fun i ↦ (high 36 _).trans (q.run i),ho⟩⟩,
    ⟨(g.nat 71 (by decide) (by decide)).trans q.prior,
      fun i ↦ (high 72 _).trans (q.answers i),fun i ↦ (high 74 _).trans (q.live i)⟩,
    (g.real 64 (by decide) (by decide)).trans q.budget_eq⟩
  · intro i
    obtain ⟨l,hl,he⟩ := q.labels i
    exact ⟨l,(high 69 _).trans hl,he⟩
  intro i j
  change t.real (slot k d a 34 + (i.rev.val*k+j.val)) = _
  rw [← Nat.add_assoc,cost,q.costs]
  rfl

lemma Persistent.restore
    (q : Prefix k d a ω s₀ (sites v) (nearest v hk ∘ x) hn h)
    (u : Prior (replay (ordered f)) (nearest v hk ∘ x) hn h)
    (hb : h.r 64 = budget (sites v) (nearest v hk ∘ x))
    (r : Rep (blocks k d a s₀) h t) :
    Persistent v hk f d a ω x hn t := by
  have hw := q.fixed.size
  have hs := q.fixed.va.space
  have hk' : n ≤ k := by simpa using hn
  have hN (j : ℕ) (hj : uses j) (i : ℕ) (hi : i < k) :
      t.nat (slot k d a j + i) = h.N j i := r.N j i hj (hi.trans_le hs)
  have hR (j : ℕ) (hj : uses j) (i : ℕ) (hi : i < k) (l : Fin k) :
      t.real (slot k d a j+i*k+l.val) = h.R j (i*k+l.val) := by
    rw [Nat.add_assoc]
    exact r.R j _ hj ((offset_lt (⟨i,hi⟩ : Fin k) l).trans_le hw)
  have hc (i : Fin n) := i.rev.isLt.trans_le hk'
  refine ⟨q.fixed.boot.ready r,(r.n _ (by decide) (by decide)).trans q.fixed.boot.scratch,
    (r.n _ (by decide) (by decide)).trans q.copies,(r.n _ (by decide) (by decide)).trans q.rows,
    (r.n _ (by decide) (by decide)).trans q.len,(r.n _ (by decide) (by decide)).trans u.len,
    fun j hj ↦ (r.n j (by unfold uses at hj; omega) (by unfold uses at hj; omega)).trans
      (q.fixed.va.base _ hj),
    fun i j ↦ (hR 70 (by unfold uses; omega) _ i.isLt j).trans (q.fixed.metric i j),?_,
    fun i j ↦ (hR 34 (by unfold uses; omega) _ (hc i) j).trans (q.costs i j),
    fun i ↦ (hN 35 (by unfold uses; omega) _ (hc i)).trans (q.snapshot.best i),
    fun i ↦ (hN 36 (by unfold uses; omega) _ (hc i)).trans (q.snapshot.run i),
    (r.r _ (by decide)).trans q.optimum,(r.r _ (by decide)).trans hb,
    fun i ↦ (hN 72 (by unfold uses; omega) _ (hc i)).trans (u.play i),
    fun i ↦ (hN 74 (by unfold uses; omega) _ i.isLt).trans (u.live i)⟩
  intro i
  obtain ⟨l,hl,he⟩ := q.projected i
  exact ⟨l,(hN 69 (by unfold uses; omega) _ (hc i)).trans hl,he⟩

end OnlineMetricMatching.RunningTime.Doubling
