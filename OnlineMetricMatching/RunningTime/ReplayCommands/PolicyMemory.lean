module

public import OnlineMetricMatching.RunningTime.ReplayCommands.ComponentTables.ScaleMatrix

/-!
# Memory isolation of the policy

The policy handoff exposes only the local input, the common uniform
cache and its private scratch. On return take the answer array from
the physical state. All other replay arrays keep their old contents,
including every global matching buffer.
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

def policyReg (j : ℕ) := j = 1 ∨ 10 ≤ j ∧ j ≤ 30 ∨ 96 ≤ j

structure Boot (k d a : ℕ) (ω : Tape T) (s₀ : State) (h : Heap) : Prop where
  start : Ready k d a ω s₀
  low : ∀ i, 2 ≤ i → i ≤ 9 → h.n i = s₀.nat i
  scratch : h.n 31 = slot k d a 96

lemma Boot.move {u w : ℕ → Prop} (b : Boot k d a ω s₀ h) (f : Frame h g u w)
    (hu : ∀ j, 2 ≤ j → j ≤ 9 → ¬u j) (hs : ¬u 31) : Boot k d a ω s₀ g :=
  ⟨b.start,fun i hi hi' ↦ (f.n _ (hu _ hi hi')).trans (b.low i hi hi'),
    (f.n _ hs).trans b.scratch⟩

lemma Boot.ready (b : Boot k d a ω s₀ h) (r : Rep (blocks k d a s₀) h s) :
    Ready k d a ω s := by
  have h (i : ℕ) (hi : 2 ≤ i) (hi' : i ≤ 9) : s.nat i = s₀.nat i :=
    (r.n _ (by omega) (by omega)).trans (b.low i hi hi')
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,r.draws.trans b.start.draws,?_⟩
  · exact (h 2 (by decide) (by decide)).trans b.start.size
  · exact (h 3 (by decide) (by decide)).trans b.start.one
  · exact (h 4 (by decide) (by decide)).trans b.start.zero
  · exact (h 5 (by decide) (by decide)).trans b.start.base
  · exact (h 6 (by decide) (by decide)).trans b.start.free
  · exact (h 7 (by decide) (by decide)).trans b.start.len
  · exact (h 8 (by decide) (by decide)).trans b.start.width
  · exact (h 9 (by decide) (by decide)).trans b.start.stride
  intro i hi
  exact (r.keep (256+i.val) ⟨by omega,by omega⟩).2.trans (b.start.cache i hi)

def returned (k d a : ℕ) (h : Heap) (t : State) : Heap where
  n i := if policyReg i then t.nat i else h.n i
  r i := if policyReg i then t.real i else h.r i
  N := update h.N 88 (fun i ↦ t.nat (slot k d a 88 + i))
  R := h.R

lemma returned_frame (h : Heap) (t : State) :
    Frame h (returned k d a h t) policyReg (Single 88) :=
  ⟨fun _ hi ↦ ite_eq_right hi,fun _ hi ↦ ite_eq_right hi,
    fun _ hi ↦ update_of_ne hi _ _,fun _ _ ↦ rfl⟩

lemma slot_before {j l : ℕ} (h : j < l) :
    slot k d a j + (k+1)^a ≤ slot k d a l := by
  unfold slot
  rw [Nat.add_assoc,← Nat.succ_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

lemma policy_rep (r : Rep (blocks k d a s₀) h s) (f : PolicyFrame s t)
    (hs : s.nat 31 = slot k d a 96) (hp : s.nat 88 = slot k d a 88) :
    Rep (blocks k d a s₀) (returned k d a h t) t := by
  have hl : 256 + (k+1)^d ≤ s.nat 88 := by rw [hp]; unfold slot; omega
  have hr : s.nat 88 ≤ s.nat 31 := by rw [hp,hs]; exact le_trans (Nat.le_add_right _ _) (slot_before (by decide))
  refine ⟨?_,?_,?_,?_,?_,f.remaining.trans r.rem,f.draws.trans r.draws⟩
  · intro i hi hi'
    by_cases he : policyReg i
    · simp [returned,he]
    simp only [returned,ite_eq_right he]
    unfold policyReg at he
    exact (f.nat i hi' (by omega) (by omega) (by omega) (by omega)).trans (r.n i hi hi')
  · intro i hi
    by_cases he : policyReg i
    · simp [returned,he]
    simp only [returned,ite_eq_right he]
    unfold policyReg at he
    exact (f.real i (by omega) (by omega) (by omega)).trans (r.r i hi)
  · intro j i hj hi
    change uses j at hj
    change i < (k+1)^a at hi
    change t.nat (slot k d a j + i) = _
    by_cases he : j = 88
    · simp [he,returned]
    have hlt : slot k d a j + i < s.nat 88 := by
      rw [hp]
      exact (Nat.add_lt_add_left hi _).trans_le (slot_before (by unfold uses at hj; omega))
    have hge : 256 ≤ slot k d a j + i := by unfold slot; omega
    rw [f.nat _ (by omega) (by omega) (by omega) (Or.inl hlt) (by omega)]
    simp [returned,he]
    exact r.N j i hj hi
  · intro j i hj hi
    change uses j at hj
    change i < (k+1)^a at hi
    have hlt : slot k d a j + i < s.nat 31 := by
      rw [hs]
      exact (Nat.add_lt_add_left hi _).trans_le (slot_before (by unfold uses at hj; omega))
    have hge : 256 ≤ slot k d a j + i := by unfold slot; omega
    exact (f.real _ (by omega) (by omega) hlt).trans (r.R j i hj hi)
  intro i hi
  change 256 ≤ i ∧ i < 256+(k+1)^d at hi
  exact ⟨(f.nat _ (by omega) (by omega) (by omega) (by omega) (by omega)).trans (r.keep i hi).1,
    (f.real _ (by omega) (by omega) (by omega)).trans (r.keep i hi).2⟩

end OnlineMetricMatching.RunningTime.Doubling
