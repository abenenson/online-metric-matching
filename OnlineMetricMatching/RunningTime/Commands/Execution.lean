module

public import OnlineMetricMatching.RunningTime.Machine

/-!
# Costed execution of structured commands

Every bound below follows from the machine clock. Loop invariants describe
the state after i iterations. The branch and sequencing rules charge dispatch
before the selected arm or the first subcommand starts.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM

open Finset

variable {k T : ℕ} {p : Ports k T} {s t : State}

def Exec (p : Ports k T) (c : Cmd) (s : State) (B : ℕ) (Q : State → Prop) : Prop :=
  ∃ t, c.run p s = some t ∧ t.ticks ≤ s.ticks + B ∧ Q t

namespace Exec

variable {a b c : Cmd} {A B : ℕ} {I Q : State → Prop}

lemma mono (h : Exec p c s A I) (hle : A ≤ B) (hi : ∀ r, I r → Q r) : Exec p c s B Q := by
  obtain ⟨r,hr,ht,hq⟩ := h
  exact ⟨r,hr,by omega,hi r hq⟩

lemma weaken (h : Exec p c s A Q) (hle : A ≤ B) : Exec p c s B Q :=
  h.mono hle fun _ hx ↦ hx

lemma post (h : Exec p c s A I) (hi : ∀ r, I r → Q r) : Exec p c s A Q :=
  h.mono le_rfl hi

lemma frame (h : Exec p c s A Q) (hf : ∀ r, c.run p s = some r → I r) :
    Exec p c s A (fun r ↦ Q r ∧ I r) := by
  obtain ⟨r,hr,ht,hq⟩ := h
  exact ⟨r,hr,ht,hq,hf r hr⟩

lemma op {o : Op} (h : o.apply p s.tick = some t) (ht : t.ticks = s.ticks + 1)
    (hq : Q t) : Exec p (.op o) s 1 Q := ⟨t,h,ht.le,hq⟩

lemma seq (ha : Exec p a s.tick A I) (hb : ∀ r, I r → Exec p b r B Q) :
    Exec p (.seq a b) s (1+A+B) Q := by
  obtain ⟨r,hr,ht,hi⟩ := ha
  obtain ⟨u,hu,hv,hq⟩ := hb r hi
  exact ⟨u,by rw [Cmd.run,hr]; exact hu,by simp only [State.tick] at ht; omega,hq⟩

lemma branch {test : Test} (ha : test.holds s → Exec p a s.tick A Q)
    (hb : ¬test.holds s → Exec p b s.tick A Q) : Exec p (.branch test a b) s (1+A) Q := by
  unfold Exec
  rw [Cmd.run]
  split
  · simpa only [Exec,State.tick,Nat.add_assoc] using ha ‹_›
  · simpa only [Exec,State.tick,Nat.add_assoc] using hb ‹_›

lemma loop {reg n : ℕ} (I : ℕ → State → Prop) (f : ℕ → ℕ)
    (h : s.nat reg = n) (init : I 0 s.tick)
    (body : ∀ i < n, ∀ r, I i r → Exec p c r.tick (f i) (I (i+1))) :
    Exec p (.loop reg c) s (1+n+∑ i ∈ range n, f i) (I n) := by
  have aux (m i : ℕ) (e : i + m = n) (r : State) (hi : I i r) :
      ∃ t, iterations (c.run p) m r = some t ∧
        t.ticks + (∑ j ∈ range i, f j) ≤ r.ticks + m + ∑ j ∈ range n, f j ∧ I n t := by
    induction m generalizing i r with
    | zero =>
      simp only [Nat.add_zero] at e
      subst i
      exact ⟨r,rfl,by simp,hi⟩
    | succ m ih =>
      obtain ⟨w,hw,ht,hw'⟩ := body i (by omega) r hi
      obtain ⟨t,hu,hv,hq⟩ := ih (i+1) (by omega) w hw'
      rw [sum_range_succ] at hv
      simp only [State.tick] at ht
      exact ⟨t,by rw [iterations,hw]; exact hu,by omega,hq⟩
  obtain ⟨t,ht,hv,hq⟩ := aux n 0 (by simp) _ init
  simp only [State.tick,range_zero,sum_empty] at hv
  exact ⟨t,by rw [Cmd.run,h]; exact ht,by omega,hq⟩

lemma loop_const {reg n : ℕ} (I : ℕ → State → Prop) (B : ℕ)
    (h : s.nat reg = n) (init : I 0 s.tick)
    (body : ∀ i < n, ∀ r, I i r → Exec p c r.tick B (I (i+1))) :
    Exec p (.loop reg c) s (1+n+n*B) (I n) := by
  simpa using loop I (fun _ ↦ B) h init body

end Exec

end OnlineMetricMatching.RunningTime.RAM
