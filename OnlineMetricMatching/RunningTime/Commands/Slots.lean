module

public import OnlineMetricMatching.RunningTime.Commands.TapeCache

/-!
# Allocation of disjoint replay buffers

Register j in the replay range receives the address of slot j. Two
consecutive addresses differ by the common polynomial stride. The final
pointer gives the first address available to the component policy. The
loop writes only pointers and leaves the cached uniforms intact.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM

open Finset

variable {k T : ℕ} {p : Ports k T} {s t : State}

open Cmd

def base (k d a j : ℕ) := 256 + (k+1)^d + j*(k+1)^a

lemma base_add (k d a j : ℕ) :
    base k d a (j+1) = base k d a j + (k+1)^a := by
  simp [base,Nat.succ_mul,Nat.add_assoc]

lemma before {i j a d n : ℕ} (hi : i < j) (hn : n < (k+1)^a) :
    base k d a i + n < base k d a j := by
  have h := Nat.mul_le_mul_right ((k+1)^a) hi
  rw [Nat.succ_mul] at h
  unfold base
  omega

def assign := seq (op (.storeN 11 12)) (seq (op (.succ 11 11)) (incBy 12 9))

structure Assigning (k d a : ℕ) (s : State) (n : ℕ) (t : State) : Prop where
  index : t.nat 11 = 32+n
  ptr : t.nat 12 = base k d a (32+n)
  table : ∀ j, 32 ≤ j → j < 32+n → t.nat j = base k d a j
  low : ∀ j, j < 11 → t.nat j = s.nat j
  real : t.real = s.real
  draws : t.draws = s.draws

lemma assign_spec {d a : ℕ} (p : Ports k T) (hs : s.nat 9 = (k+1)^a)
    (i : ℕ) (r : State) (h : Assigning k d a s i r) :
    Exec p assign r.tick (5+2*(k+1)^a) (Assigning k d a s (i+1)) := by
  have hh : r.nat 9 = (k+1)^a := (h.low 9 (by decide)).trans hs
  have h9 : 9 ≠ 32+i := by omega
  have h11 : 11 ≠ 32+i := by omega
  have h12 : 12 ≠ 32+i := by omega
  unfold Exec assign
  rw [Cmd.run,Cmd.run,Op.apply,Option.bind_some,Cmd.run,Cmd.run,Op.apply,Option.bind_some,run_incBy]
  refine ⟨_,rfl,?_,?_,?_,?_,?_,h.real,h.draws⟩
  · simp [State.tick,advance,State.putN,h.index,h9,hh,Nat.add_assoc]
    omega
  · simp [State.tick,advance,State.putN,h.index,h11,Nat.add_assoc]
  · simp [State.tick,advance,State.putN,h.index,h.ptr,h9,h12,hh,
      ← Nat.add_assoc 32 i 1,base_add k d a (32+i)]
  · intro j lj uj
    have h1 : j ≠ 11 := by omega
    have h2 : j ≠ 12 := by omega
    by_cases e : j = 32+i
    · subst j
      simp [State.tick,advance,State.putN,h.index,h.ptr,h1,h2]
    simp only [State.tick,advance,State.putN,h.index,Function.update_of_ne h1,
      Function.update_of_ne h2,Function.update_of_ne e]
    exact h.table j lj (by omega)
  · intro j hj
    simp only [State.tick,advance,State.putN,h.index,Function.update_of_ne (show j ≠ 11 by omega),
      Function.update_of_ne (show j ≠ 12 by omega),Function.update_of_ne (show j ≠ 32+i by omega)]
    exact h.low j hj

def startSlots := seq (literal 11 32) (seq (literal 13 64)
    (seq (mul 12 11 9) (incBy 12 6)))

def allocate := seq startSlots (loop 13 assign)

def allocTime (k d a : ℕ) :=
  201 + 32*(2+2*(k+1)^a) + 2*(256+(k+1)^d) + 1 + 65 + 64*(5+2*(k+1)^a)

lemma allocate_spec (p : Ports k T) {d a : ℕ} (h : Ready k d a p.tape s) :
    Exec p allocate s (allocTime k d a) (Assigning k d a s 64) := by
  obtain ⟨r,hr,tr,h0,h13⟩ :
      Exec p startSlots s.tick (201+32*(2+2*(k+1)^a)+2*(256+(k+1)^d))
        (fun r ↦ Assigning k d a s 0 r.tick ∧ r.nat 13 = 64) := by
    unfold Exec startSlots
    rw [Cmd.run,run_literal,Option.bind_some,Cmd.run,run_literal,Option.bind_some,
      Cmd.run,run_mul _ _ _ _ _ (by decide) (by decide),Option.bind_some,run_incBy]
    refine ⟨_,rfl,?_,⟨?_,?_,by omega,?_,rfl,rfl⟩,?_⟩
    · simp [State.tick,advance,State.putN,h.free,h.stride]
      omega
    · simp [State.tick,advance,State.putN]
    · simp [State.tick,advance,State.putN,h.free,h.stride,base,Nat.add_comm]
    · intro j hj
      simp [State.tick,advance,State.putN,show j ≠ 11 by omega,show j ≠ 12 by omega,
        show j ≠ 13 by omega]
    · simp [State.tick,advance,State.putN]
  obtain ⟨t,ht,tt,hf⟩ := Exec.loop_const (p := p) (c := assign) (s := r)
    (Assigning k d a s) (5+2*(k+1)^a) h13 h0 (fun i _ ↦ assign_spec p h.stride i)
  refine ⟨t,by rw [allocate,Cmd.run,hr,Option.bind_some,ht],?_,hf⟩
  simp only [State.tick,allocTime] at tr ⊢
  omega

lemma Assigning.ready {d a i : ℕ} (h : Assigning k d a s i t) {ω : Tape T}
    (hs : Ready k d a ω s) : Ready k d a ω t := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,h.draws.trans hs.draws,?_⟩
  · rw [h.low _ (by decide),hs.size]
  · rw [h.low _ (by decide),hs.one]
  · rw [h.low _ (by decide),hs.zero]
  · rw [h.low _ (by decide),hs.base]
  · rw [h.low _ (by decide),hs.free]
  · rw [h.low _ (by decide),hs.len]
  · rw [h.low _ (by decide),hs.width]
  · rw [h.low _ (by decide),hs.stride]
  · exact fun j hj ↦ (congrFun h.real _).trans (hs.cache j hj)

end OnlineMetricMatching.RunningTime.RAM
