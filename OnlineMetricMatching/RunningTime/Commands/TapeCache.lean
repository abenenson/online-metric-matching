module

public import OnlineMetricMatching.RunningTime.Commands.Capacity
public import OnlineMetricMatching.RunningTime.Guarantee

/-!
# Cache the common tape before replay

A finite initialization computes the tape length and the buffer stride.
The loop draws once per cell, in increasing order. It consumes precisely
the prefix used by every component, including for endpoint draws and
tapes outside the support of the product measure.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM

open Finset

variable {k T : ℕ} {p : Ports k T} {s t : State}

open Cmd

def Cached (ω : Tape T) (n : ℕ) (s : State) : Prop :=
  ∀ i : Fin T, i.val < n → s.real (256+i.val) = max 0 (min 1 (ω i))

def saveDraw := seq (op (.draw 1)) (seq (op (.storeR 6 1)) (op (.succ 6 6)))

structure Filling (ω : Tape T) (s : State) (i : ℕ) (r : State) : Prop where
  nat : ∀ j, j ≠ 6 → r.nat j = s.nat j
  low : ∀ j, j < 256 → j ≠ 1 → r.real j = s.real j
  ptr : r.nat 6 = 256+i
  draws : r.draws = i
  cache : Cached ω i r

lemma saveDraw_spec (p : Ports k T) (i : ℕ) (hi : i < T) (r : State)
    (h : Filling p.tape s i r) :
    Exec p saveDraw r.tick 5 (Filling p.tape s (i+1)) := by
  simp [Exec,saveDraw,Cmd.run,Op.apply,State.tick,State.putN,State.putR,h.draws,
    h.ptr,hi]
  refine ⟨fun j hj ↦ ?_,fun j hj hj' ↦ ?_,?_,rfl,?_⟩
  · simpa [hj] using h.nat j hj
  · have hne : j ≠ 256+i := by omega
    simpa [hne,hj'] using h.low j hj hj'
  · simp [Nat.add_assoc]
  · intro j hj
    by_cases e : j.val = i
    · subst i
      simp
    have hj' : 256+j.val ≠ 256+i := by omega
    have hj'' : 256+j.val ≠ 1 := by omega
    simp only [Function.update_of_ne hj',Function.update_of_ne hj'']
    exact h.cache j (by omega)

lemma cache_spec (p : Ports k T) (s : State) (n : ℕ) (hn : n ≤ T) (hl : s.nat 7 = n)
    (ha : s.nat 6 = 256) (hd : s.draws = 0) :
    Exec p (loop 7 saveDraw) s (1+n+n*5) (Filling p.tape s n) := by
  apply Exec.loop_const (Filling p.tape s) 5 hl
  · exact ⟨fun _ _ ↦ rfl,fun _ _ _ ↦ rfl,ha,hd,fun i hi ↦ by omega⟩
  · exact fun i hi ↦ saveDraw_spec p i (lt_of_lt_of_le hi hn)

def boot :=
  seq (op (.copyN 2 0)) (seq (op (.succ 3 4)) (seq (op (.succ 8 2))
    (seq (literal 5 256) (op (.copyN 6 5)))))

def prepare (d a : ℕ) :=
  seq boot (seq (power 7 d) (seq (power 9 a) (loop 7 saveDraw)))

structure Ready (k d a : ℕ) (ω : Tape T) (s : State) : Prop where
  size : s.nat 2 = k
  one : s.nat 3 = 1
  zero : s.nat 4 = 0
  base : s.nat 5 = 256
  free : s.nat 6 = 256+(k+1)^d
  len : s.nat 7 = (k+1)^d
  width : s.nat 8 = k+1
  stride : s.nat 9 = (k+1)^a
  draws : s.draws = (k+1)^d
  cache : Cached ω ((k+1)^d) s

def prepareTime (k d a : ℕ) :=
  525 + powerTime k d + powerTime k a + 1 + (k+1)^d + (k+1)^d*5

lemma prepare_spec (p : Ports k T) (d a : ℕ) (hT : (k+1)^d ≤ T) :
    Exec p (prepare d a) (initial k) (prepareTime k d a) (fun t ↦
      Ready k d a p.tape t ∧ (∀ j, 10 < j → t.nat j = 0) ∧
      ∀ j, j < 256 → j ≠ 1 → t.real j = 0) := by
  obtain ⟨b,hb,tb,hk,h₁,h₄,h₅,h₆,h₈,hd,hn,hr⟩ :
      Exec p boot (initial k).tick 521 (fun b ↦ b.nat 2 = k ∧ b.nat 3 = 1 ∧ b.nat 4 = 0 ∧
        b.nat 5 = 256 ∧ b.nat 6 = 256 ∧ b.nat 8 = k+1 ∧ b.draws = 0 ∧
        (∀ j, 10 < j → b.nat j = 0) ∧ ∀ j, b.real j = 0) := by
    unfold Exec boot
    simp only [Cmd.run,Op.apply,Option.bind_some,run_literal]
    simp [advance,State.tick,State.putN,initial]
    intro j hj
    simp [show j ≠ 0 by omega,show j ≠ 2 by omega,
      show j ≠ 3 by omega,show j ≠ 5 by omega,show j ≠ 6 by omega,show j ≠ 8 by omega]
  obtain ⟨u,hu,tu,h⟩ := power_spec p b.tick 7 d h₁ h₈ (by decide) (by decide)
  obtain ⟨v,hv,tv,g⟩ := power_spec p u.tick 9 a
    ((h.nat 3 (by decide) (by decide)).trans h₁)
    ((h.nat 8 (by decide) (by decide)).trans h₈) (by decide) (by decide)
  have eqn (j : ℕ) (h7 : j ≠ 7) (h9 : j ≠ 9) (h10 : j ≠ 10) : v.nat j = b.nat j :=
    (g.nat j h9 h10).trans (h.nat j h7 h10)
  have hl := (g.nat 7 (by decide) (by decide)).trans h.value
  obtain ⟨w,hw,tw,q⟩ := cache_spec p v _ hT hl
    ((eqn 6 (by decide) (by decide) (by decide)).trans h₆)
    (g.draws.trans (h.draws.trans hd))
  refine ⟨w,by rw [prepare,Cmd.run,hb,Option.bind_some,Cmd.run,hu,Option.bind_some,
    Cmd.run,hv,Option.bind_some,hw],?_,?_,?_,?_⟩
  · simp only [State.tick,prepareTime] at tb tu tv ⊢
    omega
  · refine ⟨?_,?_,?_,?_,q.ptr,(q.nat 7 (by decide)).trans hl,?_,
      (q.nat 9 (by decide)).trans g.value,q.draws,q.cache⟩
    all_goals
      rwa [q.nat _ (by decide),eqn _ (by decide) (by decide) (by decide)]
  · intro j hj
    rw [q.nat j (by omega),eqn j (by omega) (by omega) (by omega),hn j hj]
  · intro j hj hj'
    exact (q.low j hj hj').trans ((congrFun g.real j).trans ((congrFun h.real j).trans (hr j)))

end OnlineMetricMatching.RunningTime.RAM
