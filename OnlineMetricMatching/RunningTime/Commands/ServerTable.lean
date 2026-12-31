module

public import OnlineMetricMatching.RunningTime.Commands.Slots

/-!
# Collect the distance matrix and initialize the live permutation

A single traversal of the k rows queries the server port in increasing
column order. At the end of a row, the program records the identity
image of its label. Neither loop consults the current request port.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM

open Finset

variable {k T : ℕ} {p : Ports k T} {s t : State}

open Cmd

def putSite := seq (op (.sites 11 11 12)) (seq (op (.storeR 13 11))
    (seq (op (.succ 12 12)) (op (.succ 13 13))))

def endRow := seq (op (.storeN 14 11)) (seq (op (.succ 14 14)) (op (.succ 11 11)))

def putRow := seq (op (.zero 12)) (seq (loop 2 putSite) endRow)

def collect := seq (op (.zero 11)) (seq (op (.copyN 13 70))
    (seq (op (.copyN 14 74)) (loop 2 putRow)))

structure Collected (p : Ports k T) (s : State) (i j : ℕ) (t : State) : Prop where
  nat : ∀ l, (l < 11 ∨ 14 < l) → l < 256 → t.nat l = s.nat l
  real : ∀ l, l ≠ 11 → l < s.nat 70 → t.real l = s.real l
  draws : t.draws = s.draws
  row : t.nat 11 = i
  ptr : t.nat 13 = s.nat 70 + i*k + j
  perm : t.nat 14 = s.nat 74 + i
  identity : ∀ r < i, t.nat (s.nat 74+r) = r
  matrix : ∀ r c : Fin k, r.val*k+c.val < i*k+j →
    t.real (s.nat 70+r.val*k+c.val) = p.sites r c

lemma putSite_spec (p : Ports k T) (i j : Fin k) (t : State)
    (h : Collected p s i.val j.val t) (hc : t.nat 12 = j.val) (hb : 256 ≤ s.nat 74)
    (hd : 256 ≤ s.nat 70) :
    Exec p putSite t.tick 7 (fun r ↦ Collected p s i.val (j.val+1) r ∧ r.nat 12 = j.val+1) := by
  simp [Exec,putSite,Cmd.run,Op.apply,State.tick,State.putR,State.putN,h.row,h.ptr,hc]
  refine ⟨?_,?_,h.draws,?_,?_,?_,?_,?_⟩
  · intro l hl hu
    simpa [show l ≠ 13 by omega,show l ≠ 12 by omega] using h.nat l hl hu
  · intro l hl hu
    simp only [Function.update_of_ne (show l ≠ s.nat 70+i.val*k+j.val by omega),
      Function.update_of_ne hl]
    exact h.real l hl hu
  · simpa using h.row
  · simp [Nat.add_assoc]
  · simpa using h.perm
  · intro r hr
    simp only [Function.update_of_ne (show s.nat 74+r ≠ 13 by omega),
      Function.update_of_ne (show s.nat 74+r ≠ 12 by omega)]
    exact h.identity r hr
  · intro r c hrc
    by_cases e : r.val*k+c.val = i.val*k+j.val
    · have er : r = i := by
        apply Fin.ext
        by_contra hn
        rcases lt_or_gt_of_ne hn with hl | hl
        · have ha := Nat.mul_le_mul_right k hl
          rw [Nat.succ_mul] at ha
          omega
        · have ha := Nat.mul_le_mul_right k hl
          rw [Nat.succ_mul] at ha
          omega
      subst r
      have ec : c = j := Fin.ext (by omega)
      subst c
      simp
    simp only [Function.update_of_ne
      (show s.nat 70+r.val*k+c.val ≠ s.nat 70+i.val*k+j.val by omega),
      Function.update_of_ne (show s.nat 70+r.val*k+c.val ≠ 11 by omega)]
    exact h.matrix r c (by omega)

lemma endRow_spec (p : Ports k T) (i : ℕ) (t : State)
    (h : Collected p s i k t) (hb : 256 ≤ s.nat 74) :
    Exec p endRow t 5 (Collected p s (i+1) 0) := by
  simp [Exec,endRow,Cmd.run,Op.apply,State.tick,State.putN,h.row,h.perm]
  refine ⟨?_,h.real,h.draws,?_,?_,?_,?_,?_⟩
  · intro l hl hu
    simp only [Function.update_of_ne (show l ≠ 11 by omega),
      Function.update_of_ne (show l ≠ 14 by omega),
      Function.update_of_ne (show l ≠ s.nat 74+i by omega)]
    exact h.nat l hl hu
  · simp [Function.update_of_ne (show 11 ≠ s.nat 74+i by omega),h.row]
  · simp only [Function.update_of_ne (show 13 ≠ 11 by decide),
      Function.update_of_ne (show 13 ≠ 14 by decide),
      Function.update_of_ne (show 13 ≠ s.nat 74+i by omega)]
    simpa [Nat.succ_mul,Nat.add_assoc] using h.ptr
  · simp [Function.update_of_ne (show 14 ≠ s.nat 74+i by omega),h.perm,Nat.add_assoc]
  · intro r hr
    simp only [Function.update_of_ne (show s.nat 74+r ≠ 11 by omega),
      Function.update_of_ne (show s.nat 74+r ≠ 14 by omega)]
    by_cases e : r = i
    · subst r
      simp
    rw [Function.update_of_ne (show s.nat 74+r ≠ s.nat 74+i by omega)]
    exact h.identity r (by omega)
  · simpa [Nat.succ_mul] using h.matrix

lemma putRow_spec (p : Ports k T) (i : ℕ) (hi : i < k) (t : State)
    (h : Collected p s i 0 t) (hb : 256 ≤ s.nat 74) (hd : 256 ≤ s.nat 70)
    (hk : s.nat 2 = k) :
    Exec p putRow t.tick (9+k+k*7) (Collected p s (i+1) 0) := by
  let a := t.tick.tick.tick.putN 12 0
  have ha : Collected p s i 0 a.tick.tick := by
    refine ⟨?_,h.real,h.draws,?_,?_,?_,?_,h.matrix⟩
    · intro l hl hu
      simpa [a,State.tick,State.putN,show l ≠ 12 by omega] using h.nat l hl hu
    · simpa [a,State.tick,State.putN] using h.row
    · simpa [a,State.tick,State.putN] using h.ptr
    · simpa [a,State.tick,State.putN] using h.perm
    · intro r hr
      simp only [a,State.tick,State.putN,Function.update_of_ne (show s.nat 74+r ≠ 12 by omega)]
      exact h.identity r hr
  have hcount : a.tick.nat 2 = k := (ha.nat _ (by decide) (by decide)).trans hk
  obtain ⟨u,hu,tu,he,_⟩ := Exec.loop_const (p := p) (s := a.tick) (reg := 2) (n := k) (c := putSite)
    (fun j r ↦ Collected p s i j r ∧ r.nat 12 = j) 7 hcount
    ⟨ha,by simp [a,State.tick,State.putN]⟩
    (fun j hj r h ↦ putSite_spec p ⟨i,hi⟩ ⟨j,hj⟩ r h.1 h.2 hb hd)
  obtain ⟨v,hv,tv,hf⟩ := endRow_spec p i u he hb
  refine ⟨v,?_,?_,hf⟩
  · rw [putRow,Cmd.run,Cmd.run,Op.apply,Option.bind_some,Cmd.run,hu,Option.bind_some,hv]
  · simp only [a,State.tick,State.putN] at tu ⊢
    omega

def collectTime (k : ℕ) := 7+k+k*(9+k+k*7)

lemma collect_spec (p : Ports k T) (s : State) (hb : 256 ≤ s.nat 74) (hd : 256 ≤ s.nat 70)
    (hk : s.nat 2 = k) :
    Exec p collect s (collectTime k) (Collected p s k 0) := by
  let a := ((((s.tick.tick.putN 11 0).tick.tick.putN 13 (s.nat 70)).tick.tick).putN 14 (s.nat 74))
  have ha : Collected p s 0 0 a.tick := by
    refine ⟨?_,fun _ _ _ ↦ rfl,rfl,?_,?_,?_,by omega,?_⟩
    · intro l hl _
      simp [a,State.tick,State.putN,show l ≠ 11 by omega,show l ≠ 13 by omega,
        show l ≠ 14 by omega]
    · simp [a,State.tick,State.putN]
    · simp [a,State.tick,State.putN]
    · simp [a,State.tick,State.putN]
    · simp
  obtain ⟨t,ht,tt,hf⟩ := Exec.loop_const (p := p) (s := a) (reg := 2) (n := k) (c := putRow)
    (fun i ↦ Collected p s i 0) (9+k+k*7)
    ((ha.nat 2 (by decide) (by decide)).trans hk) ha
    (fun i hi r h ↦ putRow_spec p i hi r h hb hd hk)
  refine ⟨t,?_,?_,hf⟩
  · simpa [collect,Cmd.run,Op.apply,a,State.tick,State.putN] using ht
  · simp only [collectTime,a,State.tick,State.putN] at tt ⊢
    omega

end OnlineMetricMatching.RunningTime.RAM
