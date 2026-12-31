module

public import OnlineMetricMatching.RunningTime.GuideTables.Expressions

/-!
# Counted sums and powers of two

The dyadic exponent is already a level or a class index. No loop inspects
a distance to decide when to stop. The real accumulator and the natural
index share a register number in the two banks.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM.Tables
open Finset Cmd

variable {a d M k T n : ℕ} {s : State} {p : Ports k T} {e : E}

def dyadic := unary fun d ↦ seq (op (.cast d 3)) (loop d (op (.add d d d)))

lemma dyadic_ok (h : Gives p M a s d e N n) (ha : a ≤ d) (hl : 106 ≤ a)
    (hd : d ≤ 159) (hn : n ≤ M) (h₁ : s.nat 3 = 1) :
    Gives p M a s d (dyadic e) V (2^n) := by
  apply h.unaryOp ha
  intro t ht hx
  have ho := (ht.nat 3 (by unfold Safe; omega)).trans h₁
  have hw : ¬Safe d d := by unfold Safe; omega
  let I (i : ℕ) (r : State) := Frame d t r ∧ r.real d = 2^i
  have hi : Exec p (.op (.cast d 3)) t.tick 1
      (fun r ↦ I 0 r ∧ r.nat d = n) := by
    refine ⟨_,rfl,le_rfl,⟨((Frame.tick t).trans (.tick _)).putR hw _,?_⟩,hx⟩
    simp [State.tick,State.putR,ho]
  refine Exec.weaken (Exec.seq hi (B := 1+n+n*1) ?_) (by unfold unitCost; omega)
  rintro r ⟨⟨hr,hv⟩,hne⟩
  apply Exec.loop_const I 1 hne ⟨hr.trans (.tick _),hv⟩
  intro i _ w hw'
  refine ⟨_,rfl,le_rfl,((hw'.1.trans (.tick _)).trans (.tick _)).putR hw _,?_⟩
  simp [State.tick,State.putR,hw'.2,pow_succ,mul_two]

def total (body : ℕ → E) (idx : ℕ) : E :=
  ⟨fun d ↦ seq (op (.zero d)) <| seq (op (.cast d 4)) <| loop 165 <|
    seq ((body idx).code (d+1)) (seq (op (.add d d (d+1))) (op (.succ d d))),
   fun M ↦ 4 + (1+M+M*(1+(body idx).cost M+3))⟩

lemma total_ok {body : ℕ → E} {f : ℕ → ℝ}
    (ha : a ≤ d) (hl : 106 ≤ a) (hd : d ≤ 159)
    (hz : s.nat 4 = 0) (hc : s.nat 165 = n) (hn : n ≤ M)
    (h : ∀ i < n, ∀ r, Frame a s r → r.nat d = i →
      Gives p M (d+1) r (d+1) (body d) V (f i)) :
    Gives p M a s d (total body d) V (∑ i ∈ range n, f i) := by
  intro t ht
  have hw : ¬Safe d d := by unfold Safe; omega
  have hs : Safe (d+1) d := by unfold Safe; omega
  have h₀ := (ht.nat 4 (by unfold Safe; omega)).trans hz
  have h₁ := (ht.nat 165 (by unfold Safe; omega)).trans hc
  let I (i : ℕ) (r : State) := Frame d t r ∧ r.nat d = i ∧ r.real d = ∑ j ∈ range i, f j
  let z := (t.tick.tick.putN d 0).tick.tick.putR d 0
  have init : I 0 z.tick := by
    refine ⟨?_,?_,?_⟩
    · exact ((((((Frame.tick t).trans (.tick _)).putN hw _).trans (.tick _)).trans
        (.tick _)).putR hw _).trans (.tick _)
    · simp [z,State.tick,State.putR,State.putN]
    · simp [z,State.tick,State.putR]
  let step := seq ((body d).code (d+1)) (seq (op (.add d d (d+1))) (op (.succ d d)))
  have len : z.nat 165 = n := by simp [z,State.tick,State.putR,State.putN,
    show 165 ≠ d by omega,h₁]
  have iter (i : ℕ) (hi : i < n) (r : State) (hr : I i r) :
      Exec p step r.tick (1+(body d).cost M+3) (I (i+1)) := by
    apply Exec.seq (h i hi r (ht.trans (hr.1.lower ha)) hr.2.1 r.tick.tick
      ((Frame.tick r).trans (.tick _)))
    rintro u ⟨hu,hv⟩
    have hu' := ((Frame.tick r).trans (.tick _)).trans hu
    have hnd := (hu'.nat d hs).trans hr.2.1
    have hrd := (hu'.real d hs).trans hr.2.2
    refine ⟨_,rfl,le_rfl,?_,?_,?_⟩
    · exact (((((hr.1.trans (hu'.lower (by omega))).trans (.tick _)).trans (.tick _)).putR
        hw _).trans (.tick _)).putN hw _
    · simp [State.tick,State.putR,State.putN,hnd]
    · simp [State.tick,State.putR,State.putN,hrd,show u.real (d+1) = f i from hv,sum_range_succ]
  obtain ⟨u,hu,hb,hf⟩ := Exec.loop_const I _ len init iter
  refine ⟨u,?_,?_,hf.1,hf.2.2⟩
  · change (seq _ (seq _ (loop 165 step))).run p t = some u
    simp only [Cmd.run,Op.apply,Option.bind_some]
    simpa [Cmd.run,z,State.tick,State.putN,State.putR,show 4 ≠ d by omega,h₀] using hu
  · have hm := Nat.mul_le_mul_right (1+(body d).cost M+3) hn
    simp only [z,State.tick,State.putN,State.putR] at hb
    simp only [total]
    omega

end OnlineMetricMatching.RunningTime.RAM.Tables
