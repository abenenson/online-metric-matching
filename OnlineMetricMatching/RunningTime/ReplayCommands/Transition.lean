module

public import OnlineMetricMatching.RunningTime.ReplayCommands.Update

/-!
# One transition on the projected history

The bound below charges all three phases of a response after the
nearest-site scan. A fresh replay uses only the fixed tape family and
bridges to the old live permutation. Its answer is exactly that of the
irrevocable rule, also when strict overflow never occurs.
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

def transitionTime (L : Layout) (k B : ℕ) :=
  1+updateTime L k+(1+componentsTime L k B+switchTime L k)

def transition (policy : Cmd) := seq updateCmd (seq (componentsCmd policy) switchCmd)

theorem transition_spec [Finite X] (hv : Surjective v) (hp : PolicySpec p policy f d a B)
    (hn : n+1 ≤ Fintype.card (Fin k))
    (q : Prefix k d a p.tape s₀ v x (Nat.le_of_succ_le hn) h)
    (r : Prior (replay (ordered f)) x (Nat.le_of_succ_le hn) h) (hb : h.r 64 = budget v x)
    (l : Fin k) (hl : h.n 67 = l.val) (he : v l = y) :
    Runs p (blocks k d a s₀) (transition policy) h (transitionTime (blocks k d a s₀) k B)
      (fun t ↦ Prefix k d a p.tape s₀ v (push y x) hn t ∧
        Prior (replay (ordered f)) (push y x) hn t ∧ t.r 64 = budget v (push y x) ∧
        t.n 0 = ((replay (ordered f)).rule.run (push y x) hn 0).val) := by
  unfold transition transitionTime
  apply (update_spec hn q r hb l hl he).seq
  rintro u ⟨qu,ru,hu,hu'⟩
  have z := qu.fixed
  apply (components_spec z.va z.size z.boot hv z.metric qu.projected hn hp hu qu.len).seq
  rintro t ⟨ft,ht⟩
  have clean (i : ℕ) (hi : coreReg i ∨ i = 64 ∨ i = 71) : ¬replayReg i := by
    unfold coreReg stableReg uses at hi
    unfold replayReg visitReg callReg loopReg policyReg
    omega
  have ct := qu.move ft (fun _ hi ↦ clean _ (Or.inl hi))
    (by unfold coreSlot replaySlot nameReg visitSlot; intros; omega)
  have rt := ru.move ft (clean _ (by omega)) (by unfold replaySlot nameReg visitSlot; omega)
    (by unfold replaySlot nameReg visitSlot; omega)
  have ht' := ft.n 64 (clean _ (by omega))
  apply (switch_spec (replay (ordered f)) x y hn ct.fixed.va rt.len ct.len
    (by rw [ht']; exact hu') ht rt.play rt.live).post
  rintro w ⟨fw,hw,ho,ha,hm⟩
  exact ⟨ct.move fw (by unfold coreReg stableReg uses switchReg loopReg; intros; omega)
      (by unfold coreSlot switchSlot; intros; omega),⟨hw,ha,hm⟩,
    (fw.r 64 (by unfold switchReg loopReg; omega)).trans ((ft.r _ (clean _ (by omega))).trans hu),ho⟩

end OnlineMetricMatching.RunningTime.Doubling
