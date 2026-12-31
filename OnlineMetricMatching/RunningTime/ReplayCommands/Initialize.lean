module

public import OnlineMetricMatching.RunningTime.ReplayCommands.Response
public import OnlineMetricMatching.RunningTime.Commands.Setup

/-!
# Initialization and receipt of a request

The empty history uses the identity permutation and zero cost and
budget. Resetting the hidden query quota and ticking the machine leave
all persistent information unchanged.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.Doubling
open Finset Function

open RAM
variable {k n T d a : ℕ} {X : Type} [MetricSpace X] {v : Fin k → X} {hk : 1 ≤ k}
    {f : Family (sites v)} {ω : Tape T} {x : Fin n → X}
    {hn : n ≤ Fintype.card (Fin k)} {s : State}

lemma Persistent.receive (h : Persistent v hk f d a ω x hn s) :
    Persistent v hk f d a ω x hn {s.tick with remaining := k} :=
  ⟨⟨h.size,h.one,h.zero,h.base,h.free,h.len,h.width,h.stride,h.draws,h.cache⟩,
    h.scratch,h.copies,h.rows,h.length,h.prior,h.pointers,h.metric,h.labels,h.costs,
    h.best,h.run,h.amount,h.budget_eq,h.answers,h.live⟩

lemma Persistent.init {p : Ports k T} (hk : 1 ≤ k) (f : Family (sites v))
    (hp : ∀ i j, p.sites i j = dist (v i) (v j)) (h : Initialized p d a s)
    (x : Fin 0 → X) :
    Persistent v hk f d a p.tape x (Nat.zero_le _) s := by
  refine ⟨h.toReady,h.scratch,h.copies,h.rows,h.length,h.prior,?_,?_,
    fun r ↦ Fin.elim0 r,fun r ↦ Fin.elim0 r,fun r ↦ Fin.elim0 r,fun r ↦ Fin.elim0 r,
    ?_,h.budget,fun r ↦ Fin.elim0 r,fun i ↦ h.identity i i.isLt⟩
  · intro j hj
    unfold uses at hj
    exact h.pointers j (by omega) (by omega) (by omega) (by omega)
  · exact fun i j ↦ (h.metric i j).trans (hp i j)
  obtain ⟨b,_,he,_⟩ := exists_optimal (sites v) (nearest v hk ∘ x) (Nat.zero_le _)
  simp [← he,cost,h.amount]

end OnlineMetricMatching.RunningTime.Doubling
