module

public import OnlineMetricMatching.PathAllocation.Audit.Driver.BitVisit
public import OnlineMetricMatching.RunningTime.ReplayCommands.ResponseBound

/-!
# Checked replay on one arrival

`transition_spec` audits the update, component visits and switch on a projected
prefix. `respond_spec` includes projection and restores persistence for the next
arrival. Only the budget of the extended projected prefix needs a scale check.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.BitResponse

open Function RunningTime RunningTime.RAM RunningTime.Doubling BitAudit
open scoped Classical

variable {k n T : ℕ} {p : Ports k T} {C : Spec p} {X : Type} [MetricSpace X]
    {v : Fin k → X} {d a B : ℕ} {s₀ : State} {policy : Cmd} {f : Doubling.Family v}
    {x : Fin n → X} {y : X} {h : Heap}

private lemma project_plain : BitTrace.AllOps Plain projectCmd := by decide

private lemma update_plain : BitTrace.AllOps Plain updateCmd := by decide

private lemma switch_plain : BitTrace.AllOps Plain switchCmd := by decide

/-- Audit the transition at the budget computed by the update, including a possible reset. -/
theorem transition_spec [Finite X] (hv : Surjective v) (hp : PolicySpec p policy f d a B)
    (hn : n+1 ≤ Fintype.card (Fin k))
    (q : Prefix k d a p.tape s₀ v x (Nat.le_of_succ_le hn) h)
    (r : Prior (replay (ordered f)) x (Nat.le_of_succ_le hn) h)
    (hb : h.r 64 = Doubling.budget v x)
    (l : Fin k) (hl : h.n 67 = l.val) (he : v l = y)
    (ha : PolicyOK C v policy d a) (hs : ScaleOK C v (Doubling.budget v (push y x))) :
    C.Runs (blocks k d a s₀) (transition policy) h (transitionTime (blocks k d a s₀) k B)
      (fun t ↦ Prefix k d a p.tape s₀ v (push y x) hn t ∧
        Prior (replay (ordered f)) (push y x) hn t ∧ t.r 64 = Doubling.budget v (push y x) ∧
        t.n 0 = ((replay (ordered f)).rule.run (push y x) hn 0).val) := by
  apply Spec.Runs.of_audit (Doubling.transition_spec hv hp hn q r hb l hl he)
  intro s rep
  have update := Spec.Runs.of_plain (C := C) (update_spec hn q r hb l hl he) update_plain
  have step := update s.tick rep.tick
  apply Spec.Audit.seq step.2
  intro t ht
  obtain ⟨u, hu, qu, _, hb', _⟩ := step.result ht
  have z := qu.fixed
  have visits := BitVisit.components_spec z.va z.size z.boot hv z.metric qu.projected hn hp
    hb' qu.len ha hs
  apply Spec.Audit.seq (visits t.tick hu.tick).2
  exact fun _ _ ↦ Spec.Audit.of_plain switch_plain

/-- One checked response with the original clock, live answer and persistent state. -/
theorem respond_spec [Finite X] (v : Fin k → X) (hk : 1 ≤ k) (f : Doubling.Family (sites v))
    (y : X) (hv : ∀ i j, p.sites i j = dist (v i) (v j))
    (hp : p.current = some (fun i ↦ dist y (v i))) (hpol : PolicySpec p policy f 29 40 B)
    (x : Fin n → X) (hn : n+1 ≤ Fintype.card (Fin k)) (s : State)
    (hs : Persistent v hk f 29 40 p.tape x (Nat.le_of_succ_le hn) s) (hrem : s.remaining = k)
    (ha : PolicyOK C (sites v) policy 29 40)
    (hscale : ScaleOK C (sites v) (Doubling.budget (sites v) (nearest v hk ∘ push y x))) :
    C.Exec (respondCmd policy) s (responseTime k B) (fun t ↦
      Persistent v hk f 29 40 p.tape (push y x) hn t ∧
      t.nat 0 = (((replay (ordered f)).rule.pull (nearest v hk)).run (push y x) hn 0).val) := by
  refine ⟨Doubling.respond_spec k T policy B v hk f p y hv hp hpol x hn s hs hrem, ?_⟩
  have scan := Spec.Exec.of_plain (C := C)
    (project_site v y p hp s.tick hs.size hs.zero hrem hk) project_plain
  apply Spec.Audit.seq scan.2
  intro r hr
  obtain ⟨fr, _, l, hl, he⟩ := scan.result hr
  obtain ⟨q, u, hb⟩ := hs.tick.entry_data (by decide) fr
  have onto : Surjective (sites v) := by
    rintro ⟨_, i, rfl⟩
    exact ⟨i, rfl⟩
  simp only [push, Fin.comp_cons] at hscale
  have step := BitResponse.transition_spec onto hpol hn q u hb l
    (show (entry k 29 40 r).n 67 = l.val from hl)
    (show sites v l = nearest v hk y from Subtype.ext he) ha hscale
  exact (step r (Rep.init (blocks k 29 40 r))).2

end OnlineMetricMatching.PathAllocation.BitResponse
