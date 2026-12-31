module

public import OnlineMetricMatching.RunningTime.ReplayCommands.Persistence
public import OnlineMetricMatching.RunningTime.Assembly.TimeAndCost

/-!
# A uniform bound for the complete response command

The nearest-site scan consumes one request query per copy. Every other
step uses saved data and the fixed local policy. The time expression
uses only the copy count, fixed memory exponents, and the policy time
bound. The response is exact on every tape, including all cost ties.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.Doubling
open Finset Function

open RAM
variable {k n T d a B : ℕ} {X : Type} [MetricSpace X] {v : Fin k → X}
    {hk : 1 ≤ k} {f : Family (sites v)} {ω : Tape T} {s t s₀ : State}
    {x : Fin n → X} {hn : n ≤ Fintype.card (Fin k)} {h : Heap}

def responseTime (k B : ℕ) := 1+(3+k+k*10)+transitionTime (blocks k 29 40 (initial k)) k B

theorem respond_spec (k T : ℕ) (policy : Cmd) (B : ℕ) :
    Response k T policy B (responseTime k B) := by
  intro Y inst fin v hk f p y _ hp hpol n x hn s hs hrem
  have hv : Surjective (sites v) := by
    rintro ⟨_,i,rfl⟩
    exact ⟨i,rfl⟩
  unfold respondCmd responseTime
  apply Exec.seq (project_site v y p hp s.tick hs.size hs.zero hrem hk)
  rintro r ⟨fr,_,l,hl,he⟩
  obtain ⟨q,u,hb⟩ := hs.tick.entry_data (by decide) fr
  have hstep := transition_spec hv hpol hn q u hb l
    (show (entry k 29 40 r).n 67 = l.val from hl)
    (show sites v l = nearest v hk y from Subtype.ext he)
  have hrun := hstep r (Rep.init (blocks k 29 40 r))
  refine Exec.post (I := fun t ↦ ∃ h, Rep (blocks k 29 40 r) h t ∧
      Prefix k 29 40 p.tape r (sites v) (nearest v hk ∘ push y x) hn h ∧
      Prior (replay (ordered f)) (nearest v hk ∘ push y x) hn h ∧
      h.r 64 = budget (sites v) (nearest v hk ∘ push y x) ∧
      h.n 0 = ((replay (ordered f)).rule.run (nearest v hk ∘ push y x) hn 0).val) ?_ ?_
  · simp only [push,Fin.comp_cons]
    exact hrun
  rintro t ⟨h,hr,hq,hu,ht,ho⟩
  exact ⟨Persistent.restore hq hu ht hr,(hr.n 0 (by decide) (by decide)).trans ho⟩

end OnlineMetricMatching.RunningTime.Doubling
