module

public import OnlineMetricMatching.RunningTime.Policy.Fill

/-!
# The executable component policy

The same command serves every normalized component. It builds one
geometry, records the recommendations for all guides, then runs the
private tree on the redirected requests. The tape determines its rule
on every history, including histories with repeated requests.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM

open Finset Function Cmd SegmentGuides
open Tree.Plan (clamp)
open Scales (L Space levels)
open scoped Classical

local infixr:60 " ;; " => Cmd.seq

open Competition Offers TreeCommands
variable {X S : Type} [MetricSpace X] [Fintype X] [Fintype S] {k T n : ℕ}

open Doubling (slot LocalInput PolicyFrame)
open Geometry (addr stride)
variable {s t r : State}

def component := fillTables ;; allGuides ;; history

def componentTime (k : ℕ) := 2 + fillTime k + allTime k + historyCost ((k+1)^50)

theorem component_poly : Poly componentTime :=
  (((Poly.const 2).add fill_poly).add all_poly).add history_clock

theorem Job.plays (A : Job k T X S) :
    Doubling.Plays A.v A.order k component (componentTime k) A.rule := by
  intro p n x hn s a
  obtain ⟨r,hr,tr,l,b⟩ := Job.fill p a hn
  obtain ⟨v,hv,tv,u,c,z⟩ := Job.run_all p b hn
  obtain ⟨t,ht,tt,f,y⟩ := A.finish p.tape x hn p c.inputs c.pointers c.height c.tables z c.wins
  have h := l.trans u
  have g := h.finish f a.scratch
  refine ⟨t.tick.tick,?_,?_,⟨g.nat,g.real,g.draws,g.remaining⟩,?_⟩
  · rw [component,Cmd.run,run_tick hr,Option.bind_some,Cmd.run,run_tick (run_tick hv),
      Option.bind_some,run_tick (run_tick ht)]
  · simp only [State.tick,componentTime]
    omega
  · intro i
    rw [← h.reg 88 (by decide)]
    exact y i

theorem component_kernel (k T : ℕ) (_hk : 1 ≤ k) (ht : (k+1)^29 ≤ T) :
    Doubling.Kernel k T component (componentTime k) := by
  intro Y S _ _ _ hs v hv hp hb f
  let a : Job k T Y S := ⟨v,hv,f,hs,hb,hp,ht⟩
  exact ⟨a.rule,a.plays,a.competitive a.plays⟩

end OnlineMetricMatching.RunningTime.RAM
