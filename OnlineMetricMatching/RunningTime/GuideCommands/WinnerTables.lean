module

public import OnlineMetricMatching.RunningTime.GuideCommands.WinnerLevels

/-!
# The complete identifier and score tables

On every tape this program computes the tree identifier for each
level and copy, and the competition score for each site and level.
The table addresses are based at the policy workspace and the time
bound uses only the global copy count.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime
open Finset MeasureTheory Function Filter SegmentGuides
open Scales (Space levels L ind)
open Tree.Plan (clamp)
open scoped Classical

namespace RAM
open Direction
variable {k t j r : ℕ} {X : Type} [MetricSpace X] [Fintype X] {u : ℝ} {σ : Offset k}
  {N : Nets X} {x y : X}
open Competition
namespace Winners
open Geometry (Input Tables addr stride)
open TreeCommands (Chosen winnerID)
variable {S : Type} [Fintype S] (D : Input k X S) (N : Nets X) (z : Colors)
  {s w : State} {ω : Tape t}
open Cmd
local infixr:60 " ;; " => Cmd.seq

structure Outputs (s w : State) : Prop where
  frame : Frame k s w
  chosen : Chosen k D.u D.σ N z (center D N z)
  wins : ∀ j < L k+1, ∀ i : Fin (Fintype.card S),
    w.nat (addr k 33 0 + j * Fintype.card S + i.val) =
      winnerID k D.u D.σ (center D N z) D.onto D.order j (D.v (D.order.symm i))
  scores : ∀ x j, j ≤ L k → w.real (addr k 36 (D.row x j)) = F k D.u D.σ N z j x

lemma outputs (hv : Valid k D.u D.σ N) (h : Progress D N z s (L k+1) 0 w) :
    Outputs D N z s w := by
  refine ⟨h.frame,chosen D N z hv,?_,?_⟩
  · intro j hj i
    have he := (h.filled j (by omega) (D.order.symm i) (.inl hj)).1
    simpa only [idOffset,Input.label,Equiv.apply_symm_apply,addr,Nat.add_zero,Nat.add_assoc] using he
  intro x j hj
  obtain ⟨i,rfl⟩ := D.onto x
  exact (h.filled j hj i (.inl (by omega))).2

end Winners

variable {S : Type} [Fintype S] {D : Geometry.Input k X S} {ω : Tape t} {s : State}

def winnerTables : Cmd := Winners.fill

theorem run_winnerTables (ports : Ports k t)
    (hv : Valid k D.u D.σ N) (hp : ∀ g : Groups k, count N g ≤ k)
    (e : Coord k N (Private k) ↪ Fin t) (he : ∀ d, (e d).val = Layout.guideIndex d)
    (h : Winners.Inputs D N ω s) :
    Exec ports winnerTables s (10^18*(k+1)^42)
      (Winners.Outputs D N (colors (drawBlock e rates ω)) s) :=
  (Winners.fill_spec ports hv hp e he h).mono (Winners.fillTicks_le D.space.positive)
    (fun _ ↦ Winners.outputs D N _ hv)

end RAM

end OnlineMetricMatching.RunningTime
