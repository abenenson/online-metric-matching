module

public import OnlineMetricMatching.RunningTime.Policy.GuideFrame

/-!
# One complete recommendation pass

Build the priced edge matrix for the current guide and run chronological
augmentation on it. The resulting irrevocable labels in slot 21 are
the recommendations of the decoded rule, with the same tie breaking
and the same price sample as the cost proof.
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

def oneGuide := guideMatrix ;; optimizeGuide
def oneTime (k : ℕ) := 1 + guideMatrixTicks k + optimizeGuideTime k

namespace Job

variable (A : Job k T X S) (ω : Tape T) (x : Fin n → X) (j : ↥(guides k))

def costs : Fin n → Fin (Fintype.card S) → ℝ :=
  @Paths.pricedEdge X _ (Auxiliary.metric A.space (A.net_valid ω) j)
    (A.v ∘ A.order.symm) (θ (A.info ω).u (A.info ω).σ (A.net ω) j (A.draws ω)) ∘ x

lemma advice_eq (h : n ≤ Fintype.card S) (i : Fin n) :
    A.advice ω x h j.val i = (Paths.optimize (A.costs ω x j) h).run i.rev := by
  have he : A.rules ω j.val =
      A.guidesAt (A.info ω).u (A.info ω).σ j (A.draws ω) := by
    simp only [rules,outcome,dite_eq_left j.property]
  rw [advice,he]
  exact A.order.apply_symm_apply _

variable {A ω x}

lemma Board.snapshot (a : A.Board ω x s) (hn : n ≤ Fintype.card S) (hj : s.nat 230 = j.val) :
    GuideMatrix.Snapshot (A.info ω) (A.net ω) (A.layout.guides (A.info ω).u (A.info ω).σ)
      ω j x s :=
  ⟨a.inputs,hn,A.net_valid ω,a.tables,fun _ ↦ rfl,a.pointers.width,a.periodEq,
    a.window,a.rounded,a.width,hj,a.scores⟩

lemma guide_ceiling (hk : 1 ≤ k) (j : ↥(guides k)) : j.val ≤ 256*(k+1)+1 := by
  have h := (mem_Icc.mp j.property).2
  have he := (scales_le hk).2.2.2.2
  unfold scaleLimit at he
  omega

lemma local_base (h : LocalInput A.v A.order k ω x s) (i l : ℕ) :
    guideBase s i + l = addr k (9+i) l := by
  rw [guideBase,h.scratch,h.stride]
  unfold slot addr stride
  ring

lemma run_one (p : Ports k T) (a : A.Board p.tape x s) (hn : n ≤ Fintype.card S)
    (hj : s.nat 230 = j.val) :
    Exec p oneGuide s (oneTime k) (fun t ↦ Unchanged k (Fintype.card S) j.val s t ∧
      ∀ i : Fin n, t.nat (addr k 30 0+j.val*Fintype.card S+i.val) =
        (A.advice p.tape x hn j.val i).val) := by
  have hk := A.space.positive
  have hu := guide_ceiling hk j
  obtain ⟨u,h₁,t₁,c⟩ := run_guideMatrix p s (a.snapshot j hn hj)
  have g := Unchanged.matrix hk A.size hu c.nat c.real c.draws c.remaining
  have l := g.retains.input a.inputs hn A.size
  have he (i : Fin n) (y : Fin (Fintype.card S)) :
      u.real (guideBase u 233 + i.val*Fintype.card S + y.val) =
        A.costs p.tape x j i.rev y := by
    rw [Nat.add_assoc,local_base l]
    have hp := c.priced i.rev y
    rw [Fin.rev_rev] at hp
    exact hp
  obtain ⟨t,h₂,t₂,f,o⟩ := optimizeGuide_spec p u (A.costs p.tape x j) hn hk A.size
    (mem_Icc.mp j.property).1 hu l.size l.one l.zero l.stride l.scratch l.copies l.rows
    (g.control.trans hj) he
  have hf := g.trans (Unchanged.optimize hk A.size hu hn l.scratch l.stride f)
  refine ⟨t.tick,?_,?_,⟨hf.nat,hf.real,hf.draws,hf.remaining⟩,?_⟩
  · rw [oneGuide,Cmd.run,run_tick h₁,Option.bind_some,run_tick h₂]
  · simp only [State.tick,oneTime]
    omega
  · intro i
    have hb : guideBase u 21 = addr k 30 0 := local_base l 21 0
    rw [A.advice_eq p.tape x j hn i,← hb]
    exact o i

end Job

end OnlineMetricMatching.RunningTime.RAM
