module

public import OnlineMetricMatching.RunningTime.Policy.AllGuides
public import OnlineMetricMatching.RunningTime.GeometryCommands

/-!
# Initial registers of a component policy

Compute scales using the global number of copies, read the common
threshold and residue, and calculate the service pointers. The resulting
state supplies the normalized input exactly as the geometry command
expects, including the row width when several copies coincide.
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

def initializePolicy := geometryScales ;; firstDraws ;; pointers

def initializeTime (k : ℕ) :=
  2 + 20001*(k+1) + (19+5*scaleLimit k) + pointersTime k

lemma initialize_poly : Poly initializeTime :=
  (((Poly.const 2).add Geometry.scaleCost_poly).add ((Poly.const 19).add
    ((Poly.const 5).mul ((Poly.const 256).mul (Poly.input.add (Poly.const 1)))))).add pointers_poly

lemma safe_scales (a : ScaleFrame s t) : Safe k s t := by
  refine ⟨fun i _ hi ↦ a.nat i ?_,fun i hi ↦ a.real i ?_,a.draws,a.remaining⟩
  all_goals unfold fixedCell at hi; omega

lemma safe_outer {u : ℝ} {σ : Offset k} (a : Outer k u σ s t) : Safe k s t := by
  refine ⟨fun i _ hi ↦ a.nat i ?_ ?_,fun i hi ↦ a.real i ?_ ?_ ?_,a.draws,a.remaining⟩
  all_goals unfold fixedCell at hi; omega

namespace Job

variable (A : Job k T X S) (ω : Tape T) (x : Fin n → X)

structure Front (s : State) : Prop where
  inputs : LocalInput A.v A.order k ω x s
  pointers : Pointers k s
  height : s.nat 23 = L k+1
  periodEq : s.nat 161 = period k
  window : s.nat 162 = q k
  turns : s.nat 163 = 1 + ⌈(L k : ℝ) / m k⌉₊
  rounded : s.nat 164 = 10 + bits k
  width : s.nat 165 = L k+1

variable {A ω x}

lemma Front.ready (a : A.Front ω x s) (ho : s.nat 11 = (A.info ω).σ.val)
    (hu : s.real 10 = (A.info ω).u) : Geometry.Ready (A.info ω) s := by
  have e := a.inputs
  have m := e.pointers 87 (by decide)
  refine ⟨e.zero,e.one,e.stride,e.scratch,m,e.size,e.copies,a.periodEq,a.window,a.width,ho,hu,?_⟩
  intro i j
  have h := e.metric i j
  rw [m,Nat.add_assoc] at h
  simp only [Geometry.addr,Nat.zero_mul,Nat.add_zero]
  exact h

lemma start (p : Ports k T) (hl : LocalInput A.v A.order k p.tape x s)
    (hn : n ≤ Fintype.card S) :
    Exec p initializePolicy s (initializeTime k) (fun t ↦
      Safe k s t ∧ A.Front p.tape x t ∧ Geometry.Ready (A.info p.tape) t) := by
  obtain ⟨b,hb,tb,g⟩ := geometryScales_spec p s A.space.positive hl.size hl.width
  obtain ⟨c,hc,tc,h⟩ := read_outer p A.space.positive hl.toReady (by decide)
    A.layout.threshold A.layout.residue rfl rfl g
  have e : Safe k s c := (safe_scales g.toScaleFrame).trans (safe_outer h)
  have l := e.input hl hn A.size
  have reg (i : ℕ) (hi : 160 ≤ i ∧ i ≤ 165) := h.nat i (by omega) (by omega)
  obtain ⟨v,hv,tv,z⟩ := pointers_spec p c l.base l.width l.stride l.scratch
    (l.pointers _ (by decide)) (l.pointers _ (by decide)) ((reg _ (by decide)).trans g.width)
  have he := (e.trans z.safe).trans ((Safe.tick v).trans (Safe.tick _))
  have eqn (i : ℕ) (hi : 160 ≤ i ∧ i ≤ 165) :=
    (z.frame i (by omega) (by omega)).trans (reg i hi)
  have f : A.Front p.tape x v.tick.tick :=
    ⟨he.input hl hn A.size,⟨z.pointers.requests,z.pointers.answers,z.pointers.advice,
      z.pointers.winners,z.pointers.ordinals,z.pointers.ranks,z.pointers.occupied,z.pointers.tape,
      z.pointers.width⟩,z.height,(eqn _ (by decide)).trans g.period_eq,
      (eqn _ (by decide)).trans g.reach,(eqn _ (by decide)).trans g.turns,
      (eqn _ (by decide)).trans g.rounded,(eqn _ (by decide)).trans g.width⟩
  refine ⟨v.tick.tick,?_,?_,he,f,f.ready ((z.frame 11 (by decide) (by decide)).trans h.residue)
    ((congrFun z.real 10).trans h.threshold)⟩
  · rw [initializePolicy,Cmd.run,run_tick hb,Option.bind_some,Cmd.run,run_tick (run_tick hc),
      Option.bind_some,run_tick (run_tick hv)]
  · have := (scales_le A.space.positive).2.2.2.1
    simp only [State.tick,initializeTime]
    omega

end Job

end OnlineMetricMatching.RunningTime.RAM
