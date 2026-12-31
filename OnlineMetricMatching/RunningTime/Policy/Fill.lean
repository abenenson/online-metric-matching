module

public import OnlineMetricMatching.RunningTime.Policy.ComponentSetup

/-!
# Materializing the shared site and winner tables

Construct the greedy nets before the first guide. The geometry table
is indexed by site ranks, while the table used by service is indexed
by copies. The two views agree by the numbering fixed by the instance.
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

def fillTables := initializePolicy ;; Geometry.geometry ;; winnerTables

def fillTime (k : ℕ) := 2 + initializeTime k + Geometry.geometryCost k + 10^18*(k+1)^42

lemma fill_poly : Poly fillTime :=
  (((Poly.const 2).add initialize_poly).add Geometry.geometryCost_poly).add
    ((Poly.const (10^18)).mul ((Poly.input.add (Poly.const 1)).pow 42))

structure Unmoved (k : ℕ) (s t : State) : Prop extends Safe k s t where
  same : ∀ i, (20 < i ∧ i < 29 ∨ 160 ≤ i ∧ i ≤ 165 ∨ i = 200) → t.nat i = s.nat i

lemma geometry_fixed (h : Geometry.Frame k s t) : Unmoved k s t := by
  have e (i) (hi : fixedCell k i) : i < 96 ∨ Geometry.External k i := by
    have := fixed_below k i hi
    unfold fixedCell at hi
    unfold Geometry.External
    unfold addr at *
    omega
  refine ⟨⟨fun i _ hi ↦ h.nat i ((e i hi).imp_left (fun _ ↦ by omega)),
    fun i hi ↦ h.real i ((e i hi).imp_left (fun _ ↦ by omega)),h.draws,h.remaining⟩,?_⟩
  intro i hi
  apply h.nat
  have := Geometry.addr_large k 169 0
  unfold Geometry.External
  omega

lemma winners_fixed (h : Winners.Frame k s t) : Unmoved k s t := by
  refine ⟨safe_winners h,?_⟩
  intro i hi
  have := Geometry.addr_large k 33 0
  exact h.nat i (by omega) (.inl (by omega))

namespace Job

variable {A : Job k T X S} {ω : Tape T} {x : Fin n → X}

lemma Front.keep (a : A.Front ω x s) (hn : n ≤ Fintype.card S) (f : Unmoved k s t) :
    A.Front ω x t := by
  have hp := a.pointers
  refine ⟨f.input a.inputs hn A.size,⟨(f.reg _ (by decide)).trans hp.requests,
    (f.reg _ (by decide)).trans hp.answers,(f.same _ (by decide)).trans hp.advice,
    (f.same _ (by decide)).trans hp.winners,(f.same _ (by decide)).trans hp.ordinals,
    (f.same _ (by decide)).trans hp.ranks,(f.same _ (by decide)).trans hp.occupied,
    (f.same _ (by decide)).trans hp.tape,(f.same _ (by decide)).trans hp.width⟩,
    (f.same _ (by decide)).trans a.height,(f.same _ (by decide)).trans a.periodEq,
    (f.same _ (by decide)).trans a.window,(f.same _ (by decide)).trans a.turns,
    (f.same _ (by decide)).trans a.rounded,(f.same _ (by decide)).trans a.width⟩

theorem fill (p : Ports k T) (a : LocalInput A.v A.order k p.tape x s)
    (hn : n ≤ Fintype.card S) :
    Exec p fillTables s (fillTime k) (fun t ↦ Safe k s t ∧ A.Board p.tape x t) := by
  obtain ⟨r,hr,tr,u,b,hg⟩ := start p a hn
  obtain ⟨v,hv,tv,f,hv'⟩ := Geometry.geometry_spec p hg
  have c := b.keep hn (geometry_fixed f)
  have hs : v.nat 31 = addr k 9 0 := by
    rw [c.inputs.scratch]
    unfold slot addr stride
    ring
  rw [← A.net_eq p.tape] at hv'
  have hi : Winners.Inputs (A.info p.tape) (A.net p.tape) p.tape v :=
    ⟨c.inputs.toReady,hs,c.inputs.copies,c.rounded,c.width,hv'⟩
  obtain ⟨t,ht,tt,g⟩ := run_winnerTables p (A.net_valid p.tape) (A.palette _ _)
    (A.layout.guides (A.info p.tape).u (A.info p.tape).σ) (fun _ ↦ rfl) hi
  have d := c.keep hn (winners_fixed g.frame)
  have he : t.nat 24 = addr k 33 0 := by
    rw [d.pointers.winners]
    unfold slot addr stride
    ring
  have hb : A.Board p.tape x t :=
    ⟨d.inputs,d.pointers,d.height,d.periodEq,d.window,d.turns,d.rounded,d.width,
      (hi.keep g.frame).tables,fun j hj i ↦ by rw [he]; exact g.wins j hj i,g.scores⟩
  have endTick : Retains k t t.tick.tick := (Retains.tick _).trans (Retains.tick _)
  refine ⟨t.tick.tick,?_,?_,((u.trans (geometry_fixed f).toSafe).trans
    (safe_winners g.frame)).trans endTick.toSafe,hb.keep hn endTick⟩
  · rw [fillTables,Cmd.run,run_tick hr,Option.bind_some,Cmd.run,run_tick (run_tick hv),
      Option.bind_some,run_tick (run_tick ht)]
  · simp only [State.tick,fillTime]
    omega

end Job

end OnlineMetricMatching.RunningTime.RAM
