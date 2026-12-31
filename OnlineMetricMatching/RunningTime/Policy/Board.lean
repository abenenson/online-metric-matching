module

public import OnlineMetricMatching.RunningTime.Policy.Addresses
public import OnlineMetricMatching.RunningTime.GuideMatrix
public import OnlineMetricMatching.RunningTime.Geometry.EntryScan

/-!
# Data retained between guide calls

Each guide reuses its predecessor's matrix and matching workspace.
A smaller region holds the fixed geometric data, the winner and score
tables and the service pointers. Preserving these cells suffices to
prepare the next guide and eventually serve all requests.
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

def live (k i : ℕ) :=
  (20 < i ∧ i < 29) ∨ (160 ≤ i ∧ i ≤ 165) ∨ i = 200 ∨
    (addr k 33 0 ≤ i ∧ i < addr k 37 0) ∨ (addr k 169 0 ≤ i ∧ i < addr k 181 0)

structure Retains (k : ℕ) (s t : State) : Prop extends Safe k s t where
  natLive : ∀ i, live k i → t.nat i = s.nat i
  realLive : ∀ i, live k i → t.real i = s.real i

lemma Retains.trans (h : Retains k s r) (g : Retains k r t) : Retains k s t :=
  ⟨h.toSafe.trans g.toSafe,fun i hi ↦ (g.natLive i hi).trans (h.natLive _ hi),
    fun i hi ↦ (g.realLive i hi).trans (h.realLive _ hi)⟩

lemma Retains.ptr (f : Retains k s t) (h : Pointers k s) : Pointers k t := by
  have e (i : ℕ) (hi : 20 < i ∧ i < 29 ∨ i = 200) : t.nat i = s.nat i :=
    f.natLive _ (by unfold live; tauto)
  exact ⟨(f.reg _ (by decide)).trans h.requests,(f.reg _ (by decide)).trans h.answers,
    (e _ (by decide)).trans h.advice,(e _ (by decide)).trans h.winners,
    (e _ (by decide)).trans h.ordinals,(e _ (by decide)).trans h.ranks,
    (e _ (by decide)).trans h.occupied,(e _ (by decide)).trans h.tape,(e _ (by decide)).trans h.width⟩

lemma keep (q i : ℕ) (hl : 169 ≤ q) (hu : q < 181) (hi : i < stride k) : live k (addr k q i) := by
  refine .inr (.inr (.inr (.inr ⟨?_,Geometry.addr_lt hi hu _⟩)))
  have := Nat.mul_le_mul_right (stride k) hl
  unfold addr
  omega

lemma header_live (D : Geometry.Input k X S) (x : X) {j o : ℕ}
    (hj : j ≤ L k) (ho : o < k+2) : live k (D.header x j + o) := by
  have h := keep 174 _ (by decide) (by decide) (Geometry.start_lt D x hj ho)
  unfold Geometry.Input.header addr
  rw [Nat.add_assoc]
  exact h

lemma position_small (D : Geometry.Input k X S) {U : Finset X} {y : X} (hy : y ∈ U) :
    2+D.position U y < k+2 := by
  have h := (D.position_lt hy).trans_le ((card_le_univ _).trans D.space.size)
  omega

lemma Retains.centers {D : Geometry.Input k X S} {N : Nets X}
    (f : Retains k s t) (h : Geometry.Tables D N s) (x : X) (j : ℕ) (hj : j ≤ L k) :
    Geometry.CenterList D N t x j := by
  have g := h.list x j hj
  have hc := header_live D x hj (o := 0) (by omega)
  rw [Nat.add_zero] at hc
  have hd : live k (D.header x j+1) := header_live D x hj (o := 1) (by omega)
  have he (y : X) (hy : y ∈ (D.net N x j).centers) :
      live k (D.header x j + 2 + D.position (D.net N x j).centers y) := by
    rw [Nat.add_assoc]
    exact header_live D x hj (position_small D hy)
  refine ⟨(f.natLive _ hc).trans g.count,(f.natLive _ hd).trans g.key,
    fun y hy ↦ (f.natLive _ (he y hy)).trans (g.color y hy),
    fun y hy ↦ (f.realLive _ (he y hy)).trans (g.distance y hy),?_⟩
  intro y hy
  have hm : live k (D.entry x j (D.position (D.net N x j).centers y)) := by
    unfold Geometry.Input.entry
    rw [Nat.add_assoc]
    exact keep 176 _ (by decide) (by decide) (Geometry.start_lt D x hj (position_small D hy))
  exact (f.natLive _ hm).trans (g.label y hy)

lemma Retains.tables {D : Geometry.Input k X S} {N : Nets X}
    (f : Retains k s t) (h : Geometry.Tables D N s) : Geometry.Tables D N t := by
  have eqn (q : ℕ) (l : 169 ≤ q) (u : q < 181) (x : X) (j : ℕ) (hj : j ≤ L k) :=
    f.natLive _ (keep q _ l u (D.row_small x hj))
  exact ⟨fun i ↦ (f.natLive _ (keep 169 _ (by decide) (by decide)
    ((D.order i).isLt.trans_le D.copies))).trans (h.ranked i),
    fun x j hj ↦ (eqn 170 (by decide) (by decide) x j hj).trans (h.classIndex x j hj),
    fun x j hj ↦ (eqn 171 (by decide) (by decide) x j hj).trans (h.cutBit x j hj),
    fun x j hj ↦ (eqn 172 (by decide) (by decide) x j hj).trans (h.segment x j hj),
    fun x j hj ↦ (eqn 173 (by decide) (by decide) x j hj).trans (h.pointer x j hj),
    fun x j hj ↦ (eqn 175 (by decide) (by decide) x j hj).trans (h.palette x j hj),
    f.centers h⟩

namespace Job

variable (A : Job k T X S) (ω : Tape T) (x : Fin n → X)

structure Board (s : State) : Prop where
  inputs : LocalInput A.v A.order k ω x s
  pointers : Pointers k s
  height : s.nat 23 = L k+1
  periodEq : s.nat 161 = period k
  window : s.nat 162 = q k
  turns : s.nat 163 = 1 + ⌈(L k : ℝ) / m k⌉₊
  rounded : s.nat 164 = 10 + bits k
  width : s.nat 165 = L k+1
  tables : Geometry.Tables (A.info ω) (A.net ω) s
  wins : A.WinnersAt ω s
  scores : ∀ y j, j ≤ L k → s.real (addr k 36 ((A.info ω).row y j)) =
    F k (A.info ω).u (A.info ω).σ (A.net ω) (colors (A.draws ω)) j y

variable {A ω x}

theorem Board.keep (a : Board A ω x s) (hn : n ≤ Fintype.card S) (f : Retains k s t) :
    Board A ω x t := by
  have e (i : ℕ) (hi : 160 ≤ i ∧ i ≤ 165) := f.natLive i (.inr (.inl hi))
  refine ⟨f.input a.inputs hn A.size,f.ptr a.pointers,
    (f.natLive _ (.inl (by decide))).trans a.height,(e _ (by decide)).trans a.periodEq,
    (e _ (by decide)).trans a.window,(e _ (by decide)).trans a.turns,
    (e _ (by decide)).trans a.rounded,(e _ (by decide)).trans a.width,f.tables a.tables,?_,?_⟩
  · intro j hj i
    rw [f.natLive 24 (.inl (by decide))]
    apply Eq.trans _ (a.wins j hj i)
    apply f.natLive
    have hi := Geometry.packed_lt hj i.isLt
    have hb := (A.info ω).bounds
    have hs := A.size
    have he := hi.trans_le ((Nat.mul_le_mul hb.2 (hs.trans (by omega))).trans (Geometry.dim_square k))
    rw [a.pointers.winners]
    refine .inr (.inr (.inr (.inl ?_)))
    unfold addr slot stride at *
    omega
  · intro y j hj
    apply Eq.trans _ (a.scores y j hj)
    apply f.realLive
    refine .inr (.inr (.inr (.inl ⟨?_,Geometry.addr_lt ((A.info ω).row_small y hj) (by decide) _⟩)))
    unfold addr
    omega

end Job

end OnlineMetricMatching.RunningTime.RAM
