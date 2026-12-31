module

public import OnlineMetricMatching.RunningTime.GuideMatrix.Command
public import OnlineMetricMatching.RunningTime.GuideCommands.OrderedCenters
public import OnlineMetricMatching.RunningTime.Assembly.ComponentKernel

/-!
# The common tape and the local geometry

Use the rectangular injection of the guide coordinates into the common
tape. In particular, the scalar read for the stop has tag zero even if
there is no active turn. No generic position or interior draw is required.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM.GuideMatrix
open Finset Cmd SegmentGuides Tables
open Scales (Space levels L)
open scoped Classical

variable {X : Type} [MetricSpace X] [Fintype X] {k T n b i j : ℕ}
  {ports : Ports k T} {s t u : State} {g : Guide k X} {v : Fin b → X} {x : Fin n → X}

open Competition
open Geometry (Input addr stride)
open Tree.Plan (clamp)

variable {S : Type} [Fintype S] {D : Input k X S} {nets : Nets X}
  {e : Coord k nets (Private k) ↪ Fin T} {ω : Tape T} {r : ↥(guides k)}

def tag (k : ℕ) : ℕ → Option ↥(Scales.levels k)
  | 0 => none
  | j+1 => if h : j ∈ Scales.levels k then some ⟨j,h⟩ else none

def copies (D : Input k X S) : Fin (Fintype.card S) → X := D.v ∘ D.order.symm

def onTape (D : Input k X S) (nets : Nets X) (e : Coord k nets (Private k) ↪ Fin T)
    (ω : Tape T) (r : ↥(guides k)) : Guide k X where
  base := Doubling.slot k 29 40 96
  step := stride k
  u := D.u
  σ := D.σ
  nets := nets
  r := r
  rank := D.rank
  head := D.header
  coins := coins r (drawBlock e rates ω)
  tape i := ω (e (.inr (r,tag k i)))

lemma onTape_slot (j i : ℕ) : slot (onTape D nets e ω r) j + i = addr k (j+9) i := by
  simp only [slot,onTape,Doubling.slot,addr,stride]
  ring

lemma onTape_config : Config (onTape D nets e ω r) := by
  have h := Geometry.dim_large D.space.positive
  refine ⟨D.space,?_,?_,fun y ↦ (D.rank_lt y).trans_le D.size,?_,rfl⟩
  · simp only [onTape,Doubling.slot]
    omega
  · have hh : Layout.stride k ≤ Geometry.dim k := by unfold Layout.stride; omega
    rw [sq]
    exact (Nat.mul_le_mul hh hh).trans (Geometry.dim_square k)
  · intro j hj
    simp only [onTape,coins,tag,dite_eq_left hj]
    rfl

/-- Inputs after geometry and the winning score scans, before pricing a guide. -/
structure Snapshot (D : Input k X S) (nets : Nets X) (e : Coord k nets (Private k) ↪ Fin T)
    (ω : Tape T) (r : ↥(guides k)) (x : Fin n → X) (s : State) : Prop where
  localInput : Doubling.LocalInput D.v D.order k ω x s
  length : n ≤ Fintype.card S
  valid : Valid k D.u D.σ nets
  geometry : Geometry.Tables D nets s
  rectangular : ∀ a, (e a).val = Layout.guideIndex a
  strideReg : s.nat 26 = Layout.stride k
  period : s.nat 161 = SegmentGuides.period k
  window : s.nat 162 = q k
  logSize : s.nat 164 = 10 + bits k
  count : s.nat 165 = L k + 1
  guide : s.nat 230 = r.val
  score : ∀ y j, j ≤ L k → s.real (addr k 36 (D.row y j)) =
    F k D.u D.σ nets (colors (drawBlock e rates ω)) j y

lemma Snapshot.cache (h : Snapshot D nets e ω r x s) (hi : i ≤ L k+1) :
    s.real (scalar (onTape D nets e ω r) i) = clamp ((onTape D nets e ω r).tape i) := by
  have he : Layout.privateTag (tag k i) = i := by
    cases i with
    | zero => rfl
    | succ j =>
      have hj : j ∈ Scales.levels k := mem_range.mpr (by omega)
      simp [tag,hj,Layout.privateTag]
  let a : Coord k nets (Private k) := .inr (r,tag k i)
  have ha : (e a).val = 2 + Layout.stride k ^ 3 + r.val * Layout.stride k + i := by
    rw [h.rectangular]
    simp only [a,Layout.guideIndex,he]
  have hb : (e a).val < (k+1)^29 := by
    have hh := Layout.scalar_lt D.space.positive (r,tag k i)
    simp only [he] at hh
    have := Layout.space_needed D.space.positive
    omega
  have hc := h.localInput.cache (e a) hb
  rw [ha] at hc
  exact hc

lemma Snapshot.row (h : Snapshot D nets e ω r x s) (l : Fin (Fintype.card S)) :
    Tables.Row (onTape D nets e ω r) (copies D l) (s.putN 231 l.val) := by
  have hc := h.localInput
  have hg := h.geometry
  have ha (m z : ℕ) : (s.putN 231 l.val).nat (addr k m z) = s.nat (addr k m z) := by
    have := Geometry.addr_large k m z
    simp [State.putN,show addr k m z ≠ 231 by omega]
  have hr : D.label (D.order.symm l) = l.val := by simp [Geometry.Input.label]
  refine ⟨onTape_config,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    fun j hj ↦ ?_,fun j hj ↦ ?_,fun j hj ↦ ?_,fun j hj ↦ ?_,fun j hj ↦ ?_,fun i hi ↦ h.cache hi⟩
  · simpa [State.putN] using hc.one
  · simpa [State.putN] using hc.zero
  · simpa [State.putN,onTape,stride] using hc.stride
  · simpa [State.putN] using h.strideReg
  · simpa [State.putN,onTape] using hc.scratch
  · simpa [State.putN] using h.period
  · simpa [State.putN] using h.window
  · simpa [State.putN] using h.logSize
  · simpa [State.putN] using h.count
  · simpa [State.putN,onTape] using h.guide
  · simpa [State.putN] using l.isLt.trans_le D.size
  · have hl : (s.putN 231 l.val).nat 231 = l.val := by simp [State.putN]
    rw [hl,onTape_slot,ha,← hr]
    exact hg.ranked _
  · rw [onTape_slot,ha]
    exact hg.classIndex _ _ (Nat.le_of_lt_succ (mem_range.mp hj))
  · rw [onTape_slot,ha]
    have hh := hg.cutBit (copies D l) j (Nat.le_of_lt_succ (mem_range.mp hj))
    by_cases he : cut k D.u D.σ j (copies D l) <;>
      simpa [Geometry.Input.key,group,pos,onTape,Geometry.Input.row,he] using hh
  · rw [onTape_slot,ha]
    exact hg.segment _ _ (Nat.le_of_lt_succ (mem_range.mp hj))
  · rw [onTape_slot,ha]
    exact hg.pointer _ _ (Nat.le_of_lt_succ (mem_range.mp hj))
  · rw [onTape_slot]
    exact h.score _ _ (Nat.le_of_lt_succ (mem_range.mp hj))

lemma Snapshot.tableInputs (h : Snapshot D nets e ω r x s) :
    Tables.Inputs (onTape D nets e ω r) (copies D) s :=
  ⟨onTape_config,h.localInput.copies,D.size,h.localInput.scratch,h.localInput.stride,
    h.count,h.localInput.one,h.row⟩

end OnlineMetricMatching.RunningTime.RAM.GuideMatrix
