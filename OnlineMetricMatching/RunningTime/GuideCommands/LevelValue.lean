module

public import OnlineMetricMatching.RunningTime.GuideCommands.LevelInputs

/-!
# Competition and correction at one split

Two load pointers select a pair of records. The finite scan is interpreted
by the row semantics, while the two hinge values use the paper's truncation
estimate. The tick bound depends only on capacity and hinge count.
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

def levelValue : Cmd :=
  .seq levelLoad <| .seq bothHinges <|
    .seq (.op (.sub 118 118 100)) centerMax

def levelTicks (k : ℕ) := 49 + 18*hingeCount k + k + k*(50+24*k)

structure AtLevel (s : State) (i : ℕ) (k : ℕ) (u : ℝ) (σ : Offset k)
    (N : Nets X) (r j : ℕ) (x : X) : Prop where
  high : 256 ≤ i
  weight : s.real i = SegmentGuides.p k u σ r j x
  row : ∃ A : Row, A.Read s (s.nat i) ∧ ∃ a, A.Models k u σ N j x a

lemma AtLevel.keep {s z : State} {i l h : ℕ} (a : AtLevel s i k u σ N r j x)
    (hf : Keeps s z l h) (hh : h < 256) : AtLevel z i k u σ N r j x := by
  have := a.high
  obtain ⟨A,hr,ha⟩ := a.row
  rw [← hf.nat i (by omega)] at hr
  exact ⟨a.high,(hf.real i (by omega)).trans a.weight,A,hr.keep hf hh,ha⟩

lemma run_levelValue (ports : Ports k t) (s : State) (hk : Space k X) (hc : Constants k s)
    (hx : AtLevel s (s.nat 120) k u σ N r j x) (hy : AtLevel s (s.nat 121) k u σ N r j y) :
    Exec ports levelValue s (levelTicks k) (fun z ↦
      z.real 113 = competition k u σ N r j x y ∧
      z.real 118 = correction k u σ r x y j ∧ Constants k z ∧ Keeps s z 97 118) := by
  obtain ⟨A,ha,a,ha'⟩ := hx.row
  obtain ⟨B,hb,b,hb'⟩ := hy.row
  let m := 17 + B.len + B.len * (50+24*A.len)
  apply Exec.weaken (A := 1+7+(1+(21+18*hingeCount k)+(1+1+m)))
  case hle =>
    have h := Nat.mul_le_mul hb'.len (Nat.add_le_add_left (Nat.mul_le_mul_left 24 ha'.len) 50)
    have := hb'.len
    unfold m levelTicks
    omega
  apply Exec.seq (run_levelLoad ports s hy.high)
  rintro w ⟨h₁,h₂,h₃,h₄,hf⟩
  have hl := h₃.trans hx.weight
  have hr := h₄.trans hy.weight
  apply Exec.seq (run_bothHinges ports w.tick (hc.keep hf (by omega)).tick
    (hl.le.trans (p_upper hk u σ r j x).le) (hr.le.trans (p_upper hk u σ r j y).le))
  rintro z ⟨h₅,h₆,hz,ht,he⟩
  let v := z.tick.tick.putR 118 (z.real 118 - z.real 100)
  have hv : Keeps z v 118 118 :=
    ⟨fun _ _ ↦ rfl,fun _ h ↦ Function.update_of_ne (by omega) _ _,rfl,rfl⟩
  have hs := ((hf.widen (l' := 97) (h' := 118) (by omega) (by omega)).trans ht.untick).trans
    (hv.widen (by omega) le_rfl)
  have hA : A.Read v (v.nat 117) := by
    change A.Read v (z.nat 117)
    rw [(he 117 (by omega) (by omega)).2]
    exact h₁.symm ▸ ha.keep hs (by omega)
  have hB : B.Read v (v.nat 109) := by
    change B.Read v (z.nat 109)
    rw [(he 109 (by omega) (by omega)).2]
    exact h₂.symm ▸ hb.keep hs (by omega)
  apply Exec.seq (I := fun d ↦ d = v) (Exec.op rfl rfl rfl)
  rintro _ rfl
  apply (run_centerMax ports v hA hB hz.zero hz.one).post
  rintro d ⟨hd,hd'⟩
  refine ⟨?_,?_,(hz.keep hv (by omega)).keep hd' (by omega),
    hs.trans (hd'.widen (by omega) (by omega))⟩
  · rw [hd,hv.real 115 (by omega),hv.real 116 (by omega),
      (he 115 (by omega) (by omega)).1,(he 116 (by omega) (by omega)).1]
    simp only [State.tick,hl,hr,ha'.competition_eq hb']
  rw [hd'.real 118 (by omega)]
  simp only [v,State.putR,update_self,h₅,h₆,State.tick,hl,hr,correction]

end RAM

end OnlineMetricMatching.RunningTime
