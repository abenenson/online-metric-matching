module

public import OnlineMetricMatching.RunningTime.Geometry.GeometryPasses

/-!
# Executable geometry for a local matching instance

After the scale computation and the two shared draws, the geometry
command reads only the local distance matrix and the scale and layout
registers. It writes the exact cut, segment, net and center tables for
the guide and winner commands. The same command works on every tape.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM.Geometry

open Cmd Function Real
local infixr:60 " ;; " => Cmd.seq
variable {k T : ℕ}

open Expr SegmentGuides
open Scales (L)
open scoped Classical
variable {X S : Type} [MetricSpace X] [Fintype X] [Fintype S]
variable {D : Input k X S} {s t : State}

structure Ready (D : Input k X S) (s : State) : Prop where
  zero : s.nat 4 = 0
  one : s.nat 3 = 1
  width : s.nat 9 = stride k
  base : s.nat 31 = 256 + (k+1)^29 + 96 * stride k
  metric : s.nat 87 = 256 + (k+1)^29 + 87 * stride k
  k_eq : s.nat 2 = k
  b_eq : s.nat 81 = Fintype.card S
  m_eq : s.nat 161 = period k
  q_eq : s.nat 162 = q k
  w_eq : s.nat 165 = L k + 1
  offset : s.nat 11 = D.σ.val
  threshold : s.real 10 = D.u
  dist_eq : ∀ i j, s.real (addr k 0 (D.label i * Fintype.card S + D.label j)) =
    dist (D.v i) (D.v j)

def geometry := op (.copyN 169 9) ;; groupPasses ;; netPasses ;; listPasses

def geometryCost (k : ℕ) := 1+1+(1+groupCost k+(1+netCost k+listCost k))

lemma initialize_spec (p : Ports k T) (h : Ready D s) :
    Exec p (op (.copyN 169 9)) s.tick 1 (fun t ↦ Frame k s t ∧ Loaded D t) := by
  let t := s.tick.tick.putN 169 (s.nat 9)
  have hf (i : ℕ) (hi : i < 166 ∨ External k i) : t.nat i = s.nat i := by
    have hn : i ≠ 169 := by unfold External at hi; omega
    exact update_of_ne hn _ _
  refine Exec.op (t := t) rfl rfl ⟨⟨hf,fun _ _ ↦ rfl,rfl,rfl⟩,?_⟩
  exact ⟨⟨(hf _ (by left; decide)).trans h.zero,(hf _ (by left; decide)).trans h.one,
    (hf _ (by left; decide)).trans h.width,by simp [t,State.putN,h.width],
    (hf _ (by left; decide)).trans h.base,(hf _ (by left; decide)).trans h.metric⟩,
    (hf _ (by left; decide)).trans h.k_eq,(hf _ (by left; decide)).trans h.b_eq,
    (hf _ (by left; decide)).trans h.m_eq,(hf _ (by left; decide)).trans h.q_eq,
    (hf _ (by left; decide)).trans h.w_eq,(hf _ (by left; decide)).trans h.offset,
    h.threshold,h.dist_eq⟩

theorem geometry_spec (p : Ports k T) (h : Ready D s) :
    Exec p geometry s (geometryCost k) (fun t ↦ Frame k s t ∧ Tables D (nets D) t) := by
  refine Exec.seq (initialize_spec p h) ?_
  rintro t₁ ⟨f₁,h₁⟩
  refine Exec.seq (groupPasses_spec p h₁.tick) ?_
  rintro t₂ ⟨f₂,h₂⟩
  have f₁' : Frame k s t₁.tick := ⟨f₁.nat,f₁.real,f₁.draws,f₁.remaining⟩
  have f₂' := f₁'.trans f₂
  have h₂' : Segmented D t₂.tick := ⟨h₂.toGroups.tick,h₂.segments.tick⟩
  refine Exec.seq (netPasses_spec p h₂') ?_
  rintro t₃ ⟨f₃,h₃⟩
  have f : Frame k s t₂.tick := ⟨f₂'.nat,f₂'.real,f₂'.draws,f₂'.remaining⟩
  exact (listPasses_spec p h₃).post fun _ e ↦ ⟨(f.trans f₃).trans e.1,e.2⟩

lemma writeCost_poly : Poly writeCost :=
  ((Poly.const 2000).add ((Poly.const 600).mul stride_poly)).add
    ((Poly.const 2).mul (Poly.pow 29 (Poly.input.add (Poly.const 1))))

lemma fillCost_poly (r : ℕ) (a : Expr) : Poly (fillCost r a) := by
  have hw : Poly (rowCost r a) :=
    ((Poly.const 1).add a.cost_poly).add (((Poly.const 1).add (locate_poly r)).add
      ((Poly.const (1+1)).add ((Poly.const (1+1)).add writeCost_poly)))
  exact (Poly.const (1+1)).add (((Poly.const 1).add stride_poly).add (stride_poly.mul hw))

lemma groupCost_poly : Poly groupCost :=
  ((Poly.const 1).add (fillCost_poly 169 firstLabel)).add
    (((Poly.const 1).add (fillCost_poly 178 measureGrowth)).add
      (((Poly.const 1).add (fillCost_poly 170 classScan)).add
        (((Poly.const 1).add (fillCost_poly 179 freeTest)).add
          (((Poly.const 1).add (fillCost_poly 171 cutTest)).add (fillCost_poly 172 segmentTest)))))

lemma netCost_poly : Poly netCost :=
  ((Poly.const 1).add (fillCost_poly 177 paintScan)).add
    (((Poly.const 1).add (fillCost_poly 180 beforeCount)).add
      (((Poly.const 1).add (fillCost_poly 175 paletteSize)).add (fillCost_poly 173 blockStart)))

lemma listCost_poly : Poly listCost :=
  ((Poly.const 1).add (fillCost_poly 174 headerWords)).add
    (((Poly.const 1).add (fillCost_poly 176 centerLabel)).add (fillCost_poly 174 centerDistance))

theorem geometryCost_poly : Poly geometryCost :=
  (Poly.const (1+1)).add (((Poly.const 1).add groupCost_poly).add
    (((Poly.const 1).add netCost_poly).add listCost_poly))

theorem scaleCost_poly : Poly (fun k ↦ 20001*(k+1)) :=
  (Poly.const 20001).mul (Poly.input.add (Poly.const 1))

end OnlineMetricMatching.RunningTime.RAM.Geometry
