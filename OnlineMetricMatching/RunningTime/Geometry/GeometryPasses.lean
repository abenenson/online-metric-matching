module

public import OnlineMetricMatching.RunningTime.Geometry.Workspace

/-!
# From copies to group and center tables

The first six passes identify the sites and the shared cuts. The next
passes choose and index the centers. Finally write the headers, labels
and scaled distances, preserving all earlier output tables.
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

def groupPasses :=
  fill 169 .number firstLabel ;; fill 178 .number measureGrowth ;;
  fill 170 .number classScan ;; fill 179 .number freeTest ;;
  fill 171 .number cutTest ;; fill 172 .number segmentTest

def groupCost (k : ℕ) :=
  1 + fillCost 169 firstLabel k + (1 + fillCost 178 measureGrowth k +
  (1 + fillCost 170 classScan k + (1 + fillCost 179 freeTest k +
  (1 + fillCost 171 cutTest k + fillCost 172 segmentTest k))))

structure Segmented (D : Input k X S) (s : State) extends Groups D s where
  segments : Rows D 172 (segmentValue D) s

theorem groupPasses_spec (p : Ports k T) (h : Loaded D s) :
    Exec p groupPasses s (groupCost k) (fun t ↦ Frame k s t ∧ Segmented D t) := by
  refine chain Frame.refl (ranks_spec p h.tick) (by decide) (by decide) ?_
  intro t₁ f₁ p₁ hr
  have h₁ := h.pass p₁ (by decide)
  refine chain f₁ (growth_spec p h₁.tick hr.tick) (by decide) (by decide) ?_
  intro t₂ f₂ p₂ hg
  have h₂ := h₁.pass p₂ (by decide)
  have hr₂ := hr.pass p₂ (by decide)
  refine chain f₂ (classes_spec p h₂.tick hr₂.tick hg.tick) (by decide) (by decide) ?_
  intro t₃ f₃ p₃ hc
  have h₃ := h₂.pass p₃ (by decide)
  have hr₃ := hr₂.pass p₃ (by decide)
  refine chain f₃ (free_spec p h₃.tick hc.tick) (by decide) (by decide) ?_
  intro t₄ f₄ p₄ hf
  have h₄ := h₃.pass p₄ (by decide)
  have hr₄ := hr₃.pass p₄ (by decide)
  have hc₄ := hc.pass p₄ (by decide)
  refine chain f₄ (cuts_spec p h₄.tick hf.tick) (by decide) (by decide) ?_
  intro t₅ f₅ p₅ hb
  have h₅ : Groups D t₅ := ⟨h₄.pass p₅ (by decide),hr₄.pass p₅ (by decide),
    hc₄.pass p₅ (by decide),hb⟩
  refine (segments_spec p h₅.toLoaded hb).post ?_
  rintro t ⟨ht,hs⟩
  exact ⟨f₅.trans (ht.frame (by decide) (by decide)),h₅.pass ht (by decide),hs⟩

def netPasses :=
  fill 177 .number paintScan ;; fill 180 .number beforeCount ;;
  fill 175 .number paletteSize ;; fill 173 .pointer blockStart

def netCost (k : ℕ) :=
  1 + fillCost 177 paintScan k + (1 + fillCost 180 beforeCount k +
  (1 + fillCost 175 paletteSize k + fillCost 173 blockStart k))

structure Indexed (D : Input k X S) (s : State) extends Positioned D s where
  segments : Rows D 172 (segmentValue D) s
  palettes : Rows D 175 (paletteValue D) s
  pointers : Rows D 173 D.header s

theorem netPasses_spec (p : Ports k T) (h : Segmented D s) :
    Exec p netPasses s (netCost k) (fun t ↦ Frame k s t ∧ Indexed D t) := by
  refine chain Frame.refl (paint_spec p h.toGroups.tick) (by decide) (by decide) ?_
  intro t₁ f₁ p₁ hm
  have h₁ : Painted D t₁ := ⟨h.toGroups.pass p₁ (by decide),hm⟩
  refine chain f₁ (positions_spec p h₁.tick) (by decide) (by decide) ?_
  intro t₂ f₂ p₂ ht
  have h₂ : Positioned D t₂ := ⟨h₁.pass p₂ (by decide) (by decide),ht⟩
  refine chain f₂ (palettes_spec p h₂.toPainted.tick) (by decide) (by decide) ?_
  intro t₃ f₃ p₃ hp
  have h₃ := h₂.pass p₃ (by decide) (by decide)
  have hs := ((h.segments.pass p₁ (by decide)).pass p₂ (by decide)).pass p₃ (by decide)
  refine (pointers_spec p h₃.toLoaded).post ?_
  rintro t ⟨ht,hb⟩
  exact ⟨f₃.trans (ht.frame (by decide) (by decide)),h₃.pass ht (by decide) (by decide),
    hs.pass ht (by decide),hp.pass ht (by decide),hb⟩

lemma Indexed.pass (h : Indexed D s) {r : ℕ} {w : Kind} (hp : Pass k r w s t)
    (hr : r = 174 ∨ r = 176) : Indexed D t :=
  ⟨h.toPositioned.pass hp (by omega) (by omega),h.segments.pass hp (by omega),
    h.palettes.pass hp (by omega),h.pointers.pass hp (by omega)⟩

def listPasses :=
  fill 174 .number headerWords ;; fill 176 .number centerLabel ;;
  fill 174 .distance centerDistance

def listCost (k : ℕ) :=
  1 + fillCost 174 headerWords k + (1 + fillCost 176 centerLabel k + fillCost 174 centerDistance k)

theorem listPasses_spec (p : Ports k T) (h : Indexed D s) :
    Exec p listPasses s (listCost k) (fun t ↦ Frame k s t ∧ Tables D (nets D) t) := by
  refine chain Frame.refl (headers_spec p h.toPositioned.tick) (by decide) (by decide) ?_
  intro t₁ f₁ p₁ ha
  have h₁ := h.pass p₁ (.inl rfl)
  refine chain f₁ (labels_spec p h₁.toPositioned.tick) (by decide) (by decide) ?_
  intro t₂ f₂ p₂ hb
  have h₂ := h₁.pass p₂ (.inr rfl)
  refine (distances_spec p h₂.toPositioned).post ?_
  rintro t ⟨ht,hc⟩
  have h₃ := h₂.pass ht (.inl rfl)
  exact ⟨f₂.trans (ht.frame (by decide) (by decide)),h₃.ranked,h₃.classIndex,h₃.cutBit,
    h₃.segments,h₃.pointers,h₃.palettes,
    lists_of_entries ((ha.pass p₂ (.inr (by decide))).pass ht (.inl rfl))
      (hb.pass ht (.inl rfl)) hc⟩

end OnlineMetricMatching.RunningTime.RAM.Geometry
