module

public import OnlineMetricMatching.RunningTime.GuideTables.Pass

/-!
# The three guide table passes

Slot 230 holds a slope and its geometry pointer at each copy and level.
Slots 231 and 232 hold the stop coefficient and the total price per copy.
The two scalar passes use the constant one as the inner loop length.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM.Tables
open Finset Cmd
open SegmentGuides
open Scales (Space levels L ind)
open Tree.Plan (clamp)
open scoped Classical

variable {X : Type} [MetricSpace X] [Fintype X] {k T a d i j c : ℕ}
  {p₀ : Ports k T} {s t : State} {g : Guide k X} {x : X}
variable {b n m : ℕ} {v : Fin b → X} {u : State}

def slopes : Pass := ⟨230,165,slope 110 232,load (cell 164 232)⟩
def stops : Pass := ⟨231,3,stopWeight 110,lit 0⟩
def prices : Pass := ⟨232,3,fullPrice 110,lit 0⟩

def pVal (g : Guide k X) (x : X) (j : ℕ) := p k g.u g.σ g.r j x
def zVal (g : Guide k X) (x : X) := Z k g.u g.σ g.r x
def priceVal (g : Guide k X) (x : X) := price k g.u g.σ g.nets g.r g.coins x

lemma slopes_ok (g : Guide k X) : ValidPass g slopes (L k+1) g.head (pVal g) := by
  refine ⟨by decide,by decide,le_rfl,fun h ↦ h.width,?_,?_⟩
  · intro x s h hj T p₀
    exact slope_ok h (by decide) le_rfl (by decide) (mem_range.mpr hj) (by unfold Safe; decide)
  · intro x s h hj T p₀
    have hh : s.nat 232 ∈ levels k := mem_range.mpr hj
    rw [← h.header _ hh]
    exact load_ok (cell_ok h (by decide) (by decide) (by decide) (by decide) hh
      (by unfold Safe; decide)) (by decide) (by decide)
      (by have := h.highSlot 164 (pos g x (s.nat 232)); unfold Safe; omega)

lemma stops_ok (g : Guide k X) :
    ValidPass g stops 1 (fun _ _ ↦ 0) (fun x _ ↦ zVal g x) := by
  refine ⟨by decide,by decide,by omega,fun h ↦ h.one,?_,?_⟩
  · exact fun h _ _ _ ↦ stop_ok h (by decide) le_rfl (by decide)
  · exact fun _ _ _ _ ↦ lit_ok (by decide) (by decide)

lemma prices_ok (g : Guide k X) :
    ValidPass g prices 1 (fun _ _ ↦ 0) (fun x _ ↦ priceVal g x) := by
  refine ⟨by decide,by decide,by omega,fun h ↦ h.one,?_,?_⟩
  · exact fun h _ _ _ ↦ price_ok h (by decide) le_rfl (by decide)
  · exact fun _ _ _ _ ↦ lit_ok (by decide) (by decide)

def Protected (g : Guide k X) (i : ℕ) :=
  Live i ∧ Outside g 230 i ∧ Outside g 231 i ∧ Outside g 232 i

/-- Layout for the distance, pricing and assignment commands. -/
structure Outputs (g : Guide k X) (v : Fin b → X) (s t : State) : Prop where
  slopes : ∀ (i : Fin b) (j : ℕ), j ∈ levels k →
    t.real (slot g 230 + (i.val*(L k+1)+j)) = p k g.u g.σ g.r j (v i)
  headers : ∀ (i : Fin b) (j : ℕ), j ∈ levels k →
    t.nat (slot g 230 + (i.val*(L k+1)+j)) = g.head (v i) j
  stops : ∀ i : Fin b, t.real (slot g 231 + i.val) = Z k g.u g.σ g.r (v i)
  prices : ∀ i : Fin b, t.real (slot g 232 + i.val) =
    price k g.u g.σ g.nets g.r g.coins (v i)
  nat : ∀ i, Protected g i → t.nat i = s.nat i
  real : ∀ i, Protected g i → t.real i = s.real i
  draws : t.draws = s.draws
  remaining : t.remaining = s.remaining
  inputs : Inputs g v t

def populate := seq (fill slopes) (seq (fill stops) (fill prices))

def time (M : ℕ) := 1+fillTime slopes M+(1+fillTime stops M+fillTime prices M)

omit [MetricSpace X] [Fintype X] in
lemma Kept.tick (s : State) : Kept g n s s.tick :=
  ⟨fun _ _ _ ↦ rfl,fun _ _ _ ↦ rfl,rfl,rfl⟩

lemma populate_ok (p₀ : Ports k T) (h : Inputs g v s) :
    Exec p₀ populate s (time g.bound) (Outputs g v s) := by
  have h₀ := h.move (Kept.tick (n := 230) s) le_rfl
  apply Exec.seq (fill_ok h₀ (slopes_ok g))
  rintro r ⟨hr,hp⟩
  have hr' := (Kept.tick s).trans hr
  have h₁ := h.move hr' (by decide)
  have h₁' := h₁.move (Kept.tick (n := 231) r) (by decide)
  apply Exec.seq (fill_ok h₁' (stops_ok g))
  rintro t ⟨ht,hz⟩
  have ht' := (Kept.tick r).trans ht
  have h₂ := h₁.move ht' (by decide)
  apply (fill_ok h₂ (prices_ok g)).post
  rintro u ⟨hu,hc⟩
  have hp' := Complete.keep h (slopes_ok g)
    (Complete.keep h (slopes_ok g) hp ht' (by decide)) hu (by decide)
  have hz' := Complete.keep h (stops_ok g) hz hu (by decide)
  refine ⟨fun i j hj ↦ (hp' i j (mem_range.mp hj)).2,fun i j hj ↦ (hp' i j (mem_range.mp hj)).1,
    ?_,?_,?_,?_,hu.draws.trans (ht'.draws.trans hr'.draws),
    hu.remaining.trans (ht'.remaining.trans hr'.remaining),h₂.move hu (by decide)⟩
  · intro i
    simpa [Address,stops,zVal] using (hz' i 0 (by decide)).2
  · intro i
    simpa [Address,prices,priceVal] using (hc i 0 (by decide)).2
  · rintro i ⟨hi,ha,hb,hc'⟩
    exact (hu.nat _ hi hc').trans ((ht'.nat _ hi hb).trans (hr'.nat _ hi ha))
  · rintro i ⟨hi,ha,hb,hc'⟩
    exact (hu.real _ hi hc').trans ((ht'.real _ hi hb).trans (hr'.real _ hi ha))

end OnlineMetricMatching.RunningTime.RAM.Tables
