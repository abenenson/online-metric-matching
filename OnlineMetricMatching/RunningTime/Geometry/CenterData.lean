module

public import OnlineMetricMatching.RunningTime.Geometry.HeaderWords

/-!
# Parallel labels and scaled distances

The real bank at each color holds the distance divided by the split
radius. A parallel natural array returns the center's first local label.
Together the three passes give the full list specification.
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

def LabelTest (D : Input k X S) (i n : ℕ) :=
  ∀ x j, j ≤ L k → ∀ y ∈ centers D j (D.key x j),
    i = D.start x j + location D x j y → n = D.rank y

def DistanceTest (D : Input k X S) (i : ℕ) (_ : ℕ) (v : ℝ) :=
  ∀ x j, j ≤ L k → ∀ y ∈ centers D j (D.key x j),
    i = D.start x j + location D x j y → v = dist x y / R j

theorem labels_spec (p : Ports k T) (h : Positioned D s) :
    Exec p (fill 176 .number centerLabel) s (fillCost 176 centerLabel k)
      (fun t ↦ Pass k 176 .number s t ∧ Stored k 176 (LabelTest D) t) := by
  refine fill_number p s h.toSetup _ _ (by decide) _ ?_
  rintro _ _ t ht _ he x j hj y hy rfl
  have hb := h.pass ht (by decide) (by decide)
  exact clip_eq (val_centerLabel hb hy (atEntry hb.toLoaded hj (location_lt hy) he))
    ((D.rank_lt y).le.trans D.copies)

theorem distances_spec (p : Ports k T) (h : Positioned D s) :
    Exec p (fill 174 .distance centerDistance) s (fillCost 174 centerDistance k)
      (fun t ↦ Pass k 174 .distance s t ∧ Filled k 174 (DistanceTest D) (stride k) t) := by
  refine fill_spec p s h.toSetup _ _ _ (by decide) _ ?_
  rintro _ _ t ht _ he u hu x j hj y hy rfl
  have hb := h.pass ht (by decide) (by decide)
  exact hu.trans (val_centerDistance hb hy (atEntry hb.toLoaded hj (location_lt hy) he))

lemma header_addr (D : Input k X S) (x : X) (j i : ℕ) :
    addr k 174 (D.start x j + i) = D.header x j + i := by
  simp [Input.header,addr,Nat.add_assoc]

lemma lists_of_entries (ha : Stored k 174 (HeaderTest D) s)
    (hb : Stored k 176 (LabelTest D) s) (hc : Filled k 174 (DistanceTest D) (stride k) s)
    (x : X) (j : ℕ) (hj : j ≤ L k) : CenterList D (nets D) s x j := by
  have h (o : ℕ) (ho : o < k+2) := ha _ (start_lt D x hj ho) x j hj o ho rfl
  refine ⟨?_,?_,?_,?_,?_⟩
  · have e := (h 0 (by omega)).1 rfl
    rw [header_addr,Nat.add_zero] at e
    exact e
  · have e := (h 1 (by omega)).2.1 rfl
    rw [header_addr] at e
    exact e
  · intro y hy
    have e := (h (location D x j y) (location_lt hy)).2.2 y hy rfl
    rw [header_addr,location,← Nat.add_assoc] at e
    exact e
  · intro y hy
    have e := hc _ (start_lt D x hj (location_lt hy)) x j hj y hy rfl
    rw [header_addr,location,← Nat.add_assoc] at e
    exact e
  intro y hy
  have e := hb _ (start_lt D x hj (location_lt hy)) x j hj y hy rfl
  rw [location,← Nat.add_assoc] at e
  exact e

end OnlineMetricMatching.RunningTime.RAM.Geometry
