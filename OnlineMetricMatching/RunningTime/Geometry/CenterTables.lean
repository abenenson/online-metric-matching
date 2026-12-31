module

public import OnlineMetricMatching.RunningTime.Geometry.LocalMetric
public import OnlineMetricMatching.SplitCompetition.ColorCoins

/-!
# Reading the geometry tables

A site and level determine a group and a pointer to its center list.
Centers appear in first-label order. Each entry carries a color, a scaled
distance and the label needed to look up a winning center.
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
variable (D : Input k X S) {s t : State}

def Input.key (x : X) (j : ℕ) := group k D.u D.σ j x
def Input.net (N : Nets X) (x : X) (j : ℕ) := N j (D.key x j)
def Input.start (x : X) (j : ℕ) := D.row x j * (k+2)
def Input.header (x : X) (j : ℕ) := addr k 174 (D.start x j)
def Input.entry (x : X) (j i : ℕ) := addr k 176 (D.start x j + 2 + i)
def keyCode (g : Key) := 2 * g.1 + g.2.toNat

lemma keyCode_injective : Injective keyCode := by
  rintro ⟨a,b⟩ ⟨c,d⟩
  cases b <;> cases d <;> simp [keyCode] <;> omega

def Input.position (A : Finset X) (y : X) :=
  (A.filter fun z ↦ D.rank z < D.rank y).card

lemma Input.position_lt {A : Finset X} {y : X} (hy : y ∈ A) : D.position A y < A.card := by
  apply Finset.card_lt_card
  exact ⟨Finset.filter_subset _ _,fun h ↦ (lt_irrefl _ (Finset.mem_filter.mp (h hy)).2)⟩

lemma Input.position_strict {A : Finset X} {y z : X} (hy : y ∈ A)
    (h : D.rank y < D.rank z) : D.position A y < D.position A z := by
  apply Finset.card_lt_card
  refine ⟨Finset.monotone_filter_right A (fun _ _ e ↦ e.trans h),?_⟩
  intro e
  exact lt_irrefl _ (Finset.mem_filter.mp (e (Finset.mem_filter.mpr ⟨hy,h⟩))).2

def Input.listIndex (A : Finset X) : ↥A ≃ Fin A.card := by
  let f : ↥A → Fin A.card := fun y ↦ ⟨D.position A y,D.position_lt y.property⟩
  refine Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨?_,by simp⟩)
  intro y z e
  have he : D.position A y = D.position A z := congrArg Fin.val e
  rcases lt_trichotomy (D.rank y) (D.rank z) with h|h|h
  · exact False.elim ((D.position_strict y.property h).ne he)
  · exact Subtype.ext (siteRank_injective D.onto D.order h)
  · exact False.elim ((D.position_strict z.property h).ne he.symm)

structure CenterList (N : Nets X) (s : State) (x : X) (j : ℕ) : Prop where
  count : s.nat (D.header x j) = (D.net N x j).centers.card
  key : s.nat (D.header x j + 1) = keyCode (D.key x j)
  color : ∀ y ∈ (D.net N x j).centers,
    s.nat (D.header x j + 2 + D.position (D.net N x j).centers y) = (D.net N x j).color y
  distance : ∀ y ∈ (D.net N x j).centers,
    s.real (D.header x j + 2 + D.position (D.net N x j).centers y) = dist x y / R j
  label : ∀ y ∈ (D.net N x j).centers,
    s.nat (D.entry x j (D.position (D.net N x j).centers y)) = D.rank y

structure Tables (N : Nets X) (s : State) : Prop where
  ranked : Ranked D s
  classIndex : ∀ x j, j ≤ L k → s.nat (addr k 170 (D.row x j)) = SegmentGuides.index k D.u j x
  cutBit : ∀ x j, j ≤ L k → s.nat (addr k 171 (D.row x j)) = (D.key x j).2.toNat
  segment : ∀ x j, j ≤ L k → s.nat (addr k 172 (D.row x j)) = ordinal k D.u D.σ j x
  pointer : ∀ x j, j ≤ L k → s.nat (addr k 173 (D.row x j)) = D.header x j
  palette : ∀ x j, j ≤ L k → s.nat (addr k 175 (D.row x j)) = (D.net N x j).count
  list : ∀ x j, j ≤ L k → CenterList D N s x j

end OnlineMetricMatching.RunningTime.RAM.Geometry
