module

public import OnlineMetricMatching.RunningTime.UniformCoins.FreshBlock

/-!
# Positions of private tree draws

A split, a depth and a descendant representative index the private draws.
The representative belongs to the descendant, so even two nodes at the
same split never need the same slot. The rectangular allocation takes
at most the number of sites times the squared height.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime
open Finset MeasureTheory Function Filter SegmentGuides
open Scales (Space levels L ind)
open Tree.Plan (clamp)
open scoped Classical

namespace PrivateTree
open OnlineMetricMatching.Tree
variable {X S : Type} [Fintype X] {T n : ℕ}
  {H : Hierarchy X} {v : S → X} {j l : ℕ} {u : Finset X}

abbrev Picker (X : Type) := ∀ A : Finset X, A.Nonempty → ↥A

structure Slots (H : Hierarchy X) (T : ℕ) where
  positions : (Fin (H.J+1) × Fin (H.J+1) × X) ↪ Fin T
  pick : Picker X

theorem slots_exist (H : Hierarchy X) (ht : (H.J+1)^2 * Fintype.card X ≤ T) :
    Nonempty (Slots H T) := by
  refine ⟨⟨?_,fun _ h ↦ ⟨h.choose,h.choose_spec⟩⟩⟩
  apply Classical.choice
  apply Function.Embedding.nonempty_of_card_le
  simpa [sq,mul_assoc] using ht

lemma child_node (H : Hierarchy X) (i : H.below j u) :
    H.Node j (H.children j u i) := by
  obtain ⟨x,_,hx⟩ := mem_image.mp i.property
  exact ⟨x,hx⟩

def point (e : Slots H T) (i : H.below j u) : X :=
  (e.pick i.val (by
    obtain ⟨x,_,hx⟩ := mem_image.mp i.property
    exact ⟨x,hx ▸ H.mem j x⟩)).val

lemma point_spec (e : Slots H T) (i : H.below j u) : H.cell j (point e i) = i.val :=
  H.cell_eq (child_node H i) (e.pick _ _).property

lemma point_inj (e : Slots H T) : Injective (point (j := j) (u := u) e) := by
  intro i a h
  apply Subtype.ext
  exact (point_spec e i).symm.trans ((congrArg (H.cell j) h).trans (point_spec e a))

variable (e : Slots H T) (v : S → X)

def addr (hj : j ≤ H.J) (hu : H.Node (j+1) u) : (H.plan v hu).Axis ↪ Fin T where
  toFun i := e.positions (⟨j,Nat.lt_succ_of_le hj⟩,Fin.castLE (Nat.succ_le_succ hj) i.1,
    point e ((H.number j u i.1).symm i.2))
  inj' := by
    rintro ⟨a,i⟩ ⟨b,r⟩ h
    obtain ⟨_,hab,he⟩ := Prod.mk.inj (e.positions.injective h) |>.imp_right Prod.mk.inj
    have hd : a = b := Fin.ext (congrArg (@Fin.val (H.J+1)) hab)
    subst b
    have hi : i = r := (H.number j u a).symm.injective (point_inj e he)
    subst r
    rfl

def prices (hj : j ≤ H.J) (hu : H.Node (j+1) u) (ω : Tape T) :=
  (H.plan v hu).price (drawBlock (addr e v hj hu)
    (fun i ↦ Tree.rate ((H.plan v hu).count i.1)) ω)

def codes (ω : Tape T) (j : Fin (H.J+1)) (u : Finset X) : Code S :=
  if hu : H.Node (j.val+1) u then code (prices e v (Nat.le_of_lt_succ j.isLt) hu ω)
  else fun _ _ ↦ false

lemma codes_meas : Measurable (codes e v) := by
  refine Measurable.of_eval fun j ↦ Measurable.of_eval fun u ↦ ?_
  unfold codes
  split_ifs with h
  · exact (measurable_code (H.plan v h).measurable_price).comp
      (privateBlock_law _ (addr e v _ h)).measurable
  exact measurable_const

def layer (e : Slots H T) (j : ℕ) : Set (Fin T) :=
  {i | ∃ a, e.positions a = i ∧ a.1.val = j}

lemma prices_splice (hj : j ≤ H.J) (hu : H.Node (j+1) u) (ω z : Tape T) :
    prices e v hj hu (splice (layer e j) ω z) = prices e v hj hu z := by
  apply congrArg (H.plan v hu).price
  funext i
  have hi : addr e v hj hu i ∈ layer e j := ⟨_,rfl,rfl⟩
  simp only [drawBlock,splice,hi,ite_true]

lemma prices_other (hj : j ≤ H.J) (hu : H.Node (j+1) u) (ω z : Tape T) (h : j < l) :
    prices e v hj hu (splice (layer e l) ω z) = prices e v hj hu ω := by
  apply congrArg (H.plan v hu).price
  funext i
  have hi : addr e v hj hu i ∉ layer e l := by
    rintro ⟨a,he,ha⟩
    rw [addr] at he
    simp only [Embedding.coeFn_mk] at he
    rw [e.positions.injective he] at ha
    exact h.ne ha
  simp only [drawBlock,splice,hi,ite_false]

lemma addr_node {w : Finset X} (hj : j ≤ H.J) (hu : H.Node (j+1) u)
    (hw : H.Node (j+1) w) (i : (H.plan v hu).Axis) (a : (H.plan v hw).Axis)
    (he : addr e v hj hu i = addr e v hj hw a) : u = w := by
  have hm {t : Finset X} (ht : H.Node (j+1) t) (b : (H.plan v ht).Axis) :
      point e ((H.number j t b.1).symm b.2) ∈ t := by
    obtain ⟨x,hx,hc⟩ := mem_image.mp ((H.number j t b.1).symm b.2).property
    let y := point e ((H.number j t b.1).symm b.2)
    have hy : H.cell (j - b.1.val) y = H.cell (j - b.1.val) x :=
      (point_spec e _).trans hc.symm
    have hz := H.mem (j - b.1.val) y
    rw [hy] at hz
    have hl (l : ℕ) (hle : j - b.1.val ≤ l) (hlt : l ≤ j+1) : y ∈ H.cell l x := by
      induction l, hle using Nat.le_induction with
      | base => exact hz
      | succ l _ ih => exact H.refine l (by omega) x (ih (by omega))
    apply (H.cell_eq ht hx).subset
    exact hl _ (by omega) le_rfl
  unfold addr at he
  simp only [Embedding.coeFn_mk] at he
  have hp := (Prod.mk.inj (Prod.mk.inj (e.positions.injective he)).2).2
  have hi := hm hu i
  rw [hp] at hi
  exact (H.cell_eq hu hi).symm.trans (H.cell_eq hw (hm hw a))

end PrivateTree

end OnlineMetricMatching.RunningTime
