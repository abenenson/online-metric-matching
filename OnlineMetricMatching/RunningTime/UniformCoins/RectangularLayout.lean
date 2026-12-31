module

public import OnlineMetricMatching.RunningTime.UniformCoins.TapeIndices

/-!
# Disjoint rectangular tape regions

Reserve two uniform positions, then one cube each for shared colors,
guide-specific scalars and tree prices. The only indexing data needed are
the site labels and the color numbers. Unused addresses are harmless.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime
open Finset MeasureTheory Function Filter SegmentGuides
open Scales (Space levels L ind)
open Tree.Plan (clamp)
open scoped Classical

namespace Layout
open Competition
variable {X : Type} {k t : ℕ} {N : Nets X} {B : Family k X}

def guideIndex : Coord k N (Private k) → ℕ
  | .inl ⟨a,i⟩ => 2 + (a.1.val * stride k + groupTag a.2) * stride k + i.val
  | .inr (r,i) => 2 + stride k ^ 3 + r.val * stride k + privateTag i

def treeIndex (e : X ↪ Fin k) (a : Fin (L k+1) × Fin (L k+1) × X) :=
  2 + 2 * stride k ^ 3 + (a.1.val * stride k + a.2.1.val) * stride k + (e a.2.2).val

variable (hk : 1 ≤ k) (hn : ∀ l : Groups k, count N l ≤ k)

include hk hn in
lemma color_lt (a : Groups k) (i : Fin (count N a)) :
    (a.1.val * stride k + groupTag a.2) * stride k + i.val < stride k ^ 3 := by
  rw [pow_succ,sq]
  exact pack_lt (pack_lt (lt_trans (Nat.lt_succ_self _) (level_lt hk a.1))
    (groupTag_lt hk _)) (i.isLt.trans_le ((hn a).trans (dimensions hk).2.2.le))

include hk in
lemma scalar_lt (a : Private k) : a.1.val * stride k + privateTag a.2 < stride k ^ 3 := by
  apply (pack_lt (guide_lt hk _) (privateTag_lt hk _)).trans_le
  rw [← sq]
  exact Nat.pow_le_pow_right (by unfold stride; omega) (by decide)

include hk hn in
lemma guide_bounds (a : Coord k N (Private k)) :
    2 ≤ guideIndex a ∧ guideIndex a < 2 + 2 * stride k ^ 3 := by
  rcases a with ⟨a,i⟩|⟨r,i⟩
  · have := color_lt hk hn a i
    simp only [guideIndex]
    omega
  have := scalar_lt hk (r,i)
  simp only [guideIndex] at *
  omega

include hk hn in
lemma guide_inj : Injective (guideIndex (k := k) (N := N)) := by
  have hci (a : Groups k) (i : Fin (count N a)) : i.val < stride k :=
    i.isLt.trans_le ((hn a).trans (dimensions hk).2.2.le)
  rintro (⟨a,i⟩|⟨a,i⟩) (⟨b,j⟩|⟨b,j⟩) h <;> simp only [guideIndex] at h
  · obtain ⟨hg,hi⟩ := pack_inj (i := a.1.val * stride k + groupTag a.2) (i' := b.1.val * stride k + groupTag b.2) (hci a i) (hci b j) (by omega)
    obtain ⟨hj,ht⟩ := pack_inj (groupTag_lt hk a.2) (groupTag_lt hk b.2) hg
    have : a = b := Prod.ext (Subtype.ext hj) (groupTag_inj ht)
    subst b
    rw [Fin.ext hi]
  · have := color_lt hk hn a i
    omega
  · have := color_lt hk hn b j
    omega
  obtain ⟨hr,hi⟩ := pack_inj (i := a.val) (i' := b.val) (privateTag_lt hk i)
    (privateTag_lt hk j) (by omega)
  rw [Subtype.ext hr,privateTag_inj hi]

include hk in
lemma tree_bounds (e : X ↪ Fin k) (a : Fin (L k+1) × Fin (L k+1) × X) :
    2 + 2 * stride k ^ 3 ≤ treeIndex e a ∧ treeIndex e a < 2 + 3 * stride k ^ 3 := by
  have h := (dimensions hk).1
  have ht := pack_lt (pack_lt (a.1.isLt.trans h) (a.2.1.isLt.trans h))
    ((e a.2.2).isLt.trans (dimensions hk).2.2)
  rw [← sq,← pow_succ,show 2+1 = 3 by rfl] at ht
  unfold treeIndex
  omega

include hk in
lemma tree_inj (e : X ↪ Fin k) : Injective (treeIndex e) := by
  rintro ⟨a,b,x⟩ ⟨c,d,y⟩ h
  simp only [treeIndex] at h
  obtain ⟨hg,he⟩ := pack_inj (i := a.val * stride k + b.val) (i' := c.val * stride k + d.val)
    ((e x).isLt.trans (dimensions hk).2.2) ((e y).isLt.trans (dimensions hk).2.2) (by omega)
  obtain ⟨ha,hb⟩ := pack_inj (b.isLt.trans (dimensions hk).1) (d.isLt.trans (dimensions hk).1) hg
  rw [Fin.ext ha,Fin.ext hb,e.injective (Fin.ext he)]

def rectangular (hk : 1 ≤ k) (ht : (k+1)^29 ≤ t) (hB : ∀ u σ (l : Groups k), count (B u σ) l ≤ k)
    (e : X ↪ Fin k) (picker : PrivateTree.Picker X) : Layout B t :=
  let h := (space_needed hk).trans ht
  { threshold := ⟨0,by omega⟩
    residue := ⟨1,by omega⟩
    distinct := fun he ↦ by have : (0:ℕ) = 1 := congrArg Fin.val he; omega
    block := {i | 2 ≤ i.val ∧ i.val < 2 + 2 * stride k ^ 3}
    outside₁ := fun a ↦ by have : 2 ≤ (0:ℕ) := a.1; omega
    outside₂ := fun a ↦ by have : 2 ≤ (1:ℕ) := a.1; omega
    guides := fun u σ ↦ ⟨fun a ↦ ⟨guideIndex a,by
      have := (guide_bounds hk (hB u σ) a).2
      omega⟩,fun _ _ he ↦ guide_inj hk (hB u σ) (congrArg Fin.val he)⟩
    inside := fun u σ a ↦ guide_bounds hk (hB u σ) a
    pick := picker
    nodes := ⟨fun a ↦ ⟨treeIndex e a,((tree_bounds hk e a).2.trans_le h)⟩,
      fun _ _ he ↦ tree_inj hk e (congrArg Fin.val he)⟩
    away := fun a ↦ by
      have ha := (tree_bounds hk e a).1
      refine ⟨fun hm ↦ ha.not_gt hm.2,fun he ↦ ?_,fun he ↦ ?_⟩
      · have : 0 = treeIndex e a := congrArg Fin.val he
        omega
      have : 1 = treeIndex e a := congrArg Fin.val he
      omega }

end Layout

end OnlineMetricMatching.RunningTime
