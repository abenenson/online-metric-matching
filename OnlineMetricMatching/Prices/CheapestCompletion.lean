module

public import OnlineMetricMatching.Model
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Data.Fintype.Powerset

/-!
# Completion by a private price order

A node with copies D must include the union V of its children's choices.
Among sets of the prescribed size choose one of minimum total price,
breaking ties by a fixed enumeration of copies. The trace construction uses this choice to fill
the places left open by the children.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.Tree
open Finset Function
open scoped Classical

variable {S : Type} [Fintype S] {D V U V' U' : Finset S} {t : ℕ} {p : S → ℝ}

def index (s : S) : ℕ := (Fintype.equivFin S s).val

def key (p : S → ℝ) (U : Finset S) := toLex (∑ s ∈ U, p s, ∑ s ∈ U, index s)

structure Fill (D V : Finset S) (t : ℕ) (p : S → ℝ) (U : Finset S) : Prop where
  forced : V ⊆ U
  inside : U ⊆ D
  size : U.card = t
  best : ∀ T, V ⊆ T → T ⊆ D → T.card = t → key p U ≤ key p T

theorem exists_fill (h : V ⊆ D) (hl : V.card ≤ t) (hu : t ≤ D.card) (p : S → ℝ) :
    ∃ U, Fill D V t p U := by
  obtain ⟨U, h₁, h₂, h₃⟩ := exists_subsuperset_card_eq h hl hu
  obtain ⟨T, ⟨ht, hd, he⟩, hm⟩ := Set.exists_min_image
    {T | V ⊆ T ∧ T ⊆ D ∧ T.card = t} (key p) (Set.toFinite _) ⟨U, h₁, h₂, h₃⟩
  exact ⟨T, ht, hd, he, fun A hA hB hC ↦ hm A ⟨hA, hB, hC⟩⟩

namespace Fill

theorem cheaper (h : Fill D V t p U) {s i : S} (hs : s ∈ U) (hv : s ∉ V)
    (hi : i ∈ D) (ho : i ∉ U) :
    toLex (p s, index s) < toLex (p i, index i) := by
  have he : i ∉ U.erase s := fun e ↦ ho (mem_erase.mp e).2
  have hk := h.best (insert i (U.erase s))
    (fun a ha ↦ mem_insert_of_mem (mem_erase.mpr
      ⟨fun e ↦ hv (e ▸ ha), h.forced ha⟩))
    (insert_subset hi ((erase_subset _ _).trans h.inside))
    (by rw [card_insert_of_notMem he, card_erase_add_one hs, h.size])
  have hm := Prod.Lex.toLex_le_toLex'.mp hk
  simp only [sum_insert he] at hm
  rw [← add_sum_erase _ p hs, ← add_sum_erase _ index hs] at hm
  have hle : toLex (p s, index s) ≤ toLex (p i, index i) :=
    Prod.Lex.toLex_le_toLex'.mpr ⟨le_of_add_le_add_right hm.1,
      fun heq ↦ Nat.le_of_add_le_add_right (hm.2 (by change p s = p i at heq; rw [heq]))⟩
  refine lt_of_le_of_ne hle fun e ↦ ho ?_
  have ei := congrArg (fun a : ℝ ×ₗ ℕ ↦ (ofLex a).2) e
  have es : s = i := (Fintype.equivFin S).injective (Fin.ext ei)
  exact es ▸ hs

theorem nested (h : Fill D V t p U) (h' : Fill D V' (t + 1) p U')
    (hv : V ⊆ V') (hc : V'.card ≤ V.card + 1) : U ⊆ U' := by
  intro s hs
  by_contra ho
  have hn : s ∉ V := fun e ↦ ho (h'.forced (hv e))
  have hlt : (U ∪ V').card < (U' ∪ {s}).card := by
    have ht := card_union_add_card_inter U V'
    have hu := card_le_card (subset_inter h.forced hv)
    rw [union_singleton, card_insert_of_notMem ho, h'.size]
    have := h.size
    omega
  obtain ⟨i, hi, hout⟩ := exists_mem_notMem_of_card_lt_card hlt
  have hi' : i ∈ U' := (mem_union.mp hi).resolve_right fun he ↦
    hout (mem_union_left _ ((mem_singleton.mp he).symm ▸ hs))
  have ho' := mt mem_union.mpr hout
  exact lt_asymm (h.cheaper hs hn (h'.inside hi') (fun e ↦ ho' (.inl e)))
    (h'.cheaper hi' (fun e ↦ ho' (.inr e)) (h.inside hs) ho)

theorem gain (h : Fill D V t p U) (h' : Fill D V' (t + 1) p U')
    (hv : V ⊆ V') (hc : V'.card ≤ V.card + 1) :
    ∃ i ∈ D, i ∉ U ∧ U' = insert i U := by
  obtain ⟨i, hi, ho⟩ := exists_mem_notMem_of_card_lt_card
    (show U.card < U'.card by rw [h.size, h'.size]; omega)
  exact ⟨i, h'.inside hi, ho, (eq_of_subset_of_card_le
    (insert_subset hi (h.nested h' hv hc))
    (by rw [card_insert_of_notMem ho, h.size, h'.size])).symm⟩

/-- The increment of the extra price is nonnegative whenever a child gains a copy. -/
theorem replacement (h : Fill D V t p U) {s i : S} (hs : s ∉ V) (hi : i ∉ U)
    (h' : Fill D (insert s V) (t + 1) p (insert i U)) :
    p s ≤ p i ∧ ((∑ j ∈ insert i U, p j) - ∑ j ∈ insert s V, p j) =
      ((∑ j ∈ U, p j) - ∑ j ∈ V, p j) + (p i - p s) := by
  constructor
  · rcases mem_insert.mp (h'.forced (mem_insert_self s V)) with he|hu
    · rw [he]
    · exact (Prod.Lex.toLex_le_toLex'.mp
        (h.cheaper hu hs (h'.inside (mem_insert_self _ _)) hi).le).1
  · rw [sum_insert hi, sum_insert hs]; ring

end Fill
end OnlineMetricMatching.Tree
