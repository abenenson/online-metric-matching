module

public import OnlineMetricMatching.PathAllocation.Routes.RouteTreeCells

/-!
# Truncated descendant sets and dead ancestors

All ancestors of a fixed vertex are identified by their heights. This
gives both the terminal multiplicity and the bound on discount changes.
-/

@[expose] public section
noncomputable section

open Finset
open scoped Classical

namespace OnlineMetricMatching.PathAllocation.RouteTree

variable {X C : Type*} {N : ℕ} (H : RouteTree X C N)

variable [Fintype X]

/-- Sites available to the online rule, embedded as leaves. -/
def support (S : Finset X) := S.image H.leaf

/-- Nonroot vertices with no available descendant. -/
def dead (S : Finset X) := univ.filter fun w : H.Vertex ↦
  H.ht w < N ∧ ¬∃ d ∈ H.support S, H.Above w d

/-- Dead strict nonroot ancestors. -/
def lost (S : Finset X) (v : H.Vertex) :=
  (H.dead S).filter fun w ↦ H.Above w v ∧ H.ht v < H.ht w

/-- Terminals are the level J descendants, stopping at height zero. -/
def terminals (J : ℕ) (v : H.Vertex) :=
  univ.filter fun t ↦ H.Above v t ∧ H.ht t = H.ht v - J

theorem mem_terminals {J : ℕ} {v t : H.Vertex} : t ∈ H.terminals J v ↔
    H.Above v t ∧ H.ht t = H.ht v - J := by simp [terminals]

/-- The terminal on a site's path. -/
def terminal (J : ℕ) (v : H.Vertex) (x : X) := H.node (H.ht v - J) x

theorem terminal_spec {v : H.Vertex} {x : X} (hx : H.Above v (H.leaf x)) (J : ℕ) :
    H.terminal J v x ∈ H.terminals J v ∧ H.Above (H.terminal J v x) (H.leaf x) := by
  have hi : H.ht v - J ≤ N := (Nat.sub_le _ _).trans (H.present v).1
  unfold terminal
  rw [H.mem_terminals, H.above_node v x hi, H.above_leaf, H.ht_node _ _ hi]
  exact ⟨⟨⟨Nat.sub_le _ _, (H.above_leaf _ _).mp hx⟩, rfl⟩, rfl⟩

theorem terminal_eq {J : ℕ} {v t : H.Vertex} (ht : t ∈ H.terminals J v)
    {x : X} (hx : H.Above t (H.leaf x)) : H.terminal J v x = t := by
  unfold terminal
  rw [← (H.mem_terminals.mp ht).2]
  exact (H.above_leaf _ _).mp hx

theorem multiplicity (J : ℕ) (t : H.Vertex) (s : Finset H.Vertex) :
    (s.filter fun v ↦ t ∈ H.terminals J v).card ≤ J + 1 := by
  apply le_trans _ (card_range (J + 1)).le
  apply card_le_card_of_injOn (fun v ↦ H.ht v - H.ht t)
  · intro v hv
    have he := (H.mem_terminals.mp (mem_filter.mp hv).2).2
    simp only [mem_coe, mem_range]
    omega
  · intro u hu v hv he
    obtain ⟨ha, ea⟩ := H.mem_terminals.mp (mem_filter.mp hu).2
    obtain ⟨hb, eb⟩ := H.mem_terminals.mp (mem_filter.mp hv).2
    exact H.above_unique ha hb (by dsimp at he; omega)

theorem lost_mono {S S' : Finset X} (hs : S' ⊆ S) (v : H.Vertex) :
    H.lost S v ⊆ H.lost S' v := by
  intro w hw
  simp only [lost, dead, mem_filter, mem_univ, true_and] at hw ⊢
  exact ⟨⟨hw.1.1, fun ⟨d, hd, ha⟩ ↦ hw.1.2 ⟨d, image_mono H.leaf hs hd, ha⟩⟩, hw.2⟩

theorem lost_child (S : Finset X) {v : H.Vertex} (hv : H.ht v < N) :
    (H.lost S v).card = (H.lost S (H.parent v)).card +
      if H.parent v ∈ H.dead S then 1 else 0 := by
  have step (w : H.Vertex) : w ∈ H.lost S v ↔
      (w = H.parent v ∧ w ∈ H.dead S) ∨ w ∈ H.lost S (H.parent v) := by
    simp only [lost, mem_filter]
    constructor
    · rintro ⟨hd, ha, hl⟩
      by_cases he : H.ht w = H.ht (H.parent v)
      · exact .inl ⟨H.above_unique ha (H.parent_above hv) he, hd⟩
      · rw [H.ht_parent hv] at he
        exact .inr ⟨hd, H.above_parent ha hl, by rw [H.ht_parent hv]; omega⟩
    · rintro (⟨rfl, hd⟩ | ⟨hd, ha, hl⟩)
      · exact ⟨hd, H.parent_above hv, by rw [H.ht_parent hv]; omega⟩
      · rw [H.ht_parent hv] at hl
        exact ⟨hd, H.above_trans ha (H.parent_above hv), by omega⟩
  split
  · rename_i hd
    have he : H.lost S v = insert (H.parent v) (H.lost S (H.parent v)) := by
      ext w
      rw [step, mem_insert]
      grind
    rw [he, card_insert_of_notMem (by simp [lost])]
  · rename_i hd
    have he : H.lost S v = H.lost S (H.parent v) := by
      ext w
      rw [step]
      grind
    rw [he, add_zero]

/-- Dead ancestors added below v lie at distinct heights strictly above t
and at most the height of v. -/
theorem lost_gap (S : Finset X) {v t : H.Vertex} {J : ℕ} (ht : t ∈ H.terminals J v) :
    (H.lost S t).card ≤ (H.lost S v).card + J := by
  obtain ⟨ha, he⟩ := H.mem_terminals.mp ht
  have h : (H.lost S t \ H.lost S v).card ≤ J := by
    apply le_trans _ (card_range J).le
    apply card_le_card_of_injOn (fun w ↦ H.ht w - H.ht t - 1)
    · intro w hw
      obtain ⟨hw, hn⟩ := mem_sdiff.mp hw
      obtain ⟨hd, hw, hl⟩ := mem_filter.mp hw
      have hu : H.ht w ≤ H.ht v := by
        by_contra! lt
        apply hn
        refine mem_filter.mpr ⟨hd, ⟨lt.le, ?_⟩, lt⟩
        exact (H.coarser lt.le ((H.node_site v).trans ha.2.symm)).trans hw.2
      simp only [mem_coe, mem_range]
      omega
    · intro a ha b hb eq
      obtain ⟨_, ha, la⟩ := mem_filter.mp (mem_sdiff.mp ha).1
      obtain ⟨_, hb, lb⟩ := mem_filter.mp (mem_sdiff.mp hb).1
      exact H.above_unique ha hb (by dsimp at eq; omega)
  exact (card_le_card_sdiff_add_card (t := H.lost S v)).trans (by omega)

end OnlineMetricMatching.PathAllocation.RouteTree
