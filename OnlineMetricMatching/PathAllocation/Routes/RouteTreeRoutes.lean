module

public import OnlineMetricMatching.PathAllocation.Routes.RouteTreeTerminals
public import OnlineMetricMatching.PathAllocation.Routes.RouteTreeDistance

/-!
# Shared prefixes and one direct jump

`routes` uses one index per incoming tree edge and one per possible
extension leaf. `base_chain` and `choice_chain` verify the exact traversed
steps, including their consecutive levels.
-/

@[expose] public section
noncomputable section

open Finset
open scoped Classical

namespace OnlineMetricMatching.PathAllocation.RouteTree

variable {X C : Type*} {N : ℕ} (H : RouteTree X C N)

/-- Per-cell eligibility and caps are independent of the current live set. -/
structure Offers (O : Type*) where
  edge : H.Vertex → O → H.Vertex → Prop
  cap : H.Vertex → O → ℝ
  weight : H.Vertex → O → ℝ

variable {O : Type*} [Fintype X]

/-- Inputs supplied by the offer construction. -/
structure OfferFacts (J : ℕ) (P : H.Offers O) : Prop where
  cap : ∀ v, H.ht v < N → ∀ o, P.cap v o ≤ 2 * P.weight v o
  target : ∀ v, H.ht v < N → ∀ o t, P.edge v o t → t ∈ H.terminals J v

/-- Tree steps shared by the entire subtree of each child. -/
def segment (v t : H.Vertex) : Finset (H.Vertex ⊕ X) :=
  univ.filter fun i ↦ match i with
    | .inl w => H.Above w t ∧ H.ht w ≤ H.ht v
    | .inr _ => False

@[simp] theorem mem_segment (v t w : H.Vertex) :
    Sum.inl w ∈ H.segment v t ↔ H.Above w t ∧ H.ht w ≤ H.ht v := by simp [segment]

@[simp] theorem jump_not_mem (v t : H.Vertex) (x : X) :
    Sum.inr x ∉ H.segment v t := by simp [segment]

/-- The root index has no flow. All possible jump indices are retained
even when their sites are unavailable. -/
def routes (J : ℕ) (P : H.Offers O) (S : Finset X) (v : H.Vertex) :
    LiftRoutes H.Vertex O (H.Vertex ⊕ X) where
  src := Sum.elim H.parent (H.terminal J v)
  dst := Sum.elim id H.leaf
  len := Sum.elim H.len (fun x ↦ H.len (H.terminal J v x))
  level := Sum.elim (fun w ↦ H.ht v - H.ht w) (fun x ↦ H.ht v - H.ht (H.terminal J v x) + 1)
  path := fun i ↦ univ.filter fun p ↦ match i with
    | .inl w => Sum.inl w ∈ H.segment v p.1
    | .inr x => p.1 = H.terminal J v x ∧ p.2 = H.leaf x ∧ p.2 ≠ p.1
  terminals := H.terminals J v
  allowed := liftChoices (H.terminals J v) H.Above (H.support S)
  edge := P.edge v
  cap := P.cap v
  weight := P.weight v

variable (J : ℕ) (P : H.Offers O) (S : Finset X) (v t d : H.Vertex)

/-- Exact prefix membership for entropy accounting. -/
@[simp] theorem path_base (w : H.Vertex) :
    (t,d) ∈ (H.routes J P S v).path (.inl w) ↔ H.Above w t ∧ H.ht w ≤ H.ht v := by
  simp [routes]

@[simp] theorem path_jump (x : X) :
    (t,d) ∈ (H.routes J P S v).path (.inr x) ↔
      t = H.terminal J v x ∧ d = H.leaf x ∧ d ≠ t := by simp [routes]

theorem base_level (w : H.Vertex) :
    (H.routes J P S v).level (.inl w) = H.ht v - H.ht w := rfl

theorem jump_level (x : X) :
    (H.routes J P S v).level (.inr x) = min J (H.ht v) + 1 := by
  change H.ht v - H.ht (H.terminal J v x) + 1 = _
  unfold terminal
  rw [H.ht_node _ _ ((Nat.sub_le _ _).trans (H.present v).1)]
  omega

theorem jump_len (x : X) :
    (H.routes J P S v).len (.inr x) = (4 : ℝ) ^ (H.ht v - J) := by
  change (4 : ℝ) ^ H.ht (H.terminal J v x) = _
  unfold terminal
  rw [H.ht_node _ _ ((Nat.sub_le _ _).trans (H.present v).1)]

private theorem segment_self : H.segment v v = {Sum.inl v} := by
  ext i
  cases i with
  | inr x => simp
  | inl w =>
    simp only [mem_segment, mem_singleton, Sum.inl.injEq]
    exact ⟨fun ⟨h, le⟩ ↦ H.above_unique h (H.above_self v) (le_antisymm le h.1),
      by rintro rfl; exact ⟨H.above_self _, le_rfl⟩⟩

variable {v t d}

private theorem segment_step (h : H.Above v t) (lt : H.ht t < H.ht v) :
    H.segment v t = insert (Sum.inl t) (H.segment v (H.parent t)) := by
  have ht := lt.trans_le (H.present v).1
  ext i
  cases i with
  | inr x => simp
  | inl w =>
    simp only [mem_segment, mem_insert, Sum.inl.injEq]
    constructor
    · rintro ⟨a, le⟩
      rcases a.1.eq_or_lt with e | l
      · exact .inl (H.above_unique a (H.above_self t) e.symm)
      · exact .inr ⟨H.above_parent a l, le⟩
    · rintro (rfl | ⟨a, le⟩)
      · exact ⟨H.above_self _, h.1⟩
      · exact ⟨H.above_trans a (H.parent_above ht), le⟩

/-- Each base edge is paid once, starting at the parent of v. -/
theorem base_chain (h : H.Above v t) :
    PaidChain (H.routes J P S v) (H.parent v) t (H.ht v - H.ht t) (H.segment v t) := by
  generalize he : H.ht v - H.ht t = n
  induction n generalizing t with
  | zero =>
    have ht := h.1
    have e := H.above_unique h (H.above_self t) (by omega)
    subst t
    rw [H.segment_self]
    exact PaidChain.first (R := H.routes J P S v) (u := H.parent v) (.inl v) rfl (Nat.sub_self _)
  | succ n ih =>
    have lt : H.ht t < H.ht v := by omega
    have ep := H.ht_parent (lt.trans_le (H.present v).1)
    have hp := ih (H.above_parent h lt) (by omega)
    have hn : Sum.inl t ∉ H.segment v (H.parent t) := by
      intro hm
      have le := (H.mem_segment _ _ _).mp hm |>.1.1
      omega
    rw [H.segment_step h lt, ← cons_eq_insert _ _ hn]
    exact PaidChain.snoc (R := H.routes J P S v) (.inl t) hp he hn

private theorem stop_steps (v t : H.Vertex) :
    (H.routes J P S v).steps t t = H.segment v t := by
  ext i
  cases i <;> simp [LiftRoutes.steps]

private theorem jump_steps {x : X} (he : H.terminal J v x = t) (hne : H.leaf x ≠ t) :
    (H.routes J P S v).steps t (H.leaf x) =
      insert (Sum.inr x) (H.segment v t) := by
  ext i
  cases i with
  | inl w => simp [LiftRoutes.steps]
  | inr y =>
    simp only [LiftRoutes.steps, mem_filter, mem_univ, true_and, path_jump, mem_insert,
      Sum.inr.injEq, jump_not_mem, or_false]
    exact ⟨fun h ↦ (H.leaf_injective h.2.1).symm, by rintro rfl; exact ⟨he.symm, rfl, hne⟩⟩

/-- Direct extensions use the next level. A live leaf already at the
terminal is paid only through its incoming edge. -/
theorem choice_chain (ha : (H.routes J P S v).allowed t d) :
    ∃ n ≤ J+1, PaidChain (H.routes J P S v) (H.parent v) d n
      ((H.routes J P S v).steps t d) := by
  change liftChoices _ _ _ _ _ at ha
  obtain ⟨h, e⟩ := H.mem_terminals.mp ha.1
  have hp := H.base_chain J P S h
  by_cases hd : d = t
  · subst d
    rw [H.stop_steps]
    exact ⟨_, by omega, hp⟩
  obtain ⟨hs, hb⟩ := ha.2.resolve_right (fun a ↦ hd a.1)
  obtain ⟨x, _, rfl⟩ := mem_image.mp hs
  have he := H.terminal_eq ha.1 hb
  have hn := H.jump_not_mem v t x
  rw [H.jump_steps J P S he hd, ← cons_eq_insert _ _ hn]
  have hs' : (H.routes J P S v).src (.inr x) = t := he
  have hl : (H.routes J P S v).level (.inr x) = H.ht v - H.ht t + 1 := by
    rw [H.jump_level]
    omega
  refine ⟨H.ht v - H.ht t + 1, by omega, PaidChain.snoc (R := H.routes J P S v) (.inr x) ?_ hl hn⟩
  rw [hs']
  exact hp

/-- At any height between v and the terminal, the paid edge is indexed
by exactly the occupied cell containing the terminal's site. -/
theorem prefix_tag {x : X} (hx : H.Above t (H.leaf x)) {w : H.Vertex}
    (lo : H.ht t ≤ H.ht w) (hi : H.ht w ≤ H.ht v) (d : H.Vertex) :
    (t,d) ∈ (H.routes J P S v).path (.inl w) ↔ H.node (H.ht w) x = w := by
  rw [H.path_base]
  have e := H.coarser lo ((H.node_site t).trans ((H.above_leaf t x).mp hx).symm)
  simp only [Above, e, lo, hi, true_and, and_true]

/-- When a jump is needed, its length is exactly the scale of the terminal. -/
theorem jump_length_at_terminal {x : X} (ht : t ∈ H.terminals J v)
    (hx : H.Above t (H.leaf x)) :
    (H.routes J P S v).len (.inr x) = H.len t := by
  change H.len (H.terminal J v x) = _
  rw [H.terminal_eq ht hx]

/-- At level j there is exactly one base tag for the route to t. The tag
is the occupied ancestor of any site x in t, independent of the endpoint d. -/
theorem level_tag {x : X} (ht : t ∈ H.terminals J v) (hx : H.Above t (H.leaf x))
    (d w : H.Vertex) (j : ℕ) :
    ((t,d) ∈ (H.routes J P S v).path (.inl w) ∧ (H.routes J P S v).level (.inl w) = j) ↔
      j ≤ min J (H.ht v) ∧ w = H.node (H.ht v - j) x := by
  have he := (H.mem_terminals.mp ht).2
  rw [H.base_level]
  constructor
  · rintro ⟨hp, hj⟩
    obtain ⟨ha, hi⟩ := (H.path_base _ _ _ _ _ _ _).mp hp
    have lo := ha.1
    have hw := (H.prefix_tag J P S hx lo hi d).mp hp
    rw [show H.ht v - j = H.ht w by omega]
    exact ⟨by omega, hw.symm⟩
  · rintro ⟨hj, rfl⟩
    have hu := H.ht_node _ x ((Nat.sub_le (H.ht v) j).trans (H.present v).1)
    rw [H.prefix_tag J P S hx (by omega) (by omega), hu]
    exact ⟨rfl, by omega⟩

/-- The base scale is divided by four at every level. -/
theorem base_length {w : H.Vertex} (hp : (t,d) ∈ (H.routes J P S v).path (.inl w)) :
    (H.routes J P S v).len (.inl w) =
      H.len v / 4 ^ (H.routes J P S v).level (.inl w) := by
  have hi := ((H.path_base _ _ _ _ _ _ _).mp hp).2
  change H.len w = H.len v / 4 ^ (H.ht v - H.ht w)
  unfold len
  rw [eq_div_iff (by positivity), ← pow_add, Nat.add_sub_of_le hi]

/-- A genuine jump is possible only after all J descents. Its destination
is the tag, it has level J+1, and its length is the last base scale. -/
theorem extension_tag {x : X} (ht : t ∈ H.terminals J v) (hx : H.Above t (H.leaf x))
    (hne : H.leaf x ≠ t) :
    J < H.ht v ∧
    (∀ y, (t, H.leaf x) ∈ (H.routes J P S v).path (.inr y) ↔ y = x) ∧
    (H.routes J P S v).level (.inr x) = J+1 ∧
    (H.routes J P S v).len (.inr x) = H.len v / 4 ^ J := by
  have he := (H.mem_terminals.mp ht).2
  have hj : J < H.ht v := by
    by_contra! le
    have hz : H.ht t = 0 := by omega
    apply hne
    exact H.above_unique (H.above_self _) hx (by rw [hz, H.ht_leaf])
  refine ⟨hj, ?_, ?_, ?_⟩
  · intro y
    rw [H.path_jump]
    exact ⟨fun h ↦ (H.leaf_injective h.2.1).symm,
      by rintro rfl; exact ⟨(H.terminal_eq ht hx).symm, rfl, hne⟩⟩
  · rw [H.jump_level, min_eq_left hj.le]
  · rw [H.jump_len, pow_sub₀ _ (by norm_num) hj.le, div_eq_mul_inv]
    rfl

theorem routes_valid (h : H.OfferFacts J P) (hv : H.ht v < N) :
    (H.routes J P S v).Valid (H.parent v) (H.support S) (H.dead S) J := by
  refine ⟨?_, h.cap v hv, ?_, fun _ _ ha ↦ H.choice_chain J P S ha, ?_⟩
  · rintro (w | x)
    · exact H.len_pos w
    · exact H.len_pos (H.terminal J v x)
  · intro o t he
    have ht := h.target v hv o t he
    by_cases live : ∃ d ∈ H.support S, H.Above t d
    · obtain ⟨d, hd⟩ := live
      exact ⟨d, ht, .inl hd⟩
    · exact ⟨t, ht, .inr ⟨rfl, live⟩⟩
  · intro t d ha
    change liftChoices _ _ _ _ _ at ha
    rcases ha with ⟨ht, ⟨hs, _⟩ | ⟨e, hd⟩⟩
    · exact .inl hs
    · exact .inr ⟨e, ht, mem_filter.mpr ⟨mem_univ _,
        (H.mem_terminals.mp ht).1.1.trans_lt hv, hd⟩⟩

theorem routes_bound (v : H.Vertex) (i : H.Vertex ⊕ X) :
    H.dist ((H.routes J P S v).src i) ((H.routes J P S v).dst i) ≤ (H.routes J P S v).len i := by
  cases i with
  | inl w =>
    change H.dist (H.parent w) w ≤ H.len w
    by_cases hw : H.ht w < N
    · rw [H.dist_symm, H.dist_parent hw]
    · have e := le_antisymm (H.present w).1 (le_of_not_gt hw)
      have hp : H.parent w = w := by
        apply Eq.trans _ (H.node_site w)
        unfold parent
        simp [node, e]
      rw [hp, H.dist_self]
      exact (H.len_pos w).le
  | inr x =>
    apply H.direct_bound (v := H.terminal J v x) (x := x)
    rw [H.above_leaf]
    unfold terminal
    rw [H.ht_node _ _ ((Nat.sub_le _ _).trans (H.present v).1)]

end OnlineMetricMatching.PathAllocation.RouteTree
