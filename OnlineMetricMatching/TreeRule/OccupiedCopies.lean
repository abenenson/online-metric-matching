module

public import OnlineMetricMatching.Prices.LocalBudget

/-!
# Growing sets along histories

A trace records the copies claimed at each prefix. A partial trace may miss
requests, as happens for the union of the child sets. A completed trace always
has the lesser of the node demand and its capacity. The schedule records which of these gains
force a replacement.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.Tree
open Function Finset
open scoped Classical

variable {X S : Type} [Fintype S] {n : ℕ} {u : Finset X} {v : S → X}

def pool (v : S → X) (u : Finset X) := univ.filter fun i ↦ v i ∈ u

theorem mem_pool {i : S} : i ∈ pool v u ↔ v i ∈ u := by simp [pool]

def demand (u : Finset X) : {n : ℕ} → (Fin n → X) → ℕ
  | 0, _ => 0
  | _ + 1, x => demand u (Fin.tail x) + if x 0 ∈ u then 1 else 0

theorem demand_push (u : Finset X) (x : Fin n → X) (y : X) :
    demand u (push y x) = demand u x + if y ∈ u then 1 else 0 := by
  rw [demand]; simp [push]

abbrev Trace (X S : Type) := ∀ n : ℕ, (Fin n → X) → Finset S

/-- A partial trace can gain at most one copy per local arrival. -/
structure Partial (v : S → X) (u : Finset X) (V : Trace X S) : Prop where
  inside : ∀ {n} (x : Fin n → X), V n x ⊆ pool v u
  small : ∀ {n} (x : Fin n → X), (V n x).card ≤ demand u x
  mono : ∀ {n} (x : Fin n → X) y, V n x ⊆ V (n + 1) (push y x)
  step : ∀ {n} (x : Fin n → X) y,
    (V (n + 1) (push y x)).card ≤ (V n x).card + if y ∈ u then 1 else 0

structure Full (v : S → X) (u : Finset X) (V : Trace X S) : Prop extends Partial v u V where
  size : ∀ {n} (x : Fin n → X), (V n x).card = min (demand u x) (pool v u).card

variable {V : Trace X S}

def Partial.task (h : Partial v u V) (x : Fin n → X) : Task S where
  pool := pool v u
  forced := V n x
  size := min (demand u x) (pool v u).card
  inside := h.inside x
  lower := le_min (h.small _) (card_le_card (h.inside _))
  upper := min_le_right _ _

def Partial.complete (h : Partial v u V) (p : S → ℝ) : Trace X S :=
  fun _ x ↦ (h.task x).chosen p

theorem Partial.full (h : Partial v u V) (p : S → ℝ) :
    Full v u (h.complete p) := by
  have hc {n} (x : Fin n → X) : (h.complete p n x).card =
      min (demand u x) (pool v u).card := ((h.task x).fill p).size
  refine ⟨⟨fun x ↦ ((h.task x).fill p).inside, fun x ↦ (hc x).le.trans (min_le_left _ _),
    ?_, ?_⟩, fun x ↦ hc x⟩
  · intro n x y
    have hn := (h.task x).fill p
    have ho := (h.task (push y x)).fill p
    change Fill (pool v u) (V (n + 1) (push y x)) (min (demand u (push y x)) (pool v u).card)
      p (h.complete p (n + 1) (push y x)) at ho
    by_cases hy : y ∈ u
    · rw [demand_push, ite_eq_left hy] at ho
      by_cases hs : demand u x < (pool v u).card
      · rw [min_eq_left hs] at ho
        have hl := h.step x y
        rw [ite_eq_left hy] at hl
        have hsize : (h.task x).size = demand u x := min_eq_left hs.le
        rw [← hsize] at ho
        exact hn.nested ho (h.mono x y) hl
      · have he := eq_of_subset_of_card_le ho.inside (by rw [ho.size]; omega)
        rw [he]
        exact hn.inside
    · have he : V n x = V (n + 1) (push y x) :=
        eq_of_subset_of_card_le (h.mono x y) (by simpa [hy] using h.step x y)
      have ht : h.task (push y x) = h.task x := by simp [task, he, demand_push, hy]
      unfold complete
      rw [ht]
  · intro n x y
    rw [hc, hc, demand_push]
    omega

omit [Fintype S] in
theorem singleton_gain {A B : Finset S} (h : A ⊆ B) (he : B.card = A.card + 1) :
    ∃ s, s ∉ A ∧ B = insert s A := by
  obtain ⟨s, hs, ho⟩ := exists_mem_notMem_of_card_lt_card (show A.card < B.card by omega)
  exact ⟨s, ho, (eq_of_subset_of_card_le (insert_subset hs h)
    (by rw [card_insert_of_notMem ho, he])).symm⟩

variable [MetricSpace X]

def charge (v : S → X) (y : X) (A B : Finset S) := ∑ i ∈ B \ A, dist y (v i)

omit [Fintype S] in
theorem charge_insert {A : Finset S} {i : S} (hi : i ∉ A) (v : S → X) (y : X) :
    charge v y A (insert i A) = dist y (v i) := by
  have he : insert i A \ A = {i} := by ext; simp; grind
  simp [charge, he]

/-- Total distance of all gains at this node. -/
def spend (v : S → X) (V : Trace X S) : {n : ℕ} → (Fin n → X) → ℝ
  | 0, _ => 0
  | _ + 1, x => spend v V (Fin.tail x) +
      charge v (x 0) (V _ (Fin.tail x)) (V _ x)

omit [Fintype S] in
theorem spend_push (v : S → X) (V : Trace X S) (x : Fin n → X) (y : X) :
    spend v V (push y x) = spend v V x + charge v y (V n x) (V _ (push y x)) := by
  rw [spend]; simp [push]

end OnlineMetricMatching.Tree
