module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Extracting a trail at the first exit

A trail uses named edges without replacement. It can end at an outside
request. The cut argument needs no decomposition theorem for flows.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation
open Finset
open scoped Classical

def mark (p : Prop) : ℝ := if p then 1 else 0

@[simp] theorem mark_true {p : Prop} (h : p) : mark p = 1 := ite_eq_left h
@[simp] theorem mark_false {p : Prop} (h : ¬p) : mark p = 0 := ite_eq_right h

structure Network (E V : Type*) where
  src : E → V
  dst : E → V
  inside : V → Prop

namespace Network

variable {E V : Type*} (G : Network E V)

def flux (s : Finset E) (f : V → ℝ) :=
  ∑ e ∈ s, (f (G.src e) - f (G.dst e))

def div (s : Finset E) (x : V) := G.flux s fun y => mark (y = x)

def excess (s : Finset E) := G.flux s fun y => mark (G.inside y)

/-- Every step leaves an inside vertex. The empty suffix is already outside. -/
inductive Trail : V → Finset E → V → Prop
  | stop {b} (out : ¬G.inside b) : Trail b ∅ b
  | step {e s b} (hin : G.inside (G.src e)) (fresh : e ∉ s)
      (rest : Trail (G.dst e) s b) : Trail (G.src e) (insert e s) b

variable {G} {a b : V} {p s : Finset E}

theorem Trail.out (h : G.Trail a p b) : ¬G.inside b := by
  induction h with
  | stop out => exact out
  | step _ _ _ ih => exact ih

theorem Trail.sources (h : G.Trail a p b) : ∀ e ∈ p, G.inside (G.src e) := by
  induction h with
  | stop => simp
  | step hin _ _ ih =>
    intro e he
    rcases mem_insert.mp he with rfl | he
    · exact hin
    exact ih e he

theorem Trail.telescope (h : G.Trail a p b) (f : V → ℝ) :
    G.flux p f = f a - f b := by
  unfold flux
  induction h with
  | stop => simp
  | step _ fresh _ ih => rw [sum_insert fresh, ih]; linarith

theorem Trail.suffix (h : G.Trail a p b) (e : E) (he : e ∈ p) :
    ∃ t ⊆ p, G.Trail (G.src e) t b := by
  induction h with
  | stop => simp at he
  | @step i t b hi hf rest ih =>
    rcases mem_insert.mp he with rfl | he
    · exact ⟨_, Subset.rfl, .step hi hf rest⟩
    obtain ⟨u, hu, hut⟩ := ih he
    exact ⟨u, hu.trans (subset_insert _ _), hut⟩

theorem Trail.residual (h : G.Trail a p b) (hp : p ⊆ s) (f : V → ℝ) :
    G.flux (s \ p) f = G.flux s f - (f a - f b) := by
  rw [← h.telescope f, eq_sub_iff_add_eq]
  exact sum_sdiff hp

private theorem unit_div (G : Network E V) (s : Finset E) (a : V)
    (h : 0 < G.div s a) : 1 ≤ G.div s a := by
  have hi : ∃ n : ℤ, G.div s a = n := by
    refine ⟨∑ e ∈ s, ((if G.src e = a then (1 : ℤ) else 0) -
      (if G.dst e = a then (1 : ℤ) else 0)), ?_⟩
    simp [div, flux, mark]
  obtain ⟨n, hn⟩ := hi
  rw [hn] at h ⊢
  exact_mod_cast (Int.add_one_le_of_lt (show 0 < n by exact_mod_cast h))

/-- If the cell has excess, some vertex of positive divergence can reach
its exterior. Otherwise the inside vertices unable to escape have nonpositive
net flux, and the remaining inside vertices have nonpositive divergence. -/
theorem extract [Fintype V] (G : Network E V) (s : Finset E) (hs : 0 < G.excess s) :
    ∃ a p b, G.inside a ∧ 1 ≤ G.div s a ∧ p ⊆ s ∧ G.Trail a p b := by
  let R (x : V) := ∃ p ⊆ s, ∃ b, G.Trail x p b
  have back (e : E) (he : e ∈ s) (hi : G.inside (G.src e)) (hr : R (G.dst e)) :
      R (G.src e) := by
    obtain ⟨p, hp, b, ht⟩ := hr
    by_cases h : e ∈ p
    · obtain ⟨t, htp, hu⟩ := ht.suffix e h
      exact ⟨t, htp.trans hp, b, hu⟩
    exact ⟨_, insert_subset he hp, b, .step hi h ht⟩
  let f (x : V) := mark (G.inside x ∧ R x)
  have le : G.excess s ≤ G.flux s f := by
    apply sum_le_sum
    intro e he
    have ho : ¬G.inside (G.dst e) → R (G.dst e) :=
      fun hn => ⟨∅, empty_subset _, _, .stop hn⟩
    have hb := back e he
    simp only [f, mark]
    split_ifs <;> first | linarith | grind
  have eq : G.flux s f = ∑ x, G.div s x * f x := by
    unfold div flux
    simp_rw [sum_mul, sub_mul]
    rw [sum_comm (s := univ)]
    simp [mark, ite_mul]
  rw [eq] at le
  have pos : ∃ x, 0 < G.div s x * f x := by
    by_contra! h
    exact (hs.trans_le le).not_ge (sum_nonpos fun x _ => h x)
  obtain ⟨x, hx⟩ := pos
  by_cases hr : G.inside x ∧ R x
  · have hd : 0 < G.div s x := by simpa [f, hr] using hx
    obtain ⟨hi, p, hp, b, ht⟩ := hr
    exact ⟨x, p, b, hi, G.unit_div _ _ hd, hp, ht⟩
  simp [f, hr] at hx

end Network
end OnlineMetricMatching.PathAllocation
