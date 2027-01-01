module

public import OnlineMetricMatching.PathAllocation.Execution.Memory.ArrayEffectsWrites

/-!
# Composing service commands

`Runs.seq` combines different write permissions. `Runs.traverse` carries
agreement with the entry memory alongside a caller invariant. Its more
specialized form `Runs.traverse_post` lets a nested call protect the loop
counter simply by protecting one more named slot.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayLayout.Runs

open LocalArrays
open ArraySites (Reads)

variable {u : Input} {b c d s i n : ℕ} {a : Mem} {p q : Stmt} {N R N' R' : Finset ℕ}

theorem weaken (h : Runs u b c N R a p) (hc : d ≤ c) (hn : N ⊆ N') (hr : R ⊆ R') :
    Runs u b d N' R' a p :=
  ⟨h.safe, h.effect.weaken hc hn hr⟩

/-- The second statement is checked in the actual intermediate state. -/
theorem seq (h : Runs u b c N R a p) (g : Runs u b c N' R' (p.run u a) q) :
    Runs u b c (N ∪ N') (R ∪ R') a (.seq p q) := by
  constructor
  · rw [Stmt.Safe]
    exact ⟨h.safe, g.safe⟩
  rw [Stmt.run]
  exact h.effect.union g.effect

/-- Reuse a common permission set unchanged across several commands. -/
theorem trans (h : Runs u b c N R a p) (g : Runs u b c N R (p.run u a) q) :
    Runs u b c N R a (.seq p q) := by
  simpa only [Finset.union_idempotent] using h.seq g

/-- Only the selected branch has to meet the contract in the given memory. -/
theorem branch {test : Guard} (valid : test.Valid b)
    (yes : test.holds a → Runs u b c N R a p) (no : ¬test.holds a → Runs u b c N R a q) :
    Runs u b c N R a (.branch test p q) := by
  constructor
  · rw [Stmt.Safe]
    exact ⟨valid, fun h ↦ (yes h).safe, fun h ↦ (no h).safe⟩
  rw [Stmt.run]
  split
  · exact (yes ‹_›).effect
  exact (no ‹_›).effect

theorem of_fillN {F : ℕ → ℕ} (safe : p.Safe u b a)
    (post : FillPost s fillSlot (base u.k i) n F a (p.run u a)) (hn : n ≤ W u.k)
    (hs : fillSlot < s) : Runs u b 3 {i} ∅ a p :=
  ⟨safe, Effect.of_fillN post hn hs⟩

theorem of_fillR {F : ℕ → ℝ} (safe : p.Safe u b a)
    (post : FillPost s fillSlot (base u.k i) n F a (p.run u a)) (hn : n ≤ W u.k)
    (hs : fillSlot < s) : Runs u b 3 ∅ {i} a p :=
  ⟨safe, Effect.of_fillR post hn hs⟩

variable {count : Expr Scope.empty ℕ} {body : Stmt}

/-- Keep the loop counter in scalar c. The body may use the real scalar
at c and all higher slots. It must leave the natural counter unchanged.
At each iteration the caller can read both the current state and the
agreement accumulated since entry. The count is captured just once. -/
theorem traverse (hc : c < s) (read : Reads u a () s b count n) (len : n ≤ b)
    (room : 2*(s+count.extra) ≤ b) (I : ℕ → Mem → Prop)
    (init : ∀ m, Frame s (s+count.extra+1) a m →
      Effect u.k c N R a (m.putN (2*c) 0) → I 0 (m.putN (2*c) 0))
    (step : ∀ j < n, ∀ m, m.nat (2*c) = j → I j m → Effect u.k c N R a m →
      Runs u b c N R m body ∧ (body.run u m).nat (2*c) = j ∧
      I (j+1) ((body.run u m).putN (2*c) (j+1))) :
    Runs u b c N R a (count.traverse s c body) ∧
      I n ((count.traverse s c body).run u a) ∧
      ((count.traverse s c body).run u a).nat (2*c) = n := by
  let J := fun j m ↦ I j m ∧ Effect u.k c N R a m
  have start : ∀ m, Frame s (s+count.extra+1) a m → J 0 (m.putN (2*c) 0) := by
    intro m f
    have e : Effect u.k c N R a (m.putN (2*c) 0) :=
      (Effect.of_frame f hc.le).trans (Effect.of_frame (Frame.putN m c 0) le_rfl)
    exact ⟨init m f e, e⟩
  have advance : ∀ j < count.eval u a (), ∀ m, m.nat (2*c) = j → J j m →
      body.Safe u b m ∧ (body.run u m).nat (2*c) = j ∧
      J (j+1) ((body.run u m).putN (2*c) (j+1)) := by
    rintro j hj m idx ⟨inv, e⟩
    obtain ⟨run, keep, next⟩ := step j (hj.trans_eq read.eval) m idx inv e
    exact ⟨run.safe, keep, next, (e.trans run.effect).trans
      (Effect.of_frame (Frame.putN _ c _) le_rfl)⟩
  obtain ⟨safe, post, last⟩ := count.traverse_spec hc read.ok (read.eval.trans_le len)
    room J start advance
  rw [read.eval] at post last
  exact ⟨⟨safe, post.2⟩, post.1, last⟩

/-- Uniform precondition and postcondition rule for calls inside another loop.
The length may depend on the entry memory. Initialization sees the exact
scratch frame, the step sees the strict iteration bound, and the final
callback sees the counter equality, including for a zero-length traversal. -/
theorem traverse_post (hc : c < s) (P : Mem → Prop) (length : Mem → ℕ)
    (I : Mem → ℕ → Mem → Prop) (Q : Mem → Mem → Prop)
    (bounds : ∀ a, P a → Reads u a () s b count (length a) ∧
      length a ≤ b ∧ 2*(s+count.extra) ≤ b)
    (init : ∀ a, P a → ∀ m, Frame s (s+count.extra+1) a m →
      Effect u.k c N R a (m.putN (2*c) 0) → I a 0 (m.putN (2*c) 0))
    (step : ∀ a, P a → ∀ j < length a, ∀ m, m.nat (2*c) = j → I a j m →
      Effect u.k c N R a m → Runs u b (c+1) N R m body ∧
      I a (j+1) ((body.run u m).putN (2*c) (j+1)))
    (finish : ∀ a, P a → ∀ m, m.nat (2*c) = length a → I a (length a) m →
      Effect u.k c N R a m → Q a m) :
    ∀ a, P a → Runs u b c N R a (count.traverse s c body) ∧
      Q a ((count.traverse s c body).run u a) := by
  intro a ha
  obtain ⟨read, len, room⟩ := bounds a ha
  obtain ⟨run, post, last⟩ := traverse (body := body) hc read len room (I a) (init a ha)
    (by
      intro j hj m idx inv e
      obtain ⟨r, next⟩ := step a ha j hj m idx inv e
      exact ⟨r.weaken (Nat.le_succ _) le_rfl le_rfl,
        (r.effect.namedN c (Nat.lt_succ_self _)).trans idx, next⟩)
  exact ⟨run, finish a ha _ last post run.effect⟩

end OnlineMetricMatching.PathAllocation.ArrayLayout.Runs
