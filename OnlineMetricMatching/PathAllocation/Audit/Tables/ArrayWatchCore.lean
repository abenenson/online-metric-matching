module

public import OnlineMetricMatching.PathAllocation.Execution.Memory.ArrayEffects

/-!
# Scalar checks for service commands

`Watch.Spec` combines the memory and safety contract of `ArrayLayout.Runs`
with checks on the executed instructions. Use `free` to recover the original
contract, or keep one policy throughout a command to track table writes.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.Watch

open LocalArrays

/-- A policy accepting every instruction. -/
def free : ScalarChecks where
  nat _ _ _ _ := True
  real _ _ _ _ := True
  branch _ _ _ := True
  loop _ _ _ := True

/-- The same code can be used when only safety and effects are needed. -/
theorem free_checks (u : Input) (a : Mem) (c : Stmt) : c.checks free u a := by
  induction c generalizing a with
  | setN | setR => rw [Stmt.checks]; trivial
  | seq _ _ ih jh => rw [Stmt.checks]; exact ⟨ih _, jh _⟩
  | branch _ _ _ ih jh => rw [Stmt.checks]; exact ⟨trivial, fun _ ↦ ih _, fun _ ↦ jh _⟩
  | loop _ _ ih => rw [Stmt.checks]; exact ⟨trivial, fun _ _ ↦ ih _⟩

/-- Only real writes outside the direct even slots can require further evidence. -/
structure Basic (Q : ScalarChecks) : Prop where
  nat : ∀ u m d e, Q.nat u m d e
  branch : ∀ u m g, Q.branch u m g
  loop : ∀ u m i, Q.loop u m i
  real : ∀ u m i e, Q.real u m (.direct (2*i)) e

/-- The unrestricted policy meets the requirements for scalar operations. -/
theorem free_basic : Basic free :=
  ⟨fun _ _ _ _ ↦ trivial, fun _ _ _ ↦ trivial, fun _ _ _ ↦ trivial, fun _ _ _ _ ↦ trivial⟩

/-- A safe run with a specified write footprint and checks in the actual pre-states. -/
structure Spec (Q : ScalarChecks) (u : Input) (b i : ℕ) (N R : Finset ℕ) (a : Mem) (c : Stmt) :
    Prop extends ArrayLayout.Runs u b i N R a c where
  checked : c.checks Q u a

namespace Spec

variable {Q : ScalarChecks} {u : Input} {b c d : ℕ} {a : Mem} {p q : Stmt}
  {N R N' R' : Finset ℕ}

/-- Enlarge the write footprint without changing the policy. -/
theorem weaken (h : Spec Q u b c N R a p) (hc : d ≤ c) (hn : N ⊆ N') (hr : R ⊆ R') :
    Spec Q u b d N' R' a p :=
  ⟨h.toRuns.weaken hc hn hr, h.checked⟩

/-- Check the second command in the state produced by the first. -/
theorem seq (h : Spec Q u b c N R a p) (g : Spec Q u b c N' R' (p.run u a) q) :
    Spec Q u b c (N ∪ N') (R ∪ R') a (.seq p q) := by
  refine ⟨h.toRuns.seq g.toRuns, ?_⟩
  rw [Stmt.checks]
  exact ⟨h.checked, g.checked⟩

/-- Compose two commands with the same permissions. -/
theorem trans (h : Spec Q u b c N R a p) (g : Spec Q u b c N R (p.run u a) q) :
    Spec Q u b c N R a (.seq p q) := by
  simpa only [Finset.union_idempotent] using h.seq g

/-- The guard selects which command needs a contract. -/
theorem branch (basic : Basic Q) {test : Guard} (valid : test.Valid b)
    (yes : test.holds a → Spec Q u b c N R a p) (no : ¬test.holds a → Spec Q u b c N R a q) :
    Spec Q u b c N R a (.branch test p q) := by
  refine ⟨ArrayLayout.Runs.branch valid (fun h ↦ (yes h).toRuns) (fun h ↦ (no h).toRuns), ?_⟩
  rw [Stmt.checks]
  exact ⟨basic.branch .., fun h ↦ (yes h).checked, fun h ↦ (no h).checked⟩

end Spec
end OnlineMetricMatching.PathAllocation.Watch
