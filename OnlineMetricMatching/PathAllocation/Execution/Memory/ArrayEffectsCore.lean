module

public import OnlineMetricMatching.PathAllocation.Execution.Memory.ArrayLayout

/-!
# Preserved regions of the service memory

`Effect k c N R a m` lists what a caller can still read after a command.
The finite sets are permissions to change tables in the two banks.
Chronological records are always protected. Scalars from c upwards can
be reused without a bound on their previous values.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayLayout

open LocalArrays

/-- Memory agreement outside the named table permissions and scalar workspace. -/
structure Effect (k c : ℕ) (N R : Finset ℕ) (a m : Mem) : Prop where
  namedN : ∀ j < c, m.nat (2*j) = a.nat (2*j)
  namedR : ∀ j < c, m.real (2*j) = a.real (2*j)
  passN : ∀ j < k, entry ℕ m (8+j) = entry ℕ a (8+j)
  passR : ∀ j < k, entry ℝ m (8+j) = entry ℝ a (8+j)
  tableN : ∀ i < 16, i ∉ N → ∀ j < W k, entry ℕ m (base k i+j) = entry ℕ a (base k i+j)
  tableR : ∀ i < 16, i ∉ R → ∀ j < W k, entry ℝ m (base k i+j) = entry ℝ a (base k i+j)

namespace Effect

variable {k c d : ℕ} {N R N' R' : Finset ℕ} {a m z : Mem}

theorem refl (k c : ℕ) (N R : Finset ℕ) (a : Mem) : Effect k c N R a a :=
  ⟨by intros; rfl, by intros; rfl, by intros; rfl, by intros; rfl,
   by intros; rfl, by intros; rfl⟩

theorem trans (h : Effect k c N R a m) (g : Effect k c N R m z) : Effect k c N R a z :=
  ⟨fun j hj ↦ (g.namedN j hj).trans (h.namedN j hj),
   fun j hj ↦ (g.namedR j hj).trans (h.namedR j hj),
   fun j hj ↦ (g.passN j hj).trans (h.passN j hj),
   fun j hj ↦ (g.passR j hj).trans (h.passR j hj),
   fun i hi e j hj ↦ (g.tableN i hi e j hj).trans (h.tableN i hi e j hj),
   fun i hi e j hj ↦ (g.tableR i hi e j hj).trans (h.tableR i hi e j hj)⟩

/-- Forget some protected scalars and allow more table writes. -/
theorem weaken (h : Effect k c N R a m) (hc : d ≤ c) (hn : N ⊆ N') (hr : R ⊆ R') :
    Effect k d N' R' a m :=
  ⟨fun j hj ↦ h.namedN j (hj.trans_le hc), fun j hj ↦ h.namedR j (hj.trans_le hc),
   h.passN, h.passR, fun i hi e ↦ h.tableN i hi (fun f ↦ e (hn f)),
   fun i hi e ↦ h.tableR i hi (fun f ↦ e (hr f))⟩

/-- Sequential composition with different table permissions. -/
theorem union (h : Effect k c N R a m) (g : Effect k c N' R' m z) :
    Effect k c (N ∪ N') (R ∪ R') a z :=
  (h.weaken le_rfl Finset.subset_union_left Finset.subset_union_left).trans
    (g.weaken le_rfl Finset.subset_union_right Finset.subset_union_right)

end Effect

end OnlineMetricMatching.PathAllocation.ArrayLayout
