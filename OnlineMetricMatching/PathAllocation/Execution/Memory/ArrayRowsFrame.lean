module

public import OnlineMetricMatching.PathAllocation.Execution.Memory.ArrayRowsMemory

/-!
# Frames for natural table writes

The predicate P selects the logical natural entries to preserve. Every
named scalar and every real table entry is preserved unconditionally.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayRows

open LocalArrays
open ArraySites (Reads)
open ScanOrder (size)
open scoped Classical

variable {X : Type} [ScanOrder X] {D n rb tb s b : ℕ}
  {u : Input} {a m z : Mem} {st : EnsembleScript.State D X n}

structure Keeps (s : ℕ) (P : ℕ → Prop) (a m : Mem) : Prop where
  namedN : ∀ i < s, slot ℕ m i = slot ℕ a i
  namedR : ∀ i < s, slot ℝ m i = slot ℝ a i
  reals : ∀ q, entry ℝ m q = entry ℝ a q
  outside : ∀ q, P q → entry ℕ m q = entry ℕ a q

def Outside (rb tb width n q : ℕ) : Prop :=
  (q < rb ∨ rb+width ≤ q) ∧ (q < tb ∨ tb+n ≤ q)

variable {P Q : ℕ → Prop} {q v : ℕ}

theorem Keeps.trans (p : Keeps s P a m) (g : Keeps s P m z) : Keeps s P a z where
  namedN i h := (g.namedN i h).trans (p.namedN i h)
  namedR i h := (g.namedR i h).trans (p.namedR i h)
  reals i := (g.reals i).trans (p.reals i)
  outside i h := (g.outside i h).trans (p.outside i h)

theorem Keeps.restrict (p : Keeps s P a m) (h : ∀ i, Q i → P i) : Keeps s Q a m :=
  ⟨p.namedN, p.namedR, p.reals, fun i hi ↦ p.outside i (h i hi)⟩

theorem Keeps.frame {l h : ℕ} (f : Frame l h a m) (le : s ≤ l) : Keeps s P a m :=
  ⟨fun _ hi ↦ f.keep ℕ (hi.trans_le le), fun _ hi ↦ f.keep ℝ (hi.trans_le le),
    f.entry_eq ℝ, fun i _ ↦ f.entry_eq ℕ i⟩

/-- One natural table cell is specified exactly. -/
structure Stored (s q v : ℕ) (a m : Mem) : Prop where
  value : entry ℕ m q = v
  keep : Keeps s (· ≠ q) a m

abbrev NatExpr := Expr Scope.empty ℕ

def Room (s b : ℕ) (dst val : NatExpr) : Prop := 2*(s+dst.address.space val) ≤ b

theorem store_spec {dst val : NatExpr}
    (hd : Reads u a () s b dst q) (hv : Reads u a () s b val v)
    (addr : 2*q+1 ≤ b) (room : Room s b dst val) :
    (val.store s dst).Safe u b a ∧ Stored s q v a ((val.store s dst).run u a) := by
  obtain ⟨safe, f⟩ := val.store_spec dst hv.ok hd.ok (by rw [hd.eval]; exact addr) room
  rw [hd.eval, hv.eval] at f
  refine ⟨safe, (f.entry_eq ℕ q).trans (Bank.same ..), ?_⟩
  apply Keeps.trans (m := Bank.put a (2*q+1) v) _ (Keeps.frame f le_rfl)
  refine ⟨fun i _ ↦ Function.update_of_ne (show 2*i ≠ 2*q+1 by omega) _ _,
    fun _ _ ↦ rfl, fun _ ↦ rfl, ?_⟩
  intro i hi
  exact Function.update_of_ne (show 2*i+1 ≠ 2*q+1 by omega) _ _

/-- A scalar input carries its static register bound, not a bound on the value. -/
def Named (s : ℕ) (a : Mem) (i x : ℕ) : Prop := i < s ∧ slot ℕ a i = x

variable {i x : ℕ}

theorem Named.through (h : Named s a i x) (k : Keeps s P a m) : Named s m i x :=
  ⟨h.1, (k.namedN i h.1).trans h.2⟩

theorem Named.read (h : Named s a i x) : Reads u a (Γ := Scope.empty) () s b (Expr.scalar ℕ i) x :=
  ⟨h.1, h.2⟩

theorem Named.above (h : Named s a i x) : Named (s+1) a i x :=
  ⟨Nat.lt_succ_of_lt h.1, h.2⟩

end OnlineMetricMatching.PathAllocation.ArrayRows
