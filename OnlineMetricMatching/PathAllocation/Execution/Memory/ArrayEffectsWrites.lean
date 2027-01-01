module

public import OnlineMetricMatching.PathAllocation.Execution.Memory.ArrayEffectsRegions

/-!
# From individual writes to safe service calls

`Runs` packages safety of the given statement and agreement with its entry
memory. Assignment and store rules also return the exact value written.
The separate frame rules can be used directly with an existing compiler proof.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayLayout

open LocalArrays
open ArraySites (Reads)

variable {k c s t i j b : ℕ} {a m : Mem} {u : Input} {α : Type} [Bank α]

/-- Safety and memory agreement along the actual run of a statement. -/
structure Runs (u : Input) (b c : ℕ) (N R : Finset ℕ) (a : Mem) (p : Stmt) : Prop where
  safe : p.Safe u b a
  effect : Effect u.k c N R a (p.run u a)

namespace Effect

/-- Computing into a named scalar above the preserved prefix changes no table. -/
theorem of_assign {v : α} (f : Frame s t (Bank.put a (2*j) v) m)
    (hc : c ≤ j) (hj : j < s) : Effect k c ∅ ∅ a m :=
  (of_frame (Bank.frame a j v) hc).trans (of_frame f (hc.trans hj.le))

private theorem pass_ne {l : ℕ} (i j : ℕ) (hl : l < k) :
    2*(8+l)+1 ≠ 2*(base k i+j)+1 := by
  have := pass_before i (le_refl k)
  omega

private theorem table_ne {l r : ℕ} (e : l ∉ ({i} : Finset ℕ)) (hr : r < W k) (hj : j < W k) :
    2*(base k l+r)+1 ≠ 2*(base k i+j)+1 := by
  have ne : l ≠ i := fun eq ↦ e (Finset.mem_singleton.mpr eq)
  have := disjoint ne (le_refl (W k)) (le_refl (W k))
  omega

private theorem away [TableBank α] (a : Mem) (v : α) {p l : ℕ} (ne : 2*l+1 ≠ 2*p+1) :
    entry α (Bank.put a (2*p+1) v) l = entry α a l := by
  obtain ⟨hn, hr⟩ := TableBank.away a p v (2*l+1) ne
  exact Bank.congr hn hr

/-- A single natural store uses only the permission for its destination. -/
theorem of_storeN {v : ℕ} (f : Frame s t (a.putN (2*(base k i+j)+1) v) m)
    (hc : c ≤ s) (hj : j < W k) : Effect k c {i} ∅ a m := by
  refine Effect.trans ?_ (of_frame f hc)
  exact ⟨fun l _ ↦ Function.update_of_ne (show 2*l ≠ 2*(base k i+j)+1 by omega) _ _,
    fun _ _ ↦ rfl, fun _ hl ↦ away a v (pass_ne i j hl), fun _ _ ↦ rfl,
    fun _ _ e _ hr ↦ away a v (table_ne e hr hj), fun _ _ _ _ _ ↦ rfl⟩

/-- A single real store at the same offset preserves the entire natural bank of tables. -/
theorem of_storeR {v : ℝ} (f : Frame s t (a.putR (2*(base k i+j)+1) v) m)
    (hc : c ≤ s) (hj : j < W k) : Effect k c ∅ {i} a m := by
  refine Effect.trans ?_ (of_frame f hc)
  exact ⟨fun _ _ ↦ rfl,
    fun l _ ↦ Function.update_of_ne (show 2*l ≠ 2*(base k i+j)+1 by omega) _ _,
    fun _ _ ↦ rfl, fun _ hl ↦ away a v (pass_ne i j hl),
    fun _ _ _ _ _ ↦ rfl, fun _ _ e _ hr ↦ away a v (table_ne e hr hj)⟩

end Effect

namespace Runs

/-- Assign in either bank. No input bound is needed on the old scalar. -/
theorem assign [Writable α] {x : Expr Scope.empty α} {v : α} (hc : c ≤ j) (hj : j < s)
    (hx : Reads u a () s b x v) (room : 2*(s+x.extra) ≤ b) :
    Runs u b c ∅ ∅ a (x.assign s j) ∧ slot α ((x.assign s j).run u a) j = v := by
  obtain ⟨safe, f⟩ := x.assign_spec hj hx.ok room
  rw [hx.eval] at f
  exact ⟨⟨safe, Effect.of_assign f hc hj⟩, (f.keep α hj).trans (Bank.same ..)⟩

variable {q : Expr Scope.empty ℕ}

/-- Preserve any other logical cell, including siblings in the same table. -/
theorem store_away [TableBank α] {v : α} {p l : ℕ}
    (f : Frame s t (Bank.put a (2*p+1) v) m) (ne : l ≠ p) :
    entry α m l = entry α a l :=
  (f.entry_eq α l).trans (Effect.away a v (by omega))

private theorem store [Writable α] {x : Expr Scope.empty α} {v : α}
    {N R : Finset ℕ} (hi : i < 16) (hj : j < W u.k) (hb : budget u.k ≤ b)
    (hx : Reads u a () s b x v) (hq : Reads u a () s b q (base u.k i+j))
    (room : 2*(s+q.address.space x) ≤ b)
    (frame : ∀ m, Frame s (s+q.address.space x+1) (Bank.put a (2*(base u.k i+j)+1) v) m →
      Effect u.k c N R a m) :
    Runs u b c N R a (x.store s q) ∧ entry α ((x.store s q).run u a) (base u.k i+j) = v := by
  obtain ⟨safe, f⟩ := x.store_spec q hx.ok hq.ok
    (by rw [hq.eval]; exact address_le hb hi hj) room
  rw [hx.eval, hq.eval] at f
  exact ⟨⟨safe, frame _ f⟩, (f.entry_eq α _).trans (Bank.same ..)⟩

/-- The destination expression may compute the index in any way. -/
theorem storeN {x : Expr Scope.empty ℕ} {v : ℕ} (hc : c ≤ s)
    (hi : i < 16) (hj : j < W u.k) (hb : budget u.k ≤ b)
    (hx : Reads u a () s b x v) (hq : Reads u a () s b q (base u.k i+j))
    (room : 2*(s+q.address.space x) ≤ b) :
    Runs u b c {i} ∅ a (x.store s q) ∧ entry ℕ ((x.store s q).run u a) (base u.k i+j) = v :=
  store hi hj hb hx hq room fun _ f ↦ Effect.of_storeN f hc hj

/-- A real write leaves the natural counterpart available for the next statement. -/
theorem storeR {x : Expr Scope.empty ℝ} {v : ℝ} (hc : c ≤ s)
    (hi : i < 16) (hj : j < W u.k) (hb : budget u.k ≤ b)
    (hx : Reads u a () s b x v) (hq : Reads u a () s b q (base u.k i+j))
    (room : 2*(s+q.address.space x) ≤ b) :
    Runs u b c ∅ {i} a (x.store s q) ∧ entry ℝ ((x.store s q).run u a) (base u.k i+j) = v :=
  store hi hj hb hx hq room fun _ f ↦ Effect.of_storeR f hc hj

end Runs

end OnlineMetricMatching.PathAllocation.ArrayLayout
