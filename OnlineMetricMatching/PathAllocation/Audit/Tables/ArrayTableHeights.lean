module

public import OnlineMetricMatching.PathAllocation.Audit.Tables.ArrayTableHeightsCore

/-!
# Composing polynomial write bounds for local programs

`Regular.seq`, `Regular.branch` and `Regular.loop` use the same input height
for each executed component. `CodeTame.result_bound` also controls the value
in the output slot, so the final copy of a store has a bound even when its
destination is outside the table. `Regular.fill` combines the rules.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.LocalArrays

open RunningTime.RAM

variable {c d : Stmt} {u : Input} {a : Mem} {b L : ℕ}

theorem Addr.Valid.mono {i : Addr} (h : i.Valid b a) (le : b ≤ L) : i.Valid L a := by
  cases i with
  | direct => exact le_trans h le
  | indirect => exact ⟨h.1.trans le, h.2.trans le⟩

/-- Increasing the address and count ceiling preserves safety on the same path. -/
theorem Stmt.Safe.mono (h : c.Safe u b a) (le : b ≤ L) : c.Safe u L a := by
  rw [← Stmt.checks_bounds] at h ⊢
  refine Heights.weaken ?_ ?_ ?_ ?_ h
  · rintro m dst e ⟨hd, he⟩
    refine ⟨hd.mono le, ?_⟩
    cases e with
    | lit | succ | pred => exact le_trans he le
    | read => exact he.mono le
    | size | copies | rows => trivial
    | request => exact ⟨he.1.trans le, he.2.1.trans le, he.2.2⟩
  · rintro m dst e ⟨hd, he⟩
    refine ⟨hd.mono le, ?_⟩
    cases e with
    | read => exact he.mono le
    | cast => exact le_trans he le
    | bin | metric | cache => exact ⟨he.1.trans le, he.2.1.trans le, he.2.2⟩
  · intro m g hg
    cases g <;> exact ⟨hg.1.trans le, hg.2.trans le⟩
  intro m i hi
  exact ⟨hi.1.trans le, hi.2.trans le⟩

/-- Substitute a polynomial bound for the argument of a height estimate. -/
theorem Heights.comp_poly {p q : ℕ → ℕ} (hp : Poly p) (hq : Poly q) :
    Poly (fun L ↦ p (q L)) := by
  obtain ⟨A, d, bound⟩ := hp
  exact ((Poly.const A).mul (Poly.pow d (hq.add (Poly.const 1)))).mono
    (fun L ↦ bound (q L))

namespace Regular

/-- Natural assignments do not write to the real bank. -/
theorem setN (dst : Addr) (e : N) : Regular (.setN dst e) := by
  refine ⟨_, Poly.input, ?_⟩
  intro u a L _ _ _ _ _
  rw [Stmt.checks]
  trivial

/-- The second statement receives the same table bound at the intermediate state. -/
theorem seq (hc : Regular c) (hd : Regular d) : Regular (c.seq d) := by
  obtain ⟨p, hp, fc⟩ := hc
  obtain ⟨q, hq, fd⟩ := hd
  refine ⟨_, hp.add hq, ?_⟩
  intro u a L pos safe orig src tab
  rw [Stmt.Safe] at safe
  rw [Stmt.checks] at src tab ⊢
  exact ⟨Heights.writes_mono (fc pos safe.1 orig src.1 tab.1) (Nat.le_add_right ..),
    Heights.writes_mono (fd pos safe.2 (orig.run tab.1) src.2 tab.2) (Nat.le_add_left ..)⟩

/-- Only the branch selected in the actual pre-state is checked. -/
theorem branch (g : Guard) (hc : Regular c) (hd : Regular d) :
    Regular (.branch g c d) := by
  obtain ⟨p, hp, fc⟩ := hc
  obtain ⟨q, hq, fd⟩ := hd
  refine ⟨_, hp.add hq, ?_⟩
  intro u a L pos safe orig src tab
  rw [Stmt.Safe] at safe
  rw [Stmt.checks] at src tab ⊢
  exact ⟨trivial, fun h ↦ Heights.writes_mono
      (fc pos (safe.2.1 h) orig (src.2.1 h) (tab.2.1 h)) (Nat.le_add_right ..),
    fun h ↦ Heights.writes_mono
      (fd pos (safe.2.2 h) orig (src.2.2 h) (tab.2.2 h)) (Nat.le_add_left ..)⟩

/-- No iteration of the body's polynomial is needed. Each prefix retains
the original table bound, even when the body changes the count cell. -/
theorem loop (i : ℕ) (hc : Regular c) : Regular (.loop i c) := by
  obtain ⟨p, hp, fc⟩ := hc
  refine ⟨p, hp, ?_⟩
  intro u a L pos safe orig src tab
  rw [Stmt.Safe] at safe
  rw [Stmt.checks] at src tab ⊢
  have inv := Heights.table_prefix (c := c) (u := u) (i := a.nat i) orig
    (fun j hj init ↦ init.run (tab.2 j hj))
  exact ⟨trivial, fun j hj ↦ fc pos (safe.2.2 j hj) (inv j hj.le) (src.2 j hj) (tab.2 j hj)⟩

end Regular

variable {α : Type} [Bank α] [ValueHeight α] {x : Expr Scope.empty α} {s t : ℕ}

/-- A closed expression started at any fixed slot above its named inputs
bounds all writes and the actual output slot. Allow for the fixed extra space
of the recoverable witness by translating the input polynomial's argument. -/
theorem CodeTame.result_bound (hx : CodeTame s x) (ht : s ≤ t) :
    ∃ p, Poly p ∧ ∀ {u a L}, 1 ≤ L → (x.code () t).Safe u L a →
      Heights.Original L 0 a → (x.code () t).checks (Heights.sources L) u a →
      (x.code () t).checks (Heights.writes (p L)) u a ∧
      ValueHeight.fits (p L) (slot α ((x.code () t).run u a) t) := by
  obtain ⟨y, eq, ⟨p, hp, tame⟩, recover⟩ := hx
  let pad := 2*(t+y.extra)
  refine ⟨fun L ↦ p (L+pad), ?_, ?_⟩
  · exact Heights.comp_poly hp (Poly.input.add (Poly.const pad))
  intro u a L pos safe orig src
  rw [eq () t] at safe src ⊢
  have ready : Ready (Γ := Scope.empty) a () s () t a :=
    ⟨ht, ⟨s, Frame.refl s s a⟩, trivial⟩
  have le := Nat.le_add_right L pad
  have room : 2*(t+y.extra) ≤ L+pad := Nat.le_add_left ..
  have ok := recover ready room (safe.mono le)
  have small : Heights.Original (L+pad) s a := ⟨(orig.mono le).table⟩
  obtain ⟨val, writes⟩ := tame (pos.trans le) le_rfl ready ok room small trivial
    (Heights.sources_mono src le)
  rw [(y.spec ready ok room).value]
  exact ⟨writes, val⟩

namespace Regular

/-- Start evaluation above the named scalar interval, with unrestricted scratch. -/
theorem code_at (hx : CodeTame s x) (ht : s ≤ t) : Regular (x.code () t) := by
  obtain ⟨p, hp, h⟩ := hx.result_bound ht
  exact ⟨p, hp, fun pos safe orig src _ ↦ (h pos safe orig src).1⟩

theorem code (hx : CodeTame s x) : Regular (x.code () s) :=
  code_at hx le_rfl

/-- Copy the computed result to any address. The source slot bound covers
the copy even if the table policy makes no demand on its destination. -/
theorem copyResult (hx : CodeTame s x) (ht : s ≤ t) (dst : Addr) :
    Regular (.seq (x.code () t) (Bank.copy α dst (.direct (2*t)))) := by
  obtain ⟨p, hp, h⟩ := hx.result_bound ht
  refine ⟨p, hp, ?_⟩
  intro u a L pos safe orig src _
  rw [Stmt.Safe] at safe
  rw [Stmt.checks] at src ⊢
  obtain ⟨writes, val⟩ := h pos safe.1 orig src.1
  exact ⟨writes, ValueHeight.copy val⟩

/-- Assignment in either bank. -/
theorem assign (hx : CodeTame s x) (i : ℕ) : Regular (x.assign s i) :=
  copyResult hx le_rfl (.direct (2*i))

/-- Reassociate sequential code without changing its checks or intermediate states. -/
theorem seq_assoc {e : Stmt} : Regular ((c.seq d).seq e) ↔ Regular (c.seq (d.seq e)) := by
  simp only [Regular, Stmt.Safe, Stmt.checks, Stmt.run, and_assoc]

/-- The address calculation and value calculation use successive frontiers.
Only the odd cells of the intermediate state carry a height requirement. -/
theorem store {i : Expr Scope.empty ℕ} (hi : CodeTame s i.address) (hx : CodeTame s x) :
    Regular (x.store s i) := by
  exact seq_assoc.mpr ((code hi).seq (copyResult hx (Nat.le_succ s) (.indirect (2*s))))

/-- Counted traversal with a natural index. -/
theorem traverse {count : Expr Scope.empty ℕ} (hc : CodeTame s count)
    (i : ℕ) (body : Regular c) : Regular (count.traverse s i c) :=
  (code hc).seq ((setN _ _).seq (loop _ (body.seq (setN _ _))))

/-- A pointwise fill, with the actual table-write bound supplied at use time. -/
theorem fill {base count : Expr Scope.empty ℕ} {i : ℕ}
    (hc : CodeTame s count) (hi : CodeTame s (base.offset i).address) (hx : CodeTame s x) :
    Regular (Expr.fill base count x s i) :=
  traverse hc i (store hi hx)

/-- Supply the source checks from natural growth and bounds on accessible
metric and cache entries. Only the initial odd real cells need be bounded. -/
theorem writes_of_inputs (h : Regular c) :
    ∃ p, Poly p ∧ ∀ {u a L}, 1 ≤ L → c.Safe u L a → Heights.Original L 0 a →
      u.NatBound L → a.NatBound L → (∀ j < u.m * u.m, Fits L (u.metric j)) →
      (∀ j < (u.k+1)^29, Fits L (u.cache j)) → c.checks (Heights.tables L) u a →
      c.checks (ScalarChecks.writes (p L)) u a := by
  obtain ⟨p, hp, run⟩ := h
  refine ⟨_, Heights.comp_poly hp (c.height_poly Poly.input), ?_⟩
  intro u a L pos safe orig hu ha hm hk tab
  have le : L ≤ c.height L := Nat.le_add_right ..
  have src := sources safe le_rfl hu ha hm hk
  rw [← Heights.sources_eq] at src
  exact run (pos.trans le) (safe.mono le) (orig.mono le) src (Heights.tables_mono tab le)

end Regular

end OnlineMetricMatching.PathAllocation.LocalArrays
