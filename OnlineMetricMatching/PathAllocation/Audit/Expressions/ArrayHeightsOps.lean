module

public import OnlineMetricMatching.PathAllocation.Audit.Expressions.ArrayHeightsCore

/-!
# Scalar and branching height rules

Each rule in `Tame` follows one expression constructor. `TameAt.pair`
retains the two separate bounds for binary operations. A branch needs
source bounds only on the selected arm.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.LocalArrays

open RunningTime.RAM

open Heights
variable {Γ : Scope} [ScopeHeight Γ] {α β : Type}
  [Bank α] [ValueHeight α] [Bank β] [ValueHeight β]

namespace Tame

/-- Reading a local or named slot copies an already bounded value. -/
theorem readAt {i : Γ.Loc → ℕ} {f : Mem → Γ.Val → α} {P : ℕ → Prop}
    {valid : ∀ {a : Mem} {v s p t m}, Ready (Γ := Γ) a v s p t m → P s →
      i p < t ∧ slot α m (i p) = f a v}
    (small : ∀ {L s a v}, P s → Original L s a → ScopeHeight.fits (Γ := Γ) L v →
      ValueHeight.fits L (f a v)) : Tame (Expr.readAt i f P valid) := by
  refine ⟨_, Poly.input, ?_⟩
  intro L b u a v s loc t m _ _ r ok _ orig ctx _
  have val := small ok orig ctx
  refine ⟨val, ValueHeight.copy ?_⟩
  change ValueHeight.fits L (slot α m (i loc))
  rwa [(valid r ok).2]

theorem scalar (i : ℕ) : Tame (Expr.scalar (Γ := Γ) ℕ i) := by
  apply readAt
  · exact fun r h ↦ ⟨h.trans_le r.le, r.base.choose_spec.keep ℕ h⟩
  exact fun _ _ _ ↦ trivial

theorem index (α : Type) [Bank α] [ValueHeight α] : Tame (Expr.index (Γ := Γ) α) := by
  apply readAt
  · exact fun r _ ↦ ⟨r.locals.2.1, r.locals.2.2.2.1⟩
  intros
  trivial

theorem acc (α : Type) [Bank α] [ValueHeight α] : Tame (Expr.acc (Γ := Γ) α) := by
  apply readAt
  · exact fun r _ ↦ ⟨r.locals.2.2.1, r.locals.2.2.2.2⟩
  exact fun _ _ h ↦ h.2

theorem idx : Tame (Expr.idx (Γ := Γ)) := by
  apply readAt
  · exact fun r _ ↦ r.locals.2
  intros
  trivial

theorem lift {x : Expr Γ α} (h : Tame x) (β : Type) [Bank β] [ValueHeight β] :
    Tame (x.lift β) := by
  obtain ⟨p, hp, g⟩ := h
  refine ⟨p, hp, ?_⟩
  intro L b u a v s loc t m hb le r ok room orig ctx src
  exact g hb le ⟨r.le, r.base, r.locals.1⟩ ok room orig ctx.1 src

theorem outer {x : Expr Γ α} (h : Tame x) : Tame x.outer := by
  obtain ⟨p, hp, g⟩ := h
  refine ⟨p, hp, ?_⟩
  intro L b u a v s loc t m hb le r ok room orig ctx src
  exact g hb le ⟨r.le, r.base, r.locals.1⟩ ok room orig ctx src

theorem summand {x : Expr Γ.indexed α} (h : Tame x) : Tame x.summand := by
  obtain ⟨p, hp, g⟩ := h
  refine ⟨p, hp, ?_⟩
  intro L b u a v s loc t m hb le r ok room orig ctx src
  exact g hb le ⟨r.le, r.base, r.locals.1, r.locals.2.1, r.locals.2.2.2.1⟩ ok room orig ctx.1 src

theorem atom {e : N} {f : Input → ℕ} {P : ℕ → Prop}
    {val : ∀ u m, e.eval u m = f u} {valid : ∀ u m b, P b → e.Valid u b m} :
    Tame (Expr.atom (Γ := Γ) e f P val valid) := by
  refine ⟨_, Poly.input, ?_⟩
  intro L b u a v s loc t m _ _ _ _ _ _ _ _
  exact ⟨trivial, by simp only [Expr.atom, Stmt.checks]; trivial⟩

theorem lit (j : ℕ) : Tame (Expr.lit (Γ := Γ) j) := by apply atom
theorem k : Tame (Expr.k (Γ := Γ)) := by apply atom
theorem m : Tame (Expr.m (Γ := Γ)) := by apply atom
theorem n : Tame (Expr.n (Γ := Γ)) := by apply atom

/-- For a postprocessing instruction the pre-state contains the computed index. -/
theorem mapSlot {x : Expr Γ ℕ} {f : Input → ℕ → α} {P : Input → ℕ → ℕ → Prop}
    {c : ℕ → Stmt}
    {step : ∀ u b t a, 2*t ≤ b → P u (a.nat (2*t)) b →
      Result u b t (t+1) a (f u (a.nat (2*t))) (c t)}
    (h : Tame x) (last : ∀ L u m t, (c t).checks (sources L) u m →
      ValueHeight.fits L (f u (m.nat (2*t))) ∧ (c t).checks (writes L) u m) :
    Tame (x.mapSlot f P c step) := by
  obtain ⟨p, hp, g⟩ := h
  refine ⟨_, hp.add Poly.input, ?_⟩
  intro L b u a v s loc t z hb le r ok room orig ctx src
  simp only [Expr.mapSlot, Stmt.checks] at src ⊢
  have first := g hb le r ok.1 room orig ctx src.1
  obtain ⟨val, w⟩ := last L u _ t src.2
  have eq : ((x.code loc t).run u z).nat (2*t) = x.eval u a v := (x.spec r ok.1 room).value
  rw [eq] at val
  exact ⟨ValueHeight.mono val (Nat.le_add_left ..),
    writes_mono first.2 (Nat.le_add_right ..), writes_mono w (Nat.le_add_left ..)⟩

variable {x : Expr Γ ℕ}

theorem request (h : Tame x) : Tame x.request := by
  apply mapSlot h
  intro L u z t src
  simp only [Stmt.checks] at ⊢
  exact ⟨trivial, trivial⟩

theorem succ (h : Tame x) : Tame x.succ := by
  apply mapSlot h
  intro L u z t src
  simp only [Stmt.checks] at ⊢
  exact ⟨trivial, trivial⟩

theorem pred (h : Tame x) : Tame x.pred := by
  apply mapSlot h
  intro L u z t src
  simp only [Stmt.checks] at ⊢
  exact ⟨trivial, trivial⟩

theorem cast (h : Tame x) : Tame x.cast := by
  apply mapSlot h
  intro L u z t src
  simp only [Stmt.checks] at src ⊢
  exact ⟨src, src⟩

theorem metric (h : Tame x) : Tame x.metric := by
  apply mapSlot h
  intro L u z t src
  simp only [Stmt.checks] at src ⊢
  exact ⟨src, src⟩

theorem cache (h : Tame x) : Tame x.cache := by
  apply mapSlot h
  intro L u z t src
  simp only [Stmt.checks] at src ⊢
  exact ⟨src, src⟩

/-- The address calculation may write reals too. The final read is from
an odd cell, hence unchanged by that calculation or any prior scratch use. -/
theorem readOdd (h : Tame x) (α : Type) [Bank α] [ValueHeight α] :
    Tame (Expr.readOdd α x) := by
  obtain ⟨p, hp, g⟩ := h
  refine ⟨_, hp.add Poly.input, ?_⟩
  intro L b u a v s loc t z hb le r ok room orig ctx src
  simp only [Expr.readOdd, Stmt.checks] at src ⊢
  have first := g hb le r ok.1 room orig ctx src.1
  have spec := x.spec r ok.1 room
  have eq : ((x.code loc t).run u z).nat (2*t) = x.eval u a v := spec.value
  obtain ⟨i, hi⟩ := ok.2.2
  obtain ⟨l, f⟩ := (r.next le_rfl spec.frame).base
  obtain ⟨hn, hr⟩ := f (2*i+1) (by intros; omega)
  have val : ValueHeight.fits (p L+L) (Bank.get (α := α) a (2*i+1)) :=
    ValueHeight.mono (ValueHeight.table orig) (Nat.le_add_left ..)
  rw [hi]
  refine ⟨val, writes_mono first.2 (Nat.le_add_right ..), ValueHeight.copy ?_⟩
  rwa [Addr.get, eq, hi, Bank.congr hn hr]

end Tame

/-- Evaluate both operands with their individual bounds in shared scratch. -/
theorem TameAt.pair {x : Expr Γ α} {y : Expr Γ β} {p q : ℕ → ℕ}
    (hx : TameAt x p) (hy : TameAt y q) {L b u a v s loc t z}
    (hb : 1 ≤ b) (le : b ≤ L) (r : Ready (Γ := Γ) a v s loc t z)
    (ox : x.ok u a v s b) (oy : y.ok u a v s b) (room : 2*(t+x.space y) ≤ b)
    (orig : Original L s a) (ctx : ScopeHeight.fits (Γ := Γ) L v)
    (src : (x.pair y loc t).checks (sources L) u z) :
    ValueHeight.fits (p L) (x.eval u a v) ∧ ValueHeight.fits (q L) (y.eval u a v) ∧
    (x.pair y loc t).checks (writes (p L+q L)) u z := by
  unfold Expr.space at room
  rw [Expr.pair, seq] at src ⊢
  have first := hx hb le r ox (by omega) orig ctx src.1
  have f := (x.spec r ox (by omega)).frame
  have next := hy hb le (r.next (t' := t+1) (by omega) f) oy (by omega) orig ctx src.2
  exact ⟨first.1, next.1, writes_mono first.2 (Nat.le_add_right ..),
    writes_mono next.2 (Nat.le_add_left ..)⟩

/-- Both operands and the field operation fit the sum of the bounds plus one. -/
theorem Tame.bin {x y : Expr Γ ℝ} (op : FieldOp) (hx : Tame x) (hy : Tame y) :
    Tame (Expr.bin op x y) := by
  obtain ⟨p, hp, fx⟩ := hx
  obtain ⟨q, hq, fy⟩ := hy
  refine ⟨_, (hp.add hq).add (Poly.const 1), ?_⟩
  intro L b u a v s loc t z hb le r ok room orig ctx src
  simp only [Expr.bin, Stmt.checks] at src ⊢
  obtain ⟨vx, vy, w⟩ := fx.pair fy hb le r ok.1 ok.2.1 room orig ctx src.1
  have val := Heights.field op vx vy ok.2.2
  obtain ⟨_, _, ex, ey⟩ := x.pair_spec y r ok.1 ok.2.1 le_rfl room
  refine ⟨val, writes_mono w (Nat.le_succ _), ?_⟩
  rw [← ex, ← ey] at val
  exact val

/-- A lazy branch inherits the bounds for the comparison and the chosen arm. -/
theorem Tame.ifLE [LE α] [DecidableLE α] [Expr.Compare α] {x y : Expr Γ α}
    {yes no : Expr Γ β} (hx : Tame x) (hy : Tame y) (ht : Tame yes) (hf : Tame no) :
    Tame (Expr.ifLE x y yes no) := by
  obtain ⟨p, hp, fx⟩ := hx
  obtain ⟨q, hq, fy⟩ := hy
  obtain ⟨d, hd, ft⟩ := ht
  obtain ⟨e, he, ff⟩ := hf
  refine ⟨_, (hp.add hq).add (hd.add he), ?_⟩
  intro L b u a v s loc t z hb le r ok room orig ctx src
  simp only [Expr.ifLE, Stmt.checks] at src ⊢
  change 2*(t+max (x.space y) (max yes.extra no.extra)) ≤ b at room
  have budget : 2*(t+x.space y) ≤ b := by omega
  have w := (fx.pair fy hb le r ok.1 ok.2.1 budget orig ctx src.1).2.2
  obtain ⟨_, f, ex, ey⟩ := x.pair_spec y r ok.1 ok.2.1 le_rfl budget
  have test : (Expr.Compare.test α (2*t) (2*(t+1))).holds ((x.pair y loc t).run u z) ↔
      x.eval u a v ≤ y.eval u a v := by
    rw [Expr.Compare.holds, ← ex, ← ey]
    rfl
  have next := r.next le_rfl f
  by_cases g : x.eval u a v ≤ y.eval u a v
  · have h := ft hb le next (ok.2.2.1 g) (by omega) orig ctx (src.2.2.1 (test.mpr g))
    rw [ite_eq_left g]
    exact ⟨ValueHeight.mono h.1 (by omega), writes_mono w (by omega), trivial,
      fun _ ↦ writes_mono h.2 (by omega), fun hn ↦ (hn (test.mpr g)).elim⟩
  have h := ff hb le next (ok.2.2.2 g) (by omega) orig ctx (src.2.2.2 (mt test.mp g))
  rw [ite_eq_right g]
  exact ⟨ValueHeight.mono h.1 (by omega), writes_mono w (by omega), trivial,
    fun hn ↦ (g (test.mp hn)).elim, fun _ ↦ writes_mono h.2 (by omega)⟩

end OnlineMetricMatching.PathAllocation.LocalArrays
