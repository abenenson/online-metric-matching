module

public import OnlineMetricMatching.PathAllocation.Execution.Expressions.ArrayExpr
public import OnlineMetricMatching.PathAllocation.Audit.Scalars.UpdateBitsRegisters

/-!
# Scalar bounds along local array executions

Only a successor can raise the maximum natural value above the input and
literal bounds. `naturals` controls the bank throughout a safe execution,
and `sources` applies this to casts alongside metric and cache loads.
Neither result assumes a bound on the real bank.

Conversely, `reads` propagates any certified write bound from bounded
real memory to all real operands and comparisons. `temporaries` accounts
for unreduced integer fields without pricing integer arithmetic.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.LocalArrays

open RunningTime.RAM

/-- Input sizes and the part of the request array that can be read. -/
def Input.NatBound (u : Input) (L : ℕ) : Prop :=
  u.k ≤ L ∧ u.m ≤ L ∧ u.n ≤ L ∧ ∀ j < u.n, u.request j ≤ L

/-- The natural bank, including cells that are never used as addresses. -/
def Mem.NatBound (a : Mem) (L : ℕ) : Prop := ∀ i, a.nat i ≤ L

/-- Upper bound on the number of executed successors when counts are at most L. -/
def Stmt.growth (L : ℕ) : Stmt → ℕ
  | .setN _ (.succ _) => 1
  | .setN _ _ | .setR _ _ => 0
  | .seq c d | .branch _ c d => c.growth L + d.growth L
  | .loop _ c => L * c.growth L

/-- The same numerical bound suffices as a bit budget for every cast. -/
def Stmt.height (c : Stmt) (L : ℕ) := L + c.growth L

/-- Polynomial even after substituting a polynomial input bound. -/
theorem Stmt.height_poly (c : Stmt) {L : ℕ → ℕ} (hL : Poly L) :
    Poly (fun k ↦ c.height (L k)) := by
  apply hL.add
  induction c with
  | setN _ e => cases e <;> exact Poly.const _
  | setR => exact Poly.const _
  | seq _ _ ih jh | branch _ _ _ ih jh => exact ih.add jh
  | loop _ _ ih => exact hL.mul ih

/-- All pre-state natural cells and each computed natural result. -/
def ScalarChecks.naturals (h : ℕ) : ScalarChecks where
  nat u m _ e := m.NatBound h ∧ e.eval u m ≤ h
  real _ m _ _ := m.NatBound h
  branch _ m _ := m.NatBound h
  loop _ m _ := m.NatBound h

/-- External real inputs and conversions, independently of arithmetic results. -/
def ScalarChecks.sources (h : ℕ) : ScalarChecks where
  nat _ _ _ _ := True
  real u m _ e := match e with
    | .metric i => Fits h (u.metric (m.nat i))
    | .cache i => Fits h (u.cache (m.nat i))
    | .cast i => Fits h (m.nat i : ℝ)
    | _ => True
  branch _ _ _ := True
  loop _ _ _ := True

variable {u : Input} {a : Mem} {b L H t : ℕ} {c : Stmt}

private theorem eval_le (hu : u.NatBound L) (hb : b ≤ L) (ht : L ≤ t)
    (ha : a.NatBound t) (d : Addr) (e : N) (he : e.Valid u b a) :
    e.eval u a ≤ t + (Stmt.setN d e).growth L := by
  obtain ⟨hk, hm, hn, hr⟩ := hu
  cases e with
  | lit => exact (le_trans he hb).trans ht
  | read src => exact ha (src.get a)
  | succ i => exact Nat.succ_le_succ (ha i)
  | pred i => exact (Nat.sub_le _ _).trans (ha i)
  | size => exact hk.trans ht
  | copies => exact hm.trans ht
  | rows => exact hn.trans ht
  | request i => exact (hr _ he.2.2).trans ht

/-- Keep a running budget t for the postcondition and a common ceiling H
for all callbacks. This lets both source and natural checks use one induction. -/
private theorem propagate (hu : u.NatBound L) (hb : b ≤ L) (P : ScalarChecks)
    (pn : ∀ m d e, m.NatBound H → e.eval u m ≤ H → P.nat u m d e)
    (pr : ∀ m d e, m.NatBound H → e.Valid u b m → P.real u m d e)
    (pg : ∀ m g, m.NatBound H → P.branch u m g)
    (pl : ∀ m i, m.NatBound H → P.loop u m i)
    (hc : c.Safe u b a) (ht : L ≤ t) (ha : a.NatBound t) (room : t + c.growth L ≤ H) :
    (c.run u a).NatBound (t + c.growth L) ∧ c.checks P u a := by
  induction c generalizing a t with
  | setN d e =>
    rw [Stmt.Safe] at hc
    have he := eval_le hu hb ht ha d e hc.2
    rw [Stmt.run, Stmt.checks]
    refine ⟨?_, pn _ _ _ (fun i ↦ (ha i).trans (by omega)) (he.trans room)⟩
    intro i
    simp only [Mem.putN, Function.update_apply]
    split
    · exact he
    · exact (ha i).trans (Nat.le_add_right _ _)
  | setR d e =>
    rw [Stmt.Safe] at hc
    rw [Stmt.run, Stmt.checks]
    exact ⟨ha, pr _ _ _ (fun i ↦ (ha i).trans room) hc.2⟩
  | seq c d ih jh =>
    rw [Stmt.Safe] at hc
    rw [Stmt.growth, ← Nat.add_assoc] at room
    rw [Stmt.run, Stmt.growth, ← Nat.add_assoc, Stmt.checks]
    obtain ⟨mid, h₁⟩ := ih hc.1 ht ha (by omega)
    obtain ⟨last, h₂⟩ := jh hc.2 (by omega) mid room
    exact ⟨last, h₁, h₂⟩
  | branch g c d ih jh =>
    rw [Stmt.Safe] at hc
    rw [Stmt.growth] at room
    rw [Stmt.run, Stmt.growth, Stmt.checks]
    have test := pg a g (fun i ↦ (ha i).trans (by omega))
    split
    · rename_i h
      obtain ⟨last, path⟩ := ih (hc.2.1 h) ht ha (by omega)
      exact ⟨fun i ↦ (last i).trans (by omega), test, fun _ ↦ path, fun hn ↦ (hn h).elim⟩
    · rename_i h
      obtain ⟨last, path⟩ := jh (hc.2.2 h) ht ha (by omega)
      exact ⟨fun i ↦ (last i).trans (by omega), test, fun hp ↦ (h hp).elim, fun _ ↦ path⟩
  | loop i c ih =>
    rw [Stmt.Safe] at hc
    rw [Stmt.growth] at room
    rw [Stmt.run, Stmt.growth, Stmt.checks]
    have bound (j) (hj : j ≤ a.nat i) :
        t + j * c.growth L ≤ t + L * c.growth L :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (hj.trans (hc.2.1.trans hb))) _
    have step (j) (hj : j < a.nat i)
        (m : ((c.run u)^[j] a).NatBound (t + j * c.growth L)) :=
      ih (hc.2.2 j hj) (t := t + j * c.growth L) (by omega) m
        (by rw [Nat.add_assoc, ← Nat.succ_mul]; exact (bound _ hj).trans room)
    have inv (j) (hj : j ≤ a.nat i) :
        ((c.run u)^[j] a).NatBound (t + j * c.growth L) := by
      induction j with
      | zero => simpa using ha
      | succ j hj' =>
        rw [Function.iterate_succ_apply', Nat.succ_mul, ← Nat.add_assoc]
        exact (step j hj (hj' (by omega))).1
    exact ⟨fun k ↦ (inv _ le_rfl k).trans (bound _ le_rfl),
      pl _ _ (fun k ↦ (ha k).trans (by omega)), fun j hj ↦ (step j hj (inv j hj.le)).2⟩

/-- Natural cells at termination and at every executed instruction. -/
theorem naturals (hc : c.Safe u b a) (hb : b ≤ L) (hu : u.NatBound L) (ha : a.NatBound L) :
    (c.run u a).NatBound (c.height L) ∧ c.checks (.naturals (c.height L)) u a :=
  propagate hu hb _ (fun _ _ _ hm he ↦ ⟨hm, he⟩) (fun _ _ _ hm _ ↦ hm)
    (fun _ _ hm ↦ hm) (fun _ _ hm ↦ hm) hc le_rfl ha le_rfl

/-- Only in-range metric and cache entries are needed. Initial real cells are arbitrary. -/
theorem sources (hc : c.Safe u b a) (hb : b ≤ L) (hu : u.NatBound L) (ha : a.NatBound L)
    (hm : ∀ j < u.m * u.m, Fits L (u.metric j))
    (hk : ∀ j < (u.k + 1) ^ 29, Fits L (u.cache j)) :
    c.checks (.sources (c.height L)) u a := by
  refine (propagate hu hb (.sources (c.height L)) (fun _ _ _ _ _ ↦ trivial) ?_
    (fun _ _ _ ↦ trivial) (fun _ _ _ ↦ trivial) hc le_rfl ha le_rfl).2
  intro m d e h he
  cases e with
  | read | bin => trivial
  | cast i => exact UpdateBits.natFits (h i)
  | metric i => exact (hm _ he.2.2).mono (Nat.le_add_right _ _)
  | cache i => exact (hk _ he.2.2).mono (Nat.le_add_right _ _)

/-- Integer fields for two operands, all four operations before reduction,
and the comparison test. For division, a negative denominator may be
normalized by negating both fields without changing the magnitude bounds.
The division identity uses total division. Safety excludes a zero divisor. -/
def Temporaries (h : ℕ) (x y : ℝ) : Prop :=
  ∃ a d c v : ℤ, 0 < d ∧ 0 < v ∧
    |a| ≤ 2^h ∧ d ≤ 2^h ∧ |c| ≤ 2^h ∧ v ≤ 2^h ∧
    x = (a : ℝ) / d ∧ y = (c : ℝ) / v ∧
    |a*v| ≤ 2^(h+h) ∧ |d*c| ≤ 2^(h+h) ∧ |d*v| ≤ 2^(h+h) ∧ |a*c| ≤ 2^(h+h) ∧
    |a*v + d*c| ≤ 2^(h+h+1) ∧ |a*v - d*c| ≤ 2^(h+h+1) ∧
    (x ≤ y ↔ a*v ≤ d*c) ∧
    x + y = ((a*v + d*c : ℤ) : ℝ) / (d*v : ℤ) ∧
    x - y = ((a*v - d*c : ℤ) : ℝ) / (d*v : ℤ) ∧
    x * y = ((a*c : ℤ) : ℝ) / (d*v : ℤ) ∧
    x / y = ((a*v : ℤ) : ℝ) / (d*c : ℤ) ∧
    (y ≠ 0 → d*c ≠ 0)

/-- At most twice the input exponent plus one carry bit. -/
theorem temporaries {x y : ℝ} (hx : Fits H x) (hy : Fits H y) : Temporaries H x y := by
  obtain ⟨a, d, hd, ha, hd', rfl⟩ := hx
  obtain ⟨c, v, hv, hc, hv', rfl⟩ := hy
  have hd₁ : |d| ≤ 2^H := by rwa [abs_of_pos hd]
  have hv₁ : |v| ≤ 2^H := by rwa [abs_of_pos hv]
  obtain ⟨hav, hdc, hdv, hsum⟩ := UpdateBits.temporary ha hd₁ hc hv₁
  have hac := (UpdateBits.temporary ha hd₁ hv₁ hc).1
  have hsub := (UpdateBits.temporary ha hd₁ (by simpa using hc : |-c| ≤ 2^H) hv₁).2.2.2
  refine ⟨a, d, c, v, hd, hv, ha, hd', hc, hv', rfl, rfl, hav, hdc, hdv, hac,
    hsum, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [mul_neg, sub_eq_add_neg] using hsub
  · rw [div_le_div_iff₀ (by positivity) (by positivity), mul_comm (c : ℝ)]
    norm_cast
  · push_cast
    exact div_add_div _ _ (by positivity) (by positivity)
  · push_cast
    exact div_sub_div _ _ (by positivity) (by positivity)
  · push_cast
    rw [div_mul_div_comm]
  · push_cast
    rw [div_div_eq_mul_div, div_mul_eq_mul_div, div_div]
  · intro h
    exact mul_ne_zero hd.ne' (fun e ↦ h (by simp [e]))

/-- Every real cell admits a bounded rational representation. -/
def Mem.RealBound (m : Mem) (h : ℕ) : Prop := ∀ i, Fits h (m.real i)

/-- A check on results only, including copies, casts and external loads. -/
def ScalarChecks.writes (h : ℕ) : ScalarChecks where
  nat _ _ _ _ := True
  real u m _ e := Fits h (e.eval u m)
  branch _ _ _ := True
  loop _ _ _ := True

/-- All real pre-states, including indirect reads, together with the result
and the integer temporaries for each field operation or real guard. -/
def ScalarChecks.reads (h : ℕ) : ScalarChecks where
  nat _ m _ _ := m.RealBound h
  real u m _ e := m.RealBound h ∧ Fits h (e.eval u m) ∧ match e with
    | .bin _ i j => Temporaries h (m.real i) (m.real j)
    | _ => True
  branch _ m g := m.RealBound h ∧ match g with
    | .realLE i j => Temporaries h (m.real i) (m.real j)
    | _ => True
  loop _ m _ := m.RealBound h

/-- Bounded writes suffice along the actual path. Even for a loop whose body
changes the count cell, only the iterations executed by `run` are needed. -/
theorem reads (ha : a.RealBound H) (hw : c.checks (.writes H) u a) :
    (c.run u a).RealBound H ∧ c.checks (.reads H) u a := by
  induction c generalizing a with
  | setN => rw [Stmt.run, Stmt.checks]; exact ⟨ha, ha⟩
  | setR d e =>
    rw [Stmt.checks] at hw
    rw [Stmt.run, Stmt.checks]
    refine ⟨?_, ha, hw, ?_⟩
    · intro i
      simp only [Mem.putR, Function.update_apply]
      split
      · exact hw
      · exact ha i
    · cases e with
      | bin _ i j => exact temporaries (ha i) (ha j)
      | _ => trivial
  | seq c d ih jh =>
    rw [Stmt.checks] at hw
    rw [Stmt.run, Stmt.checks]
    obtain ⟨mid, h₁⟩ := ih ha hw.1
    obtain ⟨last, h₂⟩ := jh mid hw.2
    exact ⟨last, h₁, h₂⟩
  | branch g c d ih jh =>
    rw [Stmt.checks] at hw
    rw [Stmt.run, Stmt.checks]
    refine ⟨?_, ⟨ha, ?_⟩, fun hp ↦ (ih ha (hw.2.1 hp)).2, fun hn ↦ (jh ha (hw.2.2 hn)).2⟩
    · split
      · exact (ih ha (hw.2.1 ‹_›)).1
      · exact (jh ha (hw.2.2 ‹_›)).1
    · cases g with
      | natLE => trivial
      | realLE i j => exact temporaries (ha i) (ha j)
  | loop i c ih =>
    rw [Stmt.checks] at hw
    rw [Stmt.run, Stmt.checks]
    have inv (j) (hj : j ≤ a.nat i) : ((c.run u)^[j] a).RealBound H := by
      induction j with
      | zero => exact ha
      | succ j ih' =>
        rw [Function.iterate_succ_apply']
        exact (ih (ih' (by omega)) (hw.2 j hj)).1
    exact ⟨inv _ le_rfl, ha, fun j hj ↦ (ih (inv j hj.le) (hw.2 j hj)).2⟩

end OnlineMetricMatching.PathAllocation.LocalArrays
