module

public import OnlineMetricMatching.PathAllocation.Execution.Language.LocalArraysLanguage
public import OnlineMetricMatching.RunningTime.ReplayCommands.Policy

/-!
# Scratch memory and address translation

`Rep` relates every logical cell to its physical location and freezes everything
below the scratch pointer except the pointer temporary and two data registers.
`point_spec` charges each increment needed for a direct or indirect address.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.LocalArrays

open RunningTime RunningTime.RAM RunningTime.Doubling

open Function

/-- Decode only the three size registers and the three public input arrays.
Safety ensures that a program uses just the valid portion of each array. -/
def input (s : State) : Input :=
  ⟨s.nat 2, s.nat 81, s.nat 82, fun i ↦ s.nat (s.nat 85 + i),
    fun i ↦ s.real (s.nat 87 + i), fun i ↦ s.real (s.nat 5 + i)⟩

/-- No initialization. The first logical state is the actual suffix of each bank. -/
def scratch (s : State) : Mem :=
  ⟨fun i ↦ s.nat (s.nat 31 + i), fun i ↦ s.real (s.nat 31 + i)⟩

/-- Separation needed by the compiler. The output can be written after all reads. -/
structure Layout (s : State) : Prop where
  large : 256 ≤ s.nat 31
  req : 256 ≤ s.nat 85 ∧ s.nat 85 + s.nat 82 ≤ s.nat 31
  table : 256 ≤ s.nat 87 ∧ s.nat 87 + s.nat 81 * s.nat 81 ≤ s.nat 31
  cache : 256 ≤ s.nat 5 ∧ s.nat 5 + (s.nat 2 + 1) ^ 29 ≤ s.nat 31
  output : 256 ≤ s.nat 88 ∧ s.nat 88 + s.nat 82 ≤ s.nat 31

def Fixed (s : State) (i : ℕ) : Prop :=
  i ≠ 1 ∧ (i < 96 ∨ 97 < i) ∧ i < s.nat 31

/-- Simulation invariant, relative to the original call state `s`. -/
structure Rep (s : State) (a : Mem) (t : State) : Prop where
  layout : Layout s
  lowN : ∀ i, Fixed s i → t.nat i = s.nat i
  lowR : ∀ i, Fixed s i → t.real i = s.real i
  oneR : t.real 1 = s.real 1
  draws : t.draws = s.draws
  remaining : t.remaining = s.remaining
  nat : ∀ i, t.nat (s.nat 31 + i) = a.nat i
  real : ∀ i, t.real (s.nat 31 + i) = a.real i

variable {s t : State} {a : Mem} {k T b : ℕ}

namespace Rep

theorem initial (h : Layout s) : Rep s (scratch s) s :=
  ⟨h, fun _ _ ↦ rfl, fun _ _ ↦ rfl, rfl, rfl, rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

theorem tick (h : Rep s a t) : Rep s a t.tick :=
  ⟨h.layout, h.lowN, h.lowR, h.oneR, h.draws, h.remaining, h.nat, h.real⟩

theorem adv (h : Rep s a t) (n : ℕ) : Rep s a (advance t n) :=
  ⟨h.layout, h.lowN, h.lowR, h.oneR, h.draws, h.remaining, h.nat, h.real⟩

theorem reg (h : Rep s a t) (i : ℕ) (hi : 1 < i ∧ i < 96) : t.nat i = s.nat i :=
  h.lowN i (by have := h.layout.large; unfold Fixed; omega)

theorem tempN (h : Rep s a t) {i : ℕ} (hi : i = 1 ∨ i = 96 ∨ i = 97) (x : ℕ) :
    Rep s a (t.putN i x) := by
  have := h.layout.large
  refine ⟨h.layout, ?_, h.lowR, h.oneR, h.draws, h.remaining, ?_, h.real⟩
  · intro j hj
    unfold Fixed at hj
    exact (update_of_ne (by omega : j ≠ i) _ t.nat).trans (h.lowN j hj)
  intro j
  exact (update_of_ne (by omega : s.nat 31 + j ≠ i) _ t.nat).trans (h.nat j)

theorem tempR (h : Rep s a t) {i : ℕ} (hi : i = 96 ∨ i = 97) (x : ℝ) :
    Rep s a (t.putR i x) := by
  have := h.layout.large
  refine ⟨h.layout, h.lowN, ?_, ?_, h.draws, h.remaining, h.nat, ?_⟩
  · intro j hj
    unfold Fixed at hj
    exact (update_of_ne (by omega : j ≠ i) _ t.real).trans (h.lowR j hj)
  · exact (update_of_ne (by omega : 1 ≠ i) _ t.real).trans h.oneR
  intro j
  exact (update_of_ne (by omega : s.nat 31 + j ≠ i) _ t.real).trans (h.real j)

theorem writeN (h : Rep s a t) (i x : ℕ) :
    Rep s (a.putN i x) (t.putN (s.nat 31 + i) x) := by
  refine ⟨h.layout, ?_, h.lowR, h.oneR, h.draws, h.remaining, ?_, h.real⟩
  · intro j hj
    unfold Fixed at hj
    exact (update_of_ne (by omega : j ≠ s.nat 31 + i) _ t.nat).trans (h.lowN j hj)
  intro j
  simp [State.putN, Mem.putN, update_apply, h.nat]

theorem writeR (h : Rep s a t) (i : ℕ) (x : ℝ) :
    Rep s (a.putR i x) (t.putR (s.nat 31 + i) x) := by
  have := h.layout.large
  refine ⟨h.layout, h.lowN, ?_, ?_, h.draws, h.remaining, h.nat, ?_⟩
  · intro j hj
    unfold Fixed at hj
    exact (update_of_ne (by omega : j ≠ s.nat 31 + i) _ t.real).trans (h.lowR j hj)
  · exact (update_of_ne (by omega : 1 ≠ s.nat 31 + i) _ t.real).trans h.oneR
  intro j
  simp [State.putR, Mem.putR, update_apply, h.real]

theorem frame (h : Rep s a t) : PolicyFrame s t := by
  refine ⟨fun i hi _ hu _ hl ↦ h.lowN i ⟨hi, by omega, hl⟩, ?_, h.draws, h.remaining⟩
  intro i _ hu hl
  by_cases hi : i = 1
  · subst i; exact h.oneR
  exact h.lowR i ⟨hi, by omega, hl⟩

end Rep

/-- Leave the physical address in temporary 1. Indirection always reads its
offset from scratch, even if the target is one of the input arrays. -/
def point (base : ℕ) : Addr → Cmd
  | .direct i => .seq (literal 1 i) (incBy 1 base)
  | .indirect i => .seq (.seq (literal 1 i) (incBy 1 31))
      (.seq (.op (.loadN 1 1)) (incBy 1 base))

def span (L b : ℕ) := 10 + 4 * b + 4 * L

/-- Address resolution preserves both data temporaries used by a pending store. -/
theorem point_spec (p : Ports k T) (h : Rep s a t) {base : ℕ}
    (hb : 1 < base ∧ base < 96) (hl : s.nat base ≤ s.nat 31)
    {d : Addr} (hd : d.Valid b a) :
    Exec p (point base d) t (span (s.nat 31) b) (fun r ↦
      Rep s a r ∧ r.nat 1 = s.nat base + d.get a ∧
      r.nat 96 = t.nat 96 ∧ r.real 96 = t.real 96) := by
  have hn : base ≠ 1 := by omega
  cases d with
  | direct i =>
    change i ≤ b at hd
    unfold Exec
    rw [point, Cmd.run, run_literal, Option.bind_some, run_incBy]
    refine ⟨_, rfl, ?_, ((h.tick.tempN (Or.inl rfl) i).adv _).tempN (Or.inl rfl) _ |>.adv _,
      ?_, ?_, rfl⟩
    · simp [State.tick, State.putN, advance, hn, h.reg base hb, span]
      omega
    · simp [State.tick, State.putN, advance, hn, h.reg base hb, Addr.get, Nat.add_comm]
    · simp [State.putN, State.tick, advance]
  | indirect i =>
    change i ≤ b ∧ a.nat i ≤ b at hd
    let u := advance (t.tick.tick.putN 1 i) (1 + 2*i)
    let v := advance (u.putN 1 (u.nat 1 + u.nat 31)) (1 + 2*u.nat 31)
    have hu : Rep s a u := (h.tick.tick.tempN (Or.inl rfl) i).adv _
    have hv : Rep s a v := (hu.tempN (Or.inl rfl) _).adv _
    have he : v.nat 1 = s.nat 31 + i := by
      simp [v, u, State.putN, State.tick, advance, h.reg 31 (by decide), Nat.add_comm]
    let w := v.tick.tick.putN 1 (v.nat (v.nat 1))
    have hw : Rep s a w := hv.tick.tick.tempN (Or.inl rfl) _
    have hw1 : w.nat 1 = a.nat i := by simp [w, State.putN, he, hv.nat]
    unfold Exec
    rw [point, Cmd.run, Cmd.run, run_literal, Option.bind_some, run_incBy, Option.bind_some]
    change ∃ r, (Cmd.seq (.op (.loadN 1 1)) (incBy 1 base)).run p v = some r ∧ _
    rw [Cmd.run, Cmd.run, Op.apply, Option.bind_some]
    change ∃ r, (incBy 1 base).run p w = some r ∧ _
    rw [run_incBy]
    refine ⟨_, rfl, ?_, (hw.tempN (Or.inl rfl) _).adv _, ?_, ?_, rfl⟩
    · rw [hw.reg base hb]
      simp [w, v, u, State.tick, State.putN, advance, h.reg 31 (by decide), span]
      omega
    · simp [State.putN, advance, hw1, hw.reg base hb, Addr.get, Nat.add_comm]
    · simp [State.putN, State.tick, advance, w, v, u]

def fetchN (d base : ℕ) (i : Addr) := Cmd.seq (point base i) (.op (.loadN d 1))
def fetchR (d base : ℕ) (i : Addr) := Cmd.seq (point base i) (.op (.loadR d 1))
def storeN (i : Addr) := Cmd.seq (point 31 i) (.op (.storeN 1 96))
def storeR (i : Addr) := Cmd.seq (point 31 i) (.op (.storeR 1 96))

def access (L b : ℕ) := 1 + span L b + 1

variable {i : Addr} {base d : ℕ}

/-- The second fetch leaves the first operand intact. -/
theorem fetchN_spec (p : Ports k T) (h : Rep s a t)
    (hd : d = 96 ∨ d = 97) (hb : 1 < base ∧ base < 96) (hl : s.nat base ≤ s.nat 31)
    (hi : i.Valid b a) {x : ℕ} (read : ∀ r, Rep s a r → r.nat (s.nat base + i.get a) = x) :
    Exec p (fetchN d base i) t (access (s.nat 31) b) (fun r ↦
      Rep s a r ∧ r.nat d = x ∧ (d = 97 → r.nat 96 = t.nat 96)) := by
  refine Exec.seq (point_spec p h.tick hb hl hi) ?_
  rintro r ⟨hr, ptr, keep, _⟩
  refine Exec.op (t := r.tick.putN d (r.nat (r.nat 1))) rfl rfl
    ⟨hr.tick.tempN (.inr hd) _, ?_, ?_⟩
  · simp [State.putN, ptr, read r hr]
  rintro rfl
  simpa [State.putN, State.tick] using keep

theorem fetchR_spec (p : Ports k T) (h : Rep s a t)
    (hd : d = 96 ∨ d = 97) (hb : 1 < base ∧ base < 96) (hl : s.nat base ≤ s.nat 31)
    (hi : i.Valid b a) {x : ℝ} (read : ∀ r, Rep s a r → r.real (s.nat base + i.get a) = x) :
    Exec p (fetchR d base i) t (access (s.nat 31) b) (fun r ↦
      Rep s a r ∧ r.real d = x ∧ (d = 97 → r.real 96 = t.real 96)) := by
  refine Exec.seq (point_spec p h.tick hb hl hi) ?_
  rintro r ⟨hr, ptr, _, keep⟩
  refine Exec.op (t := r.tick.putR d (r.real (r.nat 1))) rfl rfl
    ⟨hr.tick.tempR hd _, ?_, ?_⟩
  · simp [State.putR, ptr, read r hr]
  rintro rfl
  simpa [State.putR, State.tick] using keep

theorem storeN_spec (p : Ports k T) (h : Rep s a t) (hi : i.Valid b a) :
    Exec p (storeN i) t (access (s.nat 31) b) (Rep s (a.putN (i.get a) (t.nat 96))) := by
  refine Exec.seq (point_spec p h.tick (base := 31) (by decide) le_rfl hi) ?_
  rintro r ⟨hr, ptr, keep, _⟩
  refine Exec.op (t := r.tick.putN (r.nat 1) (r.nat 96)) rfl rfl ?_
  rw [ptr, keep]
  exact hr.tick.writeN _ _

theorem storeR_spec (p : Ports k T) (h : Rep s a t) (hi : i.Valid b a) :
    Exec p (storeR i) t (access (s.nat 31) b) (Rep s (a.putR (i.get a) (t.real 96))) := by
  refine Exec.seq (point_spec p h.tick (base := 31) (by decide) le_rfl hi) ?_
  rintro r ⟨hr, ptr, _, keep⟩
  refine Exec.op (t := r.tick.putR (r.nat 1) (r.real 96)) rfl rfl ?_
  rw [ptr, keep]
  exact hr.tick.writeR _ _

end OnlineMetricMatching.PathAllocation.LocalArrays
