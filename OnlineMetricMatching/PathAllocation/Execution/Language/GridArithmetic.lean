module

public import OnlineMetricMatching.PathAllocation.Solver.Updates.GridRounding
public import OnlineMetricMatching.PathAllocation.Execution.Language.LogSeriesCommand

/-!
# Rounding signed inputs up on a bounded grid

The grid points are `(i - M) / D` for natural indices from zero through `2*M`.
`gridCmd_spec` returns the least grid point above or equal to the input, together
with its index. The two passes use the same count register and the same comparison.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.GridArithmetic
open RunningTime RunningTime.RAM RunningTime.Cmd

variable {k T m d j : ℕ} {s t : State} {x : ℝ}

private def Search (a : ℝ) (j i : ℕ) : Prop :=
  i ≤ j ∧ (i : ℝ) < a + 1 ∧ (a ≤ i ∨ i = j)

private lemma search_done {i : ℕ} (hd : 0 < d) (hu : x ≤ (m : ℝ) / d)
    (h : Search (x * d + m) (m + m) i) : Rounded m d x i (point m d i) := by
  have hp : (0 : ℝ) < d := by positivity
  obtain ⟨hi, hlt, he⟩ := h
  have hx : x * d + m ≤ i := by
    rcases he with he | rfl
    · exact he
    · push_cast
      linarith [(le_div_iff₀ hp).mp hu]
  exact rounded_of_index hd (by omega) hx hlt

/-- Scale and translate the comparison target, starting the search at index zero. -/
def initializeGrid :=
  seq (op (.cast 12 10)) <| seq (op (.cast 13 11)) <| seq (op (.mul 14 10 13)) <|
  seq (op (.add 14 14 12)) <| seq (op (.zero 15)) (op (.cast 15 15))

/-- Stop increasing at equality, so a grid point rounds to itself. -/
def advanceGrid :=
  branch (.realLE 14 15) (op (.copyN 15 15))
    (seq (op (.succ 15 15)) (op (.cast 15 15)))

/-- Convert the index back to a signed real and store both outputs. -/
def writeGrid :=
  seq (op (.sub 16 15 12)) <| seq (op (.div 16 16 13)) <|
  seq (op (.storeR 31 16)) (op (.storeN 31 15))

/-- Inputs R10 = x, N10 = M, N11 = D. Outputs R[N31] = value, N[N31] = index. -/
def gridCmd : Cmd :=
  seq initializeGrid <| seq (loop 10 advanceGrid) <| seq (loop 10 advanceGrid) writeGrid

private def Inv (s : State) (m d : ℕ) (x : ℝ) (j : ℕ) (t : State) : Prop :=
  Registers s t ∧ t.real 12 = m ∧ t.real 13 = d ∧ t.real 14 = x * d + m ∧
  t.real 15 = t.nat 15 ∧ Search (x * d + m) j (t.nat 15)

private lemma init_spec (p : Ports k T) (s : State) (hm : s.nat 10 = m)
    (hd : s.nat 11 = d) (hx : s.real 10 = x) (hl : 0 ≤ x * d + m) :
    Exec p initializeGrid s 11 (Inv s m d x 0) := by
  simp [Exec, initializeGrid, Cmd.run, Op.apply, State.tick, State.putN, State.putR,
    Inv, hm, hd, hx, Search]
  refine ⟨?_, by linarith⟩
  refine ⟨fun i hi ↦ ?_, rfl, rfl⟩
  simp (disch := omega) [Function.update_of_ne]

private lemma advance_spec (p : Ports k T) (h : Inv s m d x j t) :
    Exec p advanceGrid t 4 (Inv s m d x (j + 1)) := by
  obtain ⟨hf, hm, hd, hx, hi, hj, hlt, he⟩ := h
  unfold advanceGrid
  apply Exec.branch (A := 3)
  · intro h
    rw [Test.holds, hx, hi] at h
    have hn : t.tick.tick.putN 15 (t.nat 15) = t.tick.tick := by simp [State.tick, State.putN]
    refine ⟨t.tick.tick, congrArg some hn, by simp [State.tick], ?_⟩
    exact ⟨hf, hm, hd, hx, hi, Nat.le.step hj, hlt, Or.inl h⟩
  · intro h
    rw [Test.holds, hx, hi] at h
    have eq := he.resolve_left h
    have ha : Search (x * d + m) (j + 1) (t.nat 15 + 1) := by
      refine ⟨by omega, ?_, Or.inr (by omega)⟩
      push_cast
      linarith
    simp [Exec, Cmd.run, Op.apply, State.tick, State.putN, State.putR, Inv, hm, hd, hx, ha]
    apply hf.trans
    refine ⟨fun i hu ↦ ?_, rfl, rfl⟩
    simp (disch := omega) [Function.update_of_ne]

private lemma pass_spec (p : Ports k T) (h : Inv s m d x j t) (hm : s.nat 10 = m) :
    Exec p (loop 10 advanceGrid) t (1 + m + m * 4) (Inv s m d x (j + m)) := by
  apply Exec.loop_const (fun i ↦ Inv s m d x (j + i)) 4 ((h.1.1 10 (by decide)).1.trans hm) h
  intro i _ r hr
  rw [← Nat.add_assoc]
  exact advance_spec p hr

private lemma write_spec (p : Ports k T) (h : Inv s m d x (m + m) t) (hd : 0 < d)
    (hu : x ≤ (m : ℝ) / d) :
    Exec p writeGrid t 7 (fun r ↦ ArithmeticFrame s r 1 ∧
      Rounded m d x (r.nat (s.nat 31)) (r.real (s.nat 31))) := by
  obtain ⟨hf, hm, he, _, hi, ha⟩ := h
  have hp : t.nat 31 = s.nat 31 := (hf.1 31 (by decide)).1
  have hz : d ≠ 0 := hd.ne'
  simp [Exec, writeGrid, Cmd.run, Op.apply, State.tick, State.putN, State.putR,
    hm, he, hi, hp, hz]
  refine ⟨hf.frame ?_, search_done hd hu ha⟩
  refine ⟨fun i h₁ h₂ ↦ ?_, rfl, rfl⟩
  rw [hp] at h₂
  simp (disch := omega) [Function.update_of_ne]

/-- Two scans of length `m`, including the singleton grid when `m = 0`.
The output block may be anywhere above the arithmetic registers. -/
theorem gridCmd_spec (p : Ports k T) (s : State) (hm : s.nat 10 = m)
    (he : s.nat 11 = d) (hd : 0 < d) (hx : s.real 10 = x)
    (hl : -(m : ℝ) / d ≤ x) (hu : x ≤ (m : ℝ) / d) :
    Exec p gridCmd s (23 + 10 * m) (fun t ↦ ArithmeticFrame s t 1 ∧
      Rounded m d x (t.nat (s.nat 31)) (t.real (s.nat 31))) := by
  have ha : 0 ≤ x * d + m := by linarith [(div_le_iff₀ (by positivity)).mp hl]
  unfold gridCmd
  rw [show 23 + 10*m = 1+11+(1+(1+m+m*4)+(1+(1+m+m*4)+7)) by omega]
  apply Exec.seq (init_spec p s.tick hm he hx ha)
  intro a h
  apply Exec.seq (pass_spec (t := a.tick) p h hm)
  intro b hb
  rw [Nat.zero_add] at hb
  apply Exec.seq (pass_spec (t := b.tick) p hb hm)
  exact fun _ h' ↦ write_spec p h' hd hu

/-- A bound on the magnitude and a precision denominator determine both
the scan count and the size of the returned grid. -/
theorem gridCmd_bounded (p : Ports k T) (s : State) {B : ℕ} (hm : s.nat 10 = B * d)
    (he : s.nat 11 = d) (hd : 0 < d) (hx : s.real 10 = x) (hb : |x| ≤ B) :
    Exec p gridCmd s (23 + 10 * (B * d)) (fun t ↦ ArithmeticFrame s t 1 ∧
      Rounded (B * d) d x (t.nat (s.nat 31)) (t.real (s.nat 31))) := by
  have hp : (d : ℝ) ≠ 0 := by positivity
  apply gridCmd_spec p s hm he hd hx
  · simpa [neg_div, hp] using (abs_le.mp hb).1
  · simpa [hp] using (abs_le.mp hb).2

end OnlineMetricMatching.PathAllocation.GridArithmetic
