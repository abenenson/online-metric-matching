module

public import OnlineMetricMatching.PathAllocation.Audit.Expressions.ArrayHeightsOps

/-!
# Accumulator-sensitive height bounds

`StepAt` separates the height K of one accumulator from the height L of
all other inputs. `Tame.fold` requires an additive allowance per update,
so the height after j updates is bounded by the seed bound plus j allowances.
`Tame.foldN` uses the same induction with a vacuous accumulator bound.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.LocalArrays

open RunningTime.RAM

open Heights
variable {Γ : Scope} [ScopeHeight Γ] {α β : Type}
  [Bank α] [ValueHeight α] [Bank β] [ValueHeight β]

/-- Transfer checks through a counted loop using an invariant of its actual
prefix states. The body receives the source check for this iteration. -/
theorem Heights.loop {u : Input} {L K i : ℕ} {z : Mem} {c : Stmt}
    (I : ℕ → Mem → Prop) (init : I 0 z)
    (src : (Stmt.loop i c).checks (sources L) u z)
    (step : ∀ j < z.nat i, ∀ m, I j m → c.checks (sources L) u m →
      c.checks (writes K) u m ∧ I (j+1) (c.run u m)) :
    (Stmt.loop i c).checks (writes K) u z ∧ I (z.nat i) ((Stmt.loop i c).run u z) := by
  rw [Stmt.checks] at src
  have inv (j : ℕ) (hj : j ≤ z.nat i) : I j ((c.run u)^[j] z) := by
    induction j with
    | zero => exact init
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact (step j hj _ (ih (by omega)) (src.2 j hj)).2
  rw [Stmt.checks, Stmt.run]
  exact ⟨⟨trivial, fun j hj ↦ (step j hj _ (inv j hj.le) (src.2 j hj)).1⟩, inv _ le_rfl⟩

/-- A body adds at most p L to the current accumulator height. In particular
the coefficient of K is one, irrespective of the number of iterations. -/
def StepAt (body : Expr (Γ.push α) α) (p : ℕ → ℕ) : Prop :=
  ∀ {L K b u a v j x s loc t m}, 1 ≤ b → b ≤ L →
    Ready (Γ := Γ.push α) a (v, j, x) s loc t m →
    body.ok u a (v, j, x) s b → 2*(t+body.extra) ≤ b →
    Original L s a → ScopeHeight.fits (Γ := Γ) L v → ValueHeight.fits K x →
    (body.code loc t).checks (sources L) u m →
    ValueHeight.fits (K+p L) (body.eval u a (v, j, x)) ∧
      (body.code loc t).checks (writes (K+p L)) u m

/-- Counted folds preserve polynomial heights given additive growth in the
accumulator. The copy back into the accumulator is checked as well. -/
theorem Tame.fold {count : Expr Γ ℕ} {seed : Expr Γ α} {body : Expr (Γ.push α) α}
    {p : ℕ → ℕ} (hc : Tame count) (hs : Tame seed) (hp : Poly p) (step : StepAt body p) :
    Tame (count.fold seed body) := by
  obtain ⟨q, hq, fc⟩ := hc
  obtain ⟨d, hd, fs⟩ := hs
  refine ⟨_, (hd.add hq).add (Poly.input.mul hp), ?_⟩
  intro L b u a v s loc t z hb le r ok room orig ctx src
  simp only [Expr.fold] at ok room src ⊢
  rw [seq, seq] at src ⊢
  let B := d L + q L + L*p L
  let H := fun j ↦ d L + j*p L
  have limit (j : ℕ) (hj : j ≤ L) : H j ≤ B := by
    have := Nat.mul_le_mul_right (p L) hj
    unfold H B
    omega
  let width := max (seed.space count) (3+body.extra)
  have ht : 2*(t+3) ≤ b := by omega
  have pair := fs.pair fc hb le r ok.1 ok.2.1 (by omega) orig ctx src.1
  obtain ⟨_, f, init, len⟩ := seed.pair_spec count r ok.1 ok.2.1 (le_max_left ..) room
  let w := (seed.pair count loc t).run u z
  let w₀ := w.putN (2*(t+2)) 0
  have g : Frame (t+2) (t+3) w w₀ := Frame.putN _ _ _
  have size : w₀.nat (2*(t+1)) = count.eval u a v :=
    (g.keep ℕ (i := t+1) (by omega)).trans len
  let acc := seed.scan body u a v
  let I := fun (j : ℕ) (m : Mem) ↦ Frame t (t+width+1) z m ∧
    slot ℕ m (t+2) = j ∧ slot α m t = acc j ∧ ValueHeight.fits (H j) (acc j)
  have start : I 0 w₀ := by
    refine ⟨f.trans (g.widen (by omega) (by omega)), Function.update_self ..,
      (g.keep α (i := t) (by omega)).trans init, ?_⟩
    simpa only [H, zero_mul, add_zero, acc, Expr.scan] using pair.1
  have advance : ∀ j < w₀.nat (2*(t+1)), ∀ m, I j m →
      (body.update loc t).checks (sources L) u m →
      (body.update loc t).checks (writes B) u m ∧ I (j+1) ((body.update loc t).run u m) := by
    rintro j hj m ⟨fr, idx, val, small⟩ source
    rw [Expr.update, seq] at source
    have outer := r.next (t' := t+3) (by omega) fr
    have ready : Ready (Γ := Γ.push α) a (v, j, acc j) s (loc, t+2, t) (t+3) m :=
      ⟨outer.le, outer.base, outer.locals, by dsimp; omega, by dsimp; omega, idx, val⟩
    have lt := hj.trans_eq size
    have valid := ok.2.2.2 j lt
    have spec := body.spec ready valid (by omega)
    obtain ⟨hval, hw⟩ := step hb le ready valid (by omega) orig ctx small source.1
    have eq : H (j+1) = H j + p L := by simp only [H, Nat.succ_mul, add_assoc]
    rw [← eq] at hval hw
    have bound := limit (j+1) (lt.trans_le (ok.2.2.1.trans le))
    obtain ⟨_, hf, hn, ha⟩ := Expr.finish (u := u) ht
      ((spec.frame.keep ℕ (i := t+2) (by omega)).trans idx) spec.value
    rw [Expr.update, seq, seq, Stmt.run]
    refine ⟨⟨writes_mono hw bound, ValueHeight.copy ?_, ?_⟩, (fr.trans
      (spec.frame.widen (by omega) (by unfold width; omega))).trans
      (hf.widen le_rfl (by unfold width; omega)), hn, ha, hval⟩
    · have val' := ValueHeight.mono hval bound
      rw [← spec.value] at val'
      exact val'
    rw [Stmt.checks]
    trivial
  obtain ⟨checks, last⟩ := Heights.loop I start src.2.2 advance
  rw [size] at last
  exact ⟨ValueHeight.mono last.2.2.2 (limit _ (ok.2.2.1.trans le)),
    writes_mono pair.2.2 (Nat.le_add_right ..), by rw [Stmt.checks]; trivial, checks⟩

/-- A natural accumulator carries no real height, so a tame body always suffices. -/
theorem Tame.foldN {count seed : Expr Γ ℕ} {body : Expr (Γ.push ℕ) ℕ}
    (hc : Tame count) (hs : Tame seed) (step : Tame body) : Tame (count.fold seed body) := by
  obtain ⟨p, hp, g⟩ := step
  apply Tame.fold hc hs hp
  intro L K b u a v j x s loc t m hb le r ok room orig ctx _ src
  have h := g hb le r ok room orig ⟨ctx, trivial⟩ src
  exact ⟨trivial, writes_mono h.2 (Nat.le_add_left ..)⟩

end OnlineMetricMatching.PathAllocation.LocalArrays
