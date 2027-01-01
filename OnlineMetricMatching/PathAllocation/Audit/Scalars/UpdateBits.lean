module

public import OnlineMetricMatching.PathAllocation.Audit.Scalars.UpdateBitsRegisters

/-!
# Uniform bit bounds for probability updates

`update_bits` bounds arbitrary evaluation prefixes of a run. The cap L
dominates block sizes, fixed field sizes, reduction fanouts, exponents,
log term counts and grid parameters. T bounds the iteration count, and d
is a fixed depth before the final gradient computation. `gradient_call`
connects this budget to the existing comparison loop. `executed_updates`
applies it to actual loop outputs. `budget_poly` and `fresh_games` allow
the same polynomial to be used throughout a family of games.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.UpdateBits
open Finset LogSeries GridArithmetic RunningTime.RAM

open RunningTime
variable {L T m D d e k N : ℕ} {η γ x : ℝ} {A I : Type} {w g : ℕ → A → ℝ}

/-- Field exponent. Include a carry and comparison scratch for the grid.
The gradient rules use eleven additional levels above their input terms. -/
def budget (L T d : ℕ) := height L (seedBits L T) (d+11) + 5*L + 1

/-- A bit machine may reduce every stored rational. Products, comparisons and
unreduced additions then fit the larger temporary budget below. -/
def scratch (L T d : ℕ) := budget L T d + budget L T d + 1

theorem budget_poly {l t : ℕ → ℕ} (hl : Poly l) (ht : Poly t) (d : ℕ) :
    Poly (fun k ↦ budget (l k) (t k) d) ∧ Poly (fun k ↦ scratch (l k) (t k) d) := by
  have hs : Poly (fun k ↦ seedBits (l k) (t k)) :=
    (hl.add ht).add (ht.mul ((hl.add hl).add (Poly.const 1)))
  have hb : Poly (fun k ↦ budget (l k) (t k) d) :=
    ((height_poly hl hs (d+11)).add ((Poly.const 5).mul hl)).add (Poly.const 1)
  exact ⟨hb, (hb.add hb).add (Poly.const 1)⟩

/-- One budget for all earlier levels, including every partial reduction.
The iteration index does not count towards the expression depth. -/
theorem prefix_fits (h : Run T m D η w g) (he : Fits L η) (hm : m ≤ L) (hd : D ≤ L)
    (hx : AtStep L T w e x) (hle : e ≤ d+11) :
    Fits (height L (seedBits L T) (d+11)) x :=
  level_fits (fun _ hz ↦ input_fits h he hm hd hz) (liftLevel hx hle)

/-- The bound covers actual reduced numerators and denominators as well as
the raw common-denominator representation, including the last stored weight. -/
theorem update_bits (h : Run T m D η w g) (he : Fits L η) (hm : m ≤ L) (hd : D ≤ L)
    (d : ℕ) :
    (∃ Q : ℤ, 0 < Q ∧
      (∀ t < T, ∀ i, OnDen L D (g t i) ∧ OnDen (L+L) Q (η * g t i) ∧
        OnDen (L+L+1) Q (1 + η * g t i)) ∧
      ∀ t ≤ T, ∀ i, OnDen (t * (L+L+1)) (Q^t) (w t i)) ∧
    (∀ e ≤ d+11, ∀ z, AtStep L T w e z →
      ∃ r : ℚ, (r : ℝ) = z ∧ |r.num| ≤ 2 ^ budget L T d ∧
        (r.den : ℤ) ≤ 2 ^ budget L T d) ∧
    (∀ z i q, AtStep L T w (d+11) z → Rounded m D z i q →
      GridRegisters m D z i q (budget L T d) ∧ OnDen L D q) := by
  refine ⟨commonDenominator h he hm hd, ?_, ?_⟩
  · intro e hle z hz
    exact reduced ((prefix_fits h he hm hd hz hle).mono (by unfold budget; omega))
  · intro z i q hz hr
    exact grid_registers (prefix_fits h he hm hd hz le_rfl) hm hd h.den hr

/-- The computed argument is the chain-scaled sum of the approximate
contributions. Require the caller to supply the numeric grid range. -/
theorem gradient_call (h : Run T m D η w g) (he : Fits L η) (hm : m ≤ L) (hd : D ≤ L)
    (a : Finset I) (c v : I → ℝ) (ha : a.card ≤ L)
    (hg : AtStep L T w d γ) (hc : ∀ i ∈ a, AtStep L T w d (c i))
    (hv : ∀ i ∈ a, Contribution L (Input L T w) d (v i))
    (p : Ports k N) (s : State) (hn : s.nat 10 = m) (hD : s.nat 11 = D)
    (hx : s.real 10 = (1 - γ) * ∑ i ∈ a, c i * v i)
    (hr : |s.real 10| ≤ (m : ℝ) / D) :
    Exec p gridCmd s (23 + 10*m) (fun t ↦
      let i := t.nat (s.nat 31)
      let q := t.real (s.nat 31)
      ArithmeticFrame s t 1 ∧ Rounded m D (s.real 10) i q ∧
      GridRegisters m D (s.real 10) i q (budget L T d) ∧ OnDen L D q) := by
  have hz : AtStep L T w (d+11) (s.real 10) := hx.symm ▸ gradient_level a c v ha hg hc hv
  obtain ⟨hl, hu⟩ := abs_le.mp hr
  rw [← neg_div] at hl
  apply (gridCmd_spec p s hn hD h.den rfl hl hu).post
  rintro t ⟨hf, hq⟩
  exact ⟨hf, hq, (update_bits h he hm hd d).2.2 _ _ _ hz hq⟩

/-- The caller supplies states before and after each comparison loop.
Only the actual returned real enters the multiplication. -/
def output (s t : ℕ → A → State) (j : ℕ) (i : A) :=
  (t j i).real ((s j i).nat 31)

private lemma grid_result {p : Ports k N} {s t : State}
    (hp : 0 < D) (hn : s.nat 10 = m) (hd : s.nat 11 = D)
    (hb : |s.real 10| ≤ (m : ℝ) / D) (he : gridCmd.run p s = some t) :
    Rounded m D (s.real 10) (t.nat (s.nat 31)) (t.real (s.nat 31)) := by
  obtain ⟨hl, hu⟩ := abs_le.mp hb
  rw [← neg_div] at hl
  obtain ⟨r, hr, _, _, hq⟩ := gridCmd_spec p s hn hd hp rfl hl hu
  exact Option.some.inj (hr.symm.trans he) ▸ hq

/-- Derive the grid invariant from command execution, without requiring
a prior height bound on the unrounded gradient. -/
theorem run_of_execution (s t : ℕ → A → State) (p : ℕ → A → Ports k N)
    (hp : 0 < D) (hr : 0 ≤ η) (hs : η * ((m : ℝ) / D) ≤ 1/2)
    (hi : ∀ i, w 0 i = 1)
    (hc : ∀ j < T, ∀ i, (s j i).nat 10 = m ∧ (s j i).nat 11 = D ∧
      |(s j i).real 10| ≤ (m : ℝ) / D ∧ gridCmd.run (p j i) (s j i) = some (t j i))
    (hu : ∀ j < T, ∀ i, w (j+1) i = w j i * (1 + η * output s t j i)) :
    Run T m D η w (output s t) := by
  refine ⟨hp, hr, hs, hi, ?_, hu⟩
  intro j hj i
  obtain ⟨hm, hd, hb, he⟩ := hc j hj i
  exact ⟨_, _, grid_result hp hm hd hb he⟩

/-- End-to-end height certificate for fixed-depth reevaluation and grid output.
Each comparison target must be obtainable from the specified input leaves
by the level rules. Apply the same rules to each intermediate of an implementation. -/
theorem executed_updates (s t : ℕ → A → State) (p : ℕ → A → Ports k N)
    (hp : 0 < D) (hr : 0 ≤ η) (hs : η * ((m : ℝ) / D) ≤ 1/2)
    (hi : ∀ i, w 0 i = 1)
    (hc : ∀ j < T, ∀ i, (s j i).nat 10 = m ∧ (s j i).nat 11 = D ∧
      |(s j i).real 10| ≤ (m : ℝ) / D ∧ gridCmd.run (p j i) (s j i) = some (t j i))
    (hu : ∀ j < T, ∀ i, w (j+1) i = w j i * (1 + η * output s t j i))
    (he : Fits L η) (hm : m ≤ L) (hd : D ≤ L)
    (hz : ∀ j < T, ∀ i, AtStep L T w (d+11) ((s j i).real 10)) :
    (∀ j ≤ T, ∀ i, Fits (j * (L+L+1)) (w j i)) ∧
    (∀ e ≤ d+11, ∀ z, AtStep L T w e z → Fits (budget L T d) z) ∧
    (∀ j < T, ∀ i,
      let q := output s t j i
      GridRegisters m D ((s j i).real 10) ((t j i).nat ((s j i).nat 31)) q (budget L T d) ∧
        OnDen L D q) := by
  have h := run_of_execution s t p hp hr hs hi hc hu
  obtain ⟨⟨_, _, _, hw⟩, _, hg⟩ := update_bits h he hm hd d
  refine ⟨fun j hj i ↦ (hw j hj i).fits, fun _ hle _ h' ↦
    (prefix_fits h he hm hd h' hle).mono (by unfold budget; omega), ?_⟩
  intro j hj i
  obtain ⟨hn, hD, hb, hrun⟩ := hc j hj i
  exact hg _ _ _ (hz j hj i) (grid_result hp hn hD hb hrun)

/-- When a pool sends j of its i grid units, the leftover and the enlarged
receiving pool both become fresh leaves. Only counts and the denominator
enter this estimate, even after an arbitrary preceding computation. -/
theorem transfer_reset {i j r : ℕ} (hp : 0 < D) (hd : D ≤ L)
    (hi : i ≤ L) (hj : j ≤ i) (hr : r+j ≤ L) :
    Input L T w ((i : ℝ) / D - (j : ℝ) / D) ∧
    Input L T w ((r : ℝ) / D + (j : ℝ) / D) := by
  rw [← sub_div, ← add_div, ← Nat.cast_sub hj, ← Nat.cast_add]
  exact ⟨inventory hp hd (by omega), inventory hp hd hr⟩

/-- Independent of the number of games and of how their inputs are chosen.
Use `inventory` to treat grid counts and transport entries as fixed leaves.
Only a single game's weights occur in the evaluation of that game. -/
theorem fresh_games {G : Type} (w g : G → ℕ → A → ℝ)
    (h : ∀ a, Run T m D η (w a) (g a)) (he : Fits L η) (hm : m ≤ L) (hd : D ≤ L)
    (d : ℕ) (a : G) (hx : AtStep L T (w a) d x) : Fits (budget L T d) x :=
  (prefix_fits (h a) he hm hd hx (show d ≤ d+11 by omega)).mono (by unfold budget; omega)

end OnlineMetricMatching.PathAllocation.UpdateBits
