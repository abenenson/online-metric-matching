module

public import OnlineMetricMatching.PathAllocation.Audit.History.BitTrace
public import OnlineMetricMatching.PathAllocation.Replay.RationalSizes

/-!
# Addresses and operands of one dispatch

`addresses` includes the pointer cell as well as the indirect address.
`OpWork` and `TestWork` bound the arithmetic on every exact reduced encoding
of the actual operands. Input values are those observed by the instruction,
so the tape value here is the result of clamping.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.BitTrace

open RunningTime

variable {k N T L R : ℕ} {p : Ports k N} {s t : State}

/-- Register literals, destination first. There are no other numeric literals
in the instruction syntax. Stores give the address register first. -/
def registers : Op → List ℕ
  | .zero d | .draw d => [d]
  | .succ d a | .pred d a | .copyN d a | .copyR d a | .cast d a
  | .log d a | .exp d a | .request d a | .loadN d a | .loadR d a
  | .storeN d a | .storeR d a => [d, a]
  | .add d a b | .sub d a b | .mul d a b | .div d a b | .sites d a b => [d, a, b]

/-- All register accesses, with multiplicity. Both banks use the same index range. -/
def addresses (o : Op) (s : State) : List ℕ :=
  registers o ++ match o with
  | .loadN _ a | .loadR _ a => [s.nat a]
  | .storeN d _ | .storeR d _ => [s.nat d]
  | _ => []

/-- Both sides of a test are read, whichever way the branch goes. -/
def testAddresses : Test → List ℕ
  | .natLE a b | .realLE a b => [a, b]

/-- Maximum literal address, including the loop count register and both arms. -/
def maxReg : Cmd → ℕ
  | .op o => (registers o).max?.getD 0
  | .seq a b => max (maxReg a) (maxReg b)
  | .branch e a b => max ((testAddresses e).max?.getD 0) (max (maxReg a) (maxReg b))
  | .loop i a => max i (maxReg a)

theorem addresses_length (o : Op) (s : State) : (addresses o s).length ≤ 3 := by
  cases o <;> simp [addresses, registers]

/-- Bound even the pointed-to register using the pre-dispatch natural bank. -/
theorem addresses_lt (o : Op) (hn : NatBound k s) (ht : s.ticks ≤ T)
    {i : ℕ} (hi : i ∈ addresses o s) : i < 1 + maxReg (.op o) + k + T := by
  rcases List.mem_append.mp hi with h | h
  · have hl : i ≤ maxReg (.op o) := List.le_max?_getD_of_mem h
    omega
  have h' : ∃ j, i = s.nat j := by
    cases o <;> simp at h
    all_goals exact ⟨_, h⟩
  obtain ⟨j, rfl⟩ := h'
  have := hn j
  omega

theorem testAddresses_bound (e : Test) (a b : Cmd) :
    (testAddresses e).length = 2 ∧ ∀ i ∈ testAddresses e, i ≤ maxReg (.branch e a b) := by
  refine ⟨by cases e <;> rfl, fun _ hi ↦ ?_⟩
  exact le_max_of_le_left (List.le_max?_getD_of_mem hi)

theorem loopAddress_bound (i : ℕ) (a : Cmd) : i ≤ maxReg (.loop i a) :=
  le_max_left _ _

/-- Existence and a height bound for every exact rational representation. -/
def Encoded (L : ℕ) (x : ℝ) : Prop :=
  (∃ u : ℚ, (u : ℝ) = x) ∧ ∀ u : ℚ, (u : ℝ) = x → RatHeight L u

theorem encoded_of_fits {x : ℝ} (h : Fits L x) : Encoded L x := by
  obtain ⟨u, hu, _⟩ := h.reduced
  exact ⟨⟨u, hu⟩, fun _ he ↦ RatHeight.of_fits (he.symm ▸ h)⟩

/-- Both the operand-height charge and the padded charge fit their cubic allowances. -/
def PairWork (L R : ℕ) (op : RationalOp) (x y : ℝ) : Prop :=
  Encoded L x ∧ Encoded L y ∧
    ∀ u v : ℚ, (u : ℝ) = x → (v : ℝ) = y →
      (op = .div → v ≠ 0) ∧
      (op = .le → (u ≤ v ↔ x ≤ y)) ∧
      rationalCost L op u v ≤ 4096 * (L + 1) ^ 3 ∧
      rationalCost R op u v ≤ 4096 * (R + 1) ^ 3

theorem pairWork {op : RationalOp} {x y : ℝ} (hx : Fits L x) (hy : Fits L y)
    (hl : L ≤ R) (hd : op = .div → y ≠ 0) : PairWork L R op x y := by
  refine ⟨encoded_of_fits hx, encoded_of_fits hy, ?_⟩
  rintro u v rfl rfl
  refine ⟨fun h hv ↦ hd h (by simp [hv]), fun _ ↦ Rat.cast_le.symm, ?_, ?_⟩
  · exact rationalCost_le op (RatHeight.of_fits hx) (RatHeight.of_fits hy)
  · exact rationalCost_le op (RatHeight.of_fits (hx.mono hl)) (RatHeight.of_fits (hy.mono hl))

/-- The test price is independent of which continuation is taken. -/
def TestWork (k T L R : ℕ) (s : State) : Test → Prop
  | .natLE a b => s.nat a ≤ k + T ∧ s.nat b ≤ k + T
  | .realLE a b => PairWork L R .le (s.real a) (s.real b)

theorem testWork (e : Test) (hn : NatBound k s) (hr : RealBound L s)
    (ht : s.ticks ≤ T) (hl : L ≤ R) : TestWork k T L R s e := by
  cases e with
  | natLE a b => exact ⟨(hn a).trans (Nat.add_le_add_left ht k),
      (hn b).trans (Nat.add_le_add_left ht k)⟩
  | realLE a b => exact pairWork (hr a) (hr b) hl (by simp)

/-- Work beyond register reads, copies and elementary natural operations.
Successful port reads identify the actual indices and observed data. -/
def OpWork (T L R : ℕ) (p : Ports k N) (s : State) : Op → Prop
  | .add _ a b => PairWork L R .add (s.real a) (s.real b)
  | .sub _ a b => PairWork L R .sub (s.real a) (s.real b)
  | .mul _ a b => PairWork L R .mul (s.real a) (s.real b)
  | .div _ a b => PairWork L R .div (s.real a) (s.real b)
  | .cast _ a => s.nat a ≤ k + T ∧ RatHeight L (s.nat a : ℚ)
  | .sites _ a b => ∃ i j : Fin k, i.val = s.nat a ∧ j.val = s.nat b ∧ Encoded L (p.sites i j)
  | .request _ a => ∃ q i, p.current = some q ∧ (i : Fin k).val = s.nat a ∧ Encoded L (q i)
  | .draw _ => ∃ i : Fin N, i.val = s.draws ∧ Encoded L (max 0 (min 1 (p.tape i))) ∧
      ((p.tape i = 0 ∨ p.tape i = 1) → max 0 (min 1 (p.tape i)) = p.tape i)
  | .log .. | .exp .. => False
  | _ => True

/-- Recover the operands and port values from a literal successful primitive step. -/
theorem opWork {o : Op} (he : o.apply p s.tick = some t) (hb : Bounded L o s t)
    (hn : NatBound k s) (ht : s.ticks ≤ T) (hl : L ≤ R) : OpWork T L R p s o := by
  obtain ⟨hf, hr, ho⟩ := hb
  cases o <;> simp only [OpWork]
  case add a b => exact pairWork (hr a) (hr b) hl (by simp)
  case sub a b => exact pairWork (hr a) (hr b) hl (by simp)
  case mul a b => exact pairWork (hr a) (hr b) hl (by simp)
  case div a b =>
    apply pairWork (hr a) (hr b) hl
    intro _ hz
    simp [Op.apply, State.tick, hz] at he
  case cast d a =>
    cases Option.some.inj he
    refine ⟨(hn a).trans (Nat.add_le_add_left ht k), RatHeight.of_fits ?_⟩
    simpa [State.putR, State.tick] using ho d
  case sites d a b =>
    simp only [Op.apply] at he
    split at he <;> try contradiction
    split at he <;> try contradiction
    rename_i hi hj
    cases he
    refine ⟨⟨_, hi⟩, ⟨_, hj⟩, rfl, rfl, encoded_of_fits ?_⟩
    simpa [State.putR] using ho d
  case request d a =>
    cases hq : p.current <;> simp [Op.apply, hq] at he
    obtain ⟨_, hi, rfl⟩ := he
    refine ⟨_, ⟨_, hi⟩, rfl, rfl, encoded_of_fits ?_⟩
    simpa [State.putR] using ho d
  case draw d =>
    simp only [Op.apply] at he
    split at he <;> try contradiction
    rename_i hi
    cases he
    refine ⟨⟨_, hi⟩, rfl, encoded_of_fits ?_, ?_⟩
    · simpa [State.putR] using ho d
    · rintro (h | h) <;> simp [h]
  all_goals exact hf

end OnlineMetricMatching.PathAllocation.BitTrace
