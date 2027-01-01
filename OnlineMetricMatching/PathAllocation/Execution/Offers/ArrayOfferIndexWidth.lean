module

public import OnlineMetricMatching.PathAllocation.Execution.Offers.ArrayBudgetScales
public import OnlineMetricMatching.PathAllocation.Execution.Slots.ArraySlotCode
public import OnlineMetricMatching.PathAllocation.Execution.Slots.GameSlots

/-!
# Dense address ranges for offers

A row has a single crossing cell followed by a rectangular array indexed
by bin, level and optional scale. `code_spec` certifies the full array from
the row count alone. `localCode_spec` works without reading a row count.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayOfferIndex

open LocalArrays
open ArraySites (Reads)
open SampleMenu (B Choice)
open Expr (lit)

open RunningTime.RAM (Poly)

/-- The part of an offer that does not depend on the row. -/
abbrev Local (n k : ℕ) := SampleMenu.Local n k

/-- All keys across the rows numbered zero through `t`. -/
abbrev Offer (t k : ℕ) := SampleMenu.O (Fin (t+1)) (topLevel k) k

/-- The stride within a bin includes a separate column for the absent scale. -/
def choices (n k : ℕ) : Slots (Choice n k) :=
  (Slots.fin (n+1)).prod (GameSlots.bin k).option

/-- Consecutive columns after the crossing cell. -/
def triples (n k : ℕ) : Slots (B k × Choice n k) :=
  (GameSlots.bin k).prod (choices n k)

/-- The local layout used verbatim inside `GameSlots.offer`. -/
def localSlots (n k : ℕ) : Slots (Local n k) := GameSlots.singleton.sum (triples n k)

variable {Γ : Scope} {u : Input} {a : Mem} {z : Γ.Val} {s b t k n : ℕ}

/-- Bins are numbered from zero through the top exponent. -/
def binWidth : Expr Γ ℕ := Expr.binCount

/-- Zero is reserved for the absent scale. -/
def optionWidth : Expr Γ ℕ := binWidth.succ

/-- All lower levels, including the last one. -/
def levelWidth : Expr Γ ℕ := Expr.topLevel.succ

/-- Number of choices per bin. -/
def choiceWidth : Expr Γ ℕ := levelWidth.mul optionWidth

/-- Number of cells per row. -/
def localWidth : Expr Γ ℕ := (lit 1).add (binWidth.mul choiceWidth)

/-- Number of cells in the full array. The argument counts rows, including row zero. -/
def width (rows : Expr Γ ℕ) : Expr Γ ℕ := rows.mul localWidth

/-- Every column in one row is active. -/
def localCode : SlotCode Γ := .dense localWidth

/-- Every address in the entire offer range is active. -/
def code (rows : Expr Γ ℕ) : SlotCode Γ := .dense (width rows)

/-- A common upper bound for any one coordinate width. -/
def radix (k : ℕ) := Expr.budgetBound k + 1

/-- Cover the scale searches, the strides and up to `k^10` rows. -/
def budget (k : ℕ) :=
  let d := radix k
  d + d * d + k^10 + (k^10 + 1) * (1 + d * (d * d))

/-- All arithmetic uses polynomially bounded loops. -/
theorem budget_poly : Poly budget := by
  have x := Poly.input.add (.const 1)
  have y := (Poly.const 10).add .input
  have scale : Poly Expr.scaleBudget :=
    ((Poly.const 52).mul x).add ((Poly.const 2).mul (.pow 2 .input))
  have d : Poly radix :=
    ((((((Poly.const 512).add scale).add y).add (y.pow 3)).add
      ((Poly.const 16).mul (x.pow 12))).add (.const 2)).add (.const 1)
  have r := Poly.pow 10 Poly.input
  exact ((d.add (d.mul d)).add r).add
    ((r.add (.const 1)).mul ((Poly.const 1).add (d.mul (d.mul d))))

private theorem full {A : Type} [Fintype A] (S : Slots A) (h : Fintype.card A = S.size)
    (j : ℕ) (hj : j < S.size) : ∃ i, S.key i = j := by
  let f : A → Fin S.size := fun x ↦ ⟨S.key x, S.bounded x⟩
  have inj : Function.Injective f := fun _ _ e ↦ S.injective (congrArg Fin.val e)
  obtain ⟨i, hi⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj, h.trans (Fintype.card_fin _).symm⟩).2 ⟨j, hj⟩
  exact ⟨i, congrArg Fin.val hi⟩

/-- The subtype of exponents fills the entire bin range. -/
theorem bin_full (k : ℕ) : ∀ j < (GameSlots.bin k).size, ∃ x, (GameSlots.bin k).key x = j :=
  fun j hj ↦ ⟨⟨j, Finset.mem_range.mpr hj⟩, rfl⟩

/-- The absent tag and the shifted present tags leave no gap. -/
theorem option_full (k : ℕ) : ∀ j < (GameSlots.bin k).option.size,
    ∃ x, (GameSlots.bin k).option.key x = j := by
  apply full
  rw [Fintype.card_option, Fintype.card_coe, SampleTree.exponents, Finset.card_range]
  rfl

private theorem local_card (n k : ℕ) : Fintype.card (Local n k) = (localSlots n k).size := by
  unfold Local SampleMenu.Local Choice B
  rw [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_option, Fintype.card_coe,
    show (SampleTree.exponents k).card = SampleTree.top k + 1 from Finset.card_range _]
  rfl

/-- Every local address corresponds to a typed offer. -/
theorem local_full (n k : ℕ) : ∀ j < (localSlots n k).size, ∃ x, (localSlots n k).key x = j :=
  full _ (local_card n k)

/-- Every global address corresponds to a typed offer, including the final cell. -/
theorem offer_full (t k : ℕ) : ∀ j < (GameSlots.offer t k).size,
    ∃ x, (GameSlots.offer t k).key x = j := by
  apply full
  rw [Fintype.card_prod, Fintype.card_fin, local_card]
  rfl

private theorem bin_le (k : ℕ) : (GameSlots.bin k).size ≤ Expr.budgetBound k := by
  have h : Nat.clog 2 (16*k^12) ≤ 16*(k+1)^12 :=
    Nat.clog_le_of_le_pow ((Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.le_succ k) 12)).trans
      (Nat.lt_pow_self (by decide : 1 < 2)).le)
  rw [GameSlots.bin_size, SampleTree.top, Expr.budgetBound]
  omega

private theorem levels_le (k : ℕ) : topLevel k + 1 ≤ radix k := by
  have h : topLevel k ≤ 2*k^2 := Nat.clog_le_of_le_pow (Nat.lt_pow_self (by decide : 1 < 4)).le
  have hs := Expr.budget_scale k
  unfold Expr.scaleBudget at hs
  unfold radix
  omega

private theorem choices_le (k : ℕ) :
    (choices (topLevel k) k).size ≤ radix k * radix k :=
  Nat.mul_le_mul (levels_le k) (Nat.succ_le_succ (bin_le k))

private theorem local_le (k : ℕ) :
    (localSlots (topLevel k) k).size ≤ 1 + radix k * (radix k * radix k) :=
  Nat.add_le_add_left (Nat.mul_le_mul ((bin_le k).trans (Nat.le_succ _)) (choices_le k)) 1

theorem local_bound (k : ℕ) : (localSlots (topLevel k) k).size ≤ budget k := by
  refine (local_le k).trans ?_
  unfold budget
  exact (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (Nat.le_add_left ..)

theorem width_bound (ht : t+1 ≤ k^10) : (GameSlots.offer t k).size ≤ budget k :=
  (Nat.mul_le_mul (ht.trans (Nat.le_succ _)) (local_le k)).trans (Nat.le_add_left ..)

theorem radix_bound (k : ℕ) : radix k ≤ budget k := by
  dsimp only [budget]
  omega

theorem choice_bound (k : ℕ) : (choices (topLevel k) k).size ≤ budget k := by
  refine (choices_le k).trans ?_
  dsimp only [budget]
  omega

theorem option_bound (k : ℕ) : (GameSlots.bin k).option.size ≤ budget k :=
  (Nat.succ_le_succ (bin_le k)).trans (radix_bound k)

theorem one_le (k : ℕ) : 1 ≤ budget k := (Nat.succ_pos _).trans_le (radix_bound k)

theorem search_bound (k : ℕ) : Expr.budgetBound k ≤ budget k :=
  (Nat.le_succ _).trans (radix_bound k)

variable {rows : Expr Γ ℕ}

/-- Width of the exponent domain in the natural bank. -/
theorem binWidth_spec (h : budget u.k ≤ b) :
    Reads u a z s b binWidth (GameSlots.bin u.k).size :=
  ⟨Expr.binCount_ok ((search_bound _).trans h), rfl⟩

/-- Width of the tag domain in the natural bank. -/
theorem optionWidth_spec (h : budget u.k ≤ b) :
    Reads u a z s b optionWidth (GameSlots.bin u.k).option.size :=
  ⟨⟨(binWidth_spec (a := a) (z := z) (s := s) h).ok, trivial⟩, rfl⟩

theorem levelWidth_spec (h : budget u.k ≤ b) :
    Reads u a z s b levelWidth (topLevel u.k + 1) := by
  have hs := (Expr.budget_scale u.k).trans ((search_bound _).trans h)
  exact ⟨⟨Expr.topLevel_ok (Nat.le_of_succ_le hs), trivial⟩, congrArg Nat.succ Expr.topLevel_eval⟩

theorem choiceWidth_spec (h : budget u.k ≤ b) :
    Reads u a z s b choiceWidth (choices (topLevel u.k) u.k).size := by
  have l := levelWidth_spec (a := a) (z := z) (s := s) h
  have o := optionWidth_spec (a := a) (z := z) (s := s) h
  exact ⟨⟨l.ok, o.ok, l.eval.trans_le ((levels_le _).trans ((radix_bound _).trans h)),
    o.eval.trans_le ((option_bound _).trans h)⟩, congrArg₂ Nat.mul l.eval o.eval⟩

theorem localWidth_spec (h : budget u.k ≤ b) :
    Reads u a z s b localWidth (localSlots (topLevel u.k) u.k).size := by
  have d := binWidth_spec (a := a) (z := z) (s := s) h
  have c := choiceWidth_spec (a := a) (z := z) (s := s) h
  have e := congrArg₂ Nat.mul d.eval c.eval
  exact ⟨⟨(one_le _).trans h,
    ⟨d.ok, c.ok, d.eval.trans_le ((bin_le _).trans ((search_bound _).trans h)),
      c.eval.trans_le ((choice_bound _).trans h)⟩,
    e.trans_le ((Nat.le_add_left _ 1).trans ((local_bound _).trans h))⟩, congrArg (1 + ·) e⟩

theorem width_spec (h : budget u.k ≤ b) (ht : t+1 ≤ u.k^10)
    (hr : Reads u a z s b rows (t+1)) :
    Reads u a z s b (width rows) (GameSlots.offer t u.k).size := by
  have l := localWidth_spec (a := a) (z := z) (s := s) h
  have hb : u.k^10 ≤ budget u.k := by dsimp only [budget]; omega
  exact ⟨⟨hr.ok, l.ok, hr.eval.trans_le (ht.trans (hb.trans h)),
    l.eval.trans_le ((local_bound _).trans h)⟩, congrArg₂ Nat.mul hr.eval l.eval⟩

/-- Constant activity test for the bins. -/
theorem binCode_spec (h : budget u.k ≤ b) :
    (SlotCode.dense binWidth).Spec (GameSlots.bin u.k) u a z s b :=
  .dense (binWidth_spec h) ((bin_le _).trans ((search_bound _).trans h))
    ((one_le _).trans h) (bin_full _)

/-- Constant activity test for the optional scale. -/
theorem optionCode_spec (h : budget u.k ≤ b) :
    (SlotCode.dense optionWidth).Spec (GameSlots.bin u.k).option u a z s b :=
  .dense (optionWidth_spec h) ((option_bound _).trans h) ((one_le _).trans h) (option_full _)

/-- Constant activity test for one row. -/
theorem localCode_spec (h : budget u.k ≤ b) :
    localCode.Spec (localSlots (topLevel u.k) u.k) u a z s b :=
  .dense (localWidth_spec h) ((local_bound _).trans h) ((one_le _).trans h) (local_full _ _)

/-- The row count may itself be a computed expression in an arbitrary scope. -/
theorem code_spec (h : budget u.k ≤ b) (ht : t+1 ≤ u.k^10)
    (hr : Reads u a z s b rows (t+1)) :
    (code rows).Spec (GameSlots.offer t u.k) u a z s b :=
  .dense (width_spec h ht hr) ((width_bound ht).trans h) ((one_le _).trans h) (offer_full _ _)

end OnlineMetricMatching.PathAllocation.ArrayOfferIndex
