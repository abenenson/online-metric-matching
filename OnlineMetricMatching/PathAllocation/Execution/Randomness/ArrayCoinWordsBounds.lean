module

public import OnlineMetricMatching.PathAllocation.Execution.Randomness.ArrayCoinWordsCore

/-!
# Uniform safety of the cache decoder

The single bound `budget` controls addresses, literals and loop counts.
The width estimate uses the ceiling logarithm before exponentiation. At a radius
slot the top scale controls the powers of two, including the two empty words.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayCoinWords
open LocalArrays RunningTime.Layout

/-- One common polynomial for all three uses of the decoder. -/
def budget (k : ℕ) := (k+1)^105

variable {k b s : ℕ}

/-- A width-bit power of two is bounded by twice the 52nd power of 2k. -/
theorem width_pow_le (hk : 0 < k) : 2 ^ FiniteCoins.width k ≤ budget k := by
  have h : 2 ^ Nat.clog 2 k ≤ (k+1)^2 := by
    by_cases h1 : 1 < k
    · have h2 := Nat.pow_pred_clog_lt_self 2 h1
      have h3 := Nat.clog_pos (b := 2) (by decide) h1
      conv_lhs => rw [← Nat.succ_pred_eq_of_pos h3, pow_succ]
      nlinarith
    · have e : k = 1 := by omega
      simp [e]
  rw [FiniteCoins.width, pow_succ, pow_mul, budget, show 105 = 2 * 52 + 1 by decide,
    pow_succ (k+1), pow_mul (k+1)]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left h _) (by omega)

/-- Radius words are no larger than the top scale. -/
theorem radius_pow_le (hk : 0 < k) {i : ℕ} (hi : i ≤ topLevel k) :
    2 ^ (2 * (i-1)) ≤ budget k := by
  rw [pow_mul]
  calc
    4 ^ (i-1) ≤ 4 ^ topLevel k := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ 8*k^2 := (topLevel_bounds hk).2
    _ ≤ (k+1)^3 * (k+1)^2 :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (show 2 ≤ k+1 by omega) 3)
        (Nat.pow_le_pow_left (by omega) 2)
    _ ≤ budget k := by rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by decide)

private theorem cache_le (hb : budget k ≤ b) : (k+1)^29 ≤ b :=
  le_trans (Nat.pow_le_pow_right (by omega) (by decide : 29 ≤ 105)) hb

private theorem side_le (hk : 0 < k) (hb : budget k ≤ b) : stride k ≤ b := by
  have := space_needed hk
  have := cache_le hb
  have := Nat.le_self_pow (by decide : 3 ≠ 0) (stride k)
  omega

private theorem outcomes_le (hb : budget k ≤ b) : k^32 ≤ b :=
  (Nat.pow_le_pow_left (Nat.le_succ k) 32).trans
    ((Nat.pow_le_pow_right (by omega) (by decide : 32 ≤ 105)).trans hb)

variable {Γ : Scope} {u : Input} {a : Mem} {v : Γ.Val}
  {r l q j len count i : Expr Γ ℕ}

/-- All intermediate address calculations are bounded, and the final read is in range. -/
theorem offset_ok (hk : 0 < u.k) (hb : budget u.k ≤ b)
    (hr : r.ok u a v s b) (hl : l.ok u a v s b) (hq : q.ok u a v s b)
    (hj : j.ok u a v s b) (er : r.eval u a v < 2) (el : l.eval u a v < stride u.k)
    (eq : q.eval u a v < stride u.k) (ej : j.eval u a v < stride u.k) :
    (offset r l q j).cache.ok u a v s b := by
  have ds := side_le hk hb
  have ds' := ds
  unfold stride at ds'
  have hd : (side (Γ := Γ)).ok u a v s b :=
    ⟨show 256 ≤ b by omega, ⟨trivial, trivial⟩, show 256 ≤ b by omega,
      show u.k+1 ≤ b by omega⟩
  have h1 := pack_lt er el
  have h2 := pack_lt h1 eq
  have h3 := pack_lt h2 ej
  rw [mul_assoc, mul_assoc, ← pow_two, ← pow_succ'] at h3
  have cap : address u.k (r.eval u a v) (l.eval u a v) (q.eval u a v) (j.eval u a v) <
      (u.k+1)^29 := h3.trans_le (by
        change 2 * stride u.k ^ 3 ≤ (u.k+1)^29
        have := space_needed hk
        omega)
  have lim := cap.le.trans (cache_le hb)
  have d : 0 < stride u.k := by unfold stride; omega
  have y : (r.eval u a v * stride u.k + l.eval u a v) * stride u.k + q.eval u a v ≤ b :=
    (Nat.le_mul_of_pos_right _ d).trans ((Nat.le_add_right _ _).trans lim)
  have x : r.eval u a v * stride u.k + l.eval u a v ≤ b :=
    (Nat.le_mul_of_pos_right _ d).trans ((Nat.le_add_right _ _).trans y)
  exact ⟨⟨⟨⟨⟨⟨⟨hr, hd, show r.eval u a v ≤ b by omega, ds⟩, hl, el.le.trans ds⟩,
    hd, x, ds⟩, hq, eq.le.trans ds⟩, hd, y, ds⟩, hj, ej.le.trans ds⟩, lim, cap⟩

private theorem pow_ok (two : 2 ≤ b) (hl : len.ok u a v s b)
    (hp : 2 ^ len.eval u a v ≤ b) :
    ((Expr.lit 2).powN len).ok u a v s b :=
  ⟨by omega, two, hl, Nat.lt_two_pow_self.le.trans hp, two,
    fun _ hj ↦ (Nat.pow_le_pow_right (by decide : 0 < 2) hj.le).trans hp⟩

/-- Generic word safety for a slot inside the cube and a bounded binary range. -/
theorem word_ok (hk : 0 < u.k) (hb : budget u.k ≤ b)
    (hr : r.ok u a v s b) (hl : l.ok u a v s b) (hq : q.ok u a v s b)
    (hw : len.ok u a v s b) (er : r.eval u a v < 2) (el : l.eval u a v < stride u.k)
    (eq : q.eval u a v < stride u.k) (ew : len.eval u a v ≤ stride u.k)
    (hp : 2 ^ len.eval u a v ≤ b) :
    (word r l q len).ok u a v s b := by
  have d := side_le hk hb
  unfold stride at d
  have two : 2 ≤ b := by omega
  refine ⟨hw, ew.trans (side_le hk hb), ?_⟩
  intro t ht
  have pt := (Nat.pow_le_pow_right (by decide : 0 < 2) ht.le).trans hp
  constructor
  · refine ⟨offset_ok (r := r.outer) (l := l.outer) (q := q.outer) (j := Expr.idx)
      (Γ := Γ.indexed) (v := (v, t)) (a := a) (s := s) hk hb hr hl hq trivial er el eq
      (ht.trans_le ew),
      ⟨⟨show 1 ≤ b by omega, trivial⟩, ⟨two, trivial⟩, ?_⟩,
      fun _ ↦ Nat.zero_le _, fun _ ↦ pow_ok (Γ := Γ.indexed) (len := Expr.idx)
        (v := (v, t)) (u := u) (a := a) (s := s) two trivial pt⟩
    intro _
    change (↑(2 : ℕ) : ℝ) ≠ 0
    norm_num
  · change (if _ then 0 else 2 ^ t) ≤ b
    split
    · exact Nat.zero_le _
    · exact pt

/-- Safety for any categorical draw with at most k^32 outcomes. -/
theorem pick_ok (hk : 0 < u.k) (hb : budget u.k ≤ b)
    (hr : r.ok u a v s b) (hl : l.ok u a v s b) (hq : q.ok u a v s b)
    (hw : len.ok u a v s b) (hc : count.ok u a v s b)
    (er : r.eval u a v < 2) (el : l.eval u a v < stride u.k)
    (eq : q.eval u a v < stride u.k) (ew : len.eval u a v = FiniteCoins.width u.k)
    (ec : count.eval u a v ≤ u.k^32) :
    (pick r l q len count).ok u a v s b := by
  have d := side_le hk hb
  unfold stride at d
  have hp : 2 ^ len.eval u a v ≤ b := by rw [ew]; exact (width_pow_le hk).trans hb
  have hs : len.eval u a v ≤ stride u.k := by
    have := FiniteCoins.width_le u.k
    unfold stride
    omega
  have h := word_ok hk hb hr hl hq hw er el eq hs hp
  refine ⟨hc, ec.trans (outcomes_le hb), ⟨⟨⟨h, trivial⟩, ⟨hc, trivial⟩, by intro e; cases e⟩,
    ⟨pow_ok (by omega) hw hp, trivial⟩, ?_⟩⟩
  intro _
  change (↑(2 ^ len.eval u a v : ℕ) : ℝ) ≠ 0
  positivity

/-- A legal width and run suffice to decode the ensemble. -/
theorem ensemble_ok (hk : 0 < u.k) (hb : budget u.k ≤ b)
    (hr : r.ok u a v s b) (hw : len.ok u a v s b)
    (er : r.eval u a v < 2) (ew : len.eval u a v = FiniteCoins.width u.k) :
    (ensemble r len).ok u a v s b := by
  have d := side_le hk hb
  unfold stride at d
  have hc : (Expr.k.powN (Expr.lit 32)).ok u a v s b :=
    ⟨by omega, trivial, show 32 ≤ b by omega, show 32 ≤ b by omega, show u.k ≤ b by omega,
      fun _ h ↦ (Nat.pow_le_pow_right hk h.le).trans (outcomes_le hb)⟩
  have h0 : 0 < stride u.k := by unfold stride; omega
  exact pick_ok (l := Expr.lit 0) (q := Expr.lit 0) hk hb hr (Nat.zero_le _)
    (Nat.zero_le _) hw hc er h0 h0 ew le_rfl

/-- Every level up to the top scale has a safe radius decoder. -/
theorem radius_ok (hk : 0 < u.k) (hb : budget u.k ≤ b)
    (hr : r.ok u a v s b) (hi : i.ok u a v s b)
    (er : r.eval u a v < 2) (ei : i.eval u a v ≤ topLevel u.k) :
    (radius r i).ok u a v s b := by
  have d := side_le hk hb
  have h := FiniteCoins.levels_le hk
  unfold stride at d
  have hw : ((Expr.lit 2).mul i.pred).ok u a v s b :=
    ⟨show 2 ≤ b by omega, ⟨hi, trivial⟩, show 2 ≤ b by omega,
      show i.eval u a v - 1 ≤ b by omega⟩
  exact word_ok (l := i.succ) (q := Expr.lit 0) hk hb hr ⟨hi, trivial⟩ (Nat.zero_le _)
    hw er (show i.eval u a v + 1 < stride u.k by unfold stride; omega)
    (show 0 < stride u.k by unfold stride; omega)
    (show 2 * (i.eval u a v - 1) ≤ stride u.k by unfold stride; omega)
    ((radius_pow_le hk ei).trans hb)

/-- Digit safety uses only the level count and a bound on the number of sites. -/
theorem digit_ok (hk : 0 < u.k) (hb : budget u.k ≤ b)
    (hr : r.ok u a v s b) (hi : i.ok u a v s b) (hj : j.ok u a v s b)
    (hw : len.ok u a v s b) (er : r.eval u a v < 2)
    (ei : i.eval u a v < 3*u.k) (ej : j.eval u a v < u.k)
    (ew : len.eval u a v = FiniteCoins.width u.k) :
    (digit r i j len).ok u a v s b := by
  exact pick_ok (l := i.succ) (q := j.succ) (count := j.succ) hk hb hr ⟨hi, trivial⟩
    ⟨hj, trivial⟩ hw ⟨hj, trivial⟩ er
    (show i.eval u a v + 1 < stride u.k by unfold stride; omega)
    (show j.eval u a v + 1 < stride u.k by unfold stride; omega) ew
    (Nat.le_trans ej (Nat.le_self_pow (by decide) u.k))

end OnlineMetricMatching.PathAllocation.ArrayCoinWords
