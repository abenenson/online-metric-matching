module

public import OnlineMetricMatching.PathAllocation.Execution.Randomness.FiniteCoinsWords

/-! The hierarchy and ensemble draws for two independent runs. A word is read
little-endian. Only the categorical draws pay rounding error. -/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.FiniteCoins
open scoped BigOperators

def width (k : ℕ) := Nat.clog 2 k * 52 + 1

theorem width_le (k : ℕ) : width k ≤ 52 * k + 1 := by
  have : Nat.clog 2 k ≤ k := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le
  unfold width
  omega

theorem mesh (k : ℕ) : 2 * k^32 * k^20 ≤ 2 ^ width k := by
  rw [width, pow_succ' 2, pow_mul, mul_assoc, ← pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) k) _)

abbrev Word (k : ℕ) := Fin (width k) → Fin 2

variable {k m n N : ℕ}

def pick (k : ℕ) (hm : 0 < m) (w : Word k) := bin hm (finFunctionFinEquiv w)

def perDraw (k : ℕ) : ℝ := 1 / (k : ℝ)^17

theorem pick_bound (hk : 0 < k) (hm : 0 < m) (h : m ≤ k^32) :
    Bound ((k : ℝ)^3) (perDraw k) (pick k hm) := by
  intro F lo hi
  refine le_trans (((bin_bound (M := (k : ℝ)^3) hm (by positivity : 0 < 2 ^ width k)).reindex
    finFunctionFinEquiv (Equiv.refl _)) F lo hi) (add_le_add_right ?_ _)
  unfold perDraw
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_assoc, ← pow_add]
  have h' : m * k^20 ≤ 2 ^ width k :=
    le_trans (Nat.mul_le_mul_right _ (by omega : m ≤ 2 * k^32)) (mesh k)
  exact_mod_cast h'

/-- Insert the leading site by swapping zero with the chosen index and
    applying the smaller permutation to the remaining positions. -/
def shuffle : (n : ℕ) → ((i : Fin n) → Fin (i.val + 1)) ≃ Equiv.Perm (Fin n)
  | 0 => Equiv.ofUnique _ _
  | n+1 => (Fin.snocEquiv (fun i : Fin (n+1) => Fin (i.val+1))).symm.trans
    ((Equiv.prodCongr (Equiv.refl _) (shuffle n)).trans Equiv.Perm.decomposeFin.symm)

variable {X : Type}

def permutation (k : ℕ) (sites : Fin n ≃ X) (w : Fin n × Fin (width k) → Fin 2) :
    Equiv.Perm X :=
  sites.permCongr (shuffle n fun i => pick k (Nat.succ_pos i.val) fun j => w (i,j))

def radius (i : ℕ) : (Fin (2 * (i-1)) → Fin 2) ≃ Fin (4 ^ (i-1)) :=
  finFunctionFinEquiv.trans (finCongr (by rw [pow_mul]; rfl))

abbrev LevelBit (k n i : ℕ) := Fin (2 * (i-1)) ⊕ (Fin n × Fin (width k))

def level (k : ℕ) (sites : Fin n ≃ X) (i : ℕ) (w : LevelBit k n i → Fin 2) :
    Draw X i :=
  (radius i (fun j => w (.inl j)), permutation k sites fun a => w (.inr a))

abbrev RunBit (k n N : ℕ) := Fin (width k) ⊕ (Σ i : Fin N, LevelBit k n i.val)
abbrev Address (k n N : ℕ) := Fin 2 × RunBit k n N

def run (hk : 0 < k) (sites : Fin n ≃ X) (w : RunBit k n N → Fin 2) : Input X k N :=
  (pick k (by positivity : 0 < k^32) (fun j => w (.inl j)),
    fun i => level k sites i.val fun a => w (.inr ⟨i,a⟩))

def sample (hk : 0 < k) (sites : Fin n ≃ X) (w : Address k n N → Fin 2) :
    Fin 2 → Input X k N :=
  fun b => run hk sites fun j => w (b,j)

variable [Fintype X] [DecidableEq X] (hk : 0 < k) (hn : n ≤ k) (sites : Fin n ≃ X)

include hk hn in
theorem permutation_bound :
    Bound ((k : ℝ)^3) (n * perDraw k) (permutation k sites) := by
  have hp (i : Fin n) := pick_bound hk (Nat.succ_pos i.val)
    ((Nat.le_trans i.isLt hn).trans (Nat.le_self_pow (by decide) k))
  exact (Bound.pi _ hp).reindex (Equiv.curry _ _ _) ((shuffle n).trans sites.permCongr)

include hk hn in
theorem level_bound (i : ℕ) :
    Bound ((k : ℝ)^3) (n * perDraw k) (level k sites i) := by
  have hr : Bound ((k : ℝ)^3) 0 (radius i) := by
    intro F _ _
    rw [add_zero]
    exact (Fintype.expect_equiv (radius i) _ F (fun _ => rfl)).le
  rw [← zero_add (↑n * perDraw k)]
  exact (hr.prod (permutation_bound hk hn sites)).reindex
    (Equiv.sumArrowEquivProdArrow _ _ _) (Equiv.refl _)

include hk hn in
theorem run_bound :
    Bound ((k : ℝ)^3) (perDraw k + N * (n * perDraw k)) (run (N := N) hk sites) := by
  have ht := (Bound.pi (fun i : Fin N => level k sites i.val)
    (fun i => level_bound hk hn sites i.val)).reindex
    (Equiv.piCurry (fun (i : Fin N) (_ : LevelBit k n i.val) => Fin 2)) (Equiv.refl _)
  exact ((pick_bound hk (by positivity : 0 < k^32) le_rfl).prod ht).reindex
    (Equiv.sumArrowEquivProdArrow _ _ _) (Equiv.refl _)

private theorem twice {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [Nonempty B]
    {M ε : ℝ} {f : (A → Fin 2) → B} (h : Bound M ε f) :
    Bound M (2 * ε) (fun w : Fin 2 × A → Fin 2 => fun i => f fun j => w (i,j)) := by
  have hp := (Bound.pi (fun _ : Fin 2 => f) (fun _ => h)).reindex
    (Equiv.curry _ _ _) (Equiv.refl _)
  rw [Nat.cast_ofNat] at hp
  exact hp

include hk hn in
theorem sample_bound :
    Bound ((k : ℝ)^3) (2 * (perDraw k + N * (n * perDraw k))) (sample (N := N) hk sites) := by
  let _ : NeZero k := ⟨hk.ne'⟩
  exact twice (run_bound hk hn sites)

end OnlineMetricMatching.PathAllocation.FiniteCoins
