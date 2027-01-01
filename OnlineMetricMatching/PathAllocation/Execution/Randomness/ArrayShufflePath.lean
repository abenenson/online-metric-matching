module

public import OnlineMetricMatching.PathAllocation.Execution.Randomness.FiniteCoinsDraws

/-!
# Following a single index through the finite shuffle

Digit j exchanges the first entry of the last j+1 positions with a position
in that suffix. `shufflePath_end` identifies the increasing sequence of swaps
with `shuffle`. Each swap is its own inverse, so the same path can be read backwards.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.FiniteCoins

variable {n : ℕ} (d : (i : Fin n) → Fin (i.val + 1))

/-- The running position after t suffix swaps. -/
def shufflePath (x : ℕ) : ℕ → ℕ
  | 0 => x
  | t+1 =>
    let l := n - (t+1)
    if h : t < n then Equiv.swap l (l + (d ⟨t,h⟩).val) (shufflePath x t)
    else shufflePath x t

/-- A step in the increasing order. -/
theorem shufflePath_step (x : ℕ) {t : ℕ} (ht : t < n) :
    shufflePath d x (t+1) = Equiv.swap (n-(t+1)) (n-(t+1) + (d ⟨t,ht⟩).val)
      (shufflePath d x t) := by
  rw [shufflePath, dite_eq_left ht]

private theorem untouched {t x : ℕ} (hx : x < n-t) : shufflePath d x t = x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [shufflePath_step d x (by omega), ih (by omega)]
    exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)

private def digits {t : ℕ} (h : t ≤ n) (i : Fin t) : Fin (i.val + 1) :=
  d ⟨i.val, i.isLt.trans_le h⟩

private theorem suffix {t : ℕ} (h : t ≤ n) (i : Fin t) :
    shufflePath d (n-t+i.val) t = n-t + (shuffle t (digits d h) i).val := by
  induction t with
  | zero => exact Fin.elim0 i
  | succ t ih =>
    have ht : t < n := h
    let p : Fin (t+1) := d ⟨t,ht⟩
    let e := shuffle t (digits d ht.le)
    rw [shufflePath_step d _ ht, shuffle]
    change Equiv.swap (n-(t+1)) (n-(t+1) + p.val) _ =
      n-(t+1) + (Equiv.Perm.decomposeFin.symm (p, e) i).val
    refine Fin.cases ?_ (fun y ↦ ?_) i
    · rw [Equiv.Perm.decomposeFin_symm_apply_zero, untouched d (by simp; omega)]
      exact Equiv.swap_apply_left _ _
    have shift (a : Fin t) : n-(t+1)+a.succ.val = n-t+a.val := by
      rw [Fin.val_succ]
      omega
    have inj : Function.Injective (fun a : Fin (t+1) ↦ n-(t+1)+a.val) :=
      fun _ _ eq ↦ Fin.ext (Nat.add_left_cancel eq)
    rw [Equiv.Perm.decomposeFin_symm_apply_succ, shift, ih ht.le]
    have map := inj.map_swap 0 p (e y).succ
    dsimp only [Fin.val_zero, Nat.add_zero] at map
    rw [shift] at map
    exact map.symm

/-- At the end of the fold all n positions belong to the suffix. -/
theorem shufflePath_end (i : Fin n) : shufflePath d i.val n = (shuffle n d i).val := by
  have e := suffix d le_rfl i
  rw [Nat.sub_self, Nat.zero_add, Nat.zero_add] at e
  exact e

end OnlineMetricMatching.PathAllocation.FiniteCoins
