module

public import OnlineMetricMatching.PathAllocation.Rounding.Ensemble

/-!
# Data equations for implementing one arrival

The scan lemma `pick_scan` fixes every individual search. These equations
separate the two-row edit, the token routing, the label scan and the
physical assignment from their proof certificates.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation
open Finset Function
open scoped Classical

open ScanOrder

variable {X L : Type} {D n : ℕ}

section Labels

variable [Fintype L] [DecidableEq L] [ScanOrder L]

/-- Assign the tail first. At the head take the lowest numbered copy
at this site that the tail did not use. -/
theorem giveLabels_push (v : L → X) (a : X) (y : Fin n → X)
    (cap : ∀ z, inventory (push a y) z ≤ inventory v z)
    (old : ∀ z, inventory y z ≤ inventory v z) :
    let b := (giveLabels v y old).val
    let q := (giveLabels v (push a y) cap).val
    Fin.tail q = b ∧ ∀ l, l ∉ used b → v l = a → index (q 0) ≤ index l := by
  dsimp only
  unfold giveLabels
  rw [Fin.consInduction, Fin.consCases_cons]
  refine ⟨rfl, ?_⟩
  intro l hl e
  exact pick_min (p := fun m ↦ m ∉ used (giveLabels v y old).val ∧ v m = a)
    ⟨l, hl, e⟩ (x := l) ⟨hl, e⟩

end Labels

variable [MetricSpace X]

theorem Walk.route_join {R S T : Rows D X} {c d : Fin D → ℝ} {m : ℕ}
    (p : Walk R S c m) (q : Walk S T d n) (i : Fin D) {k : ℕ}
    (y : Fin k → X) (e : inventory y = R i) :
    ((p.join q).route i y e).val =
      (q.route i (p.route i y e).val (p.route i y e).property.1).val := by
  rfl

/-- A move in this row takes the first token still at its source. -/
theorem Walk.route_step (R : Rows D X) (i : Fin D) (a b : X) (live : 0 < R i a)
    (y : Fin n → X) (e : inventory y = R i) :
    let nz : (∑ r, unitAt (y r) a) ≠ 0 := by
      change inventory y a ≠ 0
      rw [e]
      exact live.ne'
    let j := (pick (exists_ne_zero_of_sum_ne_zero nz)).val
    ((Walk.step R i a b live).route i y e).val = update y j b := by
  simp only [route, ↓reduceDIte]

theorem Walk.route_other (R : Rows D X) {i j : Fin D} (ij : i ≠ j) (a b : X)
    (live : 0 < R j a) (y : Fin n → X) (e : inventory y = R i) :
    ((Walk.step R j a b live).route i y e).val = y := by
  simp only [route, ij, ↓reduceDIte]

section Pair

variable [Fintype L] [DecidableEq L] [ScanOrder L]

/-- Route the current row, assign free labels in order, and reconcile.
This equation exposes the data even when the inventory proofs are opaque. -/
theorem Pairing.serveData_eq (v : L → X) (p : Pairing L n)
    {R S : Rows D X} {c : Fin D → ℝ} {fuel : ℕ}
    (a : X) (w : Walk (addRequest R a) S c fuel) (i : Fin D)
    (old : inventory (v ∘ p.virtual) = R i) (cap : ∀ z, S i z ≤ inventory v z) :
    let y := w.route i (push a (v ∘ p.virtual)) (by
      funext z
      rw [inventory_push, old, add_comm]
      rfl)
    let b := giveLabels v y.val (by rw [y.property.1]; exact cap)
    (p.serveData v a w i old cap).val =
      (p.reconcile v a (b.val 0) (Fin.tail b.val)
        (by rw [push, Fin.cons_self_tail]; exact b.property.1)).val := by
  rfl

omit [ScanOrder L] in
/-- Update the permutation with one transposition, using its current
inverse on the old virtual label. -/
theorem Pairing.remap_push (v : L → X) (i j : L) (a b : Fin n → L)
    (ha : Injective (push i a)) (hb : Injective (push j b)) :
    let e := (remap v a b (inj_push.mp ha).2 (inj_push.mp hb).2).val
    (remap v (push i a) (push j b) ha hb).val =
      (Equiv.swap i (e.symm j)).trans e := by
  rfl

omit [ScanOrder L] in
theorem Pairing.reconcile_perm (v : L → X) (p : Pairing L n) (a : X)
    (j : L) (b : Fin n → L) (hb : Injective (push j b)) :
    (p.reconcile v a j b hb).val.perm =
      (remap v b p.virtual (inj_push.mp hb).2 p.inj).val.trans p.perm := by
  rfl

end Pair

section Sites

variable [Fintype X] [ScanOrder X] {H : Levels X}

theorem Levels.swap_rows {R : Rows D X} {i j : Fin D} {a b : X} {h : ℕ}
    (hr : H.Good R) (hp : H.cell (h+1) a = H.cell (h+1) b)
    (ha : H.count R h a j < H.count R h a i)
    (hb : H.count R h b i < H.count R h b j) :
    let x := (pick (H.descend ha)).val
    let y := (pick (H.descend hb)).val
    (H.swap hr hp ha hb).rows = move (move R i x y) j y x := by
  rfl

/-- Spend one tick at the first site with positive remaining demand.
The residual sum and source bound certify the smaller loop. -/
theorem Levels.ticks_succ {R : Rows D X} (hd : 0 < D) (a : X) (hr : H.Good R)
    (s : X → ℕ) (total : ∑ z, s z = n+1) (enough : ((n+1 : ℕ) : ℤ) ≤ mass R a) :
    let b := (pick (exists_ne_zero_of_sum_ne_zero
      (show ∑ z, s z ≠ 0 by rw [total]; omega))).val
    let t := fun z ↦ s z - if z = b then 1 else 0
    let first := H.transferData hd hr (a := a) (by omega) b
    ∃ (sum : ∑ z, t z = n) (live : (n : ℤ) ≤ mass first.rows a),
      let rest := H.ticks hd a first.valid.1 t n sum live
      let all := H.ticks hd a hr s (n+1) total enough
      all.rows = rest.rows ∧ all.charges = first.charges + rest.charges := by
  intro b t first
  have nz : s b ≠ 0 := (pick (exists_ne_zero_of_sum_ne_zero
    (show ∑ z, s z ≠ 0 by rw [total]; omega))).property.2
  have e (z) : t z + (if z = b then 1 else 0) = s z := by
    unfold t
    split <;> subst_vars <;> omega
  have sm := congrArg (fun f : X → ℕ ↦ ∑ z, f z) (funext e)
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte, total] at sm
  have live : (n : ℤ) ≤ mass first.rows a := by
    rw [first.valid.2.1]
    unfold unitAt
    split_ifs <;> omega
  exact ⟨by omega, live, rfl, rfl⟩

variable [Fintype L] [DecidableEq L] [ScanOrder L] {v : L → X}

/-- Both occupancy and the selected row's pairing can be read directly
from the common request computation, without searching for a state. -/
theorem Ensemble.advance_data (p : Ensemble H v D n) (hd : 0 < D) (a : X) (s : X → ℕ)
    (hs : ∑ z, s z = D) (bound : ∀ z, mass p.rows z + s z ≤ D * inventory v z) :
    let t := H.requestData hd p.good a s hs (inventory v) bound
    let q := p.advance hd a s hs bound
    q.rows = t.rows ∧ q.movement = p.movement + t.charges ∧
      ∀ i, q.pair i = (Pairing.serveData v (p.pair i) a t.walk i (p.rep i)
        (t.valid.2.2.1 i)).val := by
  unfold advance extend
  exact ⟨rfl, rfl, fun _ ↦ rfl⟩

end Sites
end OnlineMetricMatching.PathAllocation
