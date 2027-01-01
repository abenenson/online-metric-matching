module

public import OnlineMetricMatching.PathAllocation.Execution.Ensemble.EnsembleScriptMove

/-!
# Descent by local scans

At a split, scan the sites for the first leaf carrying the required sign
along its entire path. Both scans read the matrix before the exchange.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.EnsembleScript
open Finset Function
open scoped Classical

variable {D n : ℕ} {X : Type}

variable [Fintype X] [MetricSpace X] [ScanOrder X]
  (H : Levels X) (r : Fin D) {R : Rows D X} {h : ℕ} {a b : X} {i j : Fin D}

/-- First surplus path ending in the indicated cell. -/
def leaf (R : Rows D X) (h : ℕ) (a : X) (i j : Fin D) : X :=
  first a fun x ↦ H.cell h x = H.cell h a ∧
    ∀ k ≤ h, H.count R k x j < H.count R k x i

/-- The entire path test is a bounded scan, including the leaf itself. -/
theorem leaf_range (R : Rows D X) (h : ℕ) (a : X) (i j : Fin D) :
    leaf H R h a i j = first a fun x ↦ H.cell h x = H.cell h a ∧
      ∀ k ∈ range (h+1), H.count R k x j < H.count R k x i := by
  simp only [leaf, mem_range, Nat.lt_succ_iff]

def swap (h : ℕ) (a b : X) (i j : Fin D) (s : State D X n) : State D X n :=
  let x := leaf H s.rows h a i j
  let y := leaf H s.rows h b j i
  exec r (exec r s ⟨i, x, y⟩) ⟨j, y, x⟩

theorem swap_eq (hr : H.Good R) (hp : H.cell (h+1) a = H.cell (h+1) b)
    (ha : H.count R h a j < H.count R h a i)
    (hb : H.count R h b i < H.count R h b j) (y : Fin n → X) :
    swap H r h a b i j ⟨R, y⟩ = play r (H.swap hr hp ha hb).walk y := by
  unfold swap leaf
  rw [first_pick a (H.descend ha), first_pick b (H.descend hb)]
  rfl

/-- The second cell must have the opposite sign and share the parent. -/
def repair (h : ℕ) (a : X) (i j : Fin D) (s : State D X n) : State D X n :=
  let x := first a fun x ↦ H.cell (h+1) x = H.cell (h+1) a ∧
    H.count s.rows h x i < H.count s.rows h x j
  swap H r h a x i j s

theorem repair_eq (hr : H.Good R) (ha : H.count R h a j < H.count R h a i)
    (ex : ∃ x, H.cell (h+1) x = H.cell (h+1) a ∧ H.count R h x i < H.count R h x j)
    (y : Fin n → X) :
    repair H r h a i j ⟨R, y⟩ =
      play r (H.swap hr (pick ex).property.1.symm ha (pick ex).property.2).walk y := by
  unfold repair
  rw [first_pick a ex]
  exact swap_eq H r hr _ _ _ y

def prepare (high : Bool) (h : ℕ) (a : X) (i : Fin D) (s : State D X n) : State D X n :=
  let f := H.count s.rows h a
  if Levels.Extreme high f i then s
  else if high then repair H r h a (first i fun j ↦ f i < f j) i s
  else repair H r h a i (first i fun j ↦ f j < f i) s

theorem prepare_eq (hr : H.Good R) (high : Bool)
    (p : Levels.Extreme high (H.count R (h+1) a) i) (y : Fin n → X) :
    prepare H r high h a i ⟨R, y⟩ = play r (H.prepare hr high p).walk y := by
  by_cases good : Levels.Extreme high (H.count R h a) i
  · simp only [prepare, Levels.prepare, good, ↓reduceIte]
    rw [dite_eq_left good]
    rfl
  cases high
  · have g : ∃ j, H.count R h a j < H.count R h a i := by simpa [Levels.Extreme] using good
    let j := (pick g).val
    have hp : H.count R (h+1) a i ≤ H.count R (h+1) a j := by simpa using p j
    have ex := H.sibling (pick g).property (.inl hp)
    simp only [prepare, Levels.prepare, good, Bool.false_eq_true, ↓reduceIte]
    rw [dite_eq_right good]
    rw [first_pick i g]
    exact repair_eq H r hr (pick g).property ex y
  · have g : ∃ j, H.count R h a i < H.count R h a j := by simpa [Levels.Extreme] using good
    let j := (pick g).val
    have hp : H.count R (h+1) a j ≤ H.count R (h+1) a i := by simpa using p j
    have ex := H.sibling (pick g).property (.inl hp)
    simp only [prepare, Levels.prepare, good, ↓reduceIte]
    rw [dite_eq_right good]
    rw [first_pick i g]
    exact repair_eq H r hr (pick g).property ex y

/-- Count down from the parent height to zero. -/
def path (high : Bool) (a : X) (i : Fin D) : ℕ → State D X n → State D X n
  | 0, s => s
  | k+1, s => path high a i k (prepare H r high k a i s)

theorem path_eq (hr : H.Good R) (high : Bool) (p : Levels.Extreme high (H.count R h a) i)
    (y : Fin n → X) :
    path H r high a i h ⟨R, y⟩ = play r (H.path hr high p).walk y := by
  induction h generalizing R y with
  | zero => rfl
  | succ k ih =>
    let t := H.prepare hr high p
    let u := H.path t.valid.1.good high t.valid.2.1
    rw [path, prepare_eq H r hr high p]
    exact (ih t.valid.1.good t.valid.2.1 (play r t.walk y).tokens).trans
      (play_join r t.walk u.walk y).symm

end OnlineMetricMatching.PathAllocation.EnsembleScript
