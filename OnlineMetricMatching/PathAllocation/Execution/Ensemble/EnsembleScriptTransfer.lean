module

public import OnlineMetricMatching.PathAllocation.Execution.Ensemble.EnsembleScriptPath

/-!
# One tick as an ordinary state transition

Read both extrema before the first exchange. The common row must be
chosen again from the updated counts. The two paths then keep it fixed.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.EnsembleScript
open Finset Function
open scoped Classical

variable {D n : ℕ} {X : Type}

variable [Fintype X] [MetricSpace X] [ScanOrder X]
  (H : Levels X) (r : Fin D) {R : Rows D X} {h : ℕ} {a b : X} {i j : Fin D}

def zeroRow (r : Fin D) : Fin D := ⟨0, Nat.zero_lt_of_lt r.isLt⟩

def start (h : ℕ) (a b : X) (s : State D X n) : State D X n :=
  let f := H.count s.rows h a
  let g := H.count s.rows h b
  let i := first (zeroRow r) fun i ↦ i ∈ univ ∧ ∀ j ∈ univ, f j ≤ f i
  let j := first (zeroRow r) fun j ↦ j ∈ univ ∧ ∀ i ∈ univ, g j ≤ g i
  if f j < f i then
    if g j < g i then repair H r h b i j s else s
  else s

theorem start_eq (hd : 0 < D) (hr : H.Good R)
    (ne : H.cell h a ≠ H.cell h b) (e : H.cell (h+1) a = H.cell (h+1) b)
    (y : Fin n → X) :
    start H r h a b ⟨R, y⟩ = play r (H.start hd hr ne e).walk y := by
  have un : (univ : Finset (Fin D)).Nonempty := ⟨r, mem_univ _⟩
  have hi := exists_max_image univ (H.count R h a) un
  have hj := exists_min_image univ (H.count R h b) un
  let i := (pick hi).val
  let j := (pick hj).val
  dsimp only [start]
  rw [first_pick _ hi, first_pick _ hj]
  by_cases ha : H.count R h a j < H.count R h a i
  · by_cases hb : H.count R h b j < H.count R h b i
    · have ex := H.sibling hb (.inr ⟨hr.range _ _ _ _, a, e, ne, ha⟩)
      simp only [Levels.start]
      rw [ite_eq_left ha, ite_eq_left hb, dite_eq_left ha, dite_eq_left hb]
      exact repair_eq H r hr hb ex y
    · simp only [Levels.start]
      rw [ite_eq_left ha, ite_eq_right hb, dite_eq_left ha, dite_eq_right hb]
      rfl
  · simp only [Levels.start]
    rw [ite_eq_right ha, dite_eq_right ha]
    rfl

/-- Largest separating height, or zero when there is none. -/
def splitHeight (a b : X) : ℕ :=
  ((range (H.top+1)).filter fun k ↦ H.cell k a ≠ H.cell k b).sup id

omit [ScanOrder X] [Fintype X] in
theorem splitHeight_le (a b : X) : splitHeight H a b ≤ H.top := by
  apply Finset.sup_le
  intro k hk
  exact Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hk).1)

def transfer (a b : X) (s : State D X n) : State D X n :=
  if a = b then s else
    let h := splitHeight H a b
    let t := start H r h a b s
    let i := first (zeroRow r) fun i ↦ Levels.Extreme true (H.count t.rows h a) i ∧
      Levels.Extreme false (H.count t.rows h b) i
    let u := path H r true a i h t
    let v := path H r false b i h u
    exec r v ⟨i, a, b⟩

theorem transfer_eq (hd : 0 < D) (hr : H.Good R) (pos : 0 < mass R a)
    (b : X) (y : Fin n → X) :
    transfer H r a b ⟨R, y⟩ = play r (H.transferData hd hr pos b).walk y := by
  by_cases ab : a = b
  · subst b
    simp only [transfer, Levels.transferData, ↓reduceIte]
    rw [dite_eq_left (rfl : a = a)]
    rfl
  let s := (range (H.top+1)).filter fun k ↦ H.cell k a ≠ H.cell k b
  have sn : s.Nonempty := ⟨0, by simp [s, H.zero, ab]⟩
  let h := s.max' sn
  have hs : splitHeight H a b = h := (sup'_eq_sup sn id).symm
  obtain ⟨mem, ne⟩ := mem_filter.mp (show h ∈ s from max'_mem _ _)
  have e : H.cell (h+1) a = H.cell (h+1) b := by
    have le := mem_range.mp mem
    have nt : h ≠ H.top := fun t ↦ ne (t.symm ▸ H.root a b)
    by_contra nn
    have : h+1 ≤ h := le_max' s _ (mem_filter.mpr ⟨mem_range.mpr (by omega), nn⟩)
    omega
  let t := H.start hd hr ne e
  let i := (pick t.valid.2).val
  let u := H.path t.valid.1.good true (pick t.valid.2).property.1
  have low : Levels.Extreme false (H.count u.rows h b) i := by
    rw [u.valid.2.2 h b (.inl le_rfl)]
    exact (pick t.valid.2).property.2
  let v := H.path u.valid.1.good false low
  have live : 0 < v.rows i a := by
    have p : 0 < mass v.rows a := by
      rwa [v.valid.1.total, u.valid.1.total, t.valid.1.total]
    exact (H.finish v.valid.1.good p ne e
      (fun k hk ↦ by rw [v.valid.2.2 k a (.inr ne)]; exact u.valid.2.1 k hk) v.valid.2.1).1
  let w := ((t.walk.join u.walk).join v.walk).join (.step v.rows i a b live)
  have code : play r (H.transferData hd hr pos b).walk y = play r w y := by
    simp only [Levels.transferData]
    rw [dite_eq_right ab]
    rfl
  rw [code, transfer, ite_eq_right ab]
  dsimp only
  rw [hs, start_eq H r hd hr ne e]
  rw [show (play r (H.start hd hr ne e).walk y).rows = t.rows from rfl, first_pick _ t.valid.2]
  unfold w
  rw [play_join, play_join, play_join, play_step]
  change exec r (path H r false b i h
      (path H r true a i h ⟨t.rows, (play r t.walk y).tokens⟩)) ⟨i, a, b⟩ = _
  rw [path_eq H r t.valid.1.good true (pick t.valid.2).property.1]
  exact congrArg (fun z ↦ exec r z ⟨i, a, b⟩)
    (path_eq H r u.valid.1.good false low (play r u.walk (play r t.walk y).tokens).tokens)

theorem transfer_execute (hd : 0 < D) (hr : H.Good R) (pos : 0 < mass R a)
    (b : X) (y : Fin n → X) :
    transfer H r a b ⟨R, y⟩ =
      execute r ⟨R, y⟩ (H.transferData hd hr pos b).walk.script.val :=
  (transfer_eq H r hd hr pos b y).trans (execute_script _ _ _).symm

theorem transfer_route (hd : 0 < D) (hr : H.Good R) (pos : 0 < mass R a)
    (b : X) (y : Fin n → X) (e : inventory y = R r) :
    let t := H.transferData hd hr pos b
    transfer H r a b ⟨R, y⟩ = ⟨t.rows, (t.walk.route r y e).val⟩ :=
  (transfer_eq H r hd hr pos b y).trans (play_route r _ y e)

end OnlineMetricMatching.PathAllocation.EnsembleScript
