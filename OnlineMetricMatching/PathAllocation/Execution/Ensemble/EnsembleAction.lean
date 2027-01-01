module

public import OnlineMetricMatching.PathAllocation.Service.BatchedPolicy
public import OnlineMetricMatching.PathAllocation.Execution.Ensemble.EnsembleLabels
public import OnlineMetricMatching.PathAllocation.Execution.Ensemble.EnsembleScript

/-!
# One selected row of a marked policy

`request_push` identifies the count matrix and every routed token. `update_push`
identifies both label arrays and the physical answer. For a chronological input,
`request_newest` and `update_newest` use the physical batch directly. `update_final`
reads that same answer in the assignment at any later admissible horizon.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.EnsembleAction
open Transport

variable {X Y L : Type} [Fintype L] {n m : ℕ}

/-- The answer given at arrival `n` occupies the reverse index at horizon `m`. -/
theorem run_newest (R : Rule Y L) (u : ℕ → Y) (hn : n < m) (hm : m ≤ Fintype.card L) :
    R.run (newest (n+1) u) (hn.trans_le hm) 0 =
      R.run (newest m u) hm (Fin.rev ⟨n, hn⟩) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hn) with lt | rfl
    · have idx : Fin.rev (⟨n, hn⟩ : Fin (m+1)) = (Fin.rev (⟨n, lt⟩ : Fin m)).succ :=
        Fin.rev_castSucc (⟨n, lt⟩ : Fin m)
      rw [idx, newest_push u m]
      exact (ih lt (Nat.le_of_succ_le hm)).trans
        (congrFun (R.past (newest m u) (u m) hm) (Fin.rev ⟨n, lt⟩)).symm
    · rw [show Fin.rev (⟨n, hn⟩ : Fin (n+1)) = 0 from Fin.rev_last n]

variable [Fintype X] [MetricSpace X] [DecidableEq L] [ScanOrder X] [ScanOrder L]

section Marked

variable {D : ℕ} {v : L → X} {loc : Y → X} (P : MarkedPolicy v D loc)
  (H : Levels X) (i : Fin D)

/-- Virtual copies and their physical permutation in the chosen row. -/
def pair (x : Fin n → Y) (h : n ≤ Fintype.card L) : Pairing L n :=
  (P.run H x h).val.pair i

/-- The full matrix together with the sites of the chosen row's virtual copies. -/
def state (x : Fin n → Y) (h : n ≤ Fintype.card L) : EnsembleScript.State D X n :=
  ⟨(P.run H x h).val.rows, v ∘ (pair P H i x h).virtual⟩

/-- Initially the matrix is zero, the virtual array empty and the permutation identity. -/
theorem initial (x : Fin 0 → Y) (h : 0 ≤ Fintype.card L) :
    state P H i x h = ⟨0, Fin.elim0⟩ ∧ (pair P H i x h).virtual = Fin.elim0 ∧
      (pair P H i x h).perm = Equiv.refl L := by
  unfold state pair
  rw [MarkedPolicy.run]
  exact ⟨congrArg (EnsembleScript.State.mk 0) (funext fun j ↦ j.elim0), rfl, rfl⟩

/-- The computation retains both arrays and emits the policy's newest physical label. -/
theorem update_push [DecidableEq X] (x : Fin n → Y) (a : Y) (h : n+1 ≤ Fintype.card L)
    (fallback : L) :
    let p := pair P H i x (Nat.le_of_succ_le h)
    let st := EnsembleScript.request H i (loc a) (P.service x a)
      (state P H i x (Nat.le_of_succ_le h))
    let q := pair P H i (push a x) h
    EnsembleLabels.update v p.virtual p.perm st.tokens fallback =
      ⟨q.virtual, q.perm, (P.row H i).run (push a x) h 0⟩ := by
  let p := (P.run H x (Nat.le_of_succ_le h)).val
  have room := P.room H x (P.run H x (Nat.le_of_succ_le h)) a h
  have route := EnsembleScript.request_route H i P.positive p.good (loc a) (P.service x a)
    (P.total x a h) (inventory v) room _ (p.rep i)
  dsimp only [state, pair, MarkedPolicy.row]
  rw [P.run_push, route]
  exact EnsembleLabels.update_advance p P.positive (loc a) (P.service x a)
    (P.total x a h) room i fallback

/-- Routing agrees token by token, even for several virtual copies at one site. -/
theorem request_push (x : Fin n → Y) (a : Y) (h : n+1 ≤ Fintype.card L) :
    EnsembleScript.request H i (loc a) (P.service x a) (state P H i x (Nat.le_of_succ_le h)) =
      state P H i (push a x) h := by
  classical
  let p := (P.run H x (Nat.le_of_succ_le h)).val
  let q := pair P H i (push a x) h
  let st := EnsembleScript.request H i (loc a) (P.service x a)
    (state P H i x (Nat.le_of_succ_le h))
  have room := P.room H x (P.run H x (Nat.le_of_succ_le h)) a h
  have valid := EnsembleScript.request_valid H i P.positive p.good (loc a) (P.service x a)
    (P.total x a h) (inventory v) room _ (p.rep i)
  have cap : ∀ z, inventory st.tokens z ≤ inventory v z := by
    rw [show inventory st.tokens = st.rows i from valid.1]
    exact valid.2 i
  have labels : EnsembleLabels.labels v st.tokens (q.real 0) = q.virtual :=
    congrArg EnsembleLabels.Output.virtual (update_push P H i x a h (q.real 0))
  rw [EnsembleLabels.labels_eq _ _ _ cap] at labels
  have tokens : st.tokens = v ∘ q.virtual := by
    rw [← labels]
    exact (giveLabels v st.tokens cap).property.2.symm
  refine congrArg₂ EnsembleScript.State.mk ?_ tokens
  rw [P.run_push]
  exact (EnsembleScript.request_rows H i P.positive p.good (loc a) (P.service x a)
    (P.total x a h) (inventory v) room _).trans
    (p.advance_data P.positive (loc a) _ (P.total x a h) room).1.symm

end Marked

section Chronological

variable [DecidableEq X] [Nonempty X] {G M : ℕ} (g : BatchedGame X Y G M)
  (v : L → X) (loc : Y → X) (H : Levels X) (i : Fin (G*M)) (u : ℕ → Y)

/-- The physical batch alone supplies the next matrix and token sites. -/
theorem request_newest (h : n+1 ≤ Fintype.card L) :
    EnsembleScript.request H i (loc (u n)) (batch M (g.trace v u).physical n)
      (state (g.policy v loc) H i (newest n u) (Nat.le_of_succ_le h)) =
      state (g.policy v loc) H i (newest (n+1) u) h := by
  rw [← g.service_newest, newest_push u n]
  exact request_push (g.policy v loc) H i (newest n u) (u n) h

/-- Compute the selected arrays and answer on the prefix ending with `u n`. -/
theorem update_newest (h : n+1 ≤ Fintype.card L) (fallback : L) :
    let P := g.policy v loc
    let p := pair P H i (newest n u) (Nat.le_of_succ_le h)
    let st := EnsembleScript.request H i (loc (u n)) (batch M (g.trace v u).physical n)
      (state P H i (newest n u) (Nat.le_of_succ_le h))
    let q := pair P H i (newest (n+1) u) h
    EnsembleLabels.update v p.virtual p.perm st.tokens fallback =
      ⟨q.virtual, q.perm, (P.row H i).run (newest (n+1) u) h 0⟩ := by
  rw [← g.service_newest, newest_push u n]
  exact update_push (g.policy v loc) H i (newest n u) (u n) h fallback

/-- Retain the next prefix's arrays and identify the emitted answer at horizon `m`. -/
theorem update_final (hn : n < m) (hm : m ≤ Fintype.card L) (fallback : L) :
    let P := g.policy v loc
    let p := pair P H i (newest n u) (hn.le.trans hm)
    let st := EnsembleScript.request H i (loc (u n)) (batch M (g.trace v u).physical n)
      (state P H i (newest n u) (hn.le.trans hm))
    let q := pair P H i (newest (n+1) u) (hn.trans_le hm)
    EnsembleLabels.update v p.virtual p.perm st.tokens fallback =
      ⟨q.virtual, q.perm, (P.row H i).run (newest m u) hm (Fin.rev ⟨n, hn⟩)⟩ := by
  dsimp only
  rw [← run_newest _ u hn hm]
  exact update_newest g v loc H i u (hn.trans_le hm) fallback

end Chronological
end OnlineMetricMatching.PathAllocation.EnsembleAction
