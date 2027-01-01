module

public import OnlineMetricMatching.PathAllocation.Execution.Hierarchy.ArrayCells
public import OnlineMetricMatching.PathAllocation.Execution.Game.ArrayGameInput
public import OnlineMetricMatching.PathAllocation.Execution.Slots.ArraySlotCode
public import OnlineMetricMatching.PathAllocation.Execution.Slots.GameSlotsBounds

/-!
# Possible remaining counts in a sampled cell

The address of a count is the remaining capacity itself. `counts_spec` checks
both the number of rows used inside the cell and the space available outside.
The bounds for entries and atoms include holes in the sampled vertex layout.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayCounts

open Finset LocalArrays
open LocalArrays.Expr (lit idx ifLE sumN)
open ArraySites (Reads siteCount)
open scoped Classical

variable {Γ : Scope}

/-- The cell tests and the full padded game share one polynomial budget. -/
def budget (k : ℕ) := ArrayCells.budget k + (k+1)^100

theorem budget_poly : RunningTime.RAM.Poly budget :=
  .add ArrayCells.budget_poly (.pow 100 (.add .input (.const 1)))

theorem cells_le (k : ℕ) : ArrayCells.budget k ≤ budget k := Nat.le_add_right ..

/-- Include the capacity of a site exactly when it belongs to the cell. -/
def contribution (R A x : Expr Γ ℕ) : Expr Γ ℕ :=
  ifLE (lit 1) (ArrayCells.cell R A x) (ArrayGameInput.cap x) (lit 0)

/-- Scan the numbered sites at the supplied vertex address, including the root. -/
def cellCap (R A : Expr Γ ℕ) : Expr Γ ℕ :=
  sumN siteCount (contribution R.outer A.outer idx)

/-- All capacity not in the cell is available in its complement. -/
def outside (R A : Expr Γ ℕ) : Expr Γ ℕ := ArrayGameInput.m - cellCap R A

/-- A candidate remaining count determines how many rows were used inside. -/
def counts (R N A : Expr Γ ℕ) : SlotCode Γ where
  size := (cellCap R A).succ
  active i :=
    let used := cellCap R A - i
    ifLE used N (Expr.indicator (N - used) (outside R A)) (lit 0)

variable {X : Type} [Fintype X] [Nonempty X] [MetricSpace X]
  {t s b : ℕ} {u : Input} {a : Mem} {z : Γ.Val}
  {e : Fin (Fintype.card X) ≃ X} {run : Fin 2}
  {G : SampleGame.Data X (Fin (t+1)) (topLevel u.k) u.k}
  (h : ArrayGameInput.Context u a s b e run G)

local notation "V" => VertexSlots.slots G.H e

/-- Every level has a row of site columns. The last row contains the root. -/
theorem vertex_size : (V).size = (topLevel u.k + 1 + 1) * Fintype.card X := rfl

include h

theorem vertex_size_le : (V).size ≤ (u.k+1)^5 :=
  VertexSlots.sample_size_le G.D e h.hk h.raw.sites_le G.ω

/-- All physical lengths and strides follow from the actual game inputs. -/
theorem bounds : GameSlots.Bounds G e V :=
  GameSlots.bounds G e V h.hk h.raw.sites_le (vertex_size_le h) h.hcap h.total.le h.small

theorem entries_le : (GameSlots.entries G e V).size ≤ b :=
  (bounds h).product.trans ((ArrayGameInput.base_le _).trans h.budget)

theorem atoms_le : (GameSlots.atoms G e V).size ≤ b :=
  (bounds h).expansion.trans ((ArrayGameInput.base_le _).trans h.budget)

private theorem total_le : (∑ x, G.cap x) ≤ b :=
  (h.total.le.trans h.small).trans ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans
    ((Nat.pow_le_pow_right (Nat.succ_pos _) (by decide : 10 ≤ 100)).trans
      ((ArrayGameInput.base_le _).trans h.budget)))

omit h in
private theorem sub_read {i j : Expr Γ ℕ} {x y : ℕ}
    (hi : Reads u a z s b i x) (hj : Reads u a z s b j y) (hy : y ≤ b) :
    Reads u a z s b (i - j) (x - y) :=
  ⟨⟨hi.ok, hj.ok, hj.eval.trans_le hy⟩, congrArg₂ Nat.sub hi.eval hj.eval⟩

variable (hb : budget u.k ≤ b) {R N A : Expr Γ ℕ} {v : G.H.Vertex}

include hb

private theorem contribution_spec (hR : Reads u a z s b R run.val)
    (hA : Reads u a z s b A ((V).key v)) (l : Fin (Fintype.card X)) :
    Reads u a (Γ := Γ.indexed) (z, l.val) s b (contribution R.outer A.outer idx)
      (if G.H.cell v (e l) then G.cap (e l) else 0) := by
  have index : Reads u a (Γ := Γ.indexed) (z, l.val) s b idx l.val := ⟨trivial, rfl⟩
  have member := ArrayCells.cell_spec h.raw h.hk ((cells_le _).trans hb) (v := v) (l := l)
    (hR.outer l.val) (hA.outer l.val) index
  have site : Reads u a (Γ := Γ.indexed) (z, l.val) s b idx (e.symm (e l)).val := by
    rw [Equiv.symm_apply_apply]
    exact index
  have capacity := h.cap_read (x := e l) site
  have one := h.hk.trans (h.controls (v := z)).size_le
  have read := ArrayCells.branch (x := lit 1) (p := 1) (yes := ArrayGameInput.cap idx)
    (no := lit 0) (f := 0) ⟨one, rfl⟩ member capacity ⟨Nat.zero_le _, rfl⟩
  by_cases hx : G.H.cell v (e l) <;> simpa [contribution, hx] using read

/-- The scan is over sites, even if several copies have the same location. -/
theorem cellCap_spec (hR : Reads u a z s b R run.val)
    (hA : Reads u a z s b A ((V).key v)) :
    Reads u a z s b (cellCap R A) (PathAllocation.cellCap G.cap (G.H.cell v)) := by
  have n := h.raw.count (a := a) (z := z) (s := s)
  have term := contribution_spec h hb hR hA
  constructor
  · have len := ArrayCells.count_le h.raw ((cells_le _).trans hb)
    refine ⟨n.ok, n.eval.trans_le len, fun i hi ↦ ?_⟩
    let l : Fin (Fintype.card X) := ⟨i, lt_of_lt_of_eq hi n.eval⟩
    refine ⟨(term l).ok, (term l).eval.trans_le ?_⟩
    split
    · exact (single_le_sum (f := G.cap) (fun _ _ ↦ Nat.zero_le _) (mem_univ _)).trans
        (total_le h)
    · exact Nat.zero_le _
  change (∑ j ∈ range (siteCount.eval u a z),
    (contribution R.outer A.outer idx).eval u a (z, j)) = _
  rw [n.eval, ← Fin.sum_univ_eq_sum_range]
  refine (sum_congr rfl fun l _ ↦ (term l).eval).trans ?_
  exact e.sum_comp (fun x ↦ if G.H.cell v x then G.cap x else 0)

/-- Subtraction from total capacity also gives the correct zero at the root. -/
theorem outside_spec (hR : Reads u a z s b R run.val)
    (hA : Reads u a z s b A ((V).key v)) :
    Reads u a z s b (outside R A) (PathAllocation.cellCap G.cap (fun x ↦ ¬ G.H.cell v x)) := by
  have split : PathAllocation.cellCap G.cap (G.H.cell v) +
      PathAllocation.cellCap G.cap (fun x ↦ ¬ G.H.cell v x) = G.m := by
    unfold PathAllocation.cellCap
    rw [← sum_add_distrib, ← h.total]
    exact sum_congr rfl fun x _ ↦ by by_cases hx : G.H.cell v x <;> simp [hx]
  have r := sub_read h.m_read (cellCap_spec h hb hR hA)
    ((cellCap_le _ _).trans (total_le h))
  exact ⟨r.ok, r.eval.trans (by rw [← split, Nat.add_sub_cancel_left])⟩

/-- Every in-range key is accepted exactly when its remaining count is possible.
The supplied vertex key may be the root. -/
theorem counts_spec (hR : Reads u a z s b R run.val) (hN : Reads u a z s b N (t+1))
    (hA : Reads u a z s b A ((V).key v)) :
    (counts R N A).Spec (GameSlots.counts G v) u a z s b := by
  have inside := cellCap_spec h hb hR hA
  have other := outside_spec h hb hR hA
  have room := ((bounds h).count v).trans ((ArrayGameInput.base_le _).trans h.budget)
  refine ⟨⟨⟨inside.ok, trivial⟩, congrArg Nat.succ inside.eval⟩, room, ?_⟩
  intro i j hi hj
  have used := sub_read inside hi (hj.le.trans room)
  have rest := sub_read hN used ((Nat.sub_le _ _).trans ((cellCap_le _ _).trans (total_le h)))
  have one : Reads u a z s b (lit 1) 1 := ⟨h.hk.trans (h.controls (v := z)).size_le, rfl⟩
  have zero : Reads u a z s b (lit 0) 0 := ⟨Nat.zero_le _, rfl⟩
  have test := ArrayCells.branch used hN (ArrayCells.branch rest other one zero) zero
  have hit : (∃ x, (GameSlots.counts G v).key x = j) ↔
      PossibleCount G.cap (G.H.cell v) (t+1) ⟨j, hj⟩ := GameSlots.counts_hit G v ⟨j, hj⟩
  refine ⟨test.ok, test.eval.trans ?_⟩
  simp only [hit, PossibleCount, ← ite_and]

end OnlineMetricMatching.PathAllocation.ArrayCounts
