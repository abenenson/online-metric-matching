module

public import OnlineMetricMatching.PathAllocation.Execution.Hierarchy.ArrayCellsKeys
public import OnlineMetricMatching.PathAllocation.Execution.Offers.ArrayBudgetScales

/-!
# Array lengths and tree distance

The length expression includes the root's formal length. The distance sum
only visits nonroot rows, charging the edges left after cancellation.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayCells

open LocalArrays
open LocalArrays.Expr (lit ifLE index acc idx)
open ArraySites (Reads siteCount)
open ArrayRaw (sameRefined)
open scoped Classical

variable {Γ : Scope}
variable {u : Input} {a : Mem} {z : Γ.Val} {s b : ℕ}

private theorem scale_spec {i : Expr Γ ℕ} {j : ℕ} (hb : budget u.k ≤ b)
    (hi : Reads u a z s b i j) (hj : j ≤ topLevel u.k + 1) :
    Reads u a z s b ((lit 4).cast.powR i) ((4 : ℝ) ^ j) := by
  have hl := hj.trans (ArrayRaw.levels_le _)
  have h4 : 4 ≤ b := by unfold budget at hb; omega
  have hlen : j ≤ b := by unfold budget at hb; omega
  refine ⟨⟨by omega, ⟨h4, trivial⟩, hi.ok, hi.eval.trans_le hlen⟩, ?_⟩
  change (Expr.level i).eval u a z = _
  rw [Expr.level_eval, hi.eval]

private theorem cast_edges (p q j : ℕ) (P : Prop) [Decidable P] :
    ((if p ≤ j then
      if q ≤ j then (if 1 ≤ (if P then 1 else 0 : ℕ) then 0 else 2) else 1
    else if q ≤ j then 1 else 0 : ℕ) : ℝ) = VertexSlots.edgeCount p q j P := by
  by_cases h : P <;> by_cases hp : p ≤ j <;> by_cases hq : q ≤ j <;>
    simp [VertexSlots.edgeCount, hp, hq, h]

variable {X : Type} [Fintype X] {e : Fin (Fintype.card X) ≃ X} {D : SiteMetric X}
  {run : Fin 2} {Ω : Tape X (topLevel u.k + 1)}
  (c : ArrayRaw.Context u b e D run Ω) (hk : 1 ≤ u.k) (hb : budget u.k ≤ b)
  {r i x y : Expr Γ ℕ} {l t : Fin (Fintype.card X)}

local notation "T" => SampleTree.H (n := topLevel u.k) D Ω
local notation "V" => VertexSlots.slots T e

variable [Nonempty X]

include c hk hb

theorem len_spec {v : (T).Vertex} (hx : Reads u a z s b x ((V).key v)) :
    Reads u a z s b (len x) ((T).len v) :=
  scale_spec hb (height_spec c hk hb hx) ((T).present v).1

/-- Two present paths contribute either zero or two edges. A single path contributes one. -/
theorem edges_spec {v w : (T).Vertex} {j : Fin (topLevel u.k + 1)}
    (hr : Reads u a z s b r run.val) (hx : Reads u a z s b x ((V).key v))
    (hy : Reads u a z s b y ((V).key w)) (hi : Reads u a z s b i j.val) :
    Reads u a z s b (edges r x y i).cast (VertexSlots.edgeCount ((T).ht v) ((T).ht w) j.val
      (D.refined Ω j (e (VertexSlots.first T e v)) =
        D.refined Ω j (e (VertexSlots.first T e w)))) := by
  have h2 : 2 ≤ b := by unfold budget at hb; omega
  have zero : Reads u a z s b (lit 0) 0 := ⟨Nat.zero_le _, rfl⟩
  have one : Reads u a z s b (lit 1) 1 := ⟨(ArrayRaw.one_le _).trans c.budget, rfl⟩
  have two : Reads u a z s b (lit 2) 2 := ⟨h2, rfl⟩
  have same := c.sameRefined hr hi (representative_spec c hk hb hx)
    (representative_spec c hk hb hy)
  have hw := height_spec c hk hb hy
  have he := branch (height_spec c hk hb hx) hi (branch hw hi (branch one same zero two) one)
    (branch hw hi one zero)
  exact ⟨⟨he.ok, trivial⟩, (congrArg Nat.cast he.eval).trans (cast_edges _ _ _ _)⟩

/-- Exact distance on arbitrary typed keys, including a key at the root. -/
theorem distance_spec {v w : (T).Vertex} (hr : Reads u a z s b r run.val)
    (hx : Reads u a z s b x ((V).key v)) (hy : Reads u a z s b y ((V).key w)) :
    Reads u a z s b (distance r x y) ((T).dist v w) := by
  rw [VertexSlots.sample_dist_of_key D Ω e (VertexSlots.key T e v) (VertexSlots.key T e w)]
  let term : Expr Γ.indexed ℝ :=
    (lit 4).cast.powR idx * (edges r.outer x.outer y.outer idx).cast
  have ht (j : Fin (topLevel u.k + 1)) :
      Reads u a (Γ := Γ.indexed) (z, j.val) s b term ((4 : ℝ) ^ j.val *
        VertexSlots.edgeCount ((T).ht v) ((T).ht w) j.val
          (D.refined Ω j (e (VertexSlots.first T e v)) =
            D.refined Ω j (e (VertexSlots.first T e w)))) := by
    have hi : Reads u a (Γ := Γ.indexed) (z, j.val) s b idx j.val := ⟨trivial, rfl⟩
    have hl := scale_spec hb hi j.isLt.le
    have he := edges_spec c hk hb (hr.outer _) (hx.outer _) (hy.outer _) hi
    exact ⟨⟨hl.ok, he.ok, by intro h; cases h⟩, congrArg₂ (· * ·) hl.eval he.eval⟩
  have hn := ArrayRaw.levels_spec (a := a) (z := z) (s := s) c.budget
  refine ⟨⟨hn.ok, hn.eval.trans_le ((ArrayRaw.levels_le _).trans c.budget),
    fun j hj ↦ (ht ⟨j, hj.trans_eq hn.eval⟩).ok⟩, ?_⟩
  change (∑ j ∈ Finset.range (ArrayRaw.levels.eval u a z), term.eval u a (z, j)) = _
  rw [hn.eval, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun j _ ↦ (ht j).eval

end OnlineMetricMatching.PathAllocation.ArrayCells
