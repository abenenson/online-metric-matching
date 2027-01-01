module

public import OnlineMetricMatching.PathAllocation.Execution.Offers.ArrayOfferRead
public import OnlineMetricMatching.PathAllocation.Execution.Game.ArraySupportAllowed
public import OnlineMetricMatching.PathAllocation.Execution.Offers.ArrayWitness

/-!
# Offer edges in the fixed route table

`weight_spec` and `edge_spec` cover every source vertex. The root has no
incoming scale, so the height guard bypasses its menu. At a nonroot source
the terminal test is independent of the site and radius in the witness.
`eligible_spec` also checks the endpoint, including a stop at a dead terminal.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayOfferEdge

open LocalArrays
open Expr (lit ifLE)
open ArraySites (Reads)
open ArrayOfferRead (acceptedBin)
open SampleTree (depth)
open scoped Classical

variable {Γ : Scope}

/-- Support and witness tests share the same bound. -/
def budget (k : ℕ) := ArrayOfferRead.budget k + ArraySupport.budget k

theorem budget_poly : RunningTime.RAM.Poly budget :=
  .add ArrayOfferRead.budget_poly ArraySupport.budget_poly

/-- Zero at the root and the quoted weight elsewhere. -/
def weight (run v o : Expr Γ ℕ) : Expr Γ ℝ :=
  ifLE ArrayRaw.levels (ArrayCells.height v) (lit 0).cast (ArrayOfferRead.weight run v o)

/-- Check the terminal before searching it for a witness at an accepted radius. -/
def edge (run v o t : Expr Γ ℕ) : Expr Γ ℕ :=
  ifLE ArrayRaw.levels (ArrayCells.height v) (lit 0)
    (ArraySupport.both (ArraySupport.terminal run v t)
      (ArrayWitness.eligible run v (ArrayOfferRead.site o) t (ArrayOfferRead.tag o)
        (ArrayOfferRead.budgetAt run v o)))

/-- The final endpoint must be allowed by the support below the terminal. -/
def eligible (run v o t d : Expr Γ ℕ) : Expr Γ ℕ :=
  ArraySupport.both (edge run v o t) (ArraySupport.allowed run v t d)

private theorem tag_eq {k : ℕ} (j : Option (SampleMenu.B k)) :
    (GameSlots.bin k).option.key j = ArrayWitness.tagCode j := by
  cases j with
  | none => rfl
  | some h => exact Nat.add_comm h.val 1

variable {u : Input} {a : Mem} {z : Γ.Val} {s b t : ℕ}
    {X : Type} [Fintype X] [Nonempty X] [MetricSpace X]
    {e : Fin (Fintype.card X) ≃ X} {run : Fin 2}
    {G : SampleGame.Data X (Fin (t+1)) (topLevel u.k) u.k}
    (ctx : ArrayGameInput.Context u a s b e run G) (hb : budget u.k ≤ b)
    {v w d : G.H.Vertex} {o : ArrayOfferIndex.Offer t u.k}
    {R A O T E : Expr Γ ℕ}

local notation "V" => VertexSlots.slots G.H e
local notation "F" => SampleMenu.offers G.D G.ω u.k (depth u.k) G.xs v

private theorem menu_le (k : ℕ) : ArrayOfferRead.budget k ≤ budget k := Nat.le_add_right ..
private theorem support_le (k : ℕ) : ArraySupport.budget k ≤ budget k := Nat.le_add_left ..

include ctx hb

/-- Only the branch selected by the vertex height needs to be readable. -/
private theorem byHeight {α : Type} [Bank α] {root body : Expr Γ α} {value : α}
    (ha : Reads u a z s b A ((V).key v))
    (atRoot : ¬ G.H.ht v < topLevel u.k + 1 → Reads u a z s b root value)
    (below : G.H.ht v < topLevel u.k + 1 → Reads u a z s b body value) :
    Reads u a z s b (ifLE ArrayRaw.levels (ArrayCells.height A) root body) value := by
  have hl : Reads u a z s b ArrayRaw.levels (topLevel u.k + 1) :=
    ArrayRaw.levels_spec ctx.raw.budget
  have hh := ArrayCells.height_spec ctx.raw ctx.hk
    (ArraySupport.cells_le ((support_le _).trans hb)) ha
  have test : ArrayRaw.levels.eval u a z ≤ (ArrayCells.height A).eval u a z ↔
      ¬ G.H.ht v < topLevel u.k + 1 := by
    rw [hl.eval, hh.eval]
    exact not_lt.symm
  refine ⟨⟨hl.ok, hh.ok, fun h ↦ (atRoot (test.mp h)).ok,
    fun h ↦ (below (not_not.mp (mt test.mpr h))).ok⟩, ?_⟩
  by_cases h : G.H.ht v < topLevel u.k + 1
  · exact (ite_eq_right (fun p ↦ test.mp p h)).trans (below h).eval
  exact (ite_eq_left (test.mpr h)).trans (atRoot h).eval

variable (hr : Reads u a z s b R run.val)
    (ha : Reads u a z s b A ((VertexSlots.slots G.H e).key v))
    (ho : Reads u a z s b O ((GameSlots.offer t u.k).key o))
    (ht : Reads u a z s b T ((VertexSlots.slots G.H e).key w))

include hr ha ho

/-- Exact fixed weight. A rejected quote can have zero weight even below the root. -/
theorem weight_spec : Reads u a z s b (weight R A O) (((FlowAtoms.fixed G).routes v).weight o) := by
  change Reads u a z s b _ (if h : G.H.ht v < topLevel u.k + 1 then
    ((F) h).weight o else 0)
  refine byHeight ctx hb ha ?_ ?_
  · intro h
    rw [dite_eq_right h]
    exact ⟨⟨Nat.zero_le _, trivial⟩, Nat.cast_zero⟩
  intro h
  rw [dite_eq_left h]
  exact ArrayOfferRead.weight_spec ctx ((menu_le _).trans hb) h hr ha ho

include ht

/-- The fixed edge bit includes terminal membership and the entire menu witness. -/
theorem edge_spec : Reads u a z s b (edge R A O T)
    (if ((FlowAtoms.fixed G).routes v).edge o w then 1 else 0) := by
  have eq : ((FlowAtoms.fixed G).routes v).edge o w ↔
      if h : G.H.ht v < topLevel u.k + 1 then ((F) h).ok o w else False := Iff.rfl
  refine byHeight ctx hb ha ?_ ?_
  · intro h
    simp only [eq, dite_eq_right h, ↓reduceIte]
    exact ArraySupport.zero
  intro h
  have hm := (menu_le _).trans hb
  have hs := (support_le _).trans hb
  have tag := ArrayOfferRead.tag_spec ctx hm ho
  rw [tag_eq] at tag
  have hw := ArrayWitness.eligible_spec ctx hs h hr ha (ArrayOfferRead.site_spec ctx hm ho)
    ht tag (ArrayOfferRead.budgetAt_spec ctx hm h hr ha ho)
  refine ArrayWitness.iff_spec (ArraySupport.both_spec
    (ArraySupport.terminal_spec ctx hs hr ha ht) hw) ?_
  rw [eq, dite_eq_left h, SampleMenu.ok_iff]
  simp only [SampleMenu.tag, and_assoc, exists_and_left, ArrayOfferRead.accepts_iff]
  cases acceptedBin o.2 <;> rfl

/-- Exact route bit for all source, terminal and endpoint keys. -/
theorem eligible_spec (hd : Reads u a z s b E ((V).key d)) :
    Reads u a z s b (eligible R A O T E)
      (if FlowCoordinates.eligible (FlowAtoms.fixed G) v o w d then 1 else 0) :=
  ArrayWitness.iff_spec (ArraySupport.both_spec (edge_spec ctx hb hr ha ho ht)
    (ArraySupport.allowed_spec ctx ((support_le _).trans hb) hr ha ht hd)) Iff.rfl

end OnlineMetricMatching.PathAllocation.ArrayOfferEdge
