module

public import OnlineMetricMatching.PathAllocation.Execution.Slots.ArrayEntriesBasic

/-!
# Compiling all five product fibers

`fiber_spec` dispatches an occupied block to its column test. In particular,
the branch decoder recovers a vertex before requesting the local count code.
`entries_spec` first checks block membership, then rejects padding and holes
within that block using the common stride.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayEntries

open LocalArrays
open LocalArrays.Expr (ifLE lit)
open ArraySites (Reads)
open Fintype (card)

variable {Γ : Scope} {u : Input} {a : Mem} {z : Γ.Val} {s b : ℕ}

section Dispatch

/-- Select the first range or continue with the offset removed. The test
and length expressions use the same guard. -/
def cut (width : Expr Γ ℕ) (first rest : Expr Γ ℕ → SlotCode Γ)
    (key : Expr Γ ℕ) : SlotCode Γ where
  size := ifLE width key (rest (key.sub width)).size (first key).size
  active j := ifLE width key ((rest (key.sub width)).active j) ((first key).active j)

variable {A : Type} {S : Slots A} {width key : Expr Γ ℕ}
  {first rest : Expr Γ ℕ → SlotCode Γ} {w j : ℕ}

private theorem firstSpec (hw : Reads u a z s b width w) (hx : Reads u a z s b key j)
    (lt : j < w) (h : (first key).Spec S u a z s b) :
    (cut width first rest key).Spec S u a z s b where
  size := SlotCode.readIf hw hx (fun he ↦ (lt.not_ge he).elim) (fun _ ↦ h.size)
  bound := h.bound
  active hi hj := SlotCode.readIf hw hx (fun he ↦ (lt.not_ge he).elim)
    (fun _ ↦ h.active hi hj)

private theorem restSpec (hw : Reads u a z s b width w) (wb : w ≤ b)
    (hx : Reads u a z s b key (w+j))
    (h : Reads u a z s b (key.sub width) j → (rest (key.sub width)).Spec S u a z s b) :
    (cut width first rest key).Spec S u a z s b := by
  have sub : Reads u a z s b (key.sub width) j :=
    ⟨⟨hx.ok, hw.ok, hw.eval.trans_le wb⟩,
      (congrArg₂ Nat.sub hx.eval hw.eval).trans (Nat.add_sub_cancel_left ..)⟩
  have yes := h sub
  have le : w ≤ w+j := Nat.le_add_right ..
  exact ⟨SlotCode.readIf hw hx (fun _ ↦ yes.size) (fun hn ↦ (hn le).elim), yes.bound,
    fun hi hj ↦ SlotCode.readIf hw hx (fun _ ↦ yes.active hi hj) (fun hn ↦ (hn le).elim)⟩

end Dispatch

/-- Decode the block kind and its vertex when needed. The route layout is
independent of the particular offer. -/
def fiber (verts _offers : SlotCode Γ) (counts : Expr Γ ℕ → SlotCode Γ)
    (rows sites _m key : Expr Γ ℕ) : SlotCode Γ :=
  let X := SlotCode.dense sites
  cut verts.size (fun _ ↦ SlotCode.dense (lit 2))
    (cut rows (fun _ ↦ X)
      (cut verts.size counts
        (cut (verts.size.mul rows) (fun j ↦ (counts (j.head rows)).prod X)
          (fun _ ↦ (verts.prod verts).option)))) key

/-- Padded row-major storage for the whole product. -/
def entries (verts offers : SlotCode Γ) (counts : Expr Γ ℕ → SlotCode Γ)
    (rows sites m : Expr Γ ℕ) : SlotCode Γ :=
  (blocks verts offers counts rows sites m).sigma (fiber verts offers counts rows sites m)
    (entryWidth verts sites m)

variable {X : Type} [Fintype X] [Nonempty X] [MetricSpace X] {t k : ℕ}
  (G : SampleGame.Data X (Fin (t+1)) (topLevel k) k)
  (e : Fin (card X) ≃ X) (V : Slots G.H.Vertex)
  {verts offers : SlotCode Γ} {counts : Expr Γ ℕ → SlotCode Γ}
  {rows sites m : Expr Γ ℕ}

private theorem bitSpec (two : 2 ≤ b) :
    (SlotCode.dense (lit 2)).Spec GameSlots.bit u a z s b := by
  apply SlotCode.Spec.dense ⟨two, rfl⟩ two (by omega)
  intro j hj
  rw [GameSlots.bit_size] at hj
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

/-- Only an occupied block calls a fiber decoder. For count and branch blocks
the count oracle receives exactly the supplied vertex address. -/
theorem fiber_spec (h : GameSlots.Bounds G e V) (hb : GameExpansion.P k ≤ b)
    (hv : verts.Spec V u a z s b)
    (hc : ∀ v x, Reads u a z s b x (V.key v) → (counts x).Spec (GameSlots.counts G v) u a z s b)
    (hr : Reads u a z s b rows (t+1)) (hs : Reads u a z s b sites (card X))
    (p : GameSlots.Block G) {key : Expr Γ ℕ}
    (hx : Reads u a z s b key ((GameSlots.blocks G V).key p)) :
    (fiber verts offers counts rows sites m key).Spec (GameSlots.fiber G e V p) u a z s b := by
  have rb := rows_le G e V h hb
  have Xs := SlotCode.Spec.sites e.symm hs (sites_le G e V h hb) (one_le G e V h hb)
  have br := readMul hv.size hr hv.bound rb
  have room := h.rows.trans hb
  rw [GameSlots.blocks_size] at room
  have bb : V.size * (t+1) ≤ b := by omega
  unfold fiber
  cases p with
  | price v =>
    exact firstSpec hv.size hx (V.bounded v) (bitSpec (two_le G e V h hb))
  | common r =>
    rw [GameSlots.blocks_key_common] at hx
    refine restSpec hv.size hv.bound hx fun hj ↦ ?_
    exact firstSpec hr hj r.isLt Xs
  | count v =>
    rw [GameSlots.blocks_key_count] at hx
    refine restSpec hv.size hv.bound hx fun hj ↦ restSpec hr rb hj fun hi ↦ ?_
    exact firstSpec hv.size hi (V.bounded v) (hc v _ hi)
  | branch v r =>
    rw [GameSlots.blocks_key_branch] at hx
    refine restSpec hv.size hv.bound hx fun hj ↦ restSpec hr rb hj fun hi ↦
      restSpec hv.size hv.bound hi fun hy ↦ ?_
    have lt := Slots.row_lt (V.bounded v) r.isLt
    have head := (readPair hy hr (lt.le.trans bb) r.isLt rb).1
    exact firstSpec br hy lt ((hc v _ head).prod Xs ((h.columns (.branch v r)).trans hb))
  | route v o =>
    rw [GameSlots.blocks_key_route] at hx
    refine restSpec hv.size hv.bound hx fun hj ↦ restSpec hr rb hj fun hi ↦
      restSpec hv.size hv.bound hi fun hy ↦ restSpec br bb hy fun _ ↦ ?_
    have pair := (h.columns (.route v o)).trans hb
    rw [GameSlots.route_size] at pair
    exact (hv.prod hv (Nat.le_of_succ_le pair)).option pair

/-- The compiled entries have exactly the prescribed size and occupied keys,
including holes from the supplied vertex and offer codes. -/
theorem entries_spec (hv : verts.Spec V u a z s b)
    (ho : offers.Spec (GameSlots.offer t k) u a z s b)
    (hc : ∀ v x, Reads u a z s b x (V.key v) → (counts x).Spec (GameSlots.counts G v) u a z s b)
    (hr : Reads u a z s b rows (t+1)) (hs : Reads u a z s b sites (card X))
    (hm : Reads u a z s b m G.m)
    (hk : 1 ≤ k) (hx : card X ≤ k) (hV : V.size ≤ (k+1)^5)
    (ht : t+1 ≤ ∑ x, G.cap x) (cap : ∑ x, G.cap x = G.m) (size : G.m ≤ k^10)
    (hb : (k+1)^100 ≤ b) :
    (entries verts offers counts rows sites m).Spec (GameSlots.entries G e V) u a z s b := by
  have h := GameSlots.bounds G e V hk hx hV ht cap.le size
  have H := blocks_spec (counts := counts) (sites := sites) (m := m) G e V h hb hv ho hr
  have W := entryWidth_spec G e V h hb hv hs hm cap.le
  exact H.sigma (T := GameSlots.fiber G e V) (F := fiber verts offers counts rows sites m)
    (GameSlots.fiber_le G e V) W (h.stride.trans hb) (h.product.trans hb)
    (fun p _ hi ↦ fiber_spec G e V h hb hv hc hr hs p hi)

end OnlineMetricMatching.PathAllocation.ArrayEntries
