module

public import OnlineMetricMatching.PathAllocation.Audit.Tables.ArrayCheckedFill
public import OnlineMetricMatching.PathAllocation.Execution.Packets.ArrayPacket
public import OnlineMetricMatching.PathAllocation.Execution.Solver.ArrayReplyCommand

/-!
# Writing the next weight table

`value_spec` identifies a single physical entry. Only the occupied branch reads
the old weight and evaluates a gradient. `fill_spec` checks every write in the
same traversal, including the writes of one at holes. `packet_spec` supplies
the reader of the three payoff tables.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayWeightFill

open LocalArrays ArrayLayout
open ArrayGradient (PacketFn)
open ArrayWeightFrame (Cells size_le)
open ArraySites (Reads siteCount)
open ArrayReplyCommand (mixed)
open ArrayPacket (packet)
open scoped Classical

/-- Decode the current slot only when occupied. The old weight uses the raw offset. -/
def value (F : PacketFn) (run : Fin 2) : Expr Scope.empty ℝ :=
  let E := mixed (Γ := Scope.empty) run
  let d := Expr.scalar ℕ fillSlot
  let verts := ArraySupport.verts E.run
  Expr.ifLE (E.entries.active d) (Expr.lit 0) (Expr.lit 1).cast
    (ArrayGradient.nextWeight F E (lookup ℕ 6 (Expr.lit 1))
      (ArrayEntries.blockOf verts siteCount ArrayGameInput.m d)
      (ArrayEntries.coordOf verts siteCount ArrayGameInput.m d) (lookup ℝ 0 d))

/-- Write slice one in physical order, leaving the current weights in slice zero. -/
def fill (F : PacketFn) (run : Fin 2) : Stmt :=
  Expr.fill (baseE 1) (ArrayWeightFrame.count run) (value F run) 4 fillSlot

/-- Space for a traversal with the four named scalar slots reserved. -/
def scratch (F : PacketFn) (run : Fin 2) : ℕ :=
  2 * (4 + Expr.fillExtra (baseE 1) (ArrayWeightFrame.count run) (value F run) fillSlot)

/-- The actual packet budget is included so it can be used in every prefix state. -/
def budget (F : PacketFn) (k : ℕ) : ℕ :=
  ArrayReplyCommand.budget k + ArrayPacket.budget k + ∑ r, scratch F r

/-- For fixed code the extra scratch requirement is constant in the input size. -/
theorem budget_poly (F : PacketFn) : RunningTime.RAM.Poly (budget F) :=
  (ArrayReplyCommand.budget_poly.add ArrayPacket.budget_poly).add (.const _)

/-- Interpret a table on the entire physical interval, using one at unused keys. -/
def padded {B : Type} {I : B → Type} (S : Slots (Σ l, I l)) (w : Updates.Point I) : ℕ → ℝ :=
  Function.extend S.key (fun x ↦ w x.1 x.2) (fun _ ↦ 1)

private theorem padded_accepts {B : Type} {I : B → Type} (S : Slots (Σ l, I l))
    {w : Updates.Point I} {Q : ScalarChecks} (one : Watch.Accepts Q 1)
    (checked : ∀ l i, Watch.Accepts Q (w l i)) (d : ℕ) :
    Watch.Accepts Q (padded S w d) := by
  by_cases hit : ∃ x, S.key x = d
  · obtain ⟨⟨l, i⟩, rfl⟩ := hit
    rw [padded, S.injective.extend_apply]
    exact checked l i
  · rw [padded, Function.extend_apply' _ _ _ hit]
    exact one

variable {X : Type} [Fintype X] [Nonempty X] [MetricSpace X] [ScanOrder X]
  {t : ℕ} {u : Input} {a : Mem} {b : ℕ} {e : Fin (Fintype.card X) ≃ X} {run : Fin 2}
  {G : SampleGame.Data X (Fin (t+1)) (topLevel u.k) u.k} {F : PacketFn} {Q : ScalarChecks}
  (h : ArrayGameInput.Context u a 4 b e run G)

local notation "V" => VertexSlots.slots G.H e
local notation "T" => GameSlots.entries G e V
local notation "𝒪" => (ArraySolverData.oracle G h.nonempty)
local notation "η" => (ArraySolverData.eta u.k)

include h

/-- The active key gives the two typed coordinates. No value is needed at an old hole. -/
theorem value_spec (hb : ArrayReplyCommand.budget u.k ≤ b)
    (hr : a.nat 0 = t / u.k^8) (hi : a.nat 2 = t % u.k^8) (j : ℕ)
    (hw : Cells G e ((𝒪).weights η j) a 0)
    (hy : entry ℕ a (base u.k 6 + 1) = (e.symm ((𝒪).action η j).val).val)
    (hF : ArrayGradient.PacketSpec F u a 4 b e run G)
    {d : ℕ} (hd : d < (T).size) (idx : a.nat (2 * fillSlot) = d) :
    Reads u a () 4 b (value F run) (padded T ((𝒪).weights η (j+1)) d) := by
  let E := mixed (Γ := Scope.empty) run
  have hE := ArrayReplyCommand.mixed_spec (Γ := Scope.empty) (z := ()) h hb hr hi j hw
  have key : Reads (Γ := Scope.empty) u a () 4 b (Expr.scalar ℕ fillSlot) d :=
    scalar_spec (by decide) idx
  have active := (E.entries_spec h hE.hb hE.hr hE.hrows).active key hd
  have layout := (ArrayWeightFrame.layout_le _).trans ((ArrayReplyCommand.weights_le _).trans hb)
  have one := h.hk.trans (h.controls (Γ := Scope.empty) (v := ())).size_le
  have zero : Reads (Γ := Scope.empty) u a () 4 b (Expr.lit 0) 0 := ⟨Nat.zero_le _, rfl⟩
  unfold value
  by_cases hit : ∃ x, (T).key x = d
  · rw [ite_eq_left hit] at active
    obtain ⟨⟨l, i⟩, rfl⟩ := hit
    rw [padded, (T).injective.extend_apply]
    refine ArrayAtom.read_not_le active zero (by decide) ?_
    obtain ⟨hl, hc⟩ := ArrayEntries.decode_spec G e V (ArrayCounts.bounds h)
      ((ArrayGameInput.base_le _).trans h.budget) (E.verts_spec h hE.hb hE.hr)
      h.raw.count h.m_read h.total.le l i key
    have chosen := lookup_spec (Γ := Scope.empty) (a := a) (v := ()) (s := 4)
      (x := Expr.lit 1) (i := 6) (j := 1) h.hk layout ℕ (by decide) ⟨one, rfl⟩ (actions_le h.hk)
    have old := lookup_spec (i := 0) h.hk layout ℝ (by decide) key (hd.trans_le (size_le h))
    rw [hy] at chosen
    rw [hw l i] at old
    exact ArrayGradient.nextWeight_spec hF ((ArrayGradient.budget_le _).trans h.budget)
      h.nonempty j hE chosen hl hc old
  · rw [ite_eq_right hit] at active
    rw [padded, Function.extend_apply' _ _ _ hit]
    exact ArrayAtom.read_le active zero le_rfl ⟨⟨one, trivial⟩, Nat.cast_one⟩

/-- The packet contract is used in the memory at each executed iteration. -/
theorem fill_spec
    (hb : budget F u.k ≤ b)
    (hr : a.nat 0 = t / u.k^8) (hi : a.nat 2 = t % u.k^8) (j : ℕ)
    (hw : Cells G e ((𝒪).weights η j) a 0)
    (hy : entry ℕ a (base u.k 6 + 1) = (e.symm ((𝒪).action η j).val).val)
    (hF : ∀ m, ArrayGradient.PacketSpec F u m 4 b e run G)
    (basic : Watch.Basic Q) (tc : Watch.Tests Q u (ArrayWeightFrame.count run))
    (ta : Watch.Tests Q u ((baseE 1).offset fillSlot).address)
    (tv : Watch.Tests Q u (value F run))
    (one : Watch.Accepts Q 1) (checked : ∀ l i, Watch.Accepts Q ((𝒪).weights η (j+1) l i)) :
    Watch.Spec Q u b 3 ∅ {1} a (fill F run) ∧
    Cells G e ((𝒪).weights η (j+1)) ((fill F run).run u a) 1 ∧
    ∀ d < (T).size, Watch.Accepts Q
      (entry ℝ ((fill F run).run u a) (base u.k 1 + d)) := by
  have both : ArrayReplyCommand.budget u.k + ArrayPacket.budget u.k ≤ b :=
    (Nat.le_add_right ..).trans hb
  have reply := (Nat.le_add_right ..).trans both
  have weights := (ArrayReplyCommand.weights_le _).trans reply
  have room : scratch F run ≤ b :=
    (Finset.single_le_sum (f := scratch F) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ run)).trans
      ((Nat.le_add_left ..).trans hb)
  have len := size_le h
  let updated := (𝒪).weights η (j+1)
  have step : ∀ d < (T).size, ∀ m, FillPost 4 fillSlot (base u.k 1) d (padded T updated) a m →
      Reads u m () 4 b (value F run) (padded T updated d) := by
    intro d hd m p
    have f := Effect.of_fillR p (hd.le.trans len) (by decide)
    have h' := ArrayWeightFrame.context_frame h f (by simp)
    obtain ⟨hr', hi'⟩ := ArrayWeightFrame.indices_frame hr hi f (by decide)
    have hw' : Cells G e ((𝒪).weights η j) m 0 := fun l i ↦
      (f.tableR 0 (by decide) (by simp) _ (((T).bounded ⟨l, i⟩).trans_le len)).trans (hw l i)
    exact value_spec h' reply hr' hi' j hw' ((p.other ℕ _).trans hy) (hF m) hd p.index
  obtain ⟨safe, post, audit⟩ := Watch.fill_spec (s := 4) (F := padded T updated) h.hk
    ((ArrayWeightFrame.layout_le _).trans weights) 1 (ArrayWeightFrame.count run) (value F run)
    (by decide) (by decide) (ArrayWeightFrame.count_spec h hr hi (by decide) weights)
    len room step basic tc ta tv (fun d _ ↦ padded_accepts T one checked d)
  refine ⟨⟨Runs.of_fillR safe post len (by decide), audit⟩, ?_, ?_⟩
  · intro l i
    exact (post.written _ ((T).bounded ⟨l, i⟩)).trans
      ((T).injective.extend_apply (fun x ↦ updated x.1 x.2) (fun _ ↦ 1) ⟨l, i⟩)
  · intro d hd
    exact (post.written d hd).symm ▸ padded_accepts T one checked d

/-- The sampled game's actual packet supplies the contract throughout the fill. -/
theorem packet_spec
    (hb : budget packet u.k ≤ b)
    (hr : a.nat 0 = t / u.k^8) (hi : a.nat 2 = t % u.k^8) (j : ℕ)
    (hw : Cells G e ((𝒪).weights η j) a 0)
    (hy : entry ℕ a (base u.k 6 + 1) = (e.symm ((𝒪).action η j).val).val)
    (basic : Watch.Basic Q) (tc : Watch.Tests Q u (ArrayWeightFrame.count run))
    (ta : Watch.Tests Q u ((baseE 1).offset fillSlot).address)
    (tv : Watch.Tests Q u (value packet run))
    (one : Watch.Accepts Q 1) (checked : ∀ l i, Watch.Accepts Q ((𝒪).weights η (j+1) l i)) :
    Watch.Spec Q u b 3 ∅ {1} a (fill packet run) ∧
    Cells G e ((𝒪).weights η (j+1)) ((fill packet run).run u a) 1 ∧
    ∀ d < (T).size, Watch.Accepts Q
      (entry ℝ ((fill packet run).run u a) (base u.k 1 + d)) := by
  have bound : ArrayPacket.budget u.k ≤ b :=
    (Nat.le_add_left ..).trans ((Nat.le_add_right ..).trans hb)
  exact fill_spec h hb hr hi j hw hy (fun _ ↦ ArrayPacket.packet_spec bound)
    basic tc ta tv one checked

end OnlineMetricMatching.PathAllocation.ArrayWeightFill
