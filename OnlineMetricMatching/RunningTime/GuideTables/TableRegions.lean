module

public import OnlineMetricMatching.RunningTime.GuideTables.Prices

/-!
# The input and output regions of the guide table loop

Only the arithmetic workspace, the three loop registers, and slots
230 through 232 may change. Each pass owns one slot. The input
conditions concern only occupied sites and their actual geometry.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM.Tables
open Finset Cmd
open SegmentGuides
open Scales (Space levels L ind)
open Tree.Plan (clamp)
open scoped Classical

variable {X : Type} [MetricSpace X] [Fintype X] {k T a d i j c : ℕ}
  {p₀ : Ports k T} {s t : State} {g : Guide k X} {x : X}
variable {b n m : ℕ} {v : Fin b → X} {u : State}

def Live (i : ℕ) := (i < 96 ∨ 159 < i) ∧ (i < 231 ∨ 233 < i)

def Outside (g : Guide k X) (n i : ℕ) := i < slot g n ∨ slot g n + g.step ≤ i

structure Kept (g : Guide k X) (n : ℕ) (s t : State) : Prop where
  nat : ∀ i, Live i → Outside g n i → t.nat i = s.nat i
  real : ∀ i, Live i → Outside g n i → t.real i = s.real i
  draws : t.draws = s.draws
  remaining : t.remaining = s.remaining

omit [MetricSpace X] [Fintype X] in
lemma Kept.refl (s : State) : Kept g n s s := ⟨fun _ _ _ ↦ rfl,fun _ _ _ ↦ rfl,rfl,rfl⟩

omit [MetricSpace X] [Fintype X] in
lemma Kept.trans (h : Kept g n s t) (e : Kept g n t u) : Kept g n s u :=
  ⟨fun i hi ho ↦ (e.nat i hi ho).trans (h.nat i hi ho),
    fun i hi ho ↦ (e.real i hi ho).trans (h.real i hi ho),
    e.draws.trans h.draws,e.remaining.trans h.remaining⟩

omit [MetricSpace X] [Fintype X] in
lemma slot_before (g : Guide k X) (h : n < m) (hi : i < g.step) :
    slot g n + i < slot g m := by
  have hh := Nat.mul_le_mul_right g.step h
  rw [Nat.succ_mul] at hh
  unfold slot
  omega

omit [MetricSpace X] [Fintype X] in
lemma other_slot (g : Guide k X) (h : m ≠ n) (hi : i < g.step) :
    Outside g n (slot g m+i) := by
  rcases lt_or_gt_of_ne h with hm|hm
  · exact Or.inl (slot_before g hm hi)
  · have hh := Nat.mul_le_mul_right g.step hm
    rw [Nat.succ_mul] at hh
    right
    unfold slot
    omega

lemma Config.large (h : Config g) (n : ℕ) : 256 ≤ slot g n := by
  have := h.high
  unfold slot
  omega

lemma Config.live (h : Config g) (n i : ℕ) : Live (slot g n + i) := by
  have := h.large n
  unfold Live
  omega

lemma Config.stride (h : Config g) : k < g.step ∧ k * (L k+1) ≤ g.step := by
  have hd := Layout.dimensions h.space.positive
  have hr := h.room
  rw [sq] at hr
  have he := Nat.mul_le_mul hd.2.2.le hd.1.le
  have hp : 1 ≤ Layout.stride k := by omega
  exact ⟨hd.2.2.trans_le ((Nat.le_mul_of_pos_right _ hp).trans hr),he.trans hr⟩

lemma Config.scalar_lt (h : Config g) (hi : i ≤ L k + 1) : scalar g i < g.base := by
  have hs := Layout.space_needed h.space.positive
  have h₁ := Layout.guide_lt h.space.positive g.r
  have h₂ := (Layout.dimensions h.space.positive).1
  have he := Layout.pack_lt h₁ (hi.trans_lt h₂)
  have hn := Nat.pow_le_pow_right (show 1 ≤ Layout.stride k by omega) (show 2 ≤ 3 by decide)
  rw [← sq] at he
  have := h.high
  unfold scalar
  omega

/-- Each row is specified with its own label in the loop register. -/
structure Inputs (g : Guide k X) (v : Fin b → X) (s : State) : Prop extends Config g where
  count : s.nat 81 = b
  sizeBound : b ≤ k
  base : s.nat 31 = g.base
  step : s.nat 9 = g.step
  width : s.nat 165 = L k+1
  one : s.nat 3 = 1
  rows : ∀ i, Row g (v i) (s.putN 231 i.val)

lemma Kept.low (h : Kept g n s t) (hc : Config g) (i : ℕ) (hi : Live i) (hl : i < 256) :
    t.nat i = s.nat i :=
  h.nat i hi (.inl (hl.trans_le (hc.large n)))

lemma Inputs.row (h : Inputs g v s) (hf : Kept g n s t) (hn : 230 ≤ n)
    (i : Fin b) (hi : t.nat 231 = i.val) : Row g (v i) t := by
  have r := h.rows i
  have lo (z : ℕ) (hz : Live z) (lh : z < 231) : t.nat z = (s.putN 231 i.val).nat z := by
    simp [hf.low h.toConfig z hz (by omega),State.putN,show z ≠ 231 by omega]
  have geom (m : ℕ) (hm : m ≤ 164) (z : ℕ) (hz : z < g.step) :
      t.nat (slot g m + z) = (s.putN 231 i.val).nat (slot g m + z) := by
    have ht := h.large m
    simp [hf.nat _ (h.live m z) (.inl (slot_before g (by omega) hz)),
      State.putN,show slot g m+z ≠ 231 by omega]
  have hp j (hj : j ∈ levels k) := (h.pos_lt (v i) hj).trans_le h.room
  refine ⟨h.toConfig,(lo _ (by unfold Live; decide) (by decide)).trans r.one,
    (lo _ (by unfold Live; decide) (by decide)).trans r.zero,
    (lo _ (by unfold Live; decide) (by decide)).trans r.step,
    (lo _ (by unfold Live; decide) (by decide)).trans r.stride,
    (lo _ (by unfold Live; decide) (by decide)).trans r.base,
    (lo _ (by unfold Live; decide) (by decide)).trans r.period,
    (lo _ (by unfold Live; decide) (by decide)).trans r.window,
    (lo _ (by unfold Live; decide) (by decide)).trans r.logSize,
    (lo _ (by unfold Live; decide) (by decide)).trans r.count,
    (lo _ (by unfold Live; decide) (by decide)).trans r.guide,
    hi.trans_lt (i.isLt.trans_le h.sizeBound),?_,fun j hj ↦ ?_,fun j hj ↦ ?_,fun j hj ↦ ?_,
    fun j hj ↦ ?_,fun j hj ↦ ?_,fun z hz ↦ ?_⟩
  · have he : t.nat 231 = (s.putN 231 i.val).nat 231 := by simp [hi,State.putN]
    rw [he,geom _ (by decide) _ (r.label.trans h.toConfig.stride.1),r.rank]
  · exact (geom _ (by decide) _ (hp j hj)).trans (r.exponent _ hj)
  · exact (geom _ (by decide) _ (hp j hj)).trans (r.bit _ hj)
  · exact (geom _ (by decide) _ (hp j hj)).trans (r.turn _ hj)
  · exact (geom _ (by decide) _ (hp j hj)).trans (r.header _ hj)
  · exact (hf.real _ (h.live 27 _) (.inl (slot_before g (by omega) (hp j hj)))).trans
      (r.score _ hj)
  · have ht := h.scalar_lt hz
    exact (hf.real _ (by unfold Live scalar; omega) (.inl (by unfold slot; omega))).trans
      (r.cache z hz)

lemma Inputs.move (h : Inputs g v s) (hf : Kept g n s t) (hn : 230 ≤ n) : Inputs g v t := by
  refine ⟨h.toConfig,(hf.low h.toConfig _ (by unfold Live; decide) (by decide)).trans h.count,
    h.sizeBound,
    (hf.low h.toConfig _ (by unfold Live; decide) (by decide)).trans h.base,
    (hf.low h.toConfig _ (by unfold Live; decide) (by decide)).trans h.step,
    (hf.low h.toConfig _ (by unfold Live; decide) (by decide)).trans h.width,
    (hf.low h.toConfig _ (by unfold Live; decide) (by decide)).trans h.one,?_⟩
  intro i
  apply h.row (n := n) _ hn i (by simp [State.putN])
  refine ⟨fun j hj ho ↦ ?_,hf.real,hf.draws,hf.remaining⟩
  simpa [State.putN,show j ≠ 231 by unfold Live at hj; omega] using hf.nat j hj ho

end OnlineMetricMatching.RunningTime.RAM.Tables
