module

public import OnlineMetricMatching.PathAllocation.Execution.Offers.ArrayWitnessFits

/-!
# Eligibility by enumeration of sites and bins

`eligible_spec` decides whether the target cell contains an admissible witness.
The caller checks separately whether that cell is a terminal.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayWitness

open LocalArrays
open ArraySites (Reads)
open LocalArrays.Expr (lit ifLE indicator idx)
open SampleTree (cellData depth)
open scoped Classical

variable {Γ : Scope} {u : Input} {a : Mem} {z : Γ.Val} {s b : ℕ}

/-- Existential scan by excluding universal failure. -/
def any (count : Expr Γ ℕ) (test : Expr Γ.indexed ℕ) : Expr Γ ℕ :=
  indicator (ArrayFirst.all count (indicator test (lit 0))) (lit 0)

private theorem negate {test : Expr Γ ℕ} {p : Prop} [Decidable p]
    (one : 1 ≤ b) (h : Reads u a z s b test (if p then 1 else 0)) :
    Reads u a z s b (indicator test (lit 0)) (if ¬ p then 1 else 0) := by
  refine ⟨⟨h.ok, Nat.zero_le _, fun _ ↦ one, fun _ ↦ Nat.zero_le _⟩, ?_⟩
  change (if test.eval u a z ≤ 0 then 1 else 0) = _
  rw [h.eval]
  by_cases hp : p <;> simp [hp]

private theorem any_spec {α : Type} {n : ℕ} (f : α ≃ Fin n) (p : α → Prop)
    [DecidablePred p]
    {count : Expr Γ ℕ} {test : Expr Γ.indexed ℕ} (hc : Reads u a z s b count n)
    (len : n ≤ b) (one : 1 ≤ b)
    (ht : ∀ x, Reads u a (Γ := Γ.indexed) (z, (f x).val) s b test (if p x then 1 else 0)) :
    Reads u a z s b (any count test) (if ∃ x, p x then 1 else 0) := by
  let _ : ScanOrder α := ⟨n, f⟩
  have h := ArrayFirst.all_spec (test := indicator test (lit 0)) (fun x ↦ ¬ p x)
    hc len one (fun x ↦ negate one (ht x))
  exact iff_spec (negate one h) (by simp)

/-- The unrestricted tag is zero. A fixed bin uses its exponent plus one. -/
def tagCode {k : ℕ} : Option (SampleMenu.B k) → ℕ
  | none => 0
  | some h => 1 + h.val

/-- The radius constraint encoded by a tag. -/
def accepts {k : ℕ} (tag : Option (SampleMenu.B k)) (r : ℝ) : Prop :=
  match tag with
  | none => True
  | some h => r = SampleMenu.lo h

/-- Compare the positive tag against the shifted bin index. -/
def tagTest (tag j : Expr Γ ℕ) : Expr Γ ℕ :=
  ifLE tag (lit 0) (lit 1) (ifLE tag j.succ (indicator j.succ tag) (lit 0))

theorem tagTest_spec {k : ℕ} {tag : Option (SampleMenu.B k)} {j : SampleMenu.B k}
    {L I : Expr Γ ℕ} (one : 1 ≤ b) (hl : Reads u a z s b L (tagCode tag))
    (hi : Reads u a z s b I j.val) :
    Reads u a z s b (tagTest L I) (if accepts tag (SampleMenu.lo j) then 1 else 0) := by
  have hs : Reads u a z s b I.succ (j.val + 1) := ⟨⟨hi.ok, trivial⟩, congrArg Nat.succ hi.eval⟩
  refine ⟨⟨hl.ok, Nat.zero_le _, fun _ ↦ one, fun _ ↦ ⟨hl.ok, hs.ok,
    fun _ ↦ ⟨hs.ok, hl.ok, fun _ ↦ one, fun _ ↦ Nat.zero_le _⟩, fun _ ↦ Nat.zero_le _⟩⟩, ?_⟩
  change (if L.eval u a z ≤ 0 then 1 else if L.eval u a z ≤ I.succ.eval u a z then
    (if I.succ.eval u a z ≤ L.eval u a z then 1 else 0) else 0) = _
  rw [hl.eval, hs.eval]
  cases tag with
  | none => simp [tagCode, accepts]
  | some h =>
    have eq : accepts (some h) (SampleMenu.lo j) ↔ j.val = h.val :=
      pow_right_inj₀ (by norm_num : (0 : ℝ) < 2) (by norm_num)
    rw [eq, tagCode]
    split_ifs <;> omega

/-- Enumerate all dyadic radii at one site of the target. -/
def atSite (run w x target tag y : Expr Γ ℕ) (cap : Expr Γ ℝ) : Expr Γ ℕ :=
  both (ArrayCells.cell run target y)
    (any Expr.binCount (both (tagTest tag.outer idx)
      (witness run.outer w.outer x.outer y.outer idx cap.outer)))

/-- Eligibility apart from the separate terminal test. -/
def eligible (run w x target tag : Expr Γ ℕ) (cap : Expr Γ ℝ) : Expr Γ ℕ :=
  any ArraySites.siteCount
    (atSite run.outer w.outer x.outer target.outer tag.outer idx cap.outer)

private def bins (k : ℕ) : SampleMenu.B k ≃ Fin (SampleTree.top k + 1) where
  toFun j := ⟨j.val, Finset.mem_range.mp j.property⟩
  invFun i := ⟨i.val, Finset.mem_range.mpr i.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {X : Type} [Fintype X] [Nonempty X] [MetricSpace X] {t : ℕ}
    {e : Fin (Fintype.card X) ≃ X} {run : Fin 2}
    {G : SampleGame.Data X (Fin (t+1)) (topLevel u.k) u.k}
    (ctx : ArrayGameInput.Context u a s b e run G) (hb : budget u.k ≤ b)
    {v : G.H.Vertex} (hv : G.H.ht v < topLevel u.k + 1)
    {R Z L : Expr Γ ℕ} {y : X} {w : G.H.Vertex} {tag : Option (SampleMenu.B u.k)}

local notation "D" => cellData G.D G.ω u.k (depth u.k) v hv
local notation "V" => VertexSlots.slots G.H e

variable {W P T : Expr Γ ℕ} {B : ℝ} {C : Expr Γ ℝ} {x : X}

include ctx hb

private theorem atSite_spec (hr : Reads u a z s b R run.val)
    (hv' : Reads u a z s b W ((V).key v)) (hx : Reads u a z s b P (e.symm x).val)
    (hw : Reads u a z s b T ((V).key w)) (hl : Reads u a z s b L (tagCode tag))
    (hy : Reads u a z s b Z (e.symm y).val) (hc : Reads u a z s b C B) :
    Reads u a z s b (atSite R W P T L Z C)
      (if G.H.cell w y ∧ ∃ r, (D).Witness x y r B ∧ accepts tag r then 1 else 0) := by
  have mem := ArrayCells.cell_spec ctx.raw ctx.hk (cells_le hb) hr hw hy
  rw [e.apply_symm_apply] at mem
  have n : Reads u a z s b Expr.binCount (SampleTree.top u.k + 1) :=
    ⟨Expr.binCount_ok (scales_le hb), rfl⟩
  have len := n.eval.symm.trans_le (Expr.binCount_le.trans (scales_le hb))
  let p := fun j : SampleMenu.B u.k ↦
    accepts tag (SampleMenu.lo j) ∧ (D).Witness x y (SampleMenu.lo j) B
  have eq : (∃ j, p j) ↔ ∃ r, (D).Witness x y r B ∧ accepts tag r := by
    constructor
    · rintro ⟨j, ht, hd⟩
      exact ⟨_, hd, ht⟩
    · rintro ⟨r, hd, ht⟩
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hd.2.1
      exact ⟨⟨j,hj⟩, ht, hd⟩
  refine both_spec mem (iff_spec (any_spec (bins u.k) p n len (one_le hb) ?_) eq)
  intro j
  exact both_spec (tagTest_spec (j := j) (one_le hb) (hl.outer j.val) ⟨trivial, rfl⟩)
    (witness_spec (j := j) ctx hb hv (hr.outer j.val) (hv'.outer j.val) (hx.outer j.val)
      (hy.outer j.val) ⟨trivial, rfl⟩ ⟨hc.ok, hc.eval⟩)

/-- Exact bit for existence of a site and radius, with an optional fixed radius.
The target can be any vertex. Only the source vertex must be nonroot. -/
theorem eligible_spec (hr : Reads u a z s b R run.val)
    (hv' : Reads u a z s b W ((V).key v)) (hx : Reads u a z s b P (e.symm x).val)
    (hw : Reads u a z s b T ((V).key w)) (hl : Reads u a z s b L (tagCode tag))
    (hc : Reads u a z s b C B) :
    Reads u a z s b (eligible R W P T L C)
      (if ∃ y r, G.H.cell w y ∧ (D).Witness x y r B ∧
        (match (generalizing := false) tag with
         | none => True
         | some h => r = SampleMenu.lo h) then 1 else 0) := by
  let p := fun y ↦ G.H.cell w y ∧ ∃ r, (D).Witness x y r B ∧ accepts tag r
  have eq : (∃ y, p y) ↔ ∃ y r, G.H.cell w y ∧ (D).Witness x y r B ∧
      (match (generalizing := false) tag with
       | none => True
       | some h => r = SampleMenu.lo h) := by
    unfold p
    cases tag <;> simp only [accepts, exists_and_left]
  refine iff_spec (any_spec e.symm p ctx.raw.count
    (ctx.raw.sites_le.trans (Expr.budget_size (scales_le hb))) (one_le hb) ?_) eq
  intro y
  let j := (e.symm y).val
  exact atSite_spec (y := y) ctx hb hv (hr.outer j) (hv'.outer j) (hx.outer j)
    (hw.outer j) (hl.outer j) ⟨trivial, rfl⟩ ⟨hc.ok, hc.eval⟩

end OnlineMetricMatching.PathAllocation.ArrayWitness
