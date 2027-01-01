module

public import OnlineMetricMatching.PathAllocation.Execution.Ensemble.ArrayEnsembleFrameMove
public import OnlineMetricMatching.PathAllocation.Execution.Ensemble.ArrayEnsembleScans

/-!
# Executing a repair in the ensemble tables

`repair_spec` saves both leaves before moving either row. The second move
uses the updated tables but the saved choices. `prepare_spec` runs this
exchange only when the crossing row fails the requested extremality test.
Neither command requires balanced rows or a successful search.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayEnsembleRepair

open LocalArrays ArrayEnsembleFrame
open ArrayLayout (Runs)
open ArrayRows (Named NatExpr reg)
open ArraySites (Reads)
open ArrayEnsembleTests (order L)
open ArrayEnsembleScans
open scoped Classical

/-- First opposite discrepancy in the parent cell, defaulting to slot 14. -/
def sibling : NatExpr := repairSite (reg 1) (reg 4) (reg 13) (reg 14) (reg 15) (reg 16)

/-- Source of the first move. -/
def left : NatExpr := leaf (reg 1) (reg 4) (reg 13) (reg 14) (reg 15) (reg 16)

/-- Source of the reverse move, using the sibling in slot 17. -/
def right : NatExpr := leaf (reg 1) (reg 4) (reg 13) (reg 17) (reg 16) (reg 15)

/-- Slots 18 and 19 hold the two sites for both movements. -/
def repair : Stmt :=
  .seq (sibling.assign 24 17) (.seq (left.assign 24 18) (.seq (right.assign 24 19)
    (.seq (ArrayEnsembleFrame.move 15 18 19) (ArrayEnsembleFrame.move 16 19 18))))

/-- Number of rows, as a product of the grid and batch sizes. -/
def rows : NatExpr := ArrayControls.G * ArrayControls.M

/-- Test extremality at the current height in the requested direction. -/
def test (high : Bool) : NatExpr :=
  extreme high (reg 1) (reg 4) rows (reg 13) (reg 14) (reg 11)

/-- First strictly better row, defaulting to the crossing row. -/
def choice (high : Bool) : NatExpr :=
  better high (reg 1) (reg 4) rows (reg 13) (reg 14) (reg 11)

/-- Place the larger row first for the repair. -/
def exchange (high : Bool) : Stmt :=
  .seq ((if high then choice high else reg 11).assign 24 15)
    (.seq ((if high then reg 11 else choice high).assign 24 16) repair)

/-- Initialize the zero operand for the branch comparison. -/
def zero : Stmt := (Expr.lit 0).assign 24 21

/-- The guard compares the extremality bit in 20 with zero in 21. -/
def prepare (high : Bool) : Stmt :=
  .seq ((test high).assign 24 20) (.seq zero
    (.branch (.natLE (2*20) (2*21)) (exchange high) zero))

/-- Physical scratch bound for a scan above the transfer registers. -/
def room (x : NatExpr) := 2 * (24 + x.extra)

/-- Include both orientations of the preparation scans. -/
def scratch := max (max (room sibling) (max (room left) (room right)))
  (max (max (room (test false)) (room (test true)))
    (max (max (room (choice false)) (room (choice true)))
      (max (room (reg 11)) (room (Expr.lit 0)))))

/-- Bounds for the two moves, row count arithmetic and all fixed scans. -/
def budget (k : ℕ) := ArrayLayout.budget k + ArrayControls.budget k + scratch

/-- Scratch is independent of the height, input size and stored counts. -/
theorem budget_poly : RunningTime.RAM.Poly budget :=
  .add (.add ArrayLayout.budget_poly ArrayControls.budget_poly) (.const scratch)

variable {u : Input} {a : Mem} {b n h : ℕ} {X : Type} [Fintype X]
  {e : Fin (Fintype.card X) ≃ X} {δ : SiteMetric X} {run : Fin 2}
  {Ω : Tape X (topLevel u.k + 1)} {r i j : Fin (D u.k)}
  {st : EnsembleScript.State (D u.k) X (n+1)} {x : X}

private theorem bounds {k : ℕ} (hb : budget k ≤ b) :
    ArrayLayout.budget k ≤ b ∧ ArrayControls.budget k ≤ b ∧ scratch ≤ b := by
  unfold budget at hb
  omega

private theorem save {Y : Type} [ScanOrder Y] {s : EnsembleScript.State (D u.k) Y (n+1)}
    (p : Params u a Y n run r) (rep : Rep u a s)
    {l v : ℕ} {z : NatExpr} (lo : 8 ≤ l) (hi : l < 24)
    (read : Reads u a () 24 b z v) (space : room z ≤ b) :
    let cmd := z.assign 24 l
    Runs u b l ∅ ∅ a cmd ∧ Params u (cmd.run u a) Y n run r ∧
      Rep u (cmd.run u a) s ∧ Named 24 (cmd.run u a) l v := by
  obtain ⟨w, value⟩ := Runs.assign le_rfl hi read space
  exact ⟨w, p.through w.effect lo,
    Rep.through rep w.effect (by decide) (by decide) p.len_le p.sites_le, hi, value⟩

variable (c : ArrayRaw.Context u b e δ run Ω)
  (p : @Params u a X (order e) n run r) (rep : @Rep u a X (order e) (n+1) st)

local notation "T" => SampleTree.H (n := topLevel u.k) δ Ω
local notation "A" => L e δ Ω

include c p rep

/-- Repair reads a sibling and two leaves on the original state, even on a miss. -/
theorem repair_spec (hb : budget u.k ≤ b) (hs : h+1 ≤ b)
    (hh : Named 24 a 13 h) (hx : Named 24 a 14 (e.symm x).val)
    (hi : Named 24 a 15 i.val) (hj : Named 24 a 16 j.val) :
    letI := (T).leafMetric
    letI := order e
    Runs u b 17 {7,8} ∅ a repair ∧
      Rep u (repair.run u a) (EnsembleScript.repair A r h x i j st) := by
  let _ := (T).leafMetric
  let _ := order e
  obtain ⟨layout, _, space⟩ := bounds hb
  unfold scratch at space
  rw [max_le_iff, max_le_iff, max_le_iff] at space
  obtain ⟨⟨rs, rl, rr⟩, _⟩ := space
  let y := EnsembleScript.first x fun t ↦ (A).cell (h+1) t = (A).cell (h+1) x ∧
    (A).count st.rows h t i < (A).count st.rows h t j
  let v := EnsembleScript.leaf A st.rows h x i j
  let w := EnsembleScript.leaf A st.rows h y j i
  have read : Reads u a () 24 b sibling (e.symm y).val :=
    repairSite_spec c (p.fits layout) rep p.pass.read p.rows.read hh.read hx.read hi.read hj.read
  obtain ⟨s₁, p₁, rep₁, hy⟩ := save p rep (l := 17) (by decide) (by decide) read rs
  have i₁ := named_through hi s₁.effect (by decide)
  have j₁ := named_through hj s₁.effect (by decide)
  have h₁ := named_through hh s₁.effect (by decide)
  have x₁ := named_through hx s₁.effect (by decide)
  have first := leaf_spec c (p₁.fits layout) rep₁ p₁.pass.read p₁.rows.read h₁.read x₁.read
    i₁.read j₁.read hs
  obtain ⟨s₂, p₂, rep₂, hv⟩ := save p₁ rep₁ (l := 18) (by decide) (by decide) first rl
  have i₂ := named_through i₁ s₂.effect (by decide)
  have j₂ := named_through j₁ s₂.effect (by decide)
  have h₂ := named_through h₁ s₂.effect (by decide)
  have y₂ := named_through hy s₂.effect (by decide)
  have second := leaf_spec c (p₂.fits layout) rep₂ p₂.pass.read p₂.rows.read h₂.read y₂.read
    j₂.read i₂.read hs
  obtain ⟨s₃, p₃, rep₃, hw⟩ := save p₂ rep₂ (l := 19) (by decide) (by decide) second rr
  have i₃ := named_through i₂ s₃.effect (by decide)
  have j₃ := named_through j₂ s₃.effect (by decide)
  have v₃ := named_through hv s₃.effect (by decide)
  obtain ⟨s₄, rep₄⟩ := move_spec (t := ⟨i, v, w⟩) p₃ rep₃ layout i₃ v₃ hw
  obtain ⟨s₅, rep₅⟩ := move_spec (t := ⟨j, w, v⟩) (p₃.through s₄.effect (by decide))
    rep₄ layout (named_through j₃ s₄.effect (by decide)) (named_through hw s₄.effect (by decide))
    (named_through v₃ s₄.effect (by decide))
  refine ⟨?_, rep₅⟩
  exact (s₁.weaken le_rfl (Finset.empty_subset _) le_rfl).trans
    ((s₂.weaken (by decide) (Finset.empty_subset _) le_rfl).trans
      ((s₃.weaken (by decide) (Finset.empty_subset _) le_rfl).trans
        ((s₄.trans s₅).weaken (by decide) le_rfl le_rfl)))

omit c p rep in
private theorem rows_spec (hk : 1 ≤ u.k) (hb : ArrayControls.budget u.k ≤ b) :
    Reads u a () 24 b rows (D u.k) := by
  have v := ArrayControls.valid (Γ := Scope.empty) (a := a) (v := ()) (s := 24) hk hb
  exact ⟨⟨v.G_ok, v.M_ok, v.G_le, v.M_le⟩, rfl⟩

omit c p rep in
private theorem prepare_room {k : ℕ} (high : Bool) (hb : budget k ≤ b) :
    room (test high) ≤ b ∧ room (choice high) ≤ b ∧
      room (reg 11) ≤ b ∧ room (Expr.lit 0) ≤ b := by
  have space := (bounds hb).2.2
  simp only [scratch, max_le_iff] at space
  obtain ⟨_, ⟨tf, tt⟩, ⟨cf, ct⟩, rest⟩ := space
  cases high
  · exact ⟨tf, cf, rest⟩
  · exact ⟨tt, ct, rest⟩

private theorem exchange_spec (high : Bool) (hb : budget u.k ≤ b) (hs : h+1 ≤ b)
    (hh : Named 24 a 13 h) (hx : Named 24 a 14 (e.symm x).val)
    (hi : Named 24 a 11 i.val) :
    letI := (T).leafMetric
    letI := order e
    let f := (A).count st.rows h x
    let j := EnsembleScript.first i fun k ↦ if high then f i < f k else f k < f i
    Runs u b 15 {7,8} ∅ a (exchange high) ∧
      Rep u ((exchange high).run u a)
        (EnsembleScript.repair A r h x (if high then j else i) (if high then i else j) st) := by
  let _ := (T).leafMetric
  let _ := order e
  let f := (A).count st.rows h x
  let j := EnsembleScript.first i fun k ↦ if high then f i < f k else f k < f i
  obtain ⟨layout, controls, _⟩ := bounds hb
  obtain ⟨_, rc, ri, _⟩ := prepare_room high hb
  have pick {m : Mem} (pm : Params u m X n run r) (rm : Rep u m st)
      (hm : Named 24 m 13 h) (xm : Named 24 m 14 (e.symm x).val)
      (im : Named 24 m 11 i.val) : Reads u m () 24 b (choice high) j.val :=
    better_spec c (pm.fits layout) rm high pm.pass.read pm.rows.read
      (rows_spec (pm.pos.trans pm.sites_le) controls) hm.read xm.read im.read
  have first : Reads u a () 24 b (if high then choice high else reg 11)
      (if high then j else i).val := by
    have read := pick p rep hh hx hi
    split
    · exact read
    · exact hi.read
  obtain ⟨s₁, p₁, rep₁, v₁⟩ := save p rep (l := 15) (by decide) (by decide) first
    (by split
        · exact rc
        · exact ri)
  have h₁ := named_through hh s₁.effect (by decide)
  have x₁ := named_through hx s₁.effect (by decide)
  have i₁ := named_through hi s₁.effect (by decide)
  let m := ((if high then choice high else reg 11).assign 24 15).run u a
  have second : Reads u m () 24 b (if high then reg 11 else choice high)
      (if high then i else j).val := by
    have read := pick p₁ rep₁ h₁ x₁ i₁
    split
    · exact i₁.read
    · exact read
  obtain ⟨s₂, p₂, rep₂, v₂⟩ := save p₁ rep₁ (l := 16) (by decide) (by decide) second
    (by split
        · exact ri
        · exact rc)
  obtain ⟨s₃, rep₃⟩ := repair_spec c p₂ rep₂ hb hs (named_through h₁ s₂.effect (by decide))
    (named_through x₁ s₂.effect (by decide)) (named_through v₁ s₂.effect (by decide)) v₂
  refine ⟨?_, rep₃⟩
  exact (s₁.weaken le_rfl (Finset.empty_subset _) le_rfl).trans
    ((s₂.weaken (by decide) (Finset.empty_subset _) le_rfl).trans
      (s₃.weaken (by decide) le_rfl le_rfl))

private theorem branch_spec (high : Bool) (hb : budget u.k ≤ b) (hs : h+1 ≤ b)
    (hh : Named 24 a 13 h) (hx : Named 24 a 14 (e.symm x).val)
    (hi : Named 24 a 11 i.val)
    (flag : letI := (T).leafMetric
            Named 24 a 20 (if Levels.Extreme high ((A).count st.rows h x) i then 1 else 0))
    (hz : Named 24 a 21 0) :
    letI := (T).leafMetric
    letI := order e
    let cmd := Stmt.branch (.natLE (2*20) (2*21)) (exchange high) zero
    Runs u b 15 {7,8} ∅ a cmd ∧
      Rep u (cmd.run u a) (EnsembleScript.prepare A r high h x i st) := by
  let _ := (T).leafMetric
  let _ := order e
  have space : 100 ≤ b := (Nat.le_add_left _ _).trans (bounds hb).1
  have valid : (Guard.natLE (2*20) (2*21)).Valid b :=
    ⟨le_trans (by decide) space, le_trans (by decide) space⟩
  have guard : (Guard.natLE (2*20) (2*21)).holds a ↔
      ¬Levels.Extreme high ((A).count st.rows h x) i := by
    change slot ℕ a 20 ≤ slot ℕ a 21 ↔ _
    rw [flag.2, hz.2]
    by_cases he : Levels.Extreme high ((A).count st.rows h x) i <;> simp [he]
  dsimp only
  rw [Stmt.run]
  by_cases ext : Levels.Extreme high ((A).count st.rows h x) i
  · have no := mt guard.mp (not_not.mpr ext)
    have lit : Reads u a (Γ := Scope.empty) () 24 b (Expr.lit 0) 0 :=
      ⟨Nat.zero_le _, rfl⟩
    obtain ⟨s, _, post, _⟩ := save p rep (l := 21) (by decide) (by decide) lit
      (prepare_room high hb).2.2.2
    rw [ite_eq_right no]
    refine ⟨Runs.branch valid (fun yes ↦ (no yes).elim)
      (fun _ ↦ s.weaken (by decide) (Finset.empty_subset _) le_rfl), ?_⟩
    simp only [EnsembleScript.prepare, ext, ↓reduceIte]
    exact post
  · have yes := guard.mpr ext
    obtain ⟨s, post⟩ := exchange_spec c p rep high hb hs hh hx hi
    rw [ite_eq_left yes]
    refine ⟨Runs.branch valid (fun _ ↦ s) (fun no ↦ (no yes).elim), ?_⟩
    simp only [EnsembleScript.prepare, ext, ↓reduceIte]
    cases high <;> simpa only [Bool.false_eq_true, ↓reduceIte] using post

/-- Execute preparation for the row indexed by slot 11, leaving all slots through 14 intact. -/
theorem prepare_spec (high : Bool) (hb : budget u.k ≤ b) (hs : h+1 ≤ b)
    (hh : Named 24 a 13 h) (hx : Named 24 a 14 (e.symm x).val)
    (hi : Named 24 a 11 i.val) :
    letI := (T).leafMetric
    letI := order e
    Runs u b 15 {7,8} ∅ a (prepare high) ∧
      Rep u ((prepare high).run u a) (EnsembleScript.prepare A r high h x i st) := by
  let _ := (T).leafMetric
  let _ := order e
  obtain ⟨layout, controls, _⟩ := bounds hb
  obtain ⟨rt, _, _, rz⟩ := prepare_room high hb
  have flag := extreme_spec c (p.fits layout) rep high p.pass.read p.rows.read
    (rows_spec (p.pos.trans p.sites_le) controls) hh.read hx.read hi.read
  obtain ⟨s₁, p₁, rep₁, v₁⟩ := save p rep (l := 20) (by decide) (by decide) flag rt
  have lit : Reads u ((test high).assign 24 20 |>.run u a)
      (Γ := Scope.empty) () 24 b (Expr.lit 0) 0 :=
    ⟨Nat.zero_le _, rfl⟩
  obtain ⟨s₂, p₂, rep₂, v₂⟩ := save p₁ rep₁ (l := 21) (by decide) (by decide) lit rz
  have both := s₁.trans (s₂.weaken (by decide : 20 ≤ 21) le_rfl le_rfl)
  obtain ⟨s₃, post⟩ := branch_spec c p₂ rep₂ high hb hs
    (named_through hh both.effect (by decide)) (named_through hx both.effect (by decide))
    (named_through hi both.effect (by decide)) (named_through v₁ s₂.effect (by decide)) v₂
  refine ⟨?_, post⟩
  exact (s₁.weaken (by decide) (Finset.empty_subset _) le_rfl).trans
    ((s₂.weaken (by decide) (Finset.empty_subset _) le_rfl).trans s₃)

end OnlineMetricMatching.PathAllocation.ArrayEnsembleRepair
