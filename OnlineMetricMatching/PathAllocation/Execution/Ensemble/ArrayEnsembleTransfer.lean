module

public import OnlineMetricMatching.PathAllocation.Execution.Ensemble.ArrayEnsembleRepair

/-!
# One transfer in the ensemble tables

The crossing row is chosen after the initial repair and held fixed throughout
both descents. Each traversal represents a state from which completing the
remaining path gives the prescribed result. The second path starts with the
tables left by the first one.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayEnsembleTransfer

open LocalArrays ArrayEnsembleFrame
open ArrayLayout (Runs Effect)
open ArrayRows (Named NatExpr reg)
open ArraySites (Reads)
open ArrayEnsembleTests (order L)
open ArrayEnsembleRepair (rows zero repair prepare)
local notation "extent" => ArrayEnsembleRepair.room
open ArrayEnsembleScans
open scoped Classical

/-- Highest separating cell, using the current pass. -/
def height : NatExpr := ArrayEnsembleTests.split (reg 1) (reg 3) (reg 9)

/-- Maximum at the source and minimum at the destination, each defaulting to row zero. -/
def firstRow (high : Bool) : NatExpr :=
  initial high (reg 1) (reg 4) rows (reg 10) (reg (if high then 3 else 9))

/-- The two strict inequalities that trigger an initial exchange. -/
def trigger : NatExpr :=
  startTest (reg 1) (reg 4) (reg 10) (reg 3) (reg 9) (reg 15) (reg 16)

/-- Copy the height and site into the arguments of a repair or preparation. -/
def callAt (level : NatExpr) (site : ℕ) (cmd : Stmt) : Stmt :=
  .seq (level.assign 24 13) (.seq ((reg site).assign 24 14) cmd)

/-- Save both rows and compare the test bit with zero before repairing. -/
def choose : Stmt :=
  .seq ((firstRow true).assign 24 15) (.seq ((firstRow false).assign 24 16)
    (.seq (trigger.assign 24 20) (.seq zero (.branch (.natLE (2*20) (2*21)) zero repair))))

/-- Install the repair arguments below the saved row pair. -/
def start : Stmt := callAt (reg 10) 9 choose

/-- The row used for both descents and the final move. -/
def common : NatExpr := crossing (reg 1) (reg 4) rows (reg 10) (reg 3) (reg 9)

/-- Height on iteration j is h - (j + 1). -/
def nextHeight : NatExpr := reg 10 - (reg 12).succ

/-- Descend from the source when high and from the destination otherwise. -/
def path (high : Bool) : Stmt :=
  (reg 10).traverse 24 12 (callAt nextHeight (if high then 3 else 9) (prepare high))

/-- Read the crossing row from the updated counts, then execute the two paths in order. -/
def finish : Stmt :=
  .seq (common.assign 24 11) (.seq (path true) (.seq (path false) (ArrayEnsembleFrame.move 11 3 9)))

/-- Transfer between distinct sites. -/
def distinct : Stmt := .seq (height.assign 24 10) (.seq start finish)

/-- Test equality before reading the tree or any counts. -/
def transfer : Stmt :=
  .branch (.natLE (2*3) (2*9)) (.branch (.natLE (2*9) (2*3)) zero distinct) distinct

/-- Maximum physical extent of the fixed scans and descent arithmetic. -/
def scratch := max (extent height) (max (extent (firstRow true)) (max (extent (firstRow false))
  (max (extent trigger) (max (extent common) (extent nextHeight)))))

/-- Include the successor of the root index even for an empty descent. -/
def budget (k : ℕ) := ArrayEnsembleRepair.budget k + ArrayRaw.budget k + 1 + scratch

/-- The number of iterations and scratch extent fit a polynomial in the input size. -/
theorem budget_poly : RunningTime.RAM.Poly budget :=
  .add (.add (.add ArrayEnsembleRepair.budget_poly ArrayRaw.budget_poly) (.const 1))
    (.const scratch)

private theorem bounds {k b : ℕ} (hb : budget k ≤ b) :
    ArrayEnsembleRepair.budget k ≤ b ∧ ArrayLayout.budget k ≤ b ∧
    ArrayControls.budget k ≤ b ∧ 100 ≤ b ∧ ArrayRaw.budget k + 1 ≤ b ∧ scratch ≤ b := by
  unfold budget ArrayEnsembleRepair.budget ArrayLayout.budget at *
  omega

private theorem reg_room {b : ℕ} (i : ℕ) (hb : 100 ≤ b) : extent (reg i) ≤ b :=
  le_trans (show extent (reg 0) ≤ 100 by decide +kernel) hb

private theorem save {u : Input} {m : Mem} {Y : Type} [ScanOrder Y] {n b : ℕ}
    {run : Fin 2} {r : Fin (D u.k)} {st : EnsembleScript.State (D u.k) Y (n+1)}
    (p : Params u m Y n run r) (rep : Rep u m st)
    {l v : ℕ} {z : NatExpr} (lo : 8 ≤ l) (hi : l < 24)
    (read : Reads u m () 24 b z v) (space : extent z ≤ b) :
    let cmd := z.assign 24 l
    Runs u b l ∅ ∅ m cmd ∧ Params u (cmd.run u m) Y n run r ∧
      Rep u (cmd.run u m) st ∧ Named 24 (cmd.run u m) l v := by
  obtain ⟨w, value⟩ := Runs.assign le_rfl hi read space
  exact ⟨w, p.through w.effect lo,
    Rep.through rep w.effect (by decide) (by decide) p.len_le p.sites_le, hi, value⟩

variable {u : Input} {m : Mem} {b n h : ℕ} {X : Type} [Fintype X]
  {e : Fin (Fintype.card X) ≃ X} {δ : SiteMetric X} {run : Fin 2}
  {Ω : Tape X (topLevel u.k + 1)} {r i : Fin (D u.k)}
  {st : EnsembleScript.State (D u.k) X (n+1)} {a d : X}

variable (c : ArrayRaw.Context u b e δ run Ω)
  (p : @Params u m X (order e) n run r) (rep : @Rep u m X (order e) (n+1) st)

local notation "T" => SampleTree.H (n := topLevel u.k) δ Ω
local notation "A" => L e δ Ω

include c p rep

private theorem step_spec (high : Bool) (hb : budget u.k ≤ b) (hs : h+1 ≤ b)
    {j : ℕ} (hj : j < h) (idx : Named 24 m 12 j)
    (hh : Named 24 m 10 h) (hx : Named 24 m (if high then 3 else 9) (e.symm a).val)
    (hi : Named 24 m 11 i.val) :
    letI := (T).leafMetric
    letI := order e
    let cmd := callAt nextHeight (if high then 3 else 9) (prepare high)
    Runs u b 13 {7,8} ∅ m cmd ∧ Rep u (cmd.run u m)
      (EnsembleScript.prepare A r high (h-(j+1)) a i st) := by
  let _ := (T).leafMetric
  let _ := order e
  obtain ⟨repairB, _, _, small, _, space⟩ := bounds hb
  simp only [scratch, max_le_iff] at space
  have read : Reads u m () 24 b nextHeight (h-(j+1)) := by
    refine ⟨⟨hh.1, ⟨idx.1, trivial⟩, ?_⟩, ?_⟩
    · change slot ℕ m 12 + 1 ≤ b
      rw [idx.2]
      omega
    · change slot ℕ m 10 - (slot ℕ m 12 + 1) = _
      rw [hh.2, idx.2]
  obtain ⟨w, p₁, s₁, v⟩ := save p rep (l := 13) (by decide) (by decide) read
    space.2.2.2.2.2
  have x₁ := named_through hx w.effect (by split <;> decide)
  obtain ⟨z, p₂, s₂, x⟩ := save p₁ s₁ (l := 14) (by decide) (by decide) x₁.read
    (reg_room _ small)
  have i₂ := named_through (named_through hi w.effect (by decide)) z.effect (by decide)
  obtain ⟨t, post⟩ := ArrayEnsembleRepair.prepare_spec c p₂ s₂ high repairB
    (show h-(j+1)+1 ≤ b by omega) (named_through v z.effect (by decide)) x i₂
  exact ⟨(w.weaken le_rfl (Finset.empty_subset _) le_rfl).trans
    ((z.weaken (by decide) (Finset.empty_subset _) le_rfl).trans
      (t.weaken (by decide) le_rfl le_rfl)), post⟩

/-- Complete one descent with the crossing row and split height preserved. -/
theorem path_spec (high : Bool) (hb : budget u.k ≤ b) (hs : h+1 ≤ b)
    (hh : Named 24 m 10 h) (hx : Named 24 m (if high then 3 else 9) (e.symm a).val)
    (hi : Named 24 m 11 i.val) :
    letI := (T).leafMetric
    letI := order e
    Runs u b 12 {7,8} ∅ m (path high) ∧
      Rep u ((path high).run u m) (EnsembleScript.path A r high a i h st) := by
  let _ := (T).leafMetric
  let _ := order e
  let cmd := callAt nextHeight (if high then 3 else 9) (prepare high)
  let I := fun j y ↦ ∃ t : EnsembleScript.State (D u.k) X (n+1), Rep u y t ∧
    EnsembleScript.path A r high a i (h-j) t = EnsembleScript.path A r high a i h st
  suffices done : Runs u b 12 {7,8} ∅ m (path high) ∧ I h ((path high).run u m) ∧
      ((path high).run u m).nat (2*12) = h by
    obtain ⟨run, ⟨t, post, eq⟩, _⟩ := done
    rw [Nat.sub_self, EnsembleScript.path] at eq
    exact ⟨run, eq ▸ post⟩
  refine Runs.traverse (body := cmd) (by decide) hh.read (by omega)
    (reg_room _ (bounds hb).2.2.2.1) I ?_ ?_
  · intro y f _
    have e₀ : Effect u.k 12 ∅ ∅ m (y.putN (2*12) 0) :=
      (Effect.of_frame f (by decide : 12 ≤ 24)).trans
        (Effect.of_frame (Frame.putN y 12 0) le_rfl)
    exact ⟨st, Rep.through rep e₀ (by decide) (by decide) p.len_le p.sites_le, rfl⟩
  · rintro j hj y idx ⟨t, rt, eq⟩ eff
    obtain ⟨w, post⟩ := step_spec c (p.through eff (by decide)) rt high hb hs hj
      ⟨by decide, idx⟩ (named_through hh eff (by decide))
      (named_through hx eff (by split <;> decide)) (named_through hi eff (by decide))
    have keep : Effect u.k 12 ∅ ∅ (cmd.run u y) ((cmd.run u y).putN (2*12) (j+1)) :=
      Effect.of_frame (Frame.putN _ 12 _) le_rfl
    refine ⟨w.weaken (by decide) le_rfl le_rfl, (w.effect.namedN 12 (by decide)).trans idx,
      _, Rep.through post keep (by decide) (by decide) p.len_le p.sites_le, ?_⟩
    rw [show h-j = h-(j+1)+1 by omega, EnsembleScript.path] at eq
    exact eq

omit c p rep in
private theorem rows_read (hk : 1 ≤ u.k) (hb : ArrayControls.budget u.k ≤ b) :
    Reads u m () 24 b rows (D u.k) := by
  have v := ArrayControls.valid (Γ := Scope.empty) (a := m) (v := ()) (s := 24) hk hb
  exact ⟨⟨v.G_ok, v.M_ok, v.G_le, v.M_le⟩, rfl⟩

omit c in
private theorem zero_spec (small : 100 ≤ b) :
    Runs u b 21 ∅ ∅ m zero ∧ @Params u (zero.run u m) X (order e) n run r ∧
      @Rep u (zero.run u m) X (order e) (n+1) st ∧ Named 24 (zero.run u m) 21 0 := by
  let _ := order e
  exact save p rep (l := 21) (z := Expr.lit 0) (by decide) (by decide)
    ⟨Nat.zero_le _, rfl⟩ (le_trans (by decide +kernel) small)

private theorem decide_spec {j : Fin (D u.k)} (hb : budget u.k ≤ b) (hs : h+1 ≤ b)
    (hh : Named 24 m 13 h) (hd : Named 24 m 14 (e.symm d).val)
    (hi : Named 24 m 15 i.val) (hj : Named 24 m 16 j.val)
    (flag : letI := (T).leafMetric
            Named 24 m 20 (if (A).count st.rows h a j < (A).count st.rows h a i ∧
              (A).count st.rows h d j < (A).count st.rows h d i then 1 else 0)) :
    letI := (T).leafMetric
    letI := order e
    let cmd := Stmt.seq zero (.branch (.natLE (2*20) (2*21)) zero repair)
    Runs u b 17 {7,8} ∅ m cmd ∧ Rep u (cmd.run u m)
      (if (A).count st.rows h a j < (A).count st.rows h a i ∧
          (A).count st.rows h d j < (A).count st.rows h d i
        then EnsembleScript.repair A r h d i j st else st) := by
  let _ := (T).leafMetric
  let _ := order e
  obtain ⟨repairB, _, _, small, _⟩ := bounds hb
  obtain ⟨z, p₁, s₁, hz⟩ := zero_spec p rep small
  have hf := named_through flag z.effect (by decide)
  have valid : (Guard.natLE (2*20) (2*21)).Valid b :=
    ⟨le_trans (by decide) small, le_trans (by decide) small⟩
  let P := (A).count st.rows h a j < (A).count st.rows h a i ∧
    (A).count st.rows h d j < (A).count st.rows h d i
  have guard : (Guard.natLE (2*20) (2*21)).holds (zero.run u m) ↔ ¬P := by
    change slot ℕ (zero.run u m) 20 ≤ slot ℕ (zero.run u m) 21 ↔ _
    rw [hf.2, hz.2]
    change (if P then 1 else 0) ≤ (0 : ℕ) ↔ ¬P
    by_cases hp : P <;> simp [hp]
  dsimp only
  rw [Stmt.run, Stmt.run]
  by_cases hp : P
  · have no := mt guard.mp (not_not.mpr hp)
    obtain ⟨w, post⟩ := ArrayEnsembleRepair.repair_spec c p₁ s₁ repairB hs
      (named_through hh z.effect (by decide)) (named_through hd z.effect (by decide))
      (named_through hi z.effect (by decide)) (named_through hj z.effect (by decide))
    rw [ite_eq_right no, ite_eq_left hp]
    exact ⟨(z.weaken (by decide) (Finset.empty_subset _) le_rfl).trans
      (Runs.branch valid (fun yes ↦ (no yes).elim) (fun _ ↦ w)), post⟩
  · have yes := guard.mpr hp
    obtain ⟨w, _, post, _⟩ := zero_spec p₁ s₁ small
    rw [ite_eq_left yes, ite_eq_right hp]
    exact ⟨(z.weaken (by decide) (Finset.empty_subset _) le_rfl).trans
      (Runs.branch valid (fun _ ↦ w.weaken (by decide) (Finset.empty_subset _) le_rfl)
        (fun no ↦ (no yes).elim)), post⟩

private theorem choose_spec (hb : budget u.k ≤ b) (hs : h+1 ≤ b)
    (hh : Named 24 m 10 h) (ha : Named 24 m 3 (e.symm a).val)
    (hd : Named 24 m 9 (e.symm d).val) (level : Named 24 m 13 h)
    (site : Named 24 m 14 (e.symm d).val) :
    letI := (T).leafMetric
    letI := order e
    Runs u b 15 {7,8} ∅ m choose ∧
      Rep u (choose.run u m) (EnsembleScript.start A r h a d st) := by
  let _ := (T).leafMetric
  let _ := order e
  obtain ⟨_, layout, controls, _, _, space⟩ := bounds hb
  simp only [scratch, max_le_iff] at space
  obtain ⟨_, ri, rj, rt, _⟩ := space
  have left := initial_spec c (p.fits layout) rep true r p.pass.read p.rows.read
    (rows_read (p.pos.trans p.sites_le) controls) hh.read ha.read
  obtain ⟨w, p₁, s₁, hi⟩ := save p rep (l := 15) (by decide) (by decide) left ri
  have h₁ := named_through hh w.effect (by decide)
  have d₁ := named_through hd w.effect (by decide)
  have right := initial_spec c (p₁.fits layout) s₁ false r p₁.pass.read p₁.rows.read
    (rows_read (p.pos.trans p.sites_le) controls) h₁.read d₁.read
  obtain ⟨z, p₂, s₂, hj⟩ := save p₁ s₁ (l := 16) (by decide) (by decide) right rj
  have both := w.trans (z.weaken (by decide) le_rfl le_rfl)
  have i₂ := named_through hi z.effect (by decide)
  have test := startTest_spec c (p₂.fits layout) s₂ p₂.pass.read p₂.rows.read
    (named_through hh both.effect (by decide)).read (named_through ha both.effect (by decide)).read
    (named_through hd both.effect (by decide)).read i₂.read hj.read
  obtain ⟨t, p₃, s₃, flag⟩ := save p₂ s₂ (l := 20) (by decide) (by decide) test rt
  obtain ⟨f, post⟩ := decide_spec c p₃ s₃ hb hs
    (named_through (named_through level both.effect (by decide)) t.effect (by decide))
    (named_through (named_through site both.effect (by decide)) t.effect (by decide))
    (named_through i₂ t.effect (by decide)) (named_through hj t.effect (by decide)) flag
  refine ⟨(w.weaken le_rfl (Finset.empty_subset _) le_rfl).trans
    ((z.weaken (by decide) (Finset.empty_subset _) le_rfl).trans
      ((t.weaken (by decide) (Finset.empty_subset _) le_rfl).trans
        (f.weaken (by decide) le_rfl le_rfl))), ?_⟩
  simp only [EnsembleScript.start, ← ite_and]
  exact post

/-- Run the initial exchange if both strict tests hold, preserving the split height. -/
theorem start_spec (hb : budget u.k ≤ b) (hs : h+1 ≤ b)
    (hh : Named 24 m 10 h) (ha : Named 24 m 3 (e.symm a).val)
    (hd : Named 24 m 9 (e.symm d).val) :
    letI := (T).leafMetric
    letI := order e
    Runs u b 11 {7,8} ∅ m start ∧
      Rep u (start.run u m) (EnsembleScript.start A r h a d st) := by
  let _ := (T).leafMetric
  let _ := order e
  have small := (bounds hb).2.2.2.1
  obtain ⟨w, p₁, s₁, v⟩ := save p rep (l := 13) (by decide) (by decide) hh.read
    (reg_room _ small)
  obtain ⟨z, p₂, s₂, x⟩ := save p₁ s₁ (l := 14) (by decide) (by decide)
    (named_through hd w.effect (by decide)).read (reg_room _ small)
  have both := w.trans (z.weaken (by decide) le_rfl le_rfl)
  obtain ⟨t, post⟩ := choose_spec c p₂ s₂ hb hs (named_through hh both.effect (by decide))
    (named_through ha both.effect (by decide)) (named_through hd both.effect (by decide))
    (named_through v z.effect (by decide)) x
  exact ⟨(w.weaken (by decide) (Finset.empty_subset _) le_rfl).trans
    ((z.weaken (by decide) (Finset.empty_subset _) le_rfl).trans
      (t.weaken (by decide) le_rfl le_rfl)), post⟩

private theorem finish_spec (hb : budget u.k ≤ b) (hs : h+1 ≤ b)
    (hh : Named 24 m 10 h) (ha : Named 24 m 3 (e.symm a).val)
    (hd : Named 24 m 9 (e.symm d).val) :
    letI := (T).leafMetric
    letI := order e
    let i := EnsembleScript.first (EnsembleScript.zeroRow r) fun k ↦
      Levels.Extreme true ((A).count st.rows h a) k ∧
      Levels.Extreme false ((A).count st.rows h d) k
    let s := EnsembleScript.path A r true a i h st
    let t := EnsembleScript.path A r false d i h s
    Runs u b 11 {7,8} ∅ m finish ∧
      Rep u (finish.run u m) (EnsembleScript.exec r t ⟨i, a, d⟩) := by
  let _ := (T).leafMetric
  let _ := order e
  let i := EnsembleScript.first (EnsembleScript.zeroRow r) fun k ↦
    Levels.Extreme true ((A).count st.rows h a) k ∧
    Levels.Extreme false ((A).count st.rows h d) k
  obtain ⟨_, layout, controls, _, _, space⟩ := bounds hb
  simp only [scratch, max_le_iff] at space
  have read := crossing_spec c (p.fits layout) rep r p.pass.read p.rows.read
    (rows_read (p.pos.trans p.sites_le) controls) hh.read ha.read hd.read
  obtain ⟨w, p₁, s₁, hi⟩ := save p rep (l := 11) (by decide) (by decide) read
    space.2.2.2.2.1
  have h₁ := named_through hh w.effect (by decide)
  have a₁ := named_through ha w.effect (by decide)
  have d₁ := named_through hd w.effect (by decide)
  obtain ⟨x, s₂⟩ := path_spec c p₁ s₁ true hb hs h₁ a₁ hi
  have p₂ := p₁.through x.effect (by decide)
  obtain ⟨y, s₃⟩ := path_spec c p₂ s₂ false hb hs (named_through h₁ x.effect (by decide))
    (named_through d₁ x.effect (by decide)) (named_through hi x.effect (by decide))
  have both := x.trans y
  obtain ⟨z, post⟩ := move_spec (t := ⟨i, a, d⟩) (p₁.through both.effect (by decide)) s₃
    layout (named_through hi both.effect (by decide)) (named_through a₁ both.effect (by decide))
    (named_through d₁ both.effect (by decide))
  exact ⟨(w.weaken le_rfl (Finset.empty_subset _) le_rfl).trans
    ((x.weaken (by decide) le_rfl le_rfl).trans ((y.weaken (by decide) le_rfl le_rfl).trans
      (z.weaken (by decide) le_rfl le_rfl))), post⟩

private theorem distinct_spec (hb : budget u.k ≤ b)
    (ha : Named 24 m 3 (e.symm a).val) (hd : Named 24 m 9 (e.symm d).val) (ne : a ≠ d) :
    letI := (T).leafMetric
    letI := order e
    Runs u b 10 {7,8} ∅ m distinct ∧
      Rep u (distinct.run u m) (EnsembleScript.transfer A r a d st) := by
  let _ := (T).leafMetric
  let _ := order e
  obtain ⟨_, _, _, _, raw, space⟩ := bounds hb
  have hs : EnsembleScript.splitHeight A a d + 1 ≤ b :=
    (Nat.succ_le_succ (EnsembleScript.splitHeight_le A a d)).trans
      ((Nat.succ_le_succ (ArrayRaw.levels_le u.k)).trans raw)
  have read := ArrayEnsembleTests.split_spec c p.pass.read ha.read hd.read
  obtain ⟨w, p₁, s₁, hh⟩ := save p rep (l := 10) (by decide) (by decide) read
    (max_le_iff.mp space).1
  have a₁ := named_through ha w.effect (by decide)
  have d₁ := named_through hd w.effect (by decide)
  obtain ⟨x, s₂⟩ := start_spec c p₁ s₁ hb hs hh a₁ d₁
  obtain ⟨y, post⟩ := finish_spec c (p₁.through x.effect (by decide)) s₂ hb hs
    (named_through hh x.effect (by decide)) (named_through a₁ x.effect (by decide))
    (named_through d₁ x.effect (by decide))
  refine ⟨(w.weaken le_rfl (Finset.empty_subset _) le_rfl).trans
    ((x.trans y).weaken (by decide) le_rfl le_rfl), ?_⟩
  simp only [EnsembleScript.transfer, ne, ↓reduceIte]
  exact post

/-- Execute a tick on arbitrary represented tables. Only the counts and sampled tokens
may change among the tables, and the tick counter in slot 8 survives. -/
theorem transfer_spec (hb : budget u.k ≤ b)
    (ha : Named 24 m 3 (e.symm a).val) (hd : Named 24 m 9 (e.symm d).val) :
    letI := (T).leafMetric
    letI := order e
    Runs u b 9 {7,8} ∅ m transfer ∧
      Rep u (transfer.run u m) (EnsembleScript.transfer A r a d st) := by
  let _ := (T).leafMetric
  let _ := order e
  have small := (bounds hb).2.2.2.1
  have v : (Guard.natLE (2*3) (2*9)).Valid b :=
    ⟨le_trans (by decide) small, le_trans (by decide) small⟩
  have w : (Guard.natLE (2*9) (2*3)).Valid b :=
    ⟨le_trans (by decide) small, le_trans (by decide) small⟩
  have eq : (Guard.natLE (2*3) (2*9)).holds m ∧
      (Guard.natLE (2*9) (2*3)).holds m ↔ a = d := by
    change slot ℕ m 3 ≤ slot ℕ m 9 ∧ slot ℕ m 9 ≤ slot ℕ m 3 ↔ _
    rw [ha.2, hd.2, le_antisymm_iff.symm, Fin.val_inj, e.symm.injective.eq_iff]
  unfold transfer
  rw [Stmt.run, Stmt.run, ← ite_and]
  by_cases same : a = d
  · obtain ⟨left, right⟩ := eq.mpr same
    obtain ⟨z, _, post, _⟩ := zero_spec p rep small
    rw [ite_eq_left (eq.mpr same)]
    refine ⟨Runs.branch v (fun _ ↦ Runs.branch w
      (fun _ ↦ z.weaken (by decide) (Finset.empty_subset _) le_rfl)
      (fun no ↦ (no right).elim)) (fun no ↦ (no left).elim), ?_⟩
    simp only [EnsembleScript.transfer, same, ↓reduceIte]
    exact post
  · have no := mt eq.mp same
    obtain ⟨x, post⟩ := distinct_spec c p rep hb ha hd same
    have run := x.weaken (by decide : 9 ≤ 10) le_rfl le_rfl
    rw [ite_eq_right no]
    exact ⟨Runs.branch v (fun l ↦ Runs.branch w
      (fun r ↦ (no ⟨l, r⟩).elim) (fun _ ↦ run)) (fun _ ↦ run), post⟩

end OnlineMetricMatching.PathAllocation.ArrayEnsembleTransfer
