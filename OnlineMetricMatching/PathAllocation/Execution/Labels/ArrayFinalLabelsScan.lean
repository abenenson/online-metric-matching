module

public import OnlineMetricMatching.PathAllocation.Execution.Hierarchy.ArraySites
public import OnlineMetricMatching.PathAllocation.Execution.Policy.TapePolicyLocal

/-!
# A bounded scan for the first free local partner

The copy count doubles as the marker for a closed slot and an unsuccessful
scan. The metric is read only after checking that the slot is live.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayFinalLabels

open LocalArrays ArraySites TapePolicy
open LocalArrays.Expr (lit scalar table ifLE index acc)
open scoped Classical

variable {X S : Type} [Fintype S] [MetricSpace X] {v : S → X}
  {f : S ≃ Fin (Fintype.card S)} {n b : ℕ} {a : Fin n → S} {e : Equiv.Perm S}
  {u : Input} {m : Mem}

/-- Layout and address bounds, independent of the expression scratch size. -/
structure Room (u : Input) (b : ℕ) : Prop where
  rows : u.n ≤ u.m
  copies : u.m ≤ u.k
  addr : 2*(8+u.k+u.k)+1 ≤ b
  metric : ArraySites.budget u.k ≤ b

/-- Interpretation of the odd partner table after the virtual prefix a. -/
def Partners (u : Input) (m : Mem) (f : S ≃ Fin (Fintype.card S))
    (a : Fin n → S) (e : Equiv.Perm S) : Prop :=
  ∀ r, m.nat (2*(8+u.k+(f r).val)+1) =
    if r ∈ free a then (f (e r)).val else u.m

def pos {Γ : Scope} (j : Expr Γ ℕ) : Expr Γ ℕ := lit 8 + Expr.k + j

theorem pos_spec {Γ : Scope} {z : Γ.Val} {j : Expr Γ ℕ} {l : ℕ}
    (h : Room u b) (hj : Reads u m z 3 b j l) (hl : l < u.m) :
    Reads u m z 3 b (pos j) (8+u.k+l) := by
  have := h.addr
  have := h.copies
  refine ⟨⟨⟨show 8 ≤ b by omega, trivial, show u.k ≤ b by omega⟩,
    hj.ok, hj.eval.trans_le (by omega)⟩, ?_⟩
  exact congrArg (8 + u.k + ·) hj.eval

theorem partner_spec {Γ : Scope} {z : Γ.Val} {j : Expr Γ ℕ} {r : S}
    (d : ArraySites.Describes u v f) (h : Room u b) (hp : Partners u m f a e)
    (hj : Reads u m z 3 b j (f r).val) :
    Reads u m z 3 b (table ℕ (pos j)) (if r ∈ free a then (f (e r)).val else u.m) := by
  have hl : (f r).val < u.m := d.copies.symm ▸ (f r).isLt
  have p := pos_spec h hj hl
  have := h.addr
  have := h.copies
  refine ⟨⟨p.ok, ?_⟩, ?_⟩
  · rw [p.eval]
    omega
  change m.nat (2*(pos j).eval u m z+1) = _
  rw [p.eval, hp r]

/-- Scalar zero holds the chronological index, scalar one the virtual answer. -/
def probe : Expr (Scope.empty.push ℕ) ℕ :=
  let w := table ℕ (pos (index ℕ))
  ifLE Expr.m w Expr.m
    (ifLE (copyMetric (scalar ℕ 0).request w) (lit 0).cast (index ℕ) Expr.m)

def scanBody : Expr (Scope.empty.push ℕ) ℕ :=
  ifLE Expr.m (acc ℕ) probe (acc ℕ)

def scan : Expr Scope.empty ℕ := Expr.fold Expr.m Expr.m scanBody

/-- If the entire scan failed, keep the virtual choice. -/
def selectLabel : Expr Scope.empty ℕ := ifLE Expr.m scan (scalar ℕ 1) scan

def pick (v : S → X) (f : S ≃ Fin (Fintype.card S)) (y : X) (a : Fin n → S)
    (i : S) (e : Equiv.Perm S) : S :=
  if h : (eligible v f y a e).Nonempty then first v f y a e h else i

omit [MetricSpace X] in
theorem pick_free {i : S} (y : X) (hi : i ∈ free a) :
    pick v f y a i e ∈ free a := by
  unfold pick
  split
  · exact (first_spec _ _ _ _ _ _).1
  exact hi

omit [MetricSpace X] in
theorem step_eq (y : X) (i : S) :
    step v f y a i e = (Equiv.swap i (pick v f y a i e)).trans e := by
  unfold step pick
  split <;> simp

variable {c i : S} (d : ArraySites.Describes u v f) (h : Room u b)
  (hp : Partners u m f a e) (ht : m.nat 0 < u.n) (hc : u.request (m.nat 0) = (f c).val)

include d h hp ht hc in
private theorem probe_spec (r : S) (l : ℕ) :
    Reads u m (Γ := Scope.empty.push ℕ) ((), (f r).val, l) 3 b probe
      (if r ∈ free a ∧ v c = v (e r) then (f r).val else u.m) := by
  let z : (Scope.empty.push ℕ).Val := ((), (f r).val, l)
  let w := table ℕ (pos (Γ := Scope.empty.push ℕ) (index ℕ))
  have hw : Reads u m z 3 b w (if r ∈ free a then (f (e r)).val else u.m) :=
    partner_spec d h hp (r := r) ⟨trivial, rfl⟩
  by_cases hr : r ∈ free a
  · rw [ite_eq_left hr] at hw
    have lt : w.eval u m z < u.m := by rw [hw.eval, d.copies]; exact (f _).isLt
    have hm := ArraySites.copies_le d h.metric
    have req : Reads u m z 3 b (scalar ℕ 0).request (f c).val :=
      ⟨⟨show 0 < 3 by decide, show m.nat 0 ≤ b from
        ht.le.trans (h.rows.trans (d.copies.trans_le hm)), ht⟩, hc⟩
    have dist := copyMetric_spec d h.metric req hw
    refine ⟨⟨trivial, hw.ok, fun _ ↦ trivial, fun _ ↦
      ⟨dist.ok, ⟨Nat.zero_le _, trivial⟩, fun _ ↦ trivial, fun _ ↦ trivial⟩⟩, ?_⟩
    change (if u.m ≤ w.eval u m z then u.m else
      if (copyMetric (scalar ℕ 0).request w).eval u m z ≤ (↑(0 : ℕ) : ℝ)
      then (f r).val else u.m) = _
    rw [ite_eq_right (not_le.mpr lt), dist.eval, Nat.cast_zero]
    simp [hr, dist_le_zero]
  rw [ite_eq_right hr] at hw
  have ge := hw.eval.ge
  refine ⟨⟨trivial, hw.ok, fun _ ↦ trivial, fun no ↦ (no ge).elim⟩, ?_⟩
  change (if u.m ≤ w.eval u m z then u.m else _) = _
  rw [ite_eq_left ge, ite_eq_right (fun g ↦ hr g.1)]

include d h hp ht hc in
private theorem scan_spec (t : ℕ) (le : t ≤ u.m)
    (least : ∀ r ∈ free a, v c = v (e r) → t ≤ (f r).val)
    (hit : ∀ r, t = (f r).val → r ∈ free a ∧ v c = v (e r)) :
    Reads u m () 3 b scan t := by
  let g := fun j ↦ if t < j then t else u.m
  have init : (Expr.m (Γ := Scope.empty)).eval u m () = g 0 := by
    exact (ite_eq_right (Nat.not_lt_zero _)).symm
  have body (j : ℕ) (hj : j < u.m) :
      Reads u m (Γ := Scope.empty.push ℕ) ((), j, g j) 3 b scanBody (g (j+1)) := by
    obtain ⟨r, rfl⟩ : ∃ r, (f r).val = j :=
      ⟨f.symm ⟨j, hj.trans_eq d.copies⟩, by simp⟩
    have hp' := probe_spec d h hp ht hc r (g (f r).val)
    refine ⟨⟨trivial, trivial, fun _ ↦ hp'.ok, fun _ ↦ trivial⟩, ?_⟩
    change (if u.m ≤ g (f r).val then probe.eval u m ((), (f r).val, g (f r).val)
      else g (f r).val) = _
    rw [hp'.eval]
    unfold g
    by_cases hr : r ∈ free a ∧ v c = v (e r)
    · have := least r hr.1 hr.2
      rw [ite_eq_left hr]
      split_ifs <;> omega
    have ne : t ≠ (f r).val := fun eq ↦ hr (hit r eq)
    rw [ite_eq_right hr]
    split_ifs <;> omega
  have len := d.copies.trans_le (ArraySites.copies_le d h.metric)
  refine ⟨Expr.fold_ok (body := scanBody) g init (fun j hj ↦ (body j hj).eval)
    trivial trivial len (fun j hj ↦ (body j hj).ok), ?_⟩
  refine (Expr.fold_eval (body := scanBody) g init (fun j hj ↦ (body j hj).eval)).trans ?_
  change (if t < u.m then t else u.m) = t
  split <;> omega

include d h hp ht hc in
theorem selectLabel_spec (hi : m.nat 2 = (f i).val) :
    Reads u m () 3 b selectLabel (f (pick v f (v c) a i e)).val := by
  unfold pick
  split
  · rename_i he
    let r := first v f (v c) a e he
    obtain ⟨hr, eq, least⟩ := first_spec v f (v c) a e he
    have lt : (f r).val < u.m := (f r).isLt.trans_eq d.copies.symm
    have hs := scan_spec d h hp ht hc _ lt.le (fun s hs hy ↦ least s hs hy) (by
      intro s hsr
      have : r = s := f.injective (Fin.ext hsr)
      subst s
      exact ⟨hr, eq⟩)
    refine ⟨⟨trivial, hs.ok, fun _ ↦ show 1 < 3 by decide, fun _ ↦ hs.ok⟩, ?_⟩
    change (if u.m ≤ scan.eval u m () then m.nat 2 else scan.eval u m ()) = _
    rw [hs.eval, ite_eq_right (not_le.mpr lt)]
  · rename_i he
    have hs := scan_spec d h hp ht hc u.m le_rfl (by
      intro r hr eq
      exact (he ⟨f r, by simp [eligible, hr, eq]⟩).elim) (by
      intro r eq
      exact ((f r).isLt.ne (eq.symm.trans d.copies)).elim)
    refine ⟨⟨trivial, hs.ok, fun _ ↦ show 1 < 3 by decide, fun _ ↦ hs.ok⟩, ?_⟩
    change (if u.m ≤ scan.eval u m () then m.nat 2 else scan.eval u m ()) = _
    rw [hs.eval, ite_eq_left le_rfl, hi]

end OnlineMetricMatching.PathAllocation.ArrayFinalLabels
