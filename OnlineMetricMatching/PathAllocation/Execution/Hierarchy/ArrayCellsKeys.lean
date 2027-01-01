module

public import OnlineMetricMatching.PathAllocation.Execution.Hierarchy.ArrayCells

/-!
# Canonical node lookup and guards

The first matching site is the only possible change of accumulator.
`active_spec` and `nonroot_spec` cover the whole rectangle, including holes.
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

private theorem liftRead {x : Expr Γ ℕ} {v : ℕ} (h : Reads u a z s b x v) (j w : ℕ) :
    Reads u a (Γ := Γ.push ℕ) (z, j, w) s b (x.lift ℕ) v := ⟨h.ok, h.eval⟩

/-- Once the first match has been visited, every later match is larger. -/
private theorem progress {m : ℕ} (start best : Fin m) (P : Fin m → Prop) [DecidablePred P]
    (hit : P best) (early : ∀ t < best, ¬P t) (hs : P start) (j : Fin m) :
    let f := fun n ↦ if best.val < n then best.val else start.val
    (if P j then min j.val (f j.val) else f j.val) = f (j.val + 1) := by
  have le : best.val ≤ start.val := le_of_not_gt fun h ↦ early start h hs
  dsimp only
  rcases lt_trichotomy j best with lt | rfl | gt
  · rw [ite_eq_right (early j lt)]
    have : j.val < best.val := lt
    split_ifs <;> omega
  · rw [ite_eq_left hit, ite_eq_right (lt_irrefl _), ite_eq_left (Nat.lt_succ_self _),
      min_eq_left le]
  · have : best.val < j.val := gt
    rw [ite_eq_left this, ite_eq_left (Nat.lt_succ_of_lt this), min_eq_right this.le, ite_self]

variable {X : Type} [Fintype X] {e : Fin (Fintype.card X) ≃ X} {D : SiteMetric X}
  {run : Fin 2} {Ω : Tape X (topLevel u.k + 1)}
  (c : ArrayRaw.Context u b e D run Ω) (hk : 1 ≤ u.k) (hb : budget u.k ≤ b)
  {r i x y : Expr Γ ℕ} {l t : Fin (Fintype.card X)}

local notation "T" => SampleTree.H (n := topLevel u.k) D Ω
local notation "V" => VertexSlots.slots T e

include c hb

/-- Run the natural scan with the first matching site as its eventual value. -/
theorem first_spec {h : ℕ} (hr : Reads u a z s b r run.val) (hi : Reads u a z s b i h)
    (hh : h ≤ topLevel u.k + 1) (hx : Reads u a z s b x l.val) :
    Reads u a z s b (first r i x) (VertexSlots.first T e ((T).node h (e l))).val := by
  let best := VertexSlots.first T e ((T).node h (e l))
  let P := fun j ↦ (T).node h (e j) = (T).node h (e l)
  have hp := (VertexSlots.first_node_iff T e hh (e l) (j := best)).mp rfl
  let f := fun n ↦ if best.val < n then best.val else l.val
  let body := update (r.lift ℕ) (i.lift ℕ) (x.lift ℕ) (index ℕ) (acc ℕ)
  have hc := c.count (a := a) (z := z) (s := s)
  have step (j : ℕ) (hj : j < siteCount.eval u a z) :
      Reads u a (Γ := Γ.push ℕ) (z, j, f j) s b body (f (j + 1)) := by
    let t : Fin (Fintype.card X) := ⟨j, hj.trans_eq hc.eval⟩
    have hi' : Reads u a (Γ := Γ.push ℕ) (z, j, f j) s b (index ℕ) t.val := ⟨trivial, rfl⟩
    have ha : Reads u a (Γ := Γ.push ℕ) (z, j, f j) s b (acc ℕ) (f j) := ⟨trivial, rfl⟩
    have one : Reads u a (Γ := Γ.push ℕ) (z, j, f j) s b (lit 1) 1 :=
      ⟨(ArrayRaw.one_le _).trans c.budget, rfl⟩
    have hq := same_spec c (liftRead hr j (f j)) (liftRead hi j (f j)) hh hi'
      (liftRead hx j (f j))
    have he := branch one hq (branch hi' ha hi' ha) ha
    have hstep : (if P t then min t.val (f j) else f j) = f (j + 1) :=
      progress l best P hp.1 hp.2 rfl t
    rw [← hstep]
    by_cases ht : P t <;> simp only [P] at ht <;>
      simpa only [P, ht, ↓reduceIte, le_refl, show ¬(1 : ℕ) ≤ 0 by decide, min_def,
        body, update, Expr.smaller] using he
  have init : x.eval u a z = f 0 := by simpa [f] using hx.eval
  have eqn := Expr.fold_eval (body := body) (count := siteCount) f init fun j hj ↦
    (step j hj).eval
  refine ⟨Expr.fold_ok f init (fun j hj ↦ (step j hj).eval) hx.ok hc.ok
    (hc.eval.trans_le (count_le c hb)) (fun j hj ↦ (step j hj).ok), ?_⟩
  exact eqn.trans (by rw [hc.eval]; exact ite_eq_left best.isLt)

theorem node_spec {h : ℕ} (hr : Reads u a z s b r run.val) (hi : Reads u a z s b i h)
    (hh : h ≤ topLevel u.k + 1) (hx : Reads u a z s b x l.val) :
    Reads u a z s b (node r i x) ((V).key ((T).node h (e l))) := by
  have hf := first_spec c hb hr hi hh hx
  have hc := c.count (a := a) (z := z) (s := s)
  have hlen := count_le c hb
  have hrow := hh.trans ((ArrayRaw.levels_le _).trans c.budget)
  refine ⟨⟨⟨hi.ok, hc.ok, hi.eval.trans_le hrow, hc.eval.trans_le hlen⟩, hf.ok,
    hf.eval.trans_le ((VertexSlots.first T e _).isLt.le.trans hlen)⟩, ?_⟩
  change i.eval u a z * siteCount.eval u a z + (first r i x).eval u a z = _
  rw [hi.eval, hc.eval, hf.eval, VertexSlots.key, RouteTree.ht_node _ _ _ hh]

variable [Nonempty X]

theorem node_root_spec (hr : Reads u a z s b r run.val)
    (hi : Reads u a z s b i (topLevel u.k + 1)) (hx : Reads u a z s b x l.val) :
    Reads u a z s b (node r i x) ((V).key (T).root) := by
  simpa only [RouteTree.node_top] using node_spec c hb hr hi le_rfl hx

include hk

/-- Exact bit at every address, including unused columns of the root row. -/
theorem active_spec {p : ℕ} (hr : Reads u a z s b r run.val)
    (hx : Reads u a z s b x p) (hp : p < (V).size) :
    Reads u a z s b (active r x) (if ∃ v, (V).key v = p then 1 else 0) := by
  let j : Fin (Fintype.card X) := ⟨p % Fintype.card X, Nat.mod_lt _ Fintype.card_pos⟩
  let h := p / Fintype.card X
  have hh : h ≤ topLevel u.k + 1 :=
    Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul Fintype.card_pos).mpr hp)
  obtain ⟨hi, hj⟩ := coordinates c hk hb hx hp
  have hn := node_spec c hb (l := j) hr hi hh hj
  have hit : p = (V).key ((T).node h (e j)) ↔ ∃ v, (V).key v = p := by
    have eq : h * Fintype.card X + j.val = p := Nat.div_add_mod' _ _
    rw [← eq, eq_comm, VertexSlots.key_node_iff T e hh, VertexSlots.filled_iff T e hh]
    exact and_iff_right rfl
  have zero : Reads u a z s b (lit 0) 0 := ⟨Nat.zero_le _, rfl⟩
  have one : Reads u a z s b (lit 1) 1 := ⟨(ArrayRaw.one_le _).trans c.budget, rfl⟩
  dsimp only [h] at hit
  simpa only [active, Expr.indicator, ← ite_and, ← le_antisymm_iff, hit] using
    branch hx hn (branch hn hx one zero) zero

/-- The nonroot layout keeps the same keys and leaves the entire last row empty. -/
theorem nonroot_spec {p : ℕ} (hr : Reads u a z s b r run.val)
    (hx : Reads u a z s b x p) (hp : p < (V).size) :
    Reads u a z s b (nonroot r x)
      (if ∃ v, (VertexSlots.nonroot T e).key v = p then 1 else 0) := by
  have zero : Reads u a z s b (lit 0) 0 := ⟨Nat.zero_le _, rfl⟩
  have he := branch (ArrayRaw.levels_spec c.budget) (coordinates c hk hb hx hp).1
    zero (active_spec c hk hb hr hx hp)
  have hit : (∃ v, (VertexSlots.nonroot T e).key v = p) ↔
      p / Fintype.card X < topLevel u.k + 1 ∧ ∃ v, (V).key v = p := by
    constructor
    · rintro ⟨v, rfl⟩
      rw [VertexSlots.nonroot_key, VertexSlots.key_div]
      exact ⟨v.property, v.val, rfl⟩
    · rintro ⟨h, v, rfl⟩
      rw [VertexSlots.key_div] at h
      exact ⟨⟨v, h⟩, rfl⟩
  simp only [hit]
  by_cases h : topLevel u.k + 1 ≤ p / Fintype.card X
  · simpa only [nonroot, h, not_lt.mpr h, false_and, ↓reduceIte] using he
  · simpa only [nonroot, h, lt_of_not_ge h, true_and, ↓reduceIte] using he

theorem parent_spec {v : (T).Vertex} (hr : Reads u a z s b r run.val)
    (hx : Reads u a z s b x ((V).key v)) :
    Reads u a z s b (parent r x) ((V).key ((T).parent v)) := by
  have hi := height_spec c hk hb hx
  have hs : Reads u a z s b (height x).succ ((T).ht v + 1) :=
    ⟨⟨hi.ok, trivial⟩, congrArg Nat.succ hi.eval⟩
  have hn := ArrayRaw.levels_spec (a := a) (z := z) (s := s) c.budget
  have hm := branch hs hn hs hn
  rw [← min_def] at hm
  rw [VertexSlots.parent_of_key T e (VertexSlots.key T e v)]
  exact node_spec c hb hr hm (min_le_right _ _) (representative_spec c hk hb hx)

theorem parent_root_spec (hr : Reads u a z s b r run.val)
    (hx : Reads u a z s b x ((V).key (T).root)) :
    Reads u a z s b (parent r x) ((V).key (T).root) := by
  have he := parent_spec c hk hb hr hx
  rwa [VertexSlots.parent_of_key T e (VertexSlots.key T e (T).root),
    RouteTree.ht_root, min_eq_right (Nat.le_succ _), RouteTree.node_top] at he

end OnlineMetricMatching.PathAllocation.ArrayCells
