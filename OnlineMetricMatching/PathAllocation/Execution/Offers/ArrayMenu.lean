module

public import OnlineMetricMatching.PathAllocation.Execution.Offers.ArrayMenuTests
public import OnlineMetricMatching.PathAllocation.Execution.Slots.GameSlots

/-!
# Both coordinates of the sampled menu

`weight_spec` and `budget_spec` cover every actual choice, including rejected
entries. The program checks eligibility and then the incoming edge threshold.
Both projections use the same tests and decode the optional radius in slot order.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayMenu

open LocalArrays
open ArraySites (Reads)
open LocalArrays.Expr (lit ifLE indicator)
open scoped Classical

variable {Γ : Scope} {u : Input} {m : Mem} {z : Γ.Val} {s b : ℕ}

/-- Select the weight or budget coordinate at expression construction time. -/
def part {α : Type} (w : Bool) (p : α × α) := if w then p.1 else p.2

/-- A rejected quote has weight zero and budget equal to the incoming scale. -/
def quote (w : Bool) (i enabled : Expr Γ ℕ) (price cost : Expr Γ ℝ) : Expr Γ ℝ :=
  let fallback := part w ((lit 0).cast, Expr.level i)
  ifLE (lit 1) enabled
    (ifLE (Expr.level i) cost (part w (price, cost)) fallback) fallback

/-- Slot zero takes the near branch. The other slots encode a shifted bin. -/
def entry (w : Bool) (run x i a j h : Expr Γ ℕ) : Expr Γ ℝ :=
  let l := Expr.lo a
  let r := Expr.lo h.pred
  let active := below i j
  ifLE h (lit 0)
    (quote w i active (Expr.nearWeight l (Expr.level j)) (ArrayPopulation.near run j x l))
    (quote w i (ifLE (lit 1) active (allowed run x i a j h.pred) (lit 0))
      (Expr.farWeight l r) (ArrayPopulation.far run j x r))

/-- Weight at one menu choice. -/
def weight (run x i a j h : Expr Γ ℕ) := entry true run x i a j h

/-- Budget at one menu choice. -/
def budget (run x i a j h : Expr Γ ℕ) := entry false run x i a j h

variable {X : Type} [Fintype X] [MetricSpace X] {e : Fin (Fintype.card X) ≃ X}
    {D : SiteMetric X} {run : Fin 2} {Ω : Tape X (topLevel u.k + 1)}
    {i j : Fin (topLevel u.k + 1)} {x : X} {a : SampleMenu.B u.k} {h : Option (SampleMenu.B u.k)}
    {R A I J L H : Expr Γ ℕ}
    (ctx : ArrayRaw.Context u b e D run Ω) (hd : ∀ p q, dist p q = (D.dist p q : ℝ))
    (hb : Expr.budgetBound u.k ≤ b)

private theorem part_spec (w : Bool) {P C : Expr Γ ℝ} {p c : ℝ}
    (hp : Reads u m z s b P p) (hc : Reads u m z s b C c) :
    Reads u m z s b (part w (P, C)) (part w (p, c)) := by
  cases w
  · exact hc
  · exact hp

private theorem quote_spec (w : Bool) {P C : Expr Γ ℝ} {p c : ℝ}
    {gate : Expr Γ ℕ} {active : Prop} [Decidable active] (one : 1 ≤ b)
    (hi : Reads u m z s b (Expr.level I) (OfferBudget.level i))
    (hg : Reads u m z s b gate (if active then 1 else 0))
    (hp : Reads u m z s b P p) (hc : Reads u m z s b C c) :
    Reads u m z s b (quote w I gate P C) (part w (SampleMenu.quoteAt i p c active)) := by
  have zero : Reads u m z s b (lit 0).cast 0 :=
    ⟨⟨Nat.zero_le _, trivial⟩, Nat.cast_zero⟩
  have yes := part_spec w hp hc
  have no := part_spec w zero hi
  refine ⟨⟨one, hg.ok, fun _ ↦ ⟨hi.ok, hc.ok, fun _ ↦ yes.ok, fun _ ↦ no.ok⟩,
    fun _ ↦ no.ok⟩, ?_⟩
  change (if 1 ≤ gate.eval u m z then
    if (Expr.level I).eval u m z ≤ C.eval u m z then (part w (P, C)).eval u m z
    else (part w ((lit 0).cast, Expr.level I)).eval u m z
    else (part w ((lit 0).cast, Expr.level I)).eval u m z) = _
  rw [hg.eval, hi.eval, hc.eval, yes.eval, no.eval, SampleMenu.quoteAt]
  by_cases h : active <;> simp [h, apply_ite (part w)]

private theorem both_spec {P Q : Prop} [Decidable P] [Decidable Q] {f g : Expr Γ ℕ}
    (one : 1 ≤ b) (hf : Reads u m z s b f (if P then 1 else 0))
    (hg : Reads u m z s b g (if Q then 1 else 0)) :
    Reads u m z s b (ifLE (lit 1) f g (lit 0)) (if P ∧ Q then 1 else 0) := by
  refine ⟨⟨one, hf.ok, fun _ ↦ hg.ok, fun _ ↦ Nat.zero_le _⟩, ?_⟩
  change (if 1 ≤ f.eval u m z then g.eval u m z else 0) = _
  rw [hf.eval, hg.eval]
  by_cases h : P <;> simp [h]

private theorem zero_branch {p q : Expr Γ ℝ} {v : ℝ} (hh : Reads u m z s b H 0)
    (hp : Reads u m z s b p v) : Reads u m z s b (ifLE H (lit 0) p q) v := by
  refine ⟨⟨hh.ok, Nat.zero_le _, fun _ ↦ hp.ok, fun hn ↦ (hn hh.eval.le).elim⟩, ?_⟩
  change (if H.eval u m z ≤ 0 then p.eval u m z else q.eval u m z) = _
  rw [ite_eq_left hh.eval.le, hp.eval]

private theorem succ_branch {p q : Expr Γ ℝ} {v : ℝ} {n : ℕ}
    (hh : Reads u m z s b H (n+1)) (hq : Reads u m z s b q v) :
    Reads u m z s b (ifLE H (lit 0) p q) v := by
  have h0 : ¬ H.eval u m z ≤ 0 := by rw [hh.eval]; omega
  refine ⟨⟨hh.ok, Nat.zero_le _, fun h ↦ (h0 h).elim, fun _ ↦ hq.ok⟩, ?_⟩
  change (if H.eval u m z ≤ 0 then p.eval u m z else q.eval u m z) = _
  rw [ite_eq_right h0, hq.eval]

include ctx hd hb

private theorem entry_spec (w : Bool)
    (hR : Reads u m z s b R run.val) (hx : Reads u m z s b A (e.symm x).val)
    (hi : Reads u m z s b I i.val) (ha : Reads u m z s b L a.val)
    (hj : Reads u m z s b J j.val) (hh : Reads u m z s b H ((GameSlots.bin u.k).option.key h)) :
    Reads u m z s b (entry w R A I L J H)
      (part w (SampleMenu.table D Ω u.k (SampleTree.depth u.k) x i a (j, h))) := by
  have one := (ArrayRaw.one_le _).trans ctx.budget
  have d := below_spec hb hi hj
  have t := level_spec ctx hb hi
  have l := lo_spec hb ha
  cases h with
  | none =>
    have q := level_spec ctx hb hj
    have hp : Reads u m z s b (Expr.nearWeight (Expr.lo L) (Expr.level J))
        (OfferBudget.nearWeight (SampleMenu.lo a) (OfferBudget.level j)) := by
      refine ⟨Expr.nearWeight_ok _ _ hb l.ok q.ok (by rw [q.eval]; exact OfferBudget.level_pos _),
        ?_⟩
      rw [Expr.nearWeight_eval, l.eval, q.eval]
    have near := quote_spec w one t d hp (ArrayPopulation.near_spec ctx hd hb hR hj hx l)
    exact zero_branch hh near
  | some h =>
    have pred : Reads u m z s b H.pred h.val :=
      ⟨⟨hh.ok, trivial⟩, congrArg (fun n : ℕ ↦ n - 1) hh.eval⟩
    have r := lo_spec hb pred
    have hp : Reads u m z s b (Expr.farWeight (Expr.lo L) (Expr.lo H.pred))
        (OfferBudget.farWeight (SampleMenu.lo a) (SampleMenu.lo h)) := by
      refine ⟨Expr.farWeight_ok _ _ hb l.ok r.ok (by rw [r.eval]; exact SampleMenu.lo_pos _),
        ?_⟩
      rw [Expr.farWeight_eval, l.eval, r.eval]
    have g := both_spec one d (allowed_spec ctx hd hb hR hx hi ha hj pred)
    have far := quote_spec w one t g hp (ArrayPopulation.far_spec ctx hd hb hR hj hx r)
    exact succ_branch (n := h.val) hh far

/-- Read the weight of a choice in either branch, including the fallback. -/
theorem weight_spec (hR : Reads u m z s b R run.val) (hx : Reads u m z s b A (e.symm x).val)
    (hi : Reads u m z s b I i.val) (ha : Reads u m z s b L a.val)
    (hj : Reads u m z s b J j.val) (hh : Reads u m z s b H ((GameSlots.bin u.k).option.key h)) :
    Reads u m z s b (weight R A I L J H)
      (SampleMenu.weight D Ω u.k (SampleTree.depth u.k) x i a (j, h)) :=
  entry_spec ctx hd hb true hR hx hi ha hj hh

/-- Read the budget of a choice in either branch, including the fallback. -/
theorem budget_spec (hR : Reads u m z s b R run.val) (hx : Reads u m z s b A (e.symm x).val)
    (hi : Reads u m z s b I i.val) (ha : Reads u m z s b L a.val)
    (hj : Reads u m z s b J j.val) (hh : Reads u m z s b H ((GameSlots.bin u.k).option.key h)) :
    Reads u m z s b (budget R A I L J H)
      (SampleMenu.budget D Ω u.k (SampleTree.depth u.k) x i a (j, h)) :=
  entry_spec ctx hd hb false hR hx hi ha hj hh

end OnlineMetricMatching.PathAllocation.ArrayMenu
