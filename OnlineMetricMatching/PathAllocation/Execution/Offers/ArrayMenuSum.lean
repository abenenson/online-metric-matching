module

public import OnlineMetricMatching.PathAllocation.Execution.Offers.ArrayMenu
public import OnlineMetricMatching.PathAllocation.Charge.Sampling.SampleRowCharge

/-!
# Total weight times budget at one bin

`F_spec` sums the actual menu entries. The option sum visits the near
choice once, then every far radius in exponent order. All three loops
use local indices, so no address range for stored quotes is needed.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayMenu

open LocalArrays
open ArraySites (Reads)
open LocalArrays.Expr (lit idx)
open scoped Classical

variable {Γ : Scope} {u : Input} {m : Mem} {z : Γ.Val} {s b : ℕ}

/-- The two components at one address, multiplied before summation. -/
def product (run x i a j h : Expr Γ ℕ) : Expr Γ ℝ :=
  weight run x i a j h * budget run x i a j h

/-- One near term and a scan of the far terms at the same finer level. -/
def options (run x i a j : Expr Γ ℕ) : Expr Γ ℝ :=
  product run x i a j (lit 0) + Expr.sum Expr.binCount
    (product run.outer x.outer i.outer a.outer j.outer idx.succ)

/-- Sum over all finer level indices, including rejected choices of weight zero. -/
def choices (run x i a : Expr Γ ℕ) : Expr Γ ℝ :=
  Expr.sum ArrayRaw.levels (options run.outer x.outer i.outer a.outer idx)

/-- Total charge coefficient at a fixed bin. -/
def F (run x a : Expr Γ ℕ) : Expr Γ ℝ :=
  Expr.sum ArrayRaw.levels (choices run.outer x.outer idx a.outer)

variable {X : Type} [Fintype X] [MetricSpace X] {e : Fin (Fintype.card X) ≃ X}
    {D : SiteMetric X} {run : Fin 2} {Ω : Tape X (topLevel u.k + 1)}
    {i j : Fin (topLevel u.k + 1)} {x : X} {a : SampleMenu.B u.k} {h : Option (SampleMenu.B u.k)}
    {R A I J L H : Expr Γ ℕ}
    (ctx : ArrayRaw.Context u b e D run Ω) (hd : ∀ p q, dist p q = (D.dist p q : ℝ))
    (hb : Expr.budgetBound u.k ≤ b)

private theorem sum_read {T : Type} [Fintype T] (S : Slots T)
    (full : ∀ n < S.size, ∃ t, S.key t = n)
    {count : Expr Γ ℕ} {body : Expr Γ.indexed ℝ} (f : T → ℝ)
    (hc : Reads u m z s b count S.size) (len : count.eval u m z ≤ b)
    (step : ∀ t, Reads u m (Γ := Γ.indexed) (z, S.key t) s b body (f t)) :
    Reads u m z s b (Expr.sum count body) (∑ t, f t) := by
  refine ⟨⟨hc.ok, len, ?_⟩, ?_⟩
  · intro n hn
    obtain ⟨t, rfl⟩ := full n (hn.trans_eq hc.eval)
    exact (step t).ok
  change (∑ n ∈ Finset.range (count.eval u m z), body.eval u m (z, n)) = _
  rw [hc.eval]
  exact S.sum_range _ f (fun t ↦ (step t).eval) fun n hn h ↦ (h (full n hn)).elim

private theorem idx_read (z : Γ.Val) (n : ℕ) :
    Reads u m (Γ := Γ.indexed) (z, n) s b idx n := ⟨trivial, rfl⟩

omit [MetricSpace X] in
include ctx in
private theorem levels_sum {body : Expr Γ.indexed ℝ} (f : Fin (topLevel u.k + 1) → ℝ)
    (step : ∀ t, Reads u m (Γ := Γ.indexed) (z, t.val) s b body (f t)) :
    Reads u m z s b (Expr.sum ArrayRaw.levels body) (∑ t, f t) := by
  have hc : Reads u m z s b ArrayRaw.levels (topLevel u.k + 1) :=
    ArrayRaw.levels_spec ctx.budget
  exact sum_read (Slots.fin _) (fun n hn ↦ ⟨⟨n, hn⟩, rfl⟩) f hc
    (hc.eval.trans_le ((ArrayRaw.levels_le _).trans ctx.budget)) step

include ctx hd hb

/-- Form the product without assuming availability of a stored quote. -/
theorem product_spec (hR : Reads u m z s b R run.val) (hx : Reads u m z s b A (e.symm x).val)
    (hi : Reads u m z s b I i.val) (ha : Reads u m z s b L a.val)
    (hj : Reads u m z s b J j.val) (hh : Reads u m z s b H ((GameSlots.bin u.k).option.key h)) :
    Reads u m z s b (product R A I L J H)
      (SampleMenu.weight D Ω u.k (SampleTree.depth u.k) x i a (j, h) *
        SampleMenu.budget D Ω u.k (SampleTree.depth u.k) x i a (j, h)) := by
  have w := weight_spec ctx hd hb hR hx hi ha hj hh
  have c := budget_spec ctx hd hb hR hx hi ha hj hh
  exact ⟨⟨w.ok, c.ok, by intro e; cases e⟩, congrArg₂ (· * ·) w.eval c.eval⟩

private theorem options_spec (hR : Reads u m z s b R run.val)
    (hx : Reads u m z s b A (e.symm x).val) (hi : Reads u m z s b I i.val)
    (ha : Reads u m z s b L a.val) (hj : Reads u m z s b J j.val) :
    Reads u m z s b (options R A I L J)
      (∑ h, SampleMenu.weight D Ω u.k (SampleTree.depth u.k) x i a (j, h) *
        SampleMenu.budget D Ω u.k (SampleTree.depth u.k) x i a (j, h)) := by
  let f := fun h ↦ SampleMenu.weight D Ω u.k (SampleTree.depth u.k) x i a (j, h) *
    SampleMenu.budget D Ω u.k (SampleTree.depth u.k) x i a (j, h)
  have near := product_spec (h := none) (H := lit 0) ctx hd hb hR hx hi ha hj
    ⟨Nat.zero_le _, rfl⟩
  have far : Reads u m z s b (Expr.sum Expr.binCount
      (product R.outer A.outer I.outer L.outer J.outer idx.succ))
      (∑ t : SampleMenu.B u.k, f (some t)) := by
    refine sum_read (GameSlots.bin u.k)
      (fun n hn ↦ ⟨⟨n, Finset.mem_range.mpr hn⟩, rfl⟩) (fun t ↦ f (some t))
      ⟨Expr.binCount_ok hb, rfl⟩ (Expr.binCount_le.trans hb) ?_
    intro t
    exact product_spec (h := some t) (H := idx.succ) ctx hd hb (hR.outer t.val)
      (hx.outer t.val) (hi.outer t.val) (ha.outer t.val) (hj.outer t.val)
      ⟨⟨trivial, trivial⟩, rfl⟩
  rw [Fintype.sum_option]
  exact ⟨⟨near.ok, far.ok, by intro e; cases e⟩, congrArg₂ (· + ·) near.eval far.eval⟩

private theorem choices_spec (hR : Reads u m z s b R run.val)
    (hx : Reads u m z s b A (e.symm x).val) (hi : Reads u m z s b I i.val)
    (ha : Reads u m z s b L a.val) :
    Reads u m z s b (choices R A I L)
      (∑ c, SampleMenu.weight D Ω u.k (SampleTree.depth u.k) x i a c *
        SampleMenu.budget D Ω u.k (SampleTree.depth u.k) x i a c) := by
  rw [Fintype.sum_prod_type]
  unfold choices
  refine levels_sum ctx _ ?_
  intro j
  exact options_spec (j := j) ctx hd hb (hR.outer j.val) (hx.outer j.val) (hi.outer j.val)
    (ha.outer j.val) (idx_read z j.val)

/-- The three local scans evaluate the full coefficient at the input bin. -/
theorem F_spec (hR : Reads u m z s b R run.val) (hx : Reads u m z s b A (e.symm x).val)
    (ha : Reads u m z s b L a.val) :
    Reads u m z s b (F R A L) (SampleRow.F D Ω u.k (SampleTree.depth u.k) x a) := by
  rw [SampleRow.F, ← SampleMenu.total_budget D Ω u.k (SampleTree.depth u.k) x a]
  unfold F
  refine levels_sum ctx _ ?_
  intro i
  exact choices_spec (i := i) ctx hd hb (hR.outer i.val) (hx.outer i.val)
    (idx_read z i.val) (ha.outer i.val)

end OnlineMetricMatching.PathAllocation.ArrayMenu
