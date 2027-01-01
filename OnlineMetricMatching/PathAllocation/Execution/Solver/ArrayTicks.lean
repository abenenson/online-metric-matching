module

public import OnlineMetricMatching.PathAllocation.Execution.Hierarchy.ArraySites
public import OnlineMetricMatching.PathAllocation.Service.GameTicks

/-!
# Integer service from reply counters

The iteration need only preserve the first reply and one natural counter per
live site. `service` scans the sites for the requested floor and, at the first
reply only, subtracts the total of all floors from the grid. The mask guards
every counter read. The site enumeration need not be the oracle's tie order.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayTicks

open LocalArrays Finset
open LocalArrays.Expr (idx lit ifLE sumN)
open ArraySites (Reads)
open scoped Classical

variable {Γ : Scope} {u : Input} {a : Mem} {z : Γ.Val} {s b : ℕ}

/-- The body of either site scan sees the site number in `idx`. -/
structure Inputs (Γ : Scope) where
  sites : Expr Γ ℕ
  grid : Expr Γ ℕ
  rounds : Expr Γ ℕ
  first : Expr Γ ℕ
  live : Expr Γ.indexed ℕ
  count : Expr Γ.indexed ℕ

/-- Count replies at times zero through `T - 1`. -/
def visits {Y : Type} [DecidableEq Y] (T : ℕ) (act : ℕ → Y) (y : Y) : ℕ :=
  ((range T).filter fun j ↦ act j = y).card

variable {X : Type} [Fintype X] {S : Finset X} {e : Fin (Fintype.card X) ≃ X}
  {act : ℕ → ↥S} {M T : ℕ} {d : Inputs Γ}

/-- Interface to the iteration. Counts at dead indices are unrestricted. -/
structure Represents (d : Inputs Γ) (u : Input) (a : Mem) (z : Γ.Val) (s b : ℕ)
    (e : Fin (Fintype.card X) ≃ X) (M T : ℕ) (act : ℕ → ↥S) : Prop where
  sites : Reads u a z s b d.sites (Fintype.card X)
  grid : Reads u a z s b d.grid M
  rounds : Reads u a z s b d.rounds T
  first : Reads u a z s b d.first (e.symm (act 0).val).val
  live : ∀ x, Reads u a (Γ := Γ.indexed) (z, (e.symm x).val) s b d.live
    (if x ∈ S then 1 else 0)
  count : ∀ y : ↥S, Reads u a (Γ := Γ.indexed) (z, (e.symm y.val).val) s b d.count
    (visits T act y)

/-- A different reply sequence with the same counters and first site is indistinguishable. -/
theorem Represents.congr (h : Represents d u a z s b e M T act) {other : ℕ → ↥S}
    (first : other 0 = act 0) (counts : ∀ y, visits T other y = visits T act y) :
    Represents d u a z s b e M T other where
  sites := h.sites
  grid := h.grid
  rounds := h.rounds
  first := by rw [first]; exact h.first
  live := h.live
  count y := by rw [counts]; exact h.count y

/-- Test equality with two order comparisons. -/
def keep (i j term : Expr Γ ℕ) : Expr Γ ℕ :=
  ifLE i j (ifLE j i term (lit 0)) (lit 0)

/-- Scan at most the grid size, skipping dead sites before reading their counters. -/
def floorAt (d : Inputs Γ) : Expr Γ.indexed ℕ :=
  ifLE d.live (lit 0) (lit 0)
    ((d.grid.outer.cast * (d.count.cast / d.rounds.outer.cast)).floorUpTo d.grid.outer)

/-- Give each site its floor and place the whole residue at the first reply. -/
def service (d : Inputs Γ) (query : Expr Γ ℕ) : Expr Γ ℕ :=
  sumN d.sites (keep idx query.outer (floorAt d)) +
    keep query d.first (d.grid - sumN d.sites (floorAt d))

private theorem keep_spec {i j term : Expr Γ ℕ} {m n v : ℕ}
    (hi : Reads u a z s b i m) (hj : Reads u a z s b j n) (ht : Reads u a z s b term v) :
    Reads u a z s b (keep i j term) (if m = n then v else 0) := by
  refine ⟨⟨hi.ok, hj.ok, fun _ ↦ ⟨hj.ok, hi.ok, fun _ ↦ ht.ok, fun _ ↦ Nat.zero_le _⟩,
    fun _ ↦ Nat.zero_le _⟩, ?_⟩
  change (if i.eval u a z ≤ j.eval u a z then
    if j.eval u a z ≤ i.eval u a z then term.eval u a z else 0 else 0) = _
  rw [hi.eval, hj.eval, ht.eval]
  split_ifs <;> omega

private theorem sumSites {sites : Expr Γ ℕ} {term : Expr Γ.indexed ℕ} {f : X → ℕ}
    (hs : Reads u a z s b sites (Fintype.card X)) (hx : Fintype.card X ≤ b)
    (body : ∀ x, Reads u a (Γ := Γ.indexed) (z, (e.symm x).val) s b term (f x))
    (bound : ∀ x, f x ≤ b) :
    Reads u a z s b (sumN sites term) (∑ x, f x) := by
  have atIndex (i : Fin (Fintype.card X)) :
      Reads u a (Γ := Γ.indexed) (z, i.val) s b term (f (e i)) := by
    simpa only [e.symm_apply_apply] using body (e i)
  constructor
  · refine ⟨hs.ok, hs.eval.trans_le hx, fun i hi ↦ ?_⟩
    have h := atIndex ⟨i, hi.trans_eq hs.eval⟩
    exact ⟨h.ok, h.eval.trans_le (bound _)⟩
  change (∑ i ∈ range (sites.eval u a z), term.eval u a (z, i)) = _
  rw [hs.eval, ← Fin.sum_univ_eq_sum_range]
  exact Fintype.sum_equiv e _ _ fun i ↦ (atIndex i).eval

/-- Extension by zero of the live floors. -/
def base (M T : ℕ) (act : ℕ → ↥S) (x : X) : ℕ :=
  if h : x ∈ S then Updates.floors M (Updates.average T act) ⟨x, h⟩ else 0

theorem sum_base (M T : ℕ) (act : ℕ → ↥S) :
    ∑ x, base M T act x = ∑ y, Updates.floors M (Updates.average T act) y := by
  symm
  apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
  · intro x hx
    exact dite_eq_right (fun h ↦ hx ⟨⟨x, h⟩, rfl⟩)
  · intro y
    rw [base, dite_eq_left y.property]

variable (h : Represents d u a z s b e M T act) (hT : 0 < T) (hM : M ≤ b)

private theorem base_le (hT : 0 < T) (M : ℕ) (act : ℕ → ↥S) (x : X) :
    base M T act x ≤ M := by
  refine (single_le_sum (f := base M T act) (fun _ _ ↦ Nat.zero_le _) (mem_univ x)).trans ?_
  rw [sum_base]
  exact Updates.floors_le (Updates.average_prob hT act) M

include h hT hM in
theorem floorAt_spec (x : X) :
    Reads u a (Γ := Γ.indexed) (z, (e.symm x).val) s b (floorAt d) (base M T act x) := by
  have live := h.live x
  by_cases hx : x ∈ S
  · let y : ↥S := ⟨x, hx⟩
    have c := h.count y
    have g := h.grid.outer (e.symm x).val
    have r := h.rounds.outer (e.symm x).val
    have nz : (↑(d.rounds.outer.eval u a (z, (e.symm x).val)) : ℝ) ≠ 0 := by
      rw [r.eval]
      positivity
    refine ⟨⟨live.ok, Nat.zero_le _, fun _ ↦ Nat.zero_le _, fun _ ↦
      ⟨g.ok, g.eval.trans_le hM, ⟨g.ok, trivial⟩,
        ⟨⟨c.ok, trivial⟩, ⟨r.ok, trivial⟩, fun _ ↦ nz⟩, by intro he; cases he⟩⟩, ?_⟩
    let w := (z, (e.symm x).val)
    change (if d.live.eval u a w ≤ 0 then 0 else
      min (d.grid.eval u a z) ⌊(d.grid.eval u a z : ℝ) *
        (d.count.eval u a w / (d.rounds.eval u a z : ℝ))⌋₊) = _
    rw [live.eval, ite_eq_left hx, ite_eq_right (by decide : ¬1 ≤ 0), h.grid.eval, h.rounds.eval,
      c.eval, visits, natCast_card_filter]
    convert min_eq_right (base_le hT M act x) using 2
    rw [base, dite_eq_left hx]
    rfl
  · refine ⟨⟨live.ok, Nat.zero_le _, fun _ ↦ Nat.zero_le _, fun hn ↦ ?_⟩, ?_⟩
    · exact (hn (live.eval.trans_le (by rw [ite_eq_right hx]; exact le_rfl))).elim
    change (if d.live.eval u a (z, (e.symm x).val) ≤ 0 then 0 else _) = _
    rw [live.eval, ite_eq_right hx, ite_eq_left le_rfl, base, dite_eq_right hx]

variable (hX : Fintype.card X ≤ b) {query : Expr Γ ℕ} {x : X}

include h hT hM hX in
/-- The subtraction counts precisely the live floors. -/
theorem total_spec :
    Reads u a z s b (sumN d.sites (floorAt d))
      (∑ y, Updates.floors M (Updates.average T act) y) := by
  rw [← sum_base]
  exact sumSites (e := e) h.sites hX (floorAt_spec h hT hM)
    fun y ↦ (base_le hT M act y).trans hM

include h hT hM hX in
private theorem picked_spec (hq : Reads u a z s b query (e.symm x).val) :
    Reads u a z s b (sumN d.sites (keep idx query.outer (floorAt d))) (base M T act x) := by
  let f := fun y ↦ if y = x then base M T act y else 0
  have eq : ∑ y, f y = base M T act x := by simp [f]
  rw [← eq]
  apply sumSites (e := e) h.sites hX
  · intro y
    have hi : Reads u a (Γ := Γ.indexed) (z, (e.symm y).val) s b idx (e.symm y).val :=
      ⟨trivial, rfl⟩
    simpa only [Fin.val_inj, e.symm.injective.eq_iff, f] using
      keep_spec hi (hq.outer _) (floorAt_spec h hT hM y)
  · intro y
    unfold f
    split
    · exact (base_le hT M act y).trans hM
    · exact Nat.zero_le _

include h hT hM hX in
/-- Exact answer for every history producing the recorded counters and first reply. -/
theorem service_spec (hq : Reads u a z s b query (e.symm x).val) :
    Reads u a z s b (service d query)
      (if hx : x ∈ S then Updates.ticks M (Updates.average T act) (act 0) ⟨x, hx⟩ else 0) := by
  have total := total_spec h hT hM hX
  have small := Updates.floors_le (Updates.average_prob hT act) M
  have rem : Reads u a z s b (d.grid - sumN d.sites (floorAt d))
      (M - ∑ y, Updates.floors M (Updates.average T act) y) :=
    ⟨⟨h.grid.ok, total.ok, total.eval.trans_le (small.trans hM)⟩,
      congrArg₂ Nat.sub h.grid.eval total.eval⟩
  have extra := keep_spec hq h.first rem
  have front := picked_spec h hT hM hX hq
  have size : (keep query d.first (d.grid - sumN d.sites (floorAt d))).eval u a z ≤ b :=
    extra.eval.trans_le (by split; exact (Nat.sub_le _ _).trans hM; exact Nat.zero_le _)
  refine ⟨⟨front.ok, extra.ok, size⟩, ?_⟩
  change (sumN d.sites (keep idx query.outer (floorAt d))).eval u a z +
    (keep query d.first (d.grid - sumN d.sites (floorAt d))).eval u a z = _
  simp only [front.eval, extra.eval, Fin.val_inj, e.symm.injective.eq_iff]
  by_cases hx : x ∈ S
  · simp only [base, dite_eq_left hx, Updates.ticks, Subtype.ext_iff]
  · have ne : x ≠ (act 0).val := fun he ↦ hx (he.symm ▸ (act 0).property)
    rw [base, dite_eq_right hx, ite_eq_right ne, dite_eq_right hx, Nat.add_zero]

/-- On a live query the expression computes the oracle's own rounded service. -/
theorem serviceTicks_spec {B : Type} {I : B → Type} [∀ i, Fintype (I i)]
    (o : Updates.Oracle I ↥S ℝ) (η : ℝ)
    (rep : Represents d u a z s b e M T (o.action η)) (pos : 0 < T)
    (grid : M ≤ b) (sites : Fintype.card X ≤ b) (y : ↥S)
    (hq : Reads u a z s b query (e.symm y.val).val) :
    Reads u a z s b (service d query) (o.serviceTicks η T M y) := by
  have r := service_spec rep pos grid sites hq
  rw [dite_eq_left y.property] at r
  exact r

/-- The game service on the original domain, including dead sites. Only
the site and grid scans require bounds here. The iteration supplies its own
round bound and the expressions for the counters. -/
theorem ticks_spec {R : Type} [Fintype R] [Nonempty X] [MetricSpace X] {n k : ℕ}
    (G : SampleGame.Data X R n k) (o : Updates.Oracle G.I ↥G.S ℝ) (η : ℝ)
    (rep : Represents d u a z s b e (k ^ 24) T (o.action η)) (pos : 0 < T)
    (hk : 1 ≤ k) (sites : Fintype.card X ≤ k) (grid : k ^ 24 ≤ b)
    (hq : Reads u a z s b query (e.symm x).val) :
    Reads u a z s b (service d query) (G.ticks o η T x) :=
  service_spec rep pos grid (sites.trans ((le_self_pow₀ hk (by decide)).trans grid)) hq

end OnlineMetricMatching.PathAllocation.ArrayTicks
