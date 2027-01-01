module

public import OnlineMetricMatching.PathAllocation.Rounding.EnsembleRequest

/-!
# From counts to physical labels

During a walk only the destinations of tokens matter. At a request
boundary give the final tokens distinct labels, splice the old tokens'
routes into the free pairing, and remove the partner of the new token.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation
open Finset Function
open scoped Classical

variable {X : Type} [Fintype X] [MetricSpace X] {D : ℕ}

variable {L : Type} [Fintype L] [DecidableEq L] {n : ℕ}

omit [Fintype X] [MetricSpace X] in
theorem unitAt_nonneg (x z : X) : 0 ≤ unitAt x z := by unfold unitAt; split <;> decide

def inventory (v : L → X) (z : X) : ℤ := ∑ l, unitAt (v l) z

omit [Fintype X] [MetricSpace X] in
theorem inventory_push (a : X) (y : Fin n → X) (z : X) :
    inventory (push a y) z = unitAt a z + inventory y z := by
  simp [inventory, Fin.sum_univ_succ, push]

omit [Fintype X] [MetricSpace X] in
def giveLabels [ScanOrder L] (v : L → X) (y : Fin n → X) (cap : ∀ z, inventory y z ≤ inventory v z) :
    {b : Fin n → L // Injective b ∧ v ∘ b = y} := by
  induction y using Fin.consInduction with
  | elim0 => exact ⟨Fin.elim0, fun {i} ↦ i.elim0, funext fun i ↦ i.elim0⟩
  | cons a y ih =>
    let prev := ih (fun z ↦ by
      specialize cap z
      rw [inventory_push] at cap
      exact le_trans (le_add_of_nonneg_left (unitAt_nonneg a z)) cap)
    let b := prev.val
    have inj : Injective b := prev.property.1
    have e : v ∘ b = y := prev.property.2
    have fresh : ∃ l, l ∉ used b ∧ v l = a := by
      by_contra! h
      have eq : inventory (v ∘ b) a = inventory v a := by
        unfold inventory
        rw [← sum_subset (subset_univ (used b)) (fun l _ hl ↦ show unitAt (v l) a = 0 by
          simp [unitAt, Ne.symm (h l hl)])]
        rw [used, sum_image inj.injOn]
        rfl
      specialize cap a
      rw [inventory_push, ← e, eq] at cap
      simp [unitAt] at cap
    let l := pick fresh
    refine ⟨push l.val b, inj_push.mpr ⟨l.property.1, inj⟩, ?_⟩
    rw [← e]
    funext r
    cases r using Fin.cases <;> simp [push, l.property.2]

omit [Fintype X] in
def Walk.route {R S : Rows D X} {c : Fin D → ℝ} {fuel : ℕ} (p : Walk R S c fuel)
    (i : Fin D) (y : Fin n → X) (e : inventory y = R i) :
    {z : Fin n → X // inventory z = S i ∧ ∑ r, dist (y r) (z r) ≤ c i} := by
  induction p generalizing y with
  | relax _ _ ih => exact ih y e
  | stay => exact ⟨y, e, by simp⟩
  | join _ _ ih ih' =>
    obtain ⟨z, f, l⟩ := ih y e
    obtain ⟨t, g, m⟩ := ih' z f
    refine ⟨t, g, ?_⟩
    apply le_trans _ (add_le_add l m)
    rw [← sum_add_distrib]
    exact sum_le_sum fun r _ ↦ dist_triangle _ _ _
  | step R j a b live =>
    by_cases ij : i = j
    · subst j
      rw [← e] at live
      obtain ⟨r, _, h⟩ := pick (exists_ne_zero_of_sum_ne_zero (show
        (∑ r, unitAt (y r) a) ≠ 0 from live.ne'))
      have er : y r = a := by
        by_contra ne
        exact h (by simp [unitAt, Ne.symm ne])
      let z := update y r b
      refine ⟨z, ?_, ?_⟩
      · funext x
        have f (s : Fin n) : unitAt (z s) x =
            unitAt (y s) x + if s = r then unitAt b x - unitAt a x else 0 := by
          by_cases sr : s = r
          · simp [sr, z, er]
          · simp [z, sr]
        simp only [inventory, f, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte]
        simp only [move, ↓reduceIte]
        exact congrArg (· + (unitAt b x - unitAt a x)) (congrFun e x)
      · rw [sum_eq_single r]
        · simp [z, er, charge]
        · intro s _ sr
          simp [z, sr]
        · simp
    · exact ⟨y, by funext x; simp [move, ij, e], by simp [charge, ij]⟩

/-- Virtual occupied labels and a permutation taking them to their
irrevocable real labels. Only free edges are charged potential. -/
structure Pairing (L : Type) (n : ℕ) where
  virtual : Fin n → L
  inj : Injective virtual
  perm : Equiv.Perm L

namespace Pairing

def real (p : Pairing L n) := p.perm ∘ p.virtual

omit [Fintype L] [DecidableEq L] in
theorem legal (p : Pairing L n) : Injective p.real := p.perm.injective.comp p.inj

theorem free_iff (p : Pairing L n) (l : L) : p.perm l ∈ free p.real ↔ l ∈ free p.virtual := by
  simp [mem_free, mem_used, Set.mem_range, real]

/-- Restrict the permutation to the current free copies. -/
def freeEquiv (p : Pairing L n) : ↥(free p.virtual) ≃ ↥(free p.real) where
  toFun l := ⟨p.perm l, (p.free_iff l).mpr l.property⟩
  invFun l := ⟨p.perm.symm l, (p.free_iff _).mp (by simp)⟩
  left_inv l := Subtype.ext (p.perm.symm_apply_apply l)
  right_inv l := Subtype.ext (p.perm.apply_symm_apply l)

def liability (v : L → X) (p : Pairing L n) : ℝ := potential v p.virtual p.perm

omit [Fintype X] in
/-- Reconcile old tokens in order with one transposition each. The free
potential uses the replay splice inequality, specialized to old locations. -/
def remap (v : L → X) (a b : Fin n → L) (ha : Injective a) (hb : Injective b) :
    {e : Equiv.Perm L // (∀ r, e (a r) = b r) ∧
      potential v a e ≤ cost v (v ∘ b) a} := by
  induction n with
  | zero =>
    exact ⟨Equiv.refl L, fun r ↦ r.elim0, by simp [potential, cost]⟩
  | succ n ih =>
    let i := a 0
    let j := b 0
    let u := Fin.tail a
    let t := Fin.tail b
    have ea : push i u = a := Fin.cons_self_tail a
    have eb : push j t = b := Fin.cons_self_tail b
    obtain ⟨hi, hu⟩ := inj_push.mp (show Injective (push i u) by rw [ea]; exact ha)
    obtain ⟨hj, ht⟩ := inj_push.mp (show Injective (push j t) by rw [eb]; exact hb)
    obtain ⟨e, he, pay⟩ := ih u t hu ht
    let k := e.symm j
    have ek : e k = j := e.apply_symm_apply _
    refine ⟨(Equiv.swap i k).trans e, ?_, ?_⟩
    · rw [← ea, ← eb]
      intro r
      cases r using Fin.cases with
      | zero => simpa [push] using ek
      | succ r =>
        have ni : u r ≠ i := fun h ↦ hi (mem_used.mpr ⟨r, h⟩)
        have nk : u r ≠ k := fun h ↦ hj (mem_used.mpr ⟨r, (he r).symm.trans
          ((congrArg e h).trans ek)⟩)
        simpa [push, Equiv.swap_apply_of_ne_of_ne ni nk] using he r
    · have ev : v ∘ b = push (v j) (v ∘ t) := by
        funext r
        cases r using Fin.cases <;> rfl
      rw [← ea, ev, cost_push]
      apply (splice v u e hi k).trans
      rw [ek, dist_comm (v i), add_comm]
      exact add_le_add le_rfl pay

omit [Fintype X] in
def reconcile (v : L → X) (p : Pairing L n) (a : X)
    (j : L) (b : Fin n → L) (hb : Injective (push j b)) :
    {q : Pairing L (n+1) // q.virtual = push j b ∧ Fin.tail q.real = p.real ∧
      dist a (v (q.real 0)) + liability v q ≤
        cost v (push a (v ∘ p.virtual)) (push j b) + liability v p} := by
  obtain ⟨fresh, inj⟩ := inj_push.mp hb
  obtain ⟨e, he, h⟩ := remap v b p.virtual inj p.inj
  let f := e.trans p.perm
  refine ⟨⟨push j b, hb, f⟩, rfl, ?_, ?_⟩
  · funext r
    simp [Fin.tail, real, push, f, he]
  · rw [cost_push]
    change dist a (v (f j)) + potential v (push j b) f ≤
      dist a (v j) + cost v (v ∘ p.virtual) b + potential v p.virtual p.perm
    have hc : potential v b f ≤ potential v b e + potential v p.virtual p.perm :=
      potential_trans v he p.perm
    linarith [dist_triangle a (v j) (v (f j)), potential_push v b f fresh]

omit [Fintype X] in
/-- Transfer a single selected row's walk to one irrevocable extension.
The pairing preserves every past label and restricts to a free bijection. -/
def serveData [ScanOrder L] (v : L → X) (p : Pairing L n) {R S : Rows D X} {c : Fin D → ℝ} {fuel : ℕ}
    (a : X) (w : Walk (addRequest R a) S c fuel) (i : Fin D)
    (old : inventory (v ∘ p.virtual) = R i) (cap : ∀ z, S i z ≤ inventory v z) :
    {q : Pairing L (n+1) // inventory (v ∘ q.virtual) = S i ∧
      Fin.tail q.real = p.real ∧
      dist a (v (q.real 0)) + liability v q ≤ c i + liability v p} := by
  have e : inventory (push a (v ∘ p.virtual)) = addRequest R a i := by
    funext z
    rw [inventory_push, old, add_comm]
    rfl
  obtain ⟨y, f, hy⟩ := w.route i _ e
  obtain ⟨b, inj, labels⟩ := giveLabels v y (by rw [f]; exact cap)
  have eb : push (b 0) (Fin.tail b) = b := Fin.cons_self_tail b
  obtain ⟨q, eq, past, pay⟩ := reconcile v p a (b 0) (Fin.tail b) (eb.symm ▸ inj)
  rw [eb] at eq pay
  refine ⟨q, by rw [eq, labels]; exact f, past, pay.trans (add_le_add_left ?_ _)⟩
  unfold cost
  simpa only [← labels, comp_apply] using hy

omit [Fintype X] in
theorem serve [ScanOrder L] (v : L → X) (p : Pairing L n) {R S : Rows D X} {c : Fin D → ℝ} {fuel : ℕ}
    (a : X) (w : Walk (addRequest R a) S c fuel) (i : Fin D)
    (old : inventory (v ∘ p.virtual) = R i) (cap : ∀ z, S i z ≤ inventory v z) :
    ∃ q : Pairing L (n+1), inventory (v ∘ q.virtual) = S i ∧
      Fin.tail q.real = p.real ∧
      dist a (v (q.real 0)) + liability v q ≤ c i + liability v p :=
  ⟨_, (serveData v p a w i old cap).property⟩

end Pairing
end OnlineMetricMatching.PathAllocation
