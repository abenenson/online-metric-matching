module

public import OnlineMetricMatching.PathAllocation.Rounding.EnsembleEquations

/-!
# Computing the labels of one routed row

The token vector is newest first. `labels_eq` identifies each virtual copy
by counting older tokens at its site. `remap_eq` computes the entire permutation
by processing those tokens from oldest to newest. `update_serveData` and
`update_advance` identify the resulting arrays and `answer_rounded` identifies
the physical copy for the sampled row.
-/

@[expose] public section
namespace OnlineMetricMatching.PathAllocation.EnsembleLabels

open Finset Function ScanOrder

variable {X L : Type} {n D : ℕ}

section Labels

variable [DecidableEq X]

/-- The oldest token at a site has rank zero. -/
def earlier (y : Fin n → X) (r : Fin n) : ℕ :=
  #{s | r < s ∧ y s = y r}

variable [ScanOrder L]

/-- Count the slots strictly before this copy at the same site. -/
def rank (v : L → X) (l : L) : ℕ :=
  #{i : Fin (size (α := L)) | i < index l ∧ v (index.symm i) = v l}

/-- Independently scan the numbered copies for each token. The fallback
makes the operation total even if the site is over capacity. -/
def labels (v : L → X) (y : Fin n → X) (fallback : L) (r : Fin n) : L :=
  ((List.ofFn (index (α := L)).symm).find? fun l ↦
    decide (v l = y r ∧ rank v l = earlier y r)).getD fallback

private theorem rank_lt (v : L → X) {l m : L} (site : v l = v m)
    (lt : index l < index m) : rank v l < rank v m := by
  apply card_lt_card
  refine ⟨?_, ?_⟩
  · intro i hi
    obtain ⟨hi, h, e⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi, h.trans lt, e.trans site⟩
  · intro sub
    have h := sub (mem_filter.mpr ⟨mem_univ (index l), lt, by simpa using site⟩)
    exact (lt_irrefl _ (mem_filter.mp h).2.1)

variable [Fintype L] [DecidableEq L]

omit [DecidableEq X] in
private theorem first_free (v : L → X) (y : Fin n → X)
    (cap : ∀ z, inventory y z ≤ inventory v z) (r : Fin n) (l : L)
    (site : v l = y r) (fresh : ∀ s, r < s → (giveLabels v y cap).val s ≠ l) :
    index ((giveLabels v y cap).val r) ≤ index l := by
  induction y using Fin.consInduction with
  | elim0 => exact r.elim0
  | cons a y ih =>
    have old : ∀ z, inventory y z ≤ inventory v z := by
      intro z
      specialize cap z
      rw [inventory_push] at cap
      exact le_trans (le_add_of_nonneg_left (unitAt_nonneg a z)) cap
    obtain ⟨tail, head⟩ := giveLabels_push v a y cap old
    cases r using Fin.cases with
    | zero =>
      apply head l _ site
      rw [← tail, mem_used]
      rintro ⟨s, hs⟩
      exact fresh s.succ (Fin.succ_pos _) hs
    | succ r =>
      change index (Fin.tail (giveLabels v (push a y) cap).val r) ≤ _
      rw [tail]
      apply ih old r site
      intro s lt
      rw [← tail]
      exact fresh s.succ (Fin.succ_lt_succ_iff.mpr lt)

/-- At a fixed site the chronological order of tokens is the scan order
of their copies, with no gaps before the last occupied copy. -/
theorem rank_eq_earlier (v : L → X) (y : Fin n → X)
    (cap : ∀ z, inventory y z ≤ inventory v z) (r : Fin n) :
    rank v ((giveLabels v y cap).val r) = earlier y r := by
  let b := (giveLabels v y cap).val
  have inj : Injective b := (giveLabels v y cap).property.1
  have site (s) : v (b s) = y s := congrFun (giveLabels v y cap).property.2 s
  symm
  refine card_bij (fun s _ ↦ index (b s)) ?_ ?_ ?_
  · intro s hs
    obtain ⟨_, lt, eq⟩ := mem_filter.mp hs
    have le := first_free v y cap s (b r) ((site r).trans eq.symm)
      (fun t st e ↦ (lt.trans st).ne (inj e).symm)
    have ne : index (b s) ≠ index (b r) := fun e ↦ lt.ne (inj (index.injective e)).symm
    exact mem_filter.mpr ⟨mem_univ _, lt_of_le_of_ne le ne, by
      rw [Equiv.symm_apply_apply, site, eq]
      exact (site r).symm⟩
  · exact fun _ _ _ _ e ↦ inj (index.injective e)
  · intro i hi
    obtain ⟨_, lt, eq⟩ := mem_filter.mp hi
    have atSite := eq.trans (site r)
    by_cases h : ∃ s, r < s ∧ b s = index.symm i
    · obtain ⟨s, rs, e⟩ := h
      exact ⟨s, mem_filter.mpr ⟨mem_univ _, rs, by rw [← site, e, atSite]⟩, by simp [e]⟩
    · have le := first_free v y cap r _ atSite (fun s rs e ↦ h ⟨s, rs, e⟩)
      rw [Equiv.apply_symm_apply] at le
      exact (lt.not_ge le).elim

/-- The bounded scans produce precisely the virtual vector of the row. -/
theorem labels_eq (v : L → X) (y : Fin n → X) (fallback : L)
    (cap : ∀ z, inventory y z ≤ inventory v z) :
    labels v y fallback = (giveLabels v y cap).val := by
  funext r
  let l := (giveLabels v y cap).val r
  have site : v l = y r := congrFun (giveLabels v y cap).property.2 r
  have rk : rank v l = earlier y r := rank_eq_earlier v y cap r
  unfold labels
  suffices (List.ofFn (index (α := L)).symm).find? (fun m ↦
      decide (v m = y r ∧ rank v m = earlier y r)) = some l by rw [this]; rfl
  apply List.find?_ofFn_eq_some.mpr
  refine ⟨decide_eq_true ⟨site, rk⟩, index l, index.symm_apply_apply _, ?_⟩
  intro i lt yes
  obtain ⟨e, h⟩ := of_decide_eq_true yes
  exact (rank_lt v (e.trans site.symm) (by simpa using lt)).ne (h.trans rk.symm)

end Labels

variable [ScanOrder L] [DecidableEq L]

/-- Look up an inverse by testing the forward map in every numbered slot
until the first hit. On a miss, leave the target unchanged. -/
def inverse (e : L → L) (j : L) : L :=
  ((List.ofFn (index (α := L)).symm).find? fun l ↦ decide (e l = j)).getD j

/-- For a permutation the scan has a unique successful slot. -/
theorem inverse_eq (e : Equiv.Perm L) (j : L) : inverse e j = e.symm j := by
  unfold inverse
  suffices (List.ofFn (index (α := L)).symm).find? (fun l ↦ decide (e l = j)) =
      some (e.symm j) by rw [this]; rfl
  apply List.find?_ofFn_eq_some.mpr
  refine ⟨by simp, index (e.symm j), index.symm_apply_apply _, ?_⟩
  intro i lt yes
  have h := e.injective ((of_decide_eq_true yes).trans (e.apply_symm_apply j).symm)
  exact lt.ne (by simpa using congrArg index h)

/-- Read one entry of the current forward map, applying the most recent
input swap first. This loop makes no inverse searches. -/
def lookup (swaps : List (L × L)) (l : L) : L :=
  swaps.foldl (fun x p ↦ if x = p.1 then p.2 else if x = p.2 then p.1 else x) l

/-- Store one swap per token, processing the oldest token first. Looking up
the preimage of the next target uses only the already stored swaps. -/
def buildSwaps : {m : ℕ} → (Fin m → L) → (Fin m → L) → List (L × L)
  | 0, _, _ => []
  | _+1, a, b =>
    let swaps := buildSwaps (Fin.tail a) (Fin.tail b)
    (a 0, inverse (lookup swaps) (b 0)) :: swaps

/-- The lookup loop has one iteration per processed token. -/
@[simp] theorem length_buildSwaps (a b : Fin n → L) : (buildSwaps a b).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [buildSwaps, ih]

/-- For a new pair `i ↦ j`, exchange the forward entries at `i` and at the
current preimage of `j`. -/
def remap (a b : Fin n → L) : L → L := lookup (buildSwaps a b)

private theorem remap_push (i j : L) (a b : Fin n → L) (l : L) :
    remap (push i a) (push j b) l =
      let e := remap a b
      let k := inverse e j
      e (if l = i then k else if l = k then i else l) := by
  simp only [remap, buildSwaps, push, Fin.tail_cons, Fin.cons_zero]
  rfl

/-- Reconcile the older virtual labels, then apply the stored physical map. -/
def reconcile (old : Fin n → L) (perm : L → L) (b : Fin (n+1) → L) : L → L :=
  perm ∘ remap (Fin.tail b) old

/-- The two arrays to retain and the answer to emit at the arrival. -/
structure Output (L : Type) (n : ℕ) where
  virtual : Fin (n+1) → L
  perm : L → L
  answer : L

/-- One selected row after routing. Only the previous row's two arrays
and the routed sites are needed in addition to the fixed copy data. -/
def update [DecidableEq X] (v : L → X) (old : Fin n → L) (perm : L → L)
    (y : Fin (n+1) → X) (fallback : L) : Output L n :=
  let b := labels v y fallback
  let swaps := buildSwaps (Fin.tail b) old
  let f := perm ∘ lookup swaps
  ⟨b, f, f (b 0)⟩

variable [Fintype L] [MetricSpace X]

/-- Equality on every label, including all free inputs. -/
theorem remap_eq (v : L → X) (a b : Fin n → L) (ha : Injective a) (hb : Injective b) :
    remap a b = ⇑(Pairing.remap v a b ha hb).val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨i, a, rfl⟩ := Fin.exists_cons a
    obtain ⟨j, b, rfl⟩ := Fin.exists_cons b
    rw [Pairing.remap_push v i j a b ha hb]
    funext l
    rw [remap_push]
    simp only [ih a b (inj_push.mp ha).2 (inj_push.mp hb).2, inverse_eq,
      Equiv.trans_apply, Equiv.swap_apply_def]

/-- The forward map includes the previously stored pairing in the same
composition order as the physical update. -/
theorem reconcile_eq (v : L → X) (p : Pairing L n) (a : X) (j : L) (b : Fin n → L)
    (hb : Injective (push j b)) :
    reconcile p.virtual p.perm (push j b) = ⇑(p.reconcile v a j b hb).val.perm := by
  rw [Pairing.reconcile_perm]
  simp only [reconcile, push, Fin.tail_cons, remap_eq v b p.virtual (inj_push.mp hb).2 p.inj]
  rfl

variable [DecidableEq X]

/-- On the routed vector this computation returns both arrays of
`serveData` and the physical label of its newest token. -/
theorem update_serveData (v : L → X) (p : Pairing L n) {R S : Rows D X}
    {c : Fin D → ℝ} {fuel : ℕ} (a : X) (w : Walk (addRequest R a) S c fuel) (i : Fin D)
    (old : inventory (v ∘ p.virtual) = R i) (cap : ∀ z, S i z ≤ inventory v z)
    (fallback : L) :
    let y := w.route i (push a (v ∘ p.virtual)) (by
      funext z
      rw [inventory_push, old, add_comm]
      rfl)
    let q := (p.serveData v a w i old cap).val
    update v p.virtual p.perm y.val fallback = ⟨q.virtual, q.perm, q.real 0⟩ := by
  intro y q
  have room : ∀ z, inventory y.val z ≤ inventory v z := by rw [y.property.1]; exact cap
  let b := (giveLabels v y.val room).val
  have eb : push (b 0) (Fin.tail b) = b := Fin.cons_self_tail b
  have hb : Injective (push (b 0) (Fin.tail b)) := by
    rw [eb]
    exact (giveLabels v y.val room).property.1
  have eq : q = (p.reconcile v a (b 0) (Fin.tail b) hb).val :=
    Pairing.serveData_eq v p a w i old cap
  have hv : q.virtual = b := by
    rw [eq]
    exact (p.reconcile v a (b 0) (Fin.tail b) hb).property.1.trans eb
  have hp : reconcile p.virtual p.perm b = ⇑q.perm := by
    rw [eq]
    exact (congrArg (reconcile p.virtual p.perm) eb.symm).trans
      (reconcile_eq v p a (b 0) (Fin.tail b) hb)
  unfold update
  rw [labels_eq v y.val fallback room]
  change Output.mk b (reconcile p.virtual p.perm b) (reconcile p.virtual p.perm b (b 0)) = _
  rw [hp, Pairing.real, hv]
  rfl

variable [Fintype X] [ScanOrder X] {H : Levels X} {v : L → X}

/-- Only one row's old arrays are read when following a common ensemble step. -/
theorem update_advance (p : Ensemble H v D n) (hd : 0 < D) (a : X) (s : X → ℕ)
    (hs : ∑ z, s z = D) (bound : ∀ z, mass p.rows z + s z ≤ D * inventory v z)
    (i : Fin D) (fallback : L) :
    let t := H.requestData hd p.good a s hs (inventory v) bound
    let y := t.walk.route i (push a (v ∘ (p.pair i).virtual)) (by
      funext z
      rw [inventory_push, p.rep, add_comm]
      rfl)
    let q := (p.advance hd a s hs bound).pair i
    update v (p.pair i).virtual (p.pair i).perm y.val fallback =
      ⟨q.virtual, q.perm, q.real 0⟩ := by
  intro t y
  dsimp only
  rw [(p.advance_data hd a s hs bound).2.2 i]
  exact update_serveData v (p.pair i) a t.walk i (p.rep i) (t.valid.2.2.1 i) fallback

/-- For the fixed random draw `i`, the emitted answer is exactly the
newest label of the rounded online rule on this prefix. -/
theorem answer_rounded (P : Policy v D) (H : Levels X) (x : Fin n → X) (a : X)
    (h : n+1 ≤ Fintype.card L) (i : Fin D) (fallback : L) :
    let p := (P.run H x (Nat.le_of_succ_le h)).val
    let t := H.requestData P.positive p.good a (P.service x a) (P.total x a h) (inventory v)
      (P.room H x (P.run H x (Nat.le_of_succ_le h)) a h)
    let y := t.walk.route i (push a (v ∘ (p.pair i).virtual)) (by
      funext z
      rw [inventory_push, p.rep, add_comm]
      rfl)
    (update v (p.pair i).virtual (p.pair i).perm y.val fallback).answer =
      ((P.rounded H).draw i).run (push a x) h 0 := by
  intro p t y
  have eq := update_advance p P.positive a (P.service x a) (P.total x a h)
    (P.room H x (P.run H x (Nat.le_of_succ_le h)) a h) i fallback
  change _ = ((P.run H (push a x) h).val.pair i).real 0
  rw [P.run_push]
  exact congrArg Output.answer eq

end OnlineMetricMatching.PathAllocation.EnsembleLabels
