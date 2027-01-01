module

public import OnlineMetricMatching.PathAllocation.Marks.OnlineMarksScan

/-!
# A spending certificate on finite histories

`levelBatches_spec` gives `LevelMarks` for each radius and threshold. Each spent row has
one owner. Picking the last member of any remaining small cluster bounds its entire mass
by the failed final trial at that arrival.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation

open Finset MarkScan

variable {X : Type} [MetricSpace X] {n : ℕ}

/-- A mark is a row `j ∈ B j`. The set `B j` is its whole spending fiber.
Rows are chronological, with the oldest numbered zero. -/
structure LevelMarks (x : Fin n → X) (a : Fin n → ℝ) (r d : ℝ)
    (B : Fin n → Finset (Fin n)) : Prop where
  self : ∀ {i j}, i ∈ B j → j ∈ B j
  small : ∀ {i j}, i ∈ B j → 0 < a i ∧ a i < d
  close : ∀ {i j}, i ∈ B j → dist (x i) (x j) ≤ r
  order : ∀ {i j}, i ∈ B j → i ≤ j
  unique : ∀ {i j l}, i ∈ B j → i ∈ B l → j = l
  mass : ∀ {j}, j ∈ B j → d ≤ ∑ i ∈ B j, a i ∧ (∑ i ∈ B j, a i) < 2 * d
  residual : ∀ S : Finset (Fin n), (∀ i ∈ S, 0 < a i ∧ a i < d) →
    (∀ i ∈ S, ∀ j, i ∉ B j) → (∀ i ∈ S, ∀ j ∈ S, dist (x i) (x j) ≤ r) →
    (∑ i ∈ S, a i) < d

/-- A canonical witness on the subtype of spent rows. -/
def LevelMarks.owner {x : Fin n → X} {a : Fin n → ℝ} {r d : ℝ}
    {B : Fin n → Finset (Fin n)} (_ : LevelMarks x a r d B)
    (i : {i // ∃ j, i ∈ B j}) : Fin n := i.property.choose

theorem LevelMarks.owner_iff {x : Fin n → X} {a : Fin n → ℝ} {r d : ℝ}
    {B : Fin n → Finset (Fin n)} (h : LevelMarks x a r d B)
    (i : {i // ∃ j, i ∈ B j}) (j : Fin n) : h.owner i = j ↔ i.val ∈ B j := by
  constructor
  · rintro rfl
    exact i.property.choose_spec
  · exact h.unique i.property.choose_spec

/-- Sum the mark thresholds using disjoint spending fibers at this level. -/
theorem LevelMarks.charge {x : Fin n → X} {a : Fin n → ℝ} {r d : ℝ}
    {B : Fin n → Finset (Fin n)} (h : LevelMarks x a r d B) (ha : ∀ i, 0 ≤ a i) :
    (∑ j, if j ∈ B j then d else 0) ≤ ∑ i, a i := by
  have dis : (↑(univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint B := by
    intro j _ l _ hjl
    exact disjoint_left.mpr fun _ hi hi' ↦ hjl (h.unique hi hi')
  calc
    _ ≤ ∑ j, ∑ i ∈ B j, a i := by
      apply sum_le_sum
      intro j _
      split
      · exact (h.mass ‹_›).1
      · exact sum_nonneg fun i _ ↦ ha i
    _ = ∑ i ∈ univ.biUnion B, a i := (sum_biUnion dis).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ ↦ ha i

variable [Nonempty X] (x : Fin n → X) (a : Fin n → ℝ) (r d : ℝ)

/-- Extend a tuple for the scan. No decision in the tuple reads the padding. -/
def markPad {Y : Type} (f : Fin n → Y) (z : Y) (i : ℕ) : Y :=
  if h : i < n then f ⟨i, h⟩ else z

@[simp] theorem markPad_val {Y : Type} (f : Fin n → Y) (z : Y) (i : Fin n) :
    markPad f z i.val = f i := by simp [markPad]

private theorem pad_nonneg (ha : ∀ i, 0 ≤ a i) (i : ℕ) :
    0 ≤ markPad a 0 i := by
  unfold markPad
  split
  · apply ha
  · exact le_rfl

/-- Fibers of spending, in chronological coordinates. -/
def levelBatches (j : Fin n) : Finset (Fin n) :=
  univ.filter fun i ↦ i.val ∈ batch (markPad x (Classical.arbitrary X)) (markPad a 0) r d j.val

@[simp] theorem mem_levelBatches (i j : Fin n) :
    i ∈ levelBatches x a r d j ↔
      i.val ∈ batch (markPad x (Classical.arbitrary X)) (markPad a 0) r d j.val := by
  simp [levelBatches]

private theorem image_sum (S : Finset (Fin n)) :
    (∑ i ∈ S, a i) = ∑ i ∈ S.image Fin.val, markPad a 0 i := by
  rw [sum_image Fin.val_injective.injOn]
  simp

/-- Every level of the scan realizes its certificate, including empty histories. -/
theorem levelBatches_spec (ha : ∀ i, 0 ≤ a i) (hr : 0 ≤ r) (hd : 0 < d) :
    LevelMarks x a r d (levelBatches x a r d) := by
  let y := markPad x (Classical.arbitrary X)
  let b := markPad a 0
  let B := levelBatches x a r d
  have info {i j : Fin n} (hi : i ∈ B j) :
      j ∈ B j ∧ 0 < a i ∧ a i < d ∧ dist (x i) (x j) ≤ r ∧
        (i = j ∨ i < j ∧ i.val ∉ spent y b r d j.val) := by
    have h := member y b r d hr ((mem_levelBatches x a r d i j).mp hi)
    simpa only [B, mem_levelBatches, y, b, markPad_val, Fin.val_inj, Fin.lt_def] using h
  have early {i j : Fin n} (hi : i ∈ B j) : i ≤ j :=
    (info hi).2.2.2.2.elim Eq.le (fun h ↦ h.1.le)
  have first {i j l : Fin n} (hi : i ∈ B j) (hl : i ∈ B l) : l ≤ j := by
    by_contra! hj
    rcases (info hl).2.2.2.2 with e | h
    · exact hj.not_ge (e ▸ early hi)
    · exact h.2 ((mem_spent y b r d).mpr
        ⟨j.val, hj, (mem_levelBatches x a r d i j).mp hi⟩)
  refine ⟨fun h ↦ (info h).1, fun h ↦ ⟨(info h).2.1, (info h).2.2.1⟩,
    fun h ↦ (info h).2.2.2.1, fun h ↦ early h,
    fun h g ↦ le_antisymm (first g h) (first h g), ?_, ?_⟩
  · intro j hj
    have eq : (B j).image Fin.val = batch y b r d j.val := by
      ext i
      constructor
      · intro h
        obtain ⟨l, hl, rfl⟩ := mem_image.mp h
        exact (mem_levelBatches x a r d l j).mp hl
      · intro h
        have hi : i ≤ j.val := ((member y b r d hr h).2.2.2.2).elim Eq.le (fun e ↦ e.1.le)
        let l : Fin n := ⟨i, lt_of_le_of_lt hi j.isLt⟩
        exact mem_image.mpr ⟨l, (mem_levelBatches x a r d l j).mpr h, rfl⟩
    rw [image_sum a (B j), eq]
    exact mass y b r d (pad_nonneg a ha) ((mem_levelBatches x a r d j j).mp hj)
  · intro S hs hu hx
    rcases S.eq_empty_or_nonempty with e | h
    · simpa [e] using hd
    let t := S.max' h
    have ht : t ∈ S := max'_mem S h
    have ht' : 0 < b t.val ∧ b t.val < d := by simpa [b] using hs t ht
    have hn : t.val ∉ batch y b r d t.val :=
      fun e ↦ hu t ht t ((mem_levelBatches x a r d t t).mpr e)
    have sub : S.image Fin.val ⊆ trial y b r d (spent y b r d t.val) t.val t.val := by
      intro i hi
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
      rcases (le_max' S j hj).eq_or_lt with e | lt
      · exact mem_insert.mpr (Or.inl (congrArg Fin.val e))
      apply mem_insert.mpr
      right
      refine mem_filter.mpr ⟨mem_range.mpr lt, ?_, ?_⟩
      · intro e
        obtain ⟨l, hl, he⟩ := (mem_spent y b r d).mp e
        let q : Fin n := ⟨l, hl.trans t.isLt⟩
        exact hu j hj q ((mem_levelBatches x a r d j q).mpr he)
      · simpa [y, b] using And.intro (hs j hj).1 (And.intro (hs j hj).2 (hx j hj t ht))
    rw [image_sum a S]
    exact lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ ↦ pad_nonneg a ha i))
      (missed y b r d ht' hn)

/-- Individual mark decisions survive any length extension preserving the observed prefix. -/
theorem levelBatches_congr {m : ℕ} {y : Fin m → X} {b : Fin m → ℝ}
    {j : Fin n} {l : Fin m} (e : j.val = l.val)
    (hx : ∀ i : Fin n, ∀ q : Fin m, i ≤ j → i.val = q.val → x i = y q)
    (ha : ∀ i : Fin n, ∀ q : Fin m, i ≤ j → i.val = q.val → a i = b q) :
    j ∈ levelBatches x a r d j ↔ l ∈ levelBatches y b r d l := by
  have aux {Y : Type} (z : Y) {f : Fin n → Y} {g : Fin m → Y}
      (h : ∀ i : Fin n, ∀ q : Fin m, i ≤ j → i.val = q.val → f i = g q) :
      ∀ i ≤ j.val, markPad f z i = markPad g z i := by
    intro i hi
    have hn := lt_of_le_of_lt hi j.isLt
    have hm := lt_of_le_of_lt (hi.trans e.le) l.isLt
    simpa [markPad, hn, hm] using h ⟨i, hn⟩ ⟨i, hm⟩ hi rfl
  rw [mem_levelBatches, mem_levelBatches, ← e,
    batch_congr _ _ r d (aux (Classical.arbitrary X) hx) (aux 0 ha)]

end OnlineMetricMatching.PathAllocation
