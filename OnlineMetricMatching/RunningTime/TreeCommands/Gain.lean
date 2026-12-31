module

public import OnlineMetricMatching.RunningTime.UniformCoins.RankedService

/-!
# One scan of the free copies

An updated child bit takes priority over all prices. Among the remaining
copies the scan uses increasing price, then increasing local label.
`Data.select` identifies the gain of the actual ranked process.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM.TreeCommands
open Finset Function OnlineMetricMatching.Tree PrivateTree
open scoped Classical

/-- The local numbering determines both tie ranks and the order of scans. -/
structure Data (X S : Type) [Fintype X] [Fintype S] (b T : ℕ) where
  H : Hierarchy X
  e : Slots H T
  ω : Tape T
  v : S → X
  f : S ≃ Fin b
  onto : Surjective v

namespace Data
variable {X S : Type} [Fintype X] [Fintype S] {b T n : ℕ} (D : Data X S b T)

/-- The local numbering in the cardinality convention used by the ranked rule. -/
def rank : Ranking S := D.f.trans (finCongr (by simp [Fintype.card_congr D.f]))

/-- Map an internal copy of the relabeled process to its physical label. -/
def label : S ≃ Fin b := (decode D.rank).trans D.f
/-- The position of the physical copy with this local label. -/
def site (i : Fin b) := D.v (D.f.symm i)
/-- Placement on the relabeled copies. -/
def w := D.v ∘ decode D.rank

lemma idx (a : S) : index a = (D.label a).val := index_decode D.rank a

lemma loc (a : S) : D.site (D.label a) = D.w a := by simp [site,label,w]

/-- Occupied-set process in the height-l cell of y. -/
def node (l : ℕ) (y : X) (h : l ≤ D.H.J+1) : Process D.w (D.H.cell l y) :=
  occupy D.e D.w D.ω l h _ ⟨y,rfl⟩

/-- Whether copy i belongs to its own cell’s occupied set after x. -/
def bit (x : Fin n → X) (l : ℕ) (i : Fin b) : Prop :=
  ∃ h, D.label.symm i ∈ (D.node l (D.site i) h).val n x

/-- An unoccupied copy in the request cell. -/
def eligible (x : Fin n → X) (l : ℕ) (y : X) (i : Fin b) :=
  D.H.cell l (D.site i) = D.H.cell l y ∧ ¬ D.bit x l i

/-- The node price, extended by zero at leaves and above the root. -/
def price (l : ℕ) (y : X) : S → ℝ :=
  match l with
  | 0 => fun _ ↦ 0
  | j+1 => if h : j ≤ D.H.J then
      prices D.e D.w h (show D.H.Node (j+1) (D.H.cell (j+1) y) from ⟨y,rfl⟩) D.ω
    else fun _ ↦ 0

/-- The updated child already contains this copy. -/
def forced (x : Fin n → X) (l : ℕ) (i : Fin b) := 0 < l ∧ D.bit x (l-1) i

/-- Price with absolute priority for members of the child union. -/
def score (x : Fin n → X) (l : ℕ) (y : X) (i : Fin b) :=
  if D.forced x l i then (-2 : ℝ) else D.price l y (D.label.symm i)

variable (x : Fin n → X) (l : ℕ) (y : X) (h : l ≤ D.H.J+1)

lemma bit_at (i : Fin b) (he : D.H.cell l (D.site i) = D.H.cell l y) :
    D.bit x l i ↔ D.label.symm i ∈ (D.node l y h).val n x := by
  have e : (D.node l (D.site i) h).val = (D.node l y h).val := by
    unfold node
    generalize_proofs h₁ h₂
    revert h₁
    rw [he]
    intros
    rfl
  exact ⟨fun ⟨_,ha⟩ ↦ e ▸ ha,fun ha ↦ ⟨h,e.symm ▸ ha⟩⟩

lemma member (i : Fin b) :
    D.label.symm i ∈ pool D.w (D.H.cell l y) ↔ D.H.cell l (D.site i) = D.H.cell l y := by
  rw [mem_pool, ← D.loc, Equiv.apply_symm_apply]
  exact ⟨D.H.same _ _ _,fun he ↦ he ▸ D.H.mem l (D.site i)⟩

lemma fill :
    Fill (pool D.w (D.H.cell l y))
      ((pool D.w (D.H.cell l y)).filter fun a ↦ D.forced x l (D.label a))
      (min (demand (D.H.cell l y) x) (pool D.w (D.H.cell l y)).card)
      (D.price l y) ((D.node l y h).val n x) := by
  cases l with
  | zero =>
    simp only [forced,lt_self_iff_false,false_and,filter_false]
    exact ((empty_partial D.w (D.H.cell 0 y)).task x).fill (fun _ ↦ 0)
  | succ j =>
    let u := D.H.cell (j+1) y
    have hu : D.H.Node (j+1) u := ⟨y,rfl⟩
    have hj := Nat.le_of_succ_le_succ h
    let q := fun i : D.H.below j u ↦
      occupy D.e D.w D.ω j (Nat.le_of_succ_le h) _ (child_node D.H i)
    have hm := (D.H.split hj hu).partial_merge q
    have he : ((pool D.w u).filter fun a ↦ D.forced x (j+1) (D.label a)) = merge q n x := by
      ext a
      rw [mem_filter,forced,and_iff_right (Nat.succ_pos _),Nat.add_sub_cancel,
        D.bit_at x j (D.w a) (Nat.le_of_succ_le h) _ (by rw [D.loc]),Equiv.symm_apply_apply]
      constructor
      · rintro ⟨ha,ha'⟩
        exact mem_biUnion.mpr ⟨⟨_,mem_image_of_mem _ (mem_pool.mp ha)⟩,mem_univ _,ha'⟩
      intro ha
      refine ⟨hm.inside x ha,?_⟩
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp ha
      have hc := D.H.cell_eq (child_node D.H i) (mem_pool.mp ((q i).property.inside _ hi))
      unfold node
      generalize_proofs _ hn
      revert hn
      rw [hc]
      exact fun _ ↦ hi
    rw [he,price,dite_eq_left hj]
    exact (hm.task x).fill _

lemma stable (i : Fin b) (he : D.H.cell l (D.site i) ≠ D.H.cell l y) :
    D.bit (push y x) l i ↔ D.bit x l i := by
  by_cases hl : l ≤ D.H.J+1
  · rw [D.bit_at _ _ _ hl i rfl,D.bit_at _ _ _ hl i rfl]
    have hn : y ∉ D.H.cell l (D.site i) := fun m ↦ he (D.H.same _ _ _ m).symm
    have hp := (D.node l (D.site i) hl).property
    rw [eq_of_subset_of_card_le (hp.mono x y) (by simpa [hn] using hp.step x y)]
  simp [bit,hl]

lemma price_bound (i : Fin b) : -1 ≤ D.price l y (D.label.symm i) := by
  cases l with
  | zero => simp [price]
  | succ j =>
    rw [price]
    split
    · exact (Plan.price_range _ _ _).1
    norm_num

include h in
/-- An eligible minimum is exactly the unique new occupied copy in this row. -/
theorem select (i : Fin b) (hi : D.eligible x l y i)
    (hs : ∀ a, D.eligible x l y a → a ≠ i →
      toLex (D.score (push y x) l y i,i.val) < toLex (D.score (push y x) l y a,a.val))
    (a : Fin b) :
    D.bit (push y x) l a ↔ a = i ∨ D.bit x l a := by
  have hl : l ≤ D.H.J+1 := h
  by_cases ha : D.H.cell l (D.site a) = D.H.cell l y
  case neg =>
    rw [D.stable x l y a ha,or_iff_right (show a ≠ i from fun e ↦ ha (e ▸ hi.1))]
  let p := D.node l y hl
  have hn := mt (D.bit_at x l y hl i hi.1).mpr hi.2
  have hc := card_lt_card (ssubset_iff_of_subset (p.property.inside x) |>.mpr
    ⟨_,(D.member l y i).mpr hi.1,hn⟩)
  obtain ⟨s,ho,he⟩ := singleton_gain (p.property.mono x y) (by
    rw [p.property.size] at hc
    rw [p.property.size,p.property.size,demand_push,ite_eq_left (D.H.mem l y)]
    omega)
  let j := D.label s
  have hj : D.label.symm j = s := D.label.symm_apply_apply _
  have hj' : D.eligible x l y j := by
    have hm : s ∈ (D.node l y hl).val (n+1) (push y x) := he.symm ▸ mem_insert_self _ _
    have ht := (D.member l y j).mp (hj.symm ▸ p.property.inside _ hm)
    exact ⟨ht,fun w ↦ ho (hj ▸ (D.bit_at _ _ _ hl _ ht).mp w)⟩
  have eq : j = i := by
    by_contra ne
    have hv := hs j hj' ne
    have hf := D.fill (push y x) l y hl
    have hout : D.label.symm i ∉ p.val (n+1) (push y x) := by
      rw [he,mem_insert]
      exact not_or.mpr ⟨fun e ↦ ne (D.label.symm.injective (hj.trans e.symm)),hn⟩
    have hni : ¬ D.forced (push y x) l i := fun hfi ↦ hout
      (hf.forced (mem_filter.mpr ⟨(D.member l y i).mpr hi.1,by simpa⟩))
    rw [score,ite_eq_right hni,score] at hv
    split at hv
    · have hb := D.price_bound l y i
      simp only [Prod.Lex.toLex_lt_toLex] at hv
      rcases hv with h₁|⟨h₁,_⟩ <;> linarith
    rename_i hnj
    have hm : s ∈ p.val (n+1) (push y x) := by rw [he]; exact mem_insert_self _ _
    have hh := hf.cheaper hm (fun e ↦ hnj (mem_filter.mp e).2)
      ((D.member l y i).mpr hi.1) hout
    rw [D.idx,D.idx,Equiv.apply_symm_apply] at hh
    rw [hj] at hv
    exact hv.not_ge hh.le
  rw [D.bit_at _ _ _ hl a ha,D.bit_at _ _ _ hl a ha,he,mem_insert,← eq,← hj]
  simp [p]

end Data
end OnlineMetricMatching.RunningTime.RAM.TreeCommands
