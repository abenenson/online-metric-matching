module

public import OnlineMetricMatching.RunningTime.Geometry.EntryScan

/-!
# Header pointers and integer list entries

Each block starts with its length and group identifier, followed by the
colors of the centers. The pointer pass computes the absolute addresses.
All live words fit inside a single slot, including the last color.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM.Geometry

open Cmd Function Real
local infixr:60 " ;; " => Cmd.seq
variable {k T : ℕ}

open Expr SegmentGuides
open Scales (L)
open scoped Classical
variable {X S : Type} [MetricSpace X] [Fintype X] [Fintype S]
variable {D : Input k X S} {s t : State}

variable {x y : X} {j o : ℕ}

def blockStart := reg 172 * blockWidth

theorem pointers_spec (p : Ports k T) (h : Loaded D s) :
    Exec p (fill 173 .pointer blockStart) s (fillCost 173 blockStart k)
      (fun t ↦ Pass k 173 .pointer s t ∧ Rows D 173 D.header t) := by
  let P : TestRow := fun i n _ ↦ RowTest D D.header i n
  have step : ∀ i < stride k, ∀ t, Pass k 173 .pointer s t →
      Filled k 173 P i t → t.real 172 = i → ∀ u,
      Kind.pointer.atCell k (blockStart.val t) (addr k 173 i) u →
        P i (u.nat (addr k 173 i)) (u.real (addr k 173 i)) := by
    rintro _ _ t ht _ he u hu x j hj rfl
    have hv : blockStart.val t = D.start x j := by
      simp [blockStart,blockWidth,he,(h.pass ht (by decide)).k_eq,Input.start]
    have hs : D.start x j < stride k := start_lt D x hj (o := 0) (by omega)
    exact hu.trans (congrArg (addr k 174) (clip_eq hv hs.le))
  refine (fill_spec p s h.toSetup _ _ _ (by decide) P step).post ?_
  rintro t ⟨ht,hf⟩
  exact ⟨ht,fun y l hl ↦ hf _ (D.row_small y hl) y l hl rfl⟩

def centerCount := siteSum 175 (isCenter blockRow)
def headerWords := select (equals blockOffset (fixed 0)) centerCount
  (select (equals blockOffset (fixed 1)) (groupCode blockRow) centerColor)

lemma val_centerCount (h : Positioned D s) (he : AtEntry D x j o s) :
    centerCount.val s = (centers D j (D.key x j)).card := by
  apply val_siteCount h.toLoaded h.ranked
  intro y z
  exact val_isCenter (h.toPainted.bound 175 (by decide) (by decide) (D.rank y) z)
    (he.bound h.toLoaded _ _).row he.level (by simp)

lemma val_headerWords (h : Positioned D s) (he : AtEntry D x j o s) :
    headerWords.val s =
      if o = 0 then ((centers D j (D.key x j)).card : ℝ)
      else if o = 1 then (keyCode (D.key x j) : ℝ) else centerColor.val s := by
  have ht (n : ℕ) : (equals blockOffset (fixed n)).val s = if o = n then 1 else 0 := by
    rw [val_equals,he.offset,val_fixed,Nat.cast_inj]
    simp [flag]
  rw [headerWords,val_select _ _ _ _ (ht 0),val_select _ _ _ _ (ht 1),
    val_centerCount h he,val_groupCode h.toGroups he.row he.level]

lemma code_small (D : Input k X S) (x : X) (j : ℕ) :
    keyCode (D.key x j) ≤ stride k := by
  have hu := index_le D.space D.u j x
  have hb := (scales_le D.space.positive).2.2.1
  unfold q at hu
  unfold scaleLimit at hb
  have := linear_le D.space.positive
  rw [keyCode,show (D.key x j).1 = SegmentGuides.index k D.u j x from rfl]
  cases (D.key x j).2 <;> simp <;> omega

def HeaderTest (D : Input k X S) (i n : ℕ) :=
  ∀ x j, j ≤ L k → ∀ o, o < k+2 → i = D.start x j + o →
    (o = 0 → n = (centers D j (D.key x j)).card) ∧
    (o = 1 → n = keyCode (D.key x j)) ∧
    (∀ y ∈ centers D j (D.key x j), o = location D x j y → n = paintOf D j y)

def Stored (k r : ℕ) (P : ℕ → ℕ → Prop) (s : State) :=
  Filled k r (fun i n _ ↦ P i n) (stride k) s

lemma Stored.pass {r b : ℕ} {P : ℕ → ℕ → Prop} {w : Kind}
    (h : Stored k r P s) (hp : Pass k b w s t) (hr : w = .distance ∨ b ≠ r) :
    Stored k r P t := by
  intro i hi
  rw [hp.nat _ (.inr (le_trans (by decide) (addr_large _ _ _)))
    (hr.imp_right (fun he ↦ outside_slot he.symm hi))]
  exact h i hi

theorem headers_spec (p : Ports k T) (h : Positioned D s) :
    Exec p (fill 174 .number headerWords) s (fillCost 174 headerWords k)
      (fun t ↦ Pass k 174 .number s t ∧ Stored k 174 (HeaderTest D) t) := by
  refine fill_number p s h.toSetup _ _ (by decide) _ ?_
  rintro _ _ t ht _ he x j hj o ho rfl
  have hb := h.pass ht (by decide) (by decide)
  have ha := atEntry hb.toLoaded hj ho he
  have hk : k ≤ stride k := by have := linear_le D.space.positive; omega
  rw [val_headerWords hb ha]
  refine ⟨?_,?_,?_⟩
  · rintro rfl
    exact clip_eq (by simp) ((Finset.card_le_univ _).trans (D.space.size.trans hk))
  · rintro rfl
    exact clip_eq (by simp) (code_small D x j)
  rintro y hy rfl
  have hn : 2 ≤ location D x j y := Nat.le_add_right _ _
  rw [ite_eq_right (by omega),ite_eq_right (by omega)]
  exact clip_eq (val_centerColor hb hy ha)
    ((Nat.sub_le _ _).trans ((mark_le D j y).trans hk))

end OnlineMetricMatching.RunningTime.RAM.Geometry
