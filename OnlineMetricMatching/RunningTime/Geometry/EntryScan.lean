module

public import OnlineMetricMatching.RunningTime.Geometry.ListPositions

/-!
# Selecting an entry by its list position

Decode a list address into a row and an offset. Among all sites exactly
one center in that row's group has the required position. The same
selection supplies its color, distance and first label.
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

open Finset
variable {x y : X} {j o : ℕ}

structure Positioned (D : Input k X S) (s : State) extends Painted D s where
  pos : Rows D 180 (listPosition D) s

lemma Positioned.bound (h : Positioned D s) (d : ℕ) (hd : 172 ≤ d) (hu : d+1 < 200)
    (i : ℕ) (z : ℝ) : Positioned D (bindPair s d i z) :=
  ⟨h.toPainted.bound d hd hu i z,h.pos.bound _ _ _⟩

lemma Positioned.pass (h : Positioned D s) {r : ℕ} {w : Kind} (hp : Pass k r w s t)
    (hr : 171 < r) (hu : r < 177) : Positioned D t :=
  ⟨h.toPainted.pass hp hr (by omega),h.pos.pass hp (by omega)⟩

lemma start_lt (D : Input k X S) (x : X) {j : ℕ} (hj : j ≤ L k)
    {o : ℕ} (ho : o < k+2) : D.start x j + o < stride k :=
  (packed_lt (D.row_lt x hj) ho).trans_le
    ((Nat.mul_le_mul_left _ D.bounds.1).trans (dim_cube k))

def location (D : Input k X S) (x : X) (j : ℕ) (y : X) :=
  2 + D.position (centers D j (D.key x j)) y

lemma location_lt (hy : y ∈ centers D j (D.key x j)) : location D x j y < k+2 := by
  have hp := (D.position_lt hy).trans_le ((card_le_univ _).trans D.space.size)
  unfold location
  omega

def blockWidth := nat 2 + fixed 2
def blockRow := quotient (reg 172) blockWidth
def blockOffset := residue (reg 172) blockWidth

structure AtEntry (D : Input k X S) (x : X) (j o : ℕ) (s : State) : Prop where
  level : j ≤ L k
  small : o < k+2
  row : blockRow.val s = D.row x j
  offset : blockOffset.val s = o

lemma atEntry (h : Loaded D s) (hj : j ≤ L k) (ho : o < k+2)
    (he : s.real 172 = ↑(D.start x j + o)) : AtEntry D x j o s := by
  have hw : blockWidth.val s = ↑(k+2) := by simp [blockWidth,h.k_eq]
  have hr : blockRow.val s = D.row x j :=
    val_quotient_pack (a := reg 172) h.toSetup he hw ho (D.row_small x hj)
  refine ⟨hj,ho,hr,?_⟩
  change (reg 172 - blockRow * blockWidth).val s = _
  rw [val_sub,val_mul,hr,hw,val_reg,he,Input.start]
  simp

lemma AtEntry.bound (h : AtEntry D x j o s) (hs : Loaded D s) (i : ℕ) (z : ℝ) :
    AtEntry D x j o (bindPair s 175 i z) := by
  have hw : blockWidth.val s = ↑(k+2) := by simp [blockWidth,hs.k_eq]
  have he := h.offset
  change (reg 172 - blockRow * blockWidth).val s = _ at he
  rw [val_sub,val_reg,val_mul,h.row,hw] at he
  apply atEntry (hs.bound _ (by decide) (by decide) _ _) h.level h.small
  rw [bind_other (by decide),Input.start,Nat.cast_add,Nat.cast_mul]
  exact (sub_eq_iff_eq_add'.mp he)

def atPosition := isCenter blockRow *
  equals (fixed 2 + getN 180 (memberRow blockRow)) blockOffset

lemma position_inj {A : Finset X} {z : X} (hy : y ∈ A) (hz : z ∈ A)
    (e : D.position A z = D.position A y) : z = y :=
  congrArg Subtype.val ((D.listIndex A).injective
    (show D.listIndex A ⟨z,hz⟩ = D.listIndex A ⟨y,hy⟩ from Fin.ext e))

lemma val_atPosition (h : Positioned D s) (hy : y ∈ centers D j (D.key x j))
    (he : AtEntry D x j (location D x j y) s) {z : X} (hz : s.real 175 = D.rank z) :
    atPosition.val s = flag (z = y) := by
  have hh := h.pos.read h.toLoaded (val_memberRow h.toLoaded he.row he.level hz) he.level
  rw [atPosition,val_mul,val_isCenter h.toPainted he.row he.level hz,val_equals,
    val_add,val_fixed,hh,← Nat.cast_add,he.offset,Nat.cast_inj,flag_and,location,
    Nat.add_left_cancel_iff]
  apply congrArg flag
  apply propext
  constructor
  · rintro ⟨hz',e⟩
    rw [listPosition,((mem_centers D).mp hz').1] at e
    exact position_inj hy hz' e
  rintro rfl
  exact ⟨hy,by rw [listPosition,((mem_centers D).mp hy).1]⟩

def retrieve (a : Expr) := siteSum 175 (atPosition * a)

lemma val_retrieve (h : Positioned D s) (hy : y ∈ centers D j (D.key x j))
    (he : AtEntry D x j (location D x j y) s) (a : Expr) (v : ℝ)
    (body : ∀ t, Positioned D t → AtEntry D x j (location D x j y) t →
      t.real 175 = D.rank y → a.val t = v) :
    (retrieve a).val s = v := by
  refine (val_siteSum h.toLoaded h.ranked _ (fun z ↦ if z = y then v else 0) ?_).trans
    (by simp)
  intro z b
  have hb := h.bound 175 (by decide) (by decide) (D.rank z) b
  have ht := he.bound h.toLoaded (D.rank z) b
  rw [val_mul,val_atPosition hb hy ht (z := z) (by simp)]
  by_cases e : z = y
  · subst z
    rw [body _ hb ht (by simp)]
    simp [flag]
  simp [flag,e]

def centerColor := retrieve (getN 177 (memberRow blockRow) - fixed 1)
def centerLabel := retrieve (reg 175)
def centerDistance := retrieve
  (distance (siteOf blockRow) (reg 175) / power (levelOf blockRow))

lemma val_centerLabel (h : Positioned D s) (hy : y ∈ centers D j (D.key x j))
    (he : AtEntry D x j (location D x j y) s) :
    centerLabel.val s = D.rank y :=
  val_retrieve h hy he _ _ (fun _ _ _ ht ↦ ht)

lemma val_centerColor (h : Positioned D s) (hy : y ∈ centers D j (D.key x j))
    (he : AtEntry D x j (location D x j y) s) :
    centerColor.val s = paintOf D j y := by
  refine val_retrieve h hy he _ _ ?_
  intro t ht ha hb
  have hp := ((mem_centers D).mp hy).2
  rw [val_sub,ht.marks.read ht.toLoaded (val_memberRow ht.toLoaded ha.row ha.level hb)
    ha.level,val_fixed,decision,paintOf,Nat.cast_sub hp]

lemma val_centerDistance (h : Positioned D s) (hy : y ∈ centers D j (D.key x j))
    (he : AtEntry D x j (location D x j y) s) :
    centerDistance.val s = dist x y / R j := by
  refine val_retrieve h hy he _ _ ?_
  intro t ht ha hb
  rw [val_div,site_distance ht.toLoaded (val_siteOf ht.toLoaded ha.row ha.level)
    (b := reg 175) hb,val_power (val_levelOf ht.toLoaded ha.row ha.level)]

end OnlineMetricMatching.RunningTime.RAM.Geometry
