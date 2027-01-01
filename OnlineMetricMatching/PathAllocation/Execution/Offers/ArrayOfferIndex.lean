module

public import OnlineMetricMatching.PathAllocation.Execution.Offers.ArrayOfferIndexWidth

/-!
# Reading and constructing offer keys

`row`, `crossing`, `bin`, `level` and `tag` all take the full address.
The last three fields are meaningful on noncrossing offers only.
`toLocal` and `toFull` move between the full array and a single row.
`encodeCross` and `encode` construct the two kinds of full address.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayOfferIndex

open LocalArrays
open ArraySites (Reads)
open SampleMenu (B Choice)
open Expr (lit)

variable {Γ : Scope} {u : Input} {a : Mem} {z : Γ.Val} {s b t k n : ℕ}

/-- Numerical value of the crossing flag. -/
def flag : Local n k → ℕ
  | .inl _ => 1
  | .inr _ => 0

/-- Tag zero denotes absence. Every present scale is shifted by one. -/
def tagValue (h : Option (B k)) : ℕ := (GameSlots.bin k).option.key h

/-- Recover the row number. -/
def row (i : Expr Γ ℕ) : Expr Γ ℕ := i.head localWidth

/-- Remove the row offset. -/
def toLocal (i : Expr Γ ℕ) : Expr Γ ℕ := i.tail localWidth

/-- Test for the first column of the row. -/
def crossing (i : Expr Γ ℕ) : Expr Γ ℕ := Expr.ifLE (toLocal i) (lit 0) (lit 1) (lit 0)

/-- Skip the crossing column and take the bin number. -/
def bin (i : Expr Γ ℕ) : Expr Γ ℕ := (toLocal i).pred.head choiceWidth

/-- Address of the pair of lower level and optional scale. -/
def choice (i : Expr Γ ℕ) : Expr Γ ℕ := (toLocal i).pred.tail choiceWidth

/-- Recover the lower level. -/
def level (i : Expr Γ ℕ) : Expr Γ ℕ := (choice i).head optionWidth

/-- Recover the optional scale as a natural tag. -/
def tag (i : Expr Γ ℕ) : Expr Γ ℕ := (choice i).tail optionWidth

/-- A row-major pair with explicit stride. -/
def pair (r stride c : Expr Γ ℕ) := (r.mul stride).add c

/-- Attach a row to a local key. -/
def toFull (r c : Expr Γ ℕ) : Expr Γ ℕ := pair r localWidth c

/-- The crossing occupies column zero. -/
def encodeCross (r : Expr Γ ℕ) : Expr Γ ℕ := toFull r (lit 0)

/-- Place a bin, lower level and tag after the crossing. -/
def encodeLocal (d l h : Expr Γ ℕ) : Expr Γ ℕ :=
  (pair d choiceWidth (pair l optionWidth h)).succ

/-- Construct a noncrossing offer address. -/
def encode (r d l h : Expr Γ ℕ) : Expr Γ ℕ := toFull r (encodeLocal d l h)

@[simp] theorem tagValue_none : tagValue (k := k) none = 0 := rfl

@[simp] theorem tagValue_some (d : B k) : tagValue (some d) = d.val + 1 := rfl

variable {i w : Expr Γ ℕ}

/-- Split a readable product key without expanding either component layout. -/
private theorem parts {A C : Type} (S : Slots A) (T : Slots C) (p : A × C)
    (hi : Reads u a z s b i ((S.prod T).key p)) (hw : Reads u a z s b w T.size)
    (hp : (S.prod T).size ≤ b) (ht : T.size ≤ b) :
    Reads u a z s b (i.head w) (S.key p.1) ∧ Reads u a z s b (i.tail w) (T.key p.2) := by
  have len := hi.eval.trans_le (((S.prod T).bounded p).le.trans hp)
  have col := T.bounded p.2
  have pos := (Nat.zero_lt_of_lt col).trans_eq hw.eval.symm
  have bound := hw.eval.trans_le ht
  exact ⟨⟨Expr.head_ok hi.ok hw.ok len pos bound, Expr.head_eval hi.eval hw.eval col⟩,
    ⟨Expr.tail_ok hi.ok hw.ok len pos bound, Expr.tail_eval hi.eval hw.eval col⟩⟩

variable (hb : budget u.k ≤ b) (ht : t+1 ≤ u.k^10)
include hb ht

private theorem outerParts (x : Offer t u.k)
    (hi : Reads u a z s b i ((GameSlots.offer t u.k).key x)) :
    Reads u a z s b (row i) x.1.val ∧
    Reads u a z s b (toLocal i) ((localSlots (topLevel u.k) u.k).key x.2) :=
  parts (Slots.fin (t+1)) (localSlots (topLevel u.k) u.k) x hi (localWidth_spec hb)
    ((width_bound ht).trans hb) ((local_bound _).trans hb)

/-- Recover the row of any typed offer. -/
theorem row_spec (x : Offer t u.k)
    (hi : Reads u a z s b i ((GameSlots.offer t u.k).key x)) :
    Reads u a z s b (row i) x.1.val :=
  (outerParts hb ht x hi).1

/-- Recover the local address of either kind of offer. -/
theorem toLocal_spec (x : Offer t u.k)
    (hi : Reads u a z s b i ((GameSlots.offer t u.k).key x)) :
    Reads u a z s b (toLocal i) ((localSlots (topLevel u.k) u.k).key x.2) :=
  (outerParts hb ht x hi).2

/-- Exactly the crossing cell has local address zero. -/
theorem crossing_spec (x : Offer t u.k)
    (hi : Reads u a z s b i ((GameSlots.offer t u.k).key x)) :
    Reads u a z s b (crossing i) (flag x.2) := by
  have hc := toLocal_spec hb ht x hi
  have zero : Reads u a z s b (lit 0) 0 := ⟨Nat.zero_le _, rfl⟩
  apply SlotCode.readIf hc zero
  · intro h
    rcases x with ⟨r, _ | p⟩
    · exact ⟨(one_le _).trans hb, rfl⟩
    · change 1 + (triples _ _).key p ≤ 0 at h
      omega
  · intro h
    rcases x with ⟨r, _ | p⟩
    · exact False.elim (h le_rfl)
    · exact zero

variable (r : Fin (t+1)) (d : B u.k) (l : Fin (topLevel u.k + 1)) (h : Option (B u.k))
  (hi : Reads u a z s b i ((GameSlots.offer t u.k).key (r, .inr (d, l, h))))
include hi

private theorem innerParts :
    Reads u a z s b (bin i) d.val ∧
    Reads u a z s b (choice i) ((choices (topLevel u.k) u.k).key (l, h)) := by
  have hc := toLocal_spec hb ht (r, .inr (d, l, h)) hi
  have hp : Reads u a z s b (toLocal i).pred ((triples (topLevel u.k) u.k).key (d, l, h)) := by
    refine ⟨⟨hc.ok, trivial⟩, (congrArg (· - 1) hc.eval).trans ?_⟩
    change 1 + (triples (topLevel u.k) u.k).key (d, l, h) - 1 = _
    omega
  exact parts (GameSlots.bin u.k) (choices (topLevel u.k) u.k) (d, l, h) hp
    (choiceWidth_spec hb) ((Nat.le_add_left _ 1).trans ((local_bound _).trans hb))
    ((choice_bound _).trans hb)

/-- Bin of a noncrossing key. -/
theorem bin_spec : Reads u a z s b (bin i) d.val :=
  (innerParts hb ht r d l h hi).1

/-- Address of the choice within its bin. -/
theorem choice_spec : Reads u a z s b (choice i) ((choices (topLevel u.k) u.k).key (l, h)) :=
  (innerParts hb ht r d l h hi).2

private theorem choiceParts :
    Reads u a z s b (level i) l.val ∧ Reads u a z s b (tag i) (tagValue h) :=
  parts (Slots.fin (topLevel u.k + 1)) (GameSlots.bin u.k).option (l, h)
    (choice_spec hb ht r d l h hi) (optionWidth_spec hb)
    ((choice_bound _).trans hb) ((option_bound _).trans hb)

/-- Lower level of a noncrossing key. -/
theorem level_spec : Reads u a z s b (level i) l.val :=
  (choiceParts hb ht r d l h hi).1

/-- Optional scale of a noncrossing key, in the natural bank. -/
theorem tag_spec : Reads u a z s b (tag i) (tagValue h) :=
  (choiceParts hb ht r d l h hi).2

omit hi ht hb

variable {er ec ed el eh : Expr Γ ℕ}

/-- Build the product key using the same stride as the decoder. -/
private theorem pair_spec {A C : Type} (S : Slots A) (T : Slots C) (x : A) (y : C)
    (hr : Reads u a z s b er (S.key x)) (hw : Reads u a z s b w T.size)
    (hc : Reads u a z s b ec (T.key y)) (hp : (S.prod T).size ≤ b) :
    Reads u a z s b (pair er w ec) ((S.prod T).key (x, y)) := by
  have hs : S.size ≤ b := (Nat.le_mul_of_pos_right _ (Nat.zero_lt_of_lt (T.bounded y))).trans hp
  have ht : T.size ≤ b := (Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt (S.bounded x))).trans hp
  exact ⟨⟨⟨hr.ok, hw.ok, hr.eval.trans_le ((S.bounded x).le.trans hs), hw.eval.trans_le ht⟩,
    hc.ok, hc.eval.trans_le ((T.bounded y).le.trans ht)⟩,
    congrArg₂ Nat.add (congrArg₂ Nat.mul hr.eval hw.eval) hc.eval⟩

include hb

/-- Construct the local key from a typed bin, level and optional scale. -/
theorem encodeLocal_spec (hd : Reads u a z s b ed d.val) (hl : Reads u a z s b el l.val)
    (hh : Reads u a z s b eh (tagValue h)) :
    Reads u a z s b (encodeLocal ed el eh)
      ((localSlots (topLevel u.k) u.k).key (.inr (d, l, h))) := by
  have c := pair_spec (Slots.fin (topLevel u.k + 1)) (GameSlots.bin u.k).option l h
    hl (optionWidth_spec hb) hh ((choice_bound _).trans hb)
  have p := pair_spec (GameSlots.bin u.k) (choices (topLevel u.k) u.k) d (l, h)
    hd (choiceWidth_spec hb) c ((Nat.le_add_left _ 1).trans ((local_bound _).trans hb))
  exact ⟨⟨p.ok, trivial⟩, (congrArg Nat.succ p.eval).trans (Nat.add_comm _ 1)⟩

include ht

/-- A local key and a row suffice for either kind of full offer. -/
theorem toFull_spec (x : Local (topLevel u.k) u.k) (hr : Reads u a z s b er r.val)
    (hc : Reads u a z s b ec ((localSlots (topLevel u.k) u.k).key x)) :
    Reads u a z s b (toFull er ec) ((GameSlots.offer t u.k).key (r, x)) :=
  pair_spec (Slots.fin (t+1)) (localSlots (topLevel u.k) u.k) r x hr
    (localWidth_spec hb) hc ((width_bound ht).trans hb)

/-- A crossing needs only the row. -/
theorem encodeCross_spec (hr : Reads u a z s b er r.val) :
    Reads u a z s b (encodeCross er) ((GameSlots.offer t u.k).key (r, .inl ())) :=
  toFull_spec hb ht r (.inl ()) hr ⟨Nat.zero_le _, rfl⟩

/-- Assemble the full address directly from its four numerical fields. -/
theorem encode_spec (hr : Reads u a z s b er r.val) (hd : Reads u a z s b ed d.val)
    (hl : Reads u a z s b el l.val) (hh : Reads u a z s b eh (tagValue h)) :
    Reads u a z s b (encode er ed el eh)
      ((GameSlots.offer t u.k).key (r, .inr (d, l, h))) :=
  toFull_spec hb ht r (.inr (d, l, h)) hr (encodeLocal_spec hb d l h hd hl hh)

end OnlineMetricMatching.PathAllocation.ArrayOfferIndex
