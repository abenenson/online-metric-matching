module

public import OnlineMetricMatching.RunningTime.TreeCommands.Storage

/-!
# Updating one row

An exhausted node leaves its row unchanged. Otherwise the minimum
scan identifies the single bit to set. The update carries all lower
rows at the new prefix and all higher rows at the old prefix.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM.TreeCommands
open Finset Function OnlineMetricMatching.Tree PrivateTree
open scoped Classical

variable {X S : Type} [Fintype X] [Fintype S] {b T n : ℕ} (D : Data X S b T)
variable {k M : ℕ} {s t u : State} (p : Ports k T)
variable {D} {A : Table D}
variable {x : Fin n → X} {y : X} {l : ℕ}

/-- Write the gain bit, or skip a saturated node. -/
def writeCmd : Cmd :=
  .branch (.natLE 81 203) skip (writeN 3 200 81 202 203)

/-- Only the winning label of the current row becomes occupied. -/
structure Wrote (D : Data X S b T) (s t : State) : Prop where
  frame : Frame D s t
  row : t.nat 202 = s.nat 202
  label : t.nat 203 = s.nat 203
  bits : ∀ r, ∀ i : Fin b, 0 < t.nat (t.nat 200 + r*b + i.val) ↔
    (r = s.nat 202 ∧ s.nat 203 = i.val) ∨ 0 < s.nat (s.nat 200 + r*b + i.val)

lemma uniqueCell {a r l : ℕ} (ha : a < b) (i : Fin b) :
    r*b+i.val = l*b+a ↔ r = l ∧ a = i.val := by
  constructor
  · intro e
    have f := row_lt (Nat.lt_succ_self l) (⟨a,ha⟩ : Fin b)
    have g := row_lt (Nat.lt_succ_self r) i
    change l*b+a < _ at f
    rcases lt_trichotomy r l with h|h|h
    · have := Nat.mul_le_mul_right b h
      omega
    · subst r; exact ⟨rfl,by omega⟩
    have := Nat.mul_le_mul_right b h
    omega
  rintro ⟨rfl,rfl⟩
  rfl

lemma write_spec (h : Ready A M s) (hl : s.nat 202 ≤ D.H.J+1) (ha : s.nat 203 ≤ b) :
    Exec p writeCmd s (1+access M) (Wrote D s) := by
  have hb := h.baseBit
  apply Exec.branch
  · intro he
    change s.nat 81 ≤ s.nat 203 at he
    rw [h.size] at he
    refine ⟨s.tick.tick.putN 203 (s.nat 203),rfl,by simp [State.tick,State.putN,access]; omega,
      ?_,by simp [State.putN,State.tick],by simp [State.putN],?_⟩
    · exact (((Keep.tick s 203).trans (Keep.tick _ _)).trans
        (Keep.put _ _ _ le_rfl (by decide))).frame D
    intro r i
    simp [State.putN,State.tick,show s.nat 203 ≠ i.val by omega]
  intro he
  change ¬ s.nat 81 ≤ s.nat 203 at he
  rw [h.size] at he
  have ht := access_le h.topBit (h.size.le.trans h.bound)
    (hl.trans (Nat.le_of_succ_le h.high)) (ha.trans h.bound)
  let z := s.nat 200 + s.nat 202*b + s.nat 203
  have hz : s.nat 200 ≤ z := by unfold z; omega
  have htop : z < s.nat 200 + cells D := by
    have hc := row_lt (Nat.lt_succ_of_le hl) (⟨_,lt_of_not_ge he⟩ : Fin b)
    unfold z cells
    rw [Nat.add_assoc]
    exact Nat.add_lt_add_left hc _
  have ei : index s.tick 200 81 202 203 = z := by simp [index,State.tick,h.size,z]
  refine ⟨_,run_writeN p s.tick (by decide) (by decide) (by decide) (by decide)
    3 (by decide),Nat.add_le_add_left ht _,?_⟩
  rw [ei]
  refine ⟨⟨?_,fun _ _ _ ↦ rfl,rfl,rfl⟩,?_,?_,?_⟩
  · intro i hi _ _ h'
    simp [advance,State.tick,State.putN,hi,show i ≠ z by omega]
  · simp [advance,State.tick,State.putN,show 202 ≠ z by omega]
  · simp [advance,State.tick,State.putN,show 203 ≠ z by omega]
  intro r i
  have e : s.nat 200+r*b+i.val = z ↔ r = s.nat 202 ∧ s.nat 203 = i.val := by
    unfold z
    rw [Nat.add_assoc,Nat.add_assoc,Nat.add_left_cancel_iff,uniqueCell (lt_of_not_ge he)]
  simp only [advance,State.tick,State.putN,Function.update_of_ne (show 200 ≠ z by omega),
    Function.update_of_ne (by decide : (200:ℕ) ≠ 1),h.one,← e]
  by_cases eq : s.nat 200+r*b+i.val = z
  · simp [eq]
  simp [eq,show s.nat 200+r*b+i.val ≠ 1 by omega]

/-- The new occupied row is the old row with the gain added, if any. -/
def Gain (D : Data X S b T) (x : Fin n → X) (y : X) (l a : ℕ) :=
  ∀ i : Fin b, D.bit (push y x) l i ↔ a = i.val ∨ D.bit x l i

lemma Wrote.rows (e : Wrote D s t) (w : Rows D M x y l s)
    (hl : s.nat 202 = l) (g : Gain D x y l (s.nat 203)) :
    Rows D M x y (l+1) t := by
  have hb := e.frame.get w.base 200
  refine ⟨by rw [hb]; exact w.base,by rw [hb]; exact w.top,?_⟩
  intro r hr i
  rw [e.bits,w.bits _ hr,hl]
  rcases lt_trichotomy r l with h|rfl|h
  · simp [h,h.ne,show r < l+1 by omega]
  · simp [g i]
  simp [h.ne',not_lt_of_ge h.le,show ¬ r < l+1 by omega]

/-- Compute and store the new gain at a single height. -/
def update : Cmd := .seq minimum writeCmd

/-- Selection, dispatch and at most one row write. -/
def updateCost (M : ℕ) := 1+minimumCost M+(1+access M)

lemma update_spec (h : Ready A M s) (w : Rows D M x y l s) (r : Fin b)
    (hl : s.nat 202 = l) (bl : l ≤ D.H.J+1) (hr : s.nat 20 = r.val) (hy : D.site r = y) :
    Exec p update s (updateCost M) (fun t ↦ Frame D s t ∧ t.nat 202 = l ∧
      Rows D M x y (l+1) t ∧ Gain D x y l (t.nat 203)) := by
  refine Exec.seq (minimum_spec p (h.toInputs.keep (Keep.tick s 203))
    (w.keep (Keep.tick s 203)) r hl bl hr hy) ?_
  rintro v ⟨f,ha,g⟩
  have fv := (Keep.tick _ _).trans f
  have el := (fv.get 202).trans hl
  refine (write_spec p (h.frame (fv.frame D)) (el.le.trans bl) ha).post ?_
  intro t ht
  exact ⟨(fv.frame D).trans ht.frame h.baseBit,ht.row.trans el,
    ht.rows (w.keep fv) el g,by rw [ht.label]; exact g⟩

end OnlineMetricMatching.RunningTime.RAM.TreeCommands
