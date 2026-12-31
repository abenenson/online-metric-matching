module

public import OnlineMetricMatching.RunningTime.TreeCommands.PriceTerm

/-!
# Computing the price at a node

The depth counter increases as the descendant height decreases.
A leaf takes zero iterations, giving the constant zero price.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM.TreeCommands
open Finset Function OnlineMetricMatching.Tree PrivateTree
open scoped Classical

variable {X S : Type} [Fintype X] [Fintype S] {b T n : ℕ} (D : Data X S b T)
variable {k M : ℕ} {s t u : State} (p : Ports k T)
variable {D} {A : Table D}

/-- Extend the terms by zero outside the supported depth range. -/
def Data.summand (D : Data X S b T) (i : Fin b) (l d : ℕ) : ℝ :=
  match l with
  | 0 => 0
  | j+1 => if hj : j ≤ D.H.J then
      if hd : d < j+1 then D.term i j hj ⟨d,hd⟩ else 0
    else 0

lemma sum_price (i : Fin b) (l : ℕ) (hl : l ≤ D.H.J+1) (y : X)
    (he : D.H.cell l (D.site i) = D.H.cell l y) :
    -∑ r ∈ range l, D.summand i l r = D.price l y (D.label.symm i) := by
  cases l with
  | zero => simp [Data.price]
  | succ j =>
    have hj := Nat.le_of_succ_le_succ hl
    have hw : D.w (D.label.symm i) = D.site i := by rw [← D.loc,Equiv.apply_symm_apply]
    have hs : D.w (D.label.symm i) ∈ D.H.cell (j+1) y := by
      rw [hw,← he]
      exact D.H.mem _ _
    rw [Data.price,dite_eq_left hj,price_at _ _ _ _ _ hs,Finset.sum_range]
    congr 1
    apply sum_congr rfl
    intro d _
    simp only [Data.summand,dite_eq_left hj,dite_eq_left d.isLt,Data.term,he]
    have hh (B : ℝ) (hb : 0 < B) (z : ℝ) :
        Plan.clamp (uniformToCoin B z) = uniformToCoin B z :=
      Plan.clamp_eq (uniformToCoin_mem hb z)
    rw [hh _ (rate_pos (D.H.positive ⟨y,rfl⟩ d))]
    congr 4
    simp only [Prod.mk.injEq,true_and]
    exact congrArg (fun x ↦ (D.e.pick (D.H.cell (j-d.val) x) ⟨x,D.H.mem _ _⟩).val) hw.symm

/-- Compute the full private price in real cell 206. -/
def priceCmd : Cmd :=
  .seq (.op (.cast 206 4)) <|
  .seq (.op (.pred 207 202)) <|
  .seq (.op (.copyN 209 202)) <|
  scan 202 208 (.seq (.op (.pred 209 209)) termCmd)

/-- Cost of one complete depth scan. -/
def priceCost (M : ℕ) := 1+1+(1+1+(1+1+scanCost M (1+1+termCost M)))

lemma price_spec (h : Inputs A M s) {l : ℕ} (i : Fin b)
    (hl : s.nat 202 = l) (hi : s.nat 204 = i.val) (bl : l ≤ D.H.J+1) (y : X)
    (he : D.H.cell l (D.site i) = D.H.cell l y) :
    Exec p priceCmd s (priceCost M) (fun t ↦ Keep 206 s t ∧
      t.real 206 = D.price l y (D.label.symm i)) := by
  let I := fun (r : ℕ) (t : State) ↦ t.nat 209 = l-r ∧ t.nat 207 = l-1 ∧
    t.real 206 = -∑ q ∈ range r, D.summand i l q
  let u := s.tick.tick.putR 206 ↑(s.nat 4)
  let v := u.tick.tick.putN 207 (s.nat 202-1)
  let w := v.tick.tick.putN 209 (s.nat 202)
  have fw : Keep 206 s w := by
    refine ⟨fun a _ ha ↦ ?_,fun a _ ha ↦ ?_,rfl,rfl⟩
    · simp [w,v,u,State.tick,State.putN,State.putR,show a ≠ 207 by omega,show a ≠ 209 by omega]
    simp [w,v,u,State.tick,State.putN,State.putR,show a ≠ 206 by omega]
  refine Exec.seq (I := fun t ↦ t = u) (Exec.op rfl rfl rfl) ?_
  rintro _ rfl
  refine Exec.seq (I := fun t ↦ t = v) (Exec.op rfl rfl rfl) ?_
  rintro _ rfl
  refine Exec.seq (I := fun t ↦ t = w) (Exec.op rfl rfl rfl) ?_
  rintro _ rfl
  refine (scan_spec (d := 206) p I ((fw.get 202).trans hl)
    (bl.trans (Nat.le_of_succ_le h.high)) (by decide) (by decide) (by decide) ?_ ?_).post ?_
  · simp [I,u,v,w,State.tick,State.putN,State.putR,hl,h.zero]
  · rintro r hr t f e ⟨ez,ej,ea⟩
    have ft := fw.trans f
    let a := t.tick.tick.tick.tick.putN 209 (t.nat 209-1)
    have fa : Keep 209 t a := ((Keep.three _ _).trans (Keep.tick _ _)).trans
      (Keep.put _ _ _ le_rfl (by decide))
    refine Exec.seq (I := fun z ↦ z = a) (Exec.op rfl rfl rfl) ?_
    rintro _ rfl
    cases l with
    | zero => omega
    | succ j =>
      have hj := Nat.le_of_succ_le_succ bl
      have az : a.nat 209 = j-r := by simp [a,State.putN,ez]; omega
      have ga := ft.trans (fa.lower (by decide))
      refine (term_spec p (h.keep ga) i hj ⟨r,hr⟩ ((ga.get 202).trans hl)
        ((ga.get 204).trans hi) ((fa.get 207).trans ej) ((fa.get 208).trans e) az).post ?_
      rintro q ⟨g,nq,eq⟩
      refine ⟨(fa.lower (by decide)).trans g,(nq 208 (by decide) (by decide)).trans
        ((fa.get 208).trans e),?_,?_,?_⟩
      · simp [State.putN,State.tick,nq 209 (by decide) (by decide),az]
      · simp [State.putN,State.tick,nq 207 (by decide) (by decide),fa.get 207,ej]
      simp [State.putN,State.tick,eq,fa.getR 206,ea,sum_range_succ,Data.summand,hj,
        Nat.le_of_lt_succ hr]
      ring
  rintro t ⟨g,_,_,_,w'⟩
  exact ⟨fw.trans g,w'.trans (sum_price i l bl y he)⟩

end OnlineMetricMatching.RunningTime.RAM.TreeCommands
