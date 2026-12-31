module

public import OnlineMetricMatching.RunningTime.Geometry.RowAccess

/-!
# Counting distinct sites in a copy scan

A scan over labels contributes only at first copies. Its sum is over
sites even if a site has many servers. The summand needs to be correct
only on first copies, which are precisely the rows built for later use.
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

def siteSum (d : ℕ) (a : Expr) (hd : 172 ≤ d := by decide) (hu : d+1 < 182 := by decide) :=
  let i := reg d (by omega)
  scan 81 d (reg (d+1) (by omega) + Expr.le i (getN 169 i) * a) (by decide) hd hu

lemma val_siteSum {d : ℕ} {hd hu} (h : Loaded D s) (hr : Ranked D s)
    (a : Expr) (F : X → ℝ)
    (term : ∀ y z, a.val (bindPair s d (D.rank y) z) = F y) :
    (siteSum d a hd hu).val s = ∑ y, F y := by
  let A := fun n ↦ Finset.univ.filter (fun y ↦ D.rank y < n)
  have ht : A (Fintype.card S) = univ := filter_true_of_mem fun y _ ↦ D.rank_lt y
  rw [← ht]
  refine scan_inv (hd := hd) (hu := hu) (hr := by decide) _ h.count (fun n z ↦ z = ∑ y ∈ A n, F y) (by simp [A]) ?_
  intro n hn z hz
  obtain ⟨i,rfl⟩ := D.atLabel hn
  have hb := h.bound d hd (by omega) (D.label i) z
  have hr' := val_getN (a := reg d (by omega)) hb.toSetup 169 (by simp)
    (hn.le.trans D.copies)
  rw [bind_nat,hr i] at hr'
  rw [val_add,val_mul,val_le,hr',val_reg,val_reg,bind_index,bind_acc]
  simp only [Nat.cast_le]
  have he (y : X) : D.rank y = D.label i → y = D.v i := by
    intro e
    obtain ⟨l,hl,hl'⟩ := D.rank_spec y
    exact hl.symm.trans (congrArg D.v (D.order.injective (Fin.ext (hl'.trans e))))
  by_cases eq : D.label i ≤ D.rank (D.v i)
  · have hh := le_antisymm (siteRank_le D.onto D.order i) eq
    change D.rank (D.v i) = D.label i at hh
    have ha : A (D.label i+1) = insert (D.v i) (A (D.label i)) := by
      ext y
      simp only [A,mem_filter,mem_univ,true_and,mem_insert]
      constructor
      · intro hy
        exact (Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hy)).imp_left (he y)
      rintro (rfl | hy) <;> omega
    have hn' : D.v i ∉ A (D.label i) := by simp [A,hh]
    have hv := term (D.v i) z
    rw [hh] at hv
    rw [ha,sum_insert hn',ite_eq_left eq,hv,one_mul,add_comm,hz]
  have ha : A (D.label i+1) = A (D.label i) := by
    ext y
    simp only [A,mem_filter,mem_univ,true_and]
    have hne : D.rank y ≠ D.label i := fun e ↦
      eq (by rw [← he y e,e])
    omega
  rw [ha,ite_eq_right eq,zero_mul,add_zero,hz]

def flag (p : Prop) : ℝ := if p then 1 else 0

lemma val_siteCount {d : ℕ} {hd hu} (h : Loaded D s) (hr : Ranked D s)
    (a : Expr) (A : Finset X)
    (term : ∀ y z, a.val (bindPair s d (D.rank y) z) = flag (y ∈ A)) :
    (siteSum d a hd hu).val s = A.card := by
  rw [val_siteSum h hr a (fun y ↦ flag (y ∈ A)) term]
  have e := sum_filter (s := univ) (p := fun y ↦ y ∈ A) (f := fun _ ↦ (1:ℝ))
  refine Eq.trans ?_ (Eq.trans e.symm (by simp))
  apply sum_congr rfl
  intro y _
  by_cases hy : y ∈ A <;> simp [flag,hy]

lemma flag_and (P Q : Prop) : flag P * flag Q = flag (P ∧ Q) := by
  by_cases hp : P <;> simp [flag,hp]

lemma flag_not (P : Prop) : 1 - flag P = flag (¬ P) := by
  by_cases hp : P <;> simp [flag,hp]

omit [MetricSpace X] [Fintype X] in
lemma flag_pos {A : Finset X} : flag (1 ≤ (A.card : ℝ)) = flag A.Nonempty := by
  have e : 1 ≤ (A.card : ℝ) ↔ A.Nonempty := by
    rw [← card_pos]
    exact_mod_cast (show 1 ≤ A.card ↔ 0 < A.card from Iff.rfl)
  rw [e]

lemma val_test (a b : Expr) (s : State) :
    (Expr.le a b).val s = flag (a.val s ≤ b.val s) := by simp [flag]

def equals (a b : Expr) := Expr.le a b * Expr.le b a

lemma val_equals (a b : Expr) (s : State) : (equals a b).val s = flag (a.val s = b.val s) := by
  rw [equals,val_mul,val_test,val_test,flag_and,← le_antisymm_iff]

end OnlineMetricMatching.RunningTime.RAM.Geometry
