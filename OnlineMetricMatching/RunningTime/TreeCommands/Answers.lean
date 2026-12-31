module

public import OnlineMetricMatching.RunningTime.TreeCommands.Redirected
public import Mathlib.Data.Fin.Rev

/-!
# Chronological output storage

The mathematical rule lists the newest request first. Reversing the
indices makes an extension append one answer and preserve every
previous entry. The output vector lies below both the identifiers
and the mutable tree matrix.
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

variable {ds : Fin n → Route.Data b} {m : ℕ}

/-- Newest-first sequence of redirected sites for the first m chronological rows. -/
def prefixSites (D : Data X S b T) (ds : Fin n → Route.Data b) (hm : m ≤ n) (i : Fin m) :=
  D.site (ds (Fin.castLE hm i.rev)).result

lemma prefix_next (D : Data X S b T) (ds : Fin n → Route.Data b) (hm : m < n) :
    prefixSites D ds hm =
      push (D.site (ds ⟨m,hm⟩).result) (prefixSites D ds hm.le) := by
  funext i
  cases i using Fin.cases with
  | zero =>
    rw [push,Fin.cons_zero,prefixSites]
    rfl
  | succ i =>
    rw [push,Fin.cons_succ,prefixSites,prefixSites,Fin.rev_succ]
    rfl

/-- The answer vector starts at base and is in chronological order. -/
def Answers (D : Data X S b T) (x : Fin m → X) (hm : m ≤ Fintype.card S)
    (base : ℕ) (s : State) :=
  ∀ i : Fin m, s.nat (base+i.val) = (D.f (D.rule.run x hm i.rev)).val

lemma Answers.next {x : Fin m → X} {hm : m+1 ≤ Fintype.card S} {base : ℕ}
    (w : Answers D x (Nat.le_of_succ_le hm) base s)
    (old : ∀ j < m, t.nat (base+j) = s.nat (base+j))
    (ans : t.nat (base+m) = (D.f (D.rule.run (push y x) hm 0)).val) :
    Answers D (push y x) hm base t := by
  intro i
  cases i using Fin.lastCases with
  | last => simpa using ans
  | cast i =>
    rw [Fin.rev_castSucc,Fin.val_castSucc,old _ i.isLt,w]
    have e := congrFun (D.rule.past x y hm) i.rev
    rw [show D.rule.run (push y x) hm i.rev.succ = _ from e]

/-- Store the selected label and advance the chronological row index. -/
def emit : Cmd := .seq (writeN 22 88 4 4 12) (.op (.succ 12 12))
/-- Cost of appending one answer. -/
def emitCost (M : ℕ) := 1+access M+1

lemma emit_spec (lo : 256 ≤ s.nat 88) (hi : s.nat 88 ≤ M) (hz : s.nat 4 = 0)
    (hr : s.nat 12 = m) (hm : m ≤ M) :
    Exec p emit s (emitCost M) (fun t ↦ Light (s.nat 88+m) s t ∧
      t.nat 12 = m+1 ∧ t.nat (s.nat 88+m) = s.nat 22) := by
  have ht := access_le hi (hz.le.trans (Nat.zero_le M)) (hz.le.trans (Nat.zero_le M))
    (hr.le.trans hm)
  have e : index s.tick 88 4 4 12 = s.nat 88+m := by simp [index,State.tick,hr,hz]
  refine Exec.seq (I := fun t ↦ t = advance
    ((s.tick.putN 1 (index s.tick 88 4 4 12)).putN (index s.tick 88 4 4 12) (s.nat 22))
    (addressTicks s 88 4 4 12 + 2))
    ⟨_,run_writeN p s.tick (by decide) (by decide) (by decide) (by decide)
      22 (by decide),Nat.add_le_add_left ht _,rfl⟩ ?_
  rintro _ rfl
  rw [e]
  unfold Exec
  simp only [Cmd.run,Op.apply,Option.some.injEq,exists_eq_left']
  refine ⟨le_rfl,⟨?_,rfl,rfl,rfl⟩,?_,?_⟩
  · intro i h hi
    unfold safe at h
    simp [advance,State.tick,State.putN,hi,h.1,show i ≠ 12 by omega]
  · simp [advance,State.tick,State.putN,show 12 ≠ s.nat 88+m by omega,hr]
  simp [State.putN,State.tick,advance,show s.nat 88+m ≠ 12 by omega]

lemma Preserves.weaken (g : Preserves D 0 s t) (n : ℕ) : Preserves D n s t :=
  ⟨fun i e h _ f ↦ g.nat i e h (by omega) f,g.real,g.draws,g.remaining⟩

/-- The completed prefix, memory frame and answers after m iterations. -/
structure Done (A : Table D) (M : ℕ) (ds : Fin n → Route.Data b) (s : State)
    (m : ℕ) (t : State) : Prop where
  length : m ≤ n
  cap : m ≤ Fintype.card S
  kept : Preserves D n s t
  ready : Ready A M t
  row : t.nat 12 = m
  bits : Stored D (prefixSites D ds length) t
  answers : Answers D (prefixSites D ds length) cap (s.nat 88) t

/-- Read, redirect, serve and record one chronological request. -/
def rowCmd : Cmd := .seq redirected emit
/-- Worst-case ticks for a single row. -/
def rowCost (M : ℕ) := 1+redirectedCost M+emitCost M

lemma row_spec (rr : Routing (b := b) p M) (h : Batch A M ds s)
    (hm : m < n) (w : Done A M ds s m t) :
    Exec p rowCmd t.tick (rowCost M) (Done A M ds s (m+1)) := by
  let i : Fin n := ⟨m,hm⟩
  have hb := h.ready.baseBit
  have lo := h.high
  have ft := (Light.tick t).simple (Light.tick _)
  have gt := w.kept.trans (ft.outer (.inl rfl)) lo hb
  have cap : m+1 ≤ Fintype.card S := hm.trans_le h.feasible
  refine Exec.seq (redirected_spec p rr h i gt w.row
    (ft.ready w.ready (.inl rfl) (by have := w.ready.base; omega)) w.bits cap) ?_
  rintro v ⟨f,ev,rv,bv,ans⟩
  have gv := gt.trans (f.weaken n) lo hb
  have ve := gv.get lo hb 88
  have vlo : 256 ≤ v.nat 88 := lo.trans ve.ge
  refine (emit_spec p vlo (ve.le.trans h.out) rv.zero ev (hm.le.trans h.len)).post ?_
  rintro q ⟨g,eq,aq⟩
  have hv := gv.get lo hb 200
  have h₁ : v.nat 88+m < v.nat 24 := by
    have := (h.advice i).bases 24 (by decide)
    rw [ve,gv.get lo hb 24]
    omega
  have h₂ : v.nat 88+m < v.nat 200 := by rw [ve,hv]; have := h.room; omega
  have h₃ : v.nat 88+m = 1 ∨ 230 ≤ v.nat 88+m := .inr (by omega)
  refine ⟨hm,cap,gv.trans (g.outer (.inr ⟨by omega,by omega⟩)) lo hb,
    g.ready rv h₃ h₁,eq,?_,?_⟩
  · rw [prefix_next D ds hm]
    exact g.stored rv bv h₃ h₂
  rw [prefix_next D ds hm]
  apply Answers.next w.answers
  · intro j hj
    have ht := w.kept.get lo hb 200
    have := h.room
    have ei : i.val = m := rfl
    rw [g.nat _ (by unfold safe; omega) (by omega),
      f.nat _ (by unfold safe; omega) (.inr (by omega)) (by simp; omega) (.inl ?_)]
    · rfl
    change s.nat 88+j < t.nat 200
    omega
  rw [ve] at aq
  exact aq.trans ans

end OnlineMetricMatching.RunningTime.RAM.TreeCommands
