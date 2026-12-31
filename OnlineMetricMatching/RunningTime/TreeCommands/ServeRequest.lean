module

public import OnlineMetricMatching.RunningTime.TreeCommands.UpdateRow

/-!
# Private tree initialization and online service

Use `init_spec` once per component and `serve_spec` once per redirected
arrival. The occupied bits describe exactly the ranked tree policy on
the prefix. The memory and tick bounds hold for every tape.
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

lemma root_bit (hu : D.H.Node (D.H.J+1) univ) (i : Fin b) :
    D.bit x (D.H.J+1) i ↔
      D.label.symm i ∈ (occupy D.e D.w D.ω _ le_rfl _ hu).val n x := by
  rw [D.bit_at _ _ _ le_rfl i rfl]
  unfold Data.node
  generalize_proofs _ h
  revert h
  rw [D.H.top]
  intro
  rfl

lemma answer {a : ℕ} (h : Gain D x y (D.H.J+1) a) (hn : n+1 ≤ Fintype.card S) :
    a = (D.f ((ranked D.e D.v D.rank D.ω).run (push y x) hn 0)).val := by
  have hu : D.H.Node (D.H.J+1) univ := ⟨y,D.H.top y⟩
  let q := occupy D.e D.w D.ω _ le_rfl _ hu
  let i := (q.gain x y hn).choose
  have he := (q.gain x y hn).choose_spec
  have h₁ := h (D.label i)
  rw [root_bit hu,root_bit hu,Equiv.symm_apply_apply] at h₁
  have hm : i ∈ q.val (n+1) (push y x) := by rw [he.2]; exact mem_insert_self _ _
  have ha := (h₁.mp hm).resolve_right he.1
  unfold ranked relabel policy
  simp only [dite_eq_left hu,Function.comp_apply]
  change a = (D.label (q.assign (push y x) hn 0)).val
  rw [Process.assign_push]
  simpa [push,i] using ha

/-- Process the request from its singleton leaf through the root. -/
def sweep : Cmd :=
  .seq (.op (.succ 201 23)) <|
  .seq (.op (.zero 202)) <|
  .loop 201 (.seq update (.op (.succ 202 202)))

/-- Bound for all rows processed at one arrival. -/
def sweepCost (M : ℕ) := 1+1+(1+1+(1+M+M*(1+updateCost M+1)))

/-- At height l, lower rows and the previous gain agree with the new prefix. -/
structure Progress (D : Data X S b T) (M : ℕ) (x : Fin n → X) (y : X)
    (s : State) (l : ℕ) (t : State) : Prop where
  frame : Frame D s t
  counter : t.nat 202 = l
  rows : Rows D M x y l t
  last : ∀ j, l = j+1 → Gain D x y j (t.nat 203)

lemma sweep_spec (h : Ready A M s) (w : Stored D x s) (r : Fin b)
    (hr : s.nat 20 = r.val) :
    Exec p sweep s (sweepCost M) (fun t ↦ Frame D s t ∧ Stored D (push (D.site r) x) t ∧
      Gain D x (D.site r) (D.H.J+1) (t.nat 203)) := by
  let v := s.tick.tick.putN 201 (s.nat 23+1)
  let u := v.tick.tick.putN 202 0
  have fg : Keep 201 s u := by
    refine ⟨fun a _ h₁ ↦ ?_,fun _ _ _ ↦ rfl,rfl,rfl⟩
    simp [u,v,State.tick,State.putN,show a ≠ 201 by omega,show a ≠ 202 by omega]
  have eu : u.nat 201 = D.H.J+2 := by simp [u,v,State.tick,State.putN,h.height]
  have w₀ : Rows D M x (D.site r) 0 s :=
    ⟨h.baseBit,h.topBit,fun j hj i ↦ by simpa using w j hj i⟩
  refine Exec.seq (I := fun t ↦ t = v) (Exec.op rfl rfl rfl) ?_
  rintro _ rfl
  refine Exec.seq (I := fun t ↦ t = u) (Exec.op rfl rfl rfl) ?_
  rintro _ rfl
  refine (Exec.loop_const (Progress D M x (D.site r) s) (1+updateCost M+1) eu ?_ ?_).mono ?_ ?_
  · have f := fg.trans (Keep.tick _ _)
    exact ⟨f.frame D,by simp [u,State.tick,State.putN],w₀.keep f,by simp⟩
  · intro j hj t g
    have ft := (Keep.tick t 201).trans (Keep.tick _ _)
    have gt := g.frame.trans (ft.frame D) h.baseBit
    refine Exec.seq (update_spec p (h.frame gt) (g.rows.keep ft) r g.counter
      (Nat.le_of_lt_succ hj) ((gt.get h.baseBit 20).trans hr) rfl) ?_
    rintro q ⟨fq,eq,wq,gq⟩
    have f := gt.trans fq h.baseBit
    have kq := (Keep.tick q 201).trans (Keep.put _ 202 (q.nat 202+1) (by decide) (by decide))
    refine Exec.op (t := q.tick.putN 202 (q.nat 202+1)) rfl rfl
      ⟨f.trans (kq.frame D) h.baseBit,by simp [State.putN,eq],wq.keep kq,?_⟩
    intro a ea
    rw [Nat.succ.inj ea.symm]
    simpa [State.tick,State.putN] using gq
  · have := h.high
    have := Nat.mul_le_mul_right (1+updateCost M+1) h.high
    omega
  intro t g
  refine ⟨g.frame,?_,g.last _ rfl⟩
  intro j hj i
  rw [g.rows.bits j hj i,ite_eq_left (by omega)]

/-- Apply one redirected request and emit its local copy label in natural register 22. -/
def serve : Cmd := .seq sweep (.op (.copyN 22 203))

/-- One arrival including the transfer into the output register. -/
def serveCost (M : ℕ) := 1+sweepCost M+1

/-- Exact simulation and tick bound, including ties and endpoint draws. -/
theorem serve_spec (h : Ready A M s) (w : Stored D x s) (r : Fin b)
    (hr : s.nat 20 = r.val) (hn : n+1 ≤ Fintype.card S) :
    Exec p serve s (serveCost M) (fun t ↦ Frame D s t ∧ Ready A M t ∧
      Stored D (push (D.site r) x) t ∧
      t.nat 22 = (D.f ((ranked D.e D.v D.rank D.ω).run (push (D.site r) x) hn 0)).val) := by
  have fs := (Keep.tick s 201).frame D
  refine Exec.seq (sweep_spec p (h.frame fs) (x := x) (s := s.tick) w r hr) ?_
  rintro t ⟨f,wt,g⟩
  have ft := fs.trans f h.baseBit
  have fo : Frame D s (t.tick.putN 22 (t.nat 203)) :=
    ⟨fun i hi e a b ↦ (Function.update_of_ne e _ _).trans (ft.nat i hi e a b),
      ft.real,ft.draws,ft.remaining⟩
  refine Exec.op (t := t.tick.putN 22 (t.nat 203)) rfl rfl
    ⟨fo,h.frame fo,?_,by simp [State.putN,answer g hn]⟩
  intro j hj i
  have hb := (h.frame ft).baseBit
  simpa [State.putN,State.tick,show t.nat 200+j*b+i.val ≠ 22 by omega] using wt j hj i

end OnlineMetricMatching.RunningTime.RAM.TreeCommands
