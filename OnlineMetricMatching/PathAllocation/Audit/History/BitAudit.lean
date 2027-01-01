module

public import OnlineMetricMatching.PathAllocation.Audit.History.BitTrace
public import OnlineMetricMatching.RunningTime.Commands.HeapExecution
public import OnlineMetricMatching.RunningTime.Commands.Footprint

/-!
# Checked heap execution

`Spec.Exec` retains the ordinary execution guarantee and adds an audit of the
actual path up to an absolute clock limit. `Spec.Runs` and `Spec.Step` use the
same heap representation as the ordinary cost rules. Plain commands can reuse
existing execution proofs without inspecting their intermediate heaps.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.BitAudit

open RunningTime RunningTime.RAM BitTrace

/-- Instructions covered by the uniform preservation rule. -/
def Plain : Op → Prop
  | .mul .. | .div .. | .log .. | .exp .. => False
  | _ => True

instance (o : Op) : Decidable (Plain o) := by
  cases o <;> unfold Plain <;> infer_instance

/-- Closed programs have a structural plainness check, including both branch arms. -/
instance decidablePlainOps : (c : Cmd) → Decidable (AllOps Plain c)
  | .op o => inferInstanceAs (Decidable (Plain o))
  | .seq a b | .branch _ a b =>
    let _ := decidablePlainOps a
    let _ := decidablePlainOps b
    inferInstanceAs (Decidable (AllOps Plain a ∧ AllOps Plain b))
  | .loop _ a => decidablePlainOps a

variable {k T : ℕ} {p : Ports k T}

/-- The clock limit is absolute. The invariant is required at entry to the audit
and is propagated through dispatch ticks and successful plain operations. -/
structure Spec (p : Ports k T) where
  M : ℕ
  I : State → Prop
  P : Check
  tick : ∀ s, I s → I s.tick
  plain : ∀ (o : Op) (s t : State), Plain o → o.apply p s.tick = some t →
    t.ticks ≤ M → I s → P o s t ∧ I t

namespace Spec

/-- Check every instruction of a successful run within the clock limit. -/
def Audit (C : Spec p) (c : Cmd) (s : State) : Prop :=
  ∀ t, c.run p s = some t → t.ticks ≤ C.M → C.I s → Trace C.P p c s t ∧ C.I t

/-- The ordinary time and postcondition guarantee holds unconditionally. -/
def Exec (C : Spec p) (c : Cmd) (s : State) (B : ℕ) (Q : State → Prop) : Prop :=
  RAM.Exec p c s B Q ∧ C.Audit c s

/-- A checked command with a heap postcondition, for every representing state. -/
def Runs (C : Spec p) (L : Layout) (c : Cmd) (h : Heap) (B : ℕ) (Q : Heap → Prop) : Prop :=
  ∀ s, Rep L h s → C.Exec c s B (fun t ↦ ∃ g, Rep L g t ∧ Q g)

/-- A checked command with a specified output heap. -/
def Step (C : Spec p) (L : Layout) (c : Cmd) (h : Heap) (B : ℕ) (g : Heap) : Prop :=
  ∀ s, Rep L h s → C.Exec c s B (Rep L g)

variable {C : Spec p} {a b c : Cmd} {s t : State} {A B : ℕ}

/-- The sole local obligation for a special instruction at a given state. -/
theorem Audit.op {o : Op}
    (step : ∀ t, o.apply p s.tick = some t → t.ticks ≤ C.M → C.I s → C.P o s t ∧ C.I t) :
    C.Audit (.op o) s := by
  intro t he ht hi
  obtain ⟨hp, hu⟩ := step t he ht hi
  exact ⟨.op he hp, hu⟩

/-- Uniformly audit any successful execution of syntactically plain code. -/
theorem Audit.of_plain (hall : AllOps Plain c) : C.Audit c s := by
  intro t he ht hi
  exact (Trace.of_allOps he hall).transfer_le hi ht C.tick
    fun o u v hv ho hu hn ↦ C.plain o u v ho hv hn hu

/-- The suffix of a successful sequence bounds the intermediate clock. -/
theorem Audit.seq (ha : C.Audit a s.tick)
    (hb : ∀ r, a.run p s.tick = some r → C.Audit b r) : C.Audit (.seq a b) s := by
  intro t he ht hi
  rw [Cmd.run, Option.bind_eq_some_iff] at he
  obtain ⟨r, hr, hv⟩ := he
  have hm := (Trace.trivial hv).tick_mono.trans ht
  obtain ⟨ta, ir⟩ := ha r hr hm (C.tick s hi)
  obtain ⟨tb, it⟩ := hb r hr t hv ht ir
  exact ⟨.seq ta tb, it⟩

namespace Exec

variable {I Q : State → Prop}

/-- Recover the original execution theorem with the same budget. -/
theorem forget (h : C.Exec c s B Q) : RAM.Exec p c s B Q := h.1

/-- Reuse any ordinary proof for plain code. -/
theorem of_plain (h : RAM.Exec p c s B Q) (hall : AllOps Plain c) : C.Exec c s B Q :=
  ⟨h, Audit.of_plain hall⟩

/-- Determinism identifies the ordinary postcondition at the audited endpoint. -/
theorem result (h : C.Exec c s B Q) (he : c.run p s = some t) : Q t := by
  obtain ⟨u, hu, _, hq⟩ := h.forget
  exact Option.some.inj (hu.symm.trans he) ▸ hq

theorem mono (h : C.Exec c s A I) (hle : A ≤ B) (hi : ∀ r, I r → Q r) :
    C.Exec c s B Q := ⟨h.forget.mono hle hi, h.2⟩

theorem weaken (h : C.Exec c s A Q) (hle : A ≤ B) : C.Exec c s B Q :=
  ⟨h.forget.weaken hle, h.2⟩

theorem post (h : C.Exec c s A I) (hi : ∀ r, I r → Q r) : C.Exec c s A Q :=
  ⟨h.forget.post hi, h.2⟩

theorem frame (h : C.Exec c s A Q) (hf : ∀ r, c.run p s = some r → I r) :
    C.Exec c s A (fun r ↦ Q r ∧ I r) := ⟨h.forget.frame hf, h.2⟩

/-- Compose using the postcondition at the intermediate state of this run. -/
theorem seq (ha : C.Exec a s.tick A I) (hb : ∀ r, I r → C.Exec b r B Q) :
    C.Exec (.seq a b) s (1+A+B) Q :=
  ⟨RAM.Exec.seq ha.forget (fun r hi ↦ (hb r hi).forget),
    Audit.seq ha.2 fun r hr ↦ (hb r (ha.result hr)).2⟩

/-- Only the selected arm must supply an audit. -/
theorem branch {test : Test} (ha : test.holds s → C.Exec a s.tick A Q)
    (hb : ¬test.holds s → C.Exec b s.tick A Q) : C.Exec (.branch test a b) s (1+A) Q := by
  refine ⟨RAM.Exec.branch (fun h ↦ (ha h).forget) (fun h ↦ (hb h).forget), ?_⟩
  intro t he ht hi
  rw [Cmd.run] at he
  split at he
  · rename_i h
    obtain ⟨ta, it⟩ := (ha h).2 t he ht (C.tick s hi)
    exact ⟨.yes h ta, it⟩
  · rename_i h
    obtain ⟨tb, it⟩ := (hb h).2 t he ht (C.tick s hi)
    exact ⟨.no h tb, it⟩

open Finset in
/-- Propagate the loop invariant and the audit invariant on the same prefix states. -/
theorem loop {reg n : ℕ} (J : ℕ → State → Prop) (f : ℕ → ℕ)
    (h : s.nat reg = n) (init : J 0 s.tick)
    (body : ∀ i < n, ∀ r, J i r → C.Exec c r.tick (f i) (J (i+1))) :
    C.Exec (.loop reg c) s (1+n+∑ i ∈ range n, f i) (J n) := by
  refine ⟨RAM.Exec.loop J f h init (fun i hi r hr ↦ (body i hi r hr).forget), ?_⟩
  intro t he ht hi
  subst n
  suffices Trace C.P p (.loop reg c) s t ∧ J (s.nat reg) t ∧ C.I t from
    ⟨this.1, this.2.2⟩
  apply Trace.loop_of_run he (fun i r ↦ J i r ∧ C.I r) ⟨init, C.tick s hi⟩
  rintro i hit u v _ ⟨hu, iu⟩ hv hm
  have e := body i hit u hu
  obtain ⟨tr, iv⟩ := e.2 v hv (hm.trans ht) (C.tick u iu)
  exact ⟨tr, e.result hv, iv⟩

theorem loop_const {reg n : ℕ} (J : ℕ → State → Prop) (B : ℕ)
    (h : s.nat reg = n) (init : J 0 s.tick)
    (body : ∀ i < n, ∀ r, J i r → C.Exec c r.tick B (J (i+1))) :
    C.Exec (.loop reg c) s (1+n+n*B) (J n) := by
  simpa using loop J (fun _ ↦ B) h init body

end Exec

variable {L : Layout} {h g : Heap} {Q P : Heap → Prop}

/-- Lift a heap proof using a separate audit on representing states. -/
theorem Runs.of_audit (run : RAM.Runs p L c h B Q)
    (audit : ∀ s, Rep L h s → C.Audit c s) : C.Runs L c h B Q :=
  fun s hs ↦ ⟨run s hs, audit s hs⟩

/-- Lift a fixed-output heap proof using a separate audit. -/
theorem Step.of_audit (run : RAM.Step p L c h B g)
    (audit : ∀ s, Rep L h s → C.Audit c s) : C.Step L c h B g :=
  fun s hs ↦ ⟨run s hs, audit s hs⟩

/-- Reuse an ordinary heap proof for any plain command. -/
theorem Runs.of_plain (run : RAM.Runs p L c h B Q) (hall : AllOps Plain c) :
    C.Runs L c h B Q := Runs.of_audit run fun _ _ ↦ Audit.of_plain hall

/-- Reuse an ordinary fixed-output proof for any plain command. -/
theorem Step.of_plain (run : RAM.Step p L c h B g) (hall : AllOps Plain c) :
    C.Step L c h B g := Step.of_audit run fun _ _ ↦ Audit.of_plain hall

/-- Reuse the functional proof of a special operation. Its preservation proof
can use the representation of the input heap, including the actual operands. -/
theorem Step.of_op {o : Op} (run : RAM.Step p L (.op o) h B g)
    (step : ∀ s, Rep L h s → ∀ t, o.apply p s.tick = some t → t.ticks ≤ C.M →
      C.I s → C.P o s t ∧ C.I t) : C.Step L (.op o) h B g :=
  Step.of_audit run fun s hs ↦ Audit.op (step s hs)

theorem Runs.forget (ha : C.Runs L c h B Q) : RAM.Runs p L c h B Q :=
  fun s hs ↦ (ha s hs).forget

theorem Step.forget (ha : C.Step L c h B g) : RAM.Step p L c h B g :=
  fun s hs ↦ (ha s hs).forget

theorem Runs.mono (ha : C.Runs L c h A P) (hle : A ≤ B) (hq : ∀ t, P t → Q t) :
    C.Runs L c h B Q :=
  Runs.of_audit (ha.forget.mono hle hq) fun s hs ↦ (ha s hs).2

theorem Runs.post (ha : C.Runs L c h A P) (hq : ∀ t, P t → Q t) :
    C.Runs L c h A Q := ha.mono le_rfl hq

theorem Runs.weaken (ha : C.Runs L c h A Q) (hle : A ≤ B) : C.Runs L c h B Q :=
  ha.mono hle fun _ hx ↦ hx

theorem Step.weaken (ha : C.Step L c h A g) (hle : A ≤ B) : C.Step L c h B g :=
  fun s hs ↦ (ha s hs).weaken hle

theorem Runs.seq (ha : C.Runs L a h A P) (hb : ∀ t, P t → C.Runs L b t B Q) :
    C.Runs L (.seq a b) h (1+A+B) Q := by
  intro s hs
  apply Exec.seq (ha s.tick hs.tick)
  rintro r ⟨u, hu, hp⟩
  exact hb u hp r hu

theorem Step.seq (ha : C.Step L a h A g) (hb : C.Runs L b g B Q) :
    C.Runs L (.seq a b) h (1+A+B) Q :=
  fun s hs ↦ Exec.seq (ha s.tick hs.tick) hb

theorem Step.done (ha : C.Step L a h A g) (hq : Q g) : C.Runs L a h A Q :=
  fun s hs ↦ (ha s hs).post fun _ ht ↦ ⟨g, ht, hq⟩

theorem Step.more {h' : Heap} (ha : C.Step L a h A g) (hb : C.Step L b g B h') :
    C.Step L (.seq a b) h (1+A+B) h' :=
  fun s hs ↦ Exec.seq (ha s.tick hs.tick) hb

/-- The captured count and the heap postcondition are those of the ordinary loop. -/
theorem Runs.loop {i n : ℕ} (I : ℕ → Heap → Prop) (B : ℕ)
    (hi : i < 256) (hi' : i ≠ 1) (hn : h.n i = n) (h0 : I 0 h)
    (body : ∀ j < n, ∀ r, I j r → C.Runs L c r B (I (j+1))) :
    C.Runs L (.loop i c) h (1+n+n*B) (I n) := by
  intro s hs
  apply Exec.loop_const (fun j t ↦ ∃ g, Rep L g t ∧ I j g) B
    ((hs.n i hi hi').trans hn) ⟨h, hs.tick, h0⟩
  rintro j hj t ⟨r, hr, hp⟩
  exact body j hj r hp _ hr.tick

/-- Audit initialization, loop dispatches and the counter increments as well as the body. -/
theorem Runs.each {i m n : ℕ} (I : ℕ → Heap → Prop) (B : ℕ)
    (hi : i < 256) (hi' : i ≠ 1) (hm : m < 256) (hm' : m ≠ 1) (hne : m ≠ i)
    (hn : h.n m = n) (h0 : I 0 (h.set i 0))
    (body : ∀ j < n, ∀ r, I j r → C.Runs L c r B
      (fun t ↦ I (j+1) (t.set i (t.n i + 1)))) :
    C.Runs L (Paths.Code.each i m c) h (1+1+(1+n+n*(1+B+1))) (I n) := by
  apply Step.seq (Step.of_plain (RAM.Step.zero hi) True.intro)
  apply Runs.loop I _ hm hm' (by simp [Heap.set, hne, hn]) h0
  intro j hj r hr
  apply (body j hj r hr).seq
  intro t ht
  exact Step.done (Step.of_plain (RAM.Step.succ hi ⟨hi, hi'⟩) True.intro) ht

/-- The bounded counter rule with the same final projection and cost as `RAM.Runs.eachBound`. -/
theorem Runs.eachBound {i m n : ℕ} (I : ℕ → Heap → Prop) (B : ℕ)
    (hi : Reg i) (hm : Reg m) (hne : m ≠ i)
    (hn : h.n m = n) (h0 : I 0 (h.set i 0))
    (body : ∀ j < n, ∀ r, I j r → C.Runs L c r B
      (fun t ↦ I (j+1) (t.set i (t.n i + 1)))) (hq : ∀ r, I n r → Q r) :
    C.Runs L (Paths.Code.each i m c) h (eachTime n B) Q :=
  (Runs.each I B hi.lt hi.ne hm.lt hm.ne hne hn h0 body).post hq

theorem Runs.branch {test : Test} {H : Prop}
    (ht : ∀ s, Rep L h s → (test.holds s ↔ H))
    (ha : H → C.Runs L a h B Q) (hb : ¬H → C.Runs L b h B Q) :
    C.Runs L (.branch test a b) h (1+B) Q := by
  intro s hs
  exact Exec.branch (fun hp ↦ ha ((ht s hs).mp hp) _ hs.tick)
    (fun hp ↦ hb (mt (ht s hs).mpr hp) _ hs.tick)

theorem Runs.ifN {i j : ℕ} (hi : i < 256) (hi' : i ≠ 1) (hj : j < 256) (hj' : j ≠ 1)
    (ha : h.n i ≤ h.n j → C.Runs L a h B Q) (hb : ¬h.n i ≤ h.n j → C.Runs L b h B Q) :
    C.Runs L (.branch (.natLE i j) a b) h (1+B) Q :=
  Runs.branch (fun _ hs ↦ by rw [Test.holds, hs.n _ hi hi', hs.n _ hj hj']) ha hb

theorem Runs.ifR {i j : ℕ} (hi : i < 256) (hj : j < 256)
    (ha : h.r i ≤ h.r j → C.Runs L a h B Q) (hb : ¬h.r i ≤ h.r j → C.Runs L b h B Q) :
    C.Runs L (.branch (.realLE i j) a b) h (1+B) Q :=
  Runs.branch (fun _ hs ↦ by rw [Test.holds, hs.r _ hi, hs.r _ hj]) ha hb

theorem Step.nop : C.Step L Paths.Code.nop h 1 h :=
  Step.of_plain RAM.Step.nop True.intro

namespace Step

variable {d j w r i x : ℕ}

/-- Address multiplication is implemented by natural counter loops. -/
private theorem address_plain (j w r i : ℕ) : AllOps Plain (RAM.address j w r i) := by
  repeat' constructor

theorem readN (hd : d < 256) (hj : Reg j) (hw : Reg w)
    (hr : Reg r) (hc : Reg i) (a : Access L h j w r i x) :
    C.Step L (RAM.readN d j w r i) h L.charge
      (h.set d (h.N j x)) :=
  of_plain (RAM.Step.readN hd hj hw hr hc a) ⟨address_plain j w r i, True.intro⟩

theorem readR (hd : d < 256) (hj : Reg j) (hw : Reg w)
    (hr : Reg r) (hc : Reg i) (a : Access L h j w r i x) :
    C.Step L (RAM.readR d j w r i) h L.charge
      (h.real d (h.R j x)) :=
  of_plain (RAM.Step.readR hd hj hw hr hc a) ⟨address_plain j w r i, True.intro⟩

theorem writeN (hd : Reg d) (hj : Reg j) (hw : Reg w)
    (hr : Reg r) (hc : Reg i) (a : Access L h j w r i x) :
    C.Step L (RAM.writeN d j w r i) h L.charge
      (h.put j x (h.n d)) :=
  of_plain (RAM.Step.writeN hd hj hw hr hc a) ⟨address_plain j w r i, True.intro⟩

theorem writeR (hd : d < 256) (hj : Reg j) (hw : Reg w)
    (hr : Reg r) (hc : Reg i) (a : Access L h j w r i x) :
    C.Step L (RAM.writeR d j w r i) h L.charge
      (h.store j x (h.r d)) :=
  of_plain (RAM.Step.writeR hd hj hw hr hc a) ⟨address_plain j w r i, True.intro⟩

theorem zero (hd : d < 256) :
    C.Step L (.op (.zero d)) h 1 (h.set d 0) :=
  of_plain (RAM.Step.zero hd) True.intro

theorem copyN (hd : d < 256) (hj : Reg j) :
    C.Step L (.op (.copyN d j)) h 1 (h.set d (h.n j)) :=
  of_plain (RAM.Step.copyN hd hj) True.intro

theorem succ (hd : d < 256) (hj : Reg j) :
    C.Step L (.op (.succ d j)) h 1 (h.set d (h.n j + 1)) :=
  of_plain (RAM.Step.succ hd hj) True.intro

theorem cast (hd : d < 256) (hj : Reg j) :
    C.Step L (.op (.cast d j)) h 1 (h.real d (h.n j)) :=
  of_plain (RAM.Step.cast hd hj) True.intro

theorem copyR (hd : d < 256) (hj : j < 256) :
    C.Step L (.op (.copyR d j)) h 1 (h.real d (h.r j)) :=
  of_plain (RAM.Step.copyR hd hj) True.intro

theorem add (hd : d < 256) (hj : j < 256) (hw : w < 256) :
    C.Step L (.op (.add d j w)) h 1 (h.real d (h.r j + h.r w)) :=
  of_plain (RAM.Step.add hd hj hw) True.intro

theorem sub (hd : d < 256) (hj : j < 256) (hw : w < 256) :
    C.Step L (.op (.sub d j w)) h 1 (h.real d (h.r j - h.r w)) :=
  of_plain (RAM.Step.sub hd hj hw) True.intro

theorem get (hd : d < 256) (hj : Reg j) (hi : Reg i)
    (a : VectorAt L h j i x) {y : ℕ} (hy : h.N j x = y) :
    C.Step L (Paths.Code.get d j i) h L.charge (h.set d y) :=
  of_plain (RAM.Step.get hd hj hi a hy) ⟨address_plain j 4 4 i, True.intro⟩

theorem put (hd : Reg d) (hj : Reg j) (hi : Reg i)
    (a : VectorAt L h j i x) {y : ℕ} (hy : h.n d = y) :
    C.Step L (Paths.Code.put d j i) h L.charge (h.put j x y) :=
  of_plain (RAM.Step.put hd hj hi a hy) ⟨address_plain j 4 4 i, True.intro⟩

theorem getCost (hd : d < 256) (hj : Reg j) (hi : Reg i)
    (a : VectorAt L h j i x) {y : ℝ} (hy : h.R j x = y) :
    C.Step L (Paths.Code.getCost d j i) h L.charge (h.real d y) :=
  of_plain (RAM.Step.getCost hd hj hi a hy) ⟨address_plain j 4 4 i, True.intro⟩

theorem putCost (hd : d < 256) (hj : Reg j) (hi : Reg i)
    (a : VectorAt L h j i x) {y : ℝ} (hy : h.r d = y) :
    C.Step L (Paths.Code.putCost d j i) h L.charge (h.store j x y) :=
  of_plain (RAM.Step.putCost hd hj hi a hy) ⟨address_plain j 4 4 i, True.intro⟩

/-- The multiplication audit only has to handle the known real product. -/
theorem mul (hd : d < 256) (hj : j < 256) (hw : w < 256)
    (check : ∀ s, Rep L h s → s.ticks + 1 ≤ C.M → C.I s →
      let t := s.tick.putR d (h.r j * h.r w)
      C.P (.mul d j w) s t ∧ C.I t) :
    C.Step L (.op (.mul d j w)) h 1 (h.real d (h.r j * h.r w)) := by
  apply of_op (RAM.Step.mul hd hj hw)
  intro s hs t he ht hi
  rw [Op.apply, hs.tick.r j hj, hs.tick.r w hw] at he
  cases Option.some.inj he
  exact check s hs ht hi

/-- Use the existing nonzero proof to expose the exact quotient to the audit. -/
theorem div (hd : d < 256) (hj : j < 256) (hw : w < 256) (hne : h.r w ≠ 0)
    (check : ∀ s, Rep L h s → s.ticks + 1 ≤ C.M → C.I s →
      let t := s.tick.putR d (h.r j / h.r w)
      C.P (.div d j w) s t ∧ C.I t) :
    C.Step L (.op (.div d j w)) h 1 (h.real d (h.r j / h.r w)) := by
  apply of_op (RAM.Step.div hd hj hw hne)
  intro s hs t he ht hi
  rw [Op.apply, hs.tick.r j hj, hs.tick.r w hw, ite_eq_right hne] at he
  cases Option.some.inj he
  exact check s hs ht hi

end Step

end Spec

end OnlineMetricMatching.PathAllocation.BitAudit
