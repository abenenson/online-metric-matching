module

public import OnlineMetricMatching.RunningTime.GeometryScales
public import OnlineMetricMatching.RunningTime.Commands.Arrays
public import OnlineMetricMatching.RunningTime.Commands.Polynomial

/-!
# Scalar calculations for geometry tables

The geometry scans keep local variables in real cells 172 through 181.
An expression uses a stack starting at 182. Its specification preserves
the entire table, the enclosing loop variables and earlier stack entries.
Every operation has a clock bound independent of its real operands.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM.Geometry

open Cmd Function Real
local infixr:60 " ;; " => Cmd.seq
variable {k T : ℕ}

def stride (k : ℕ) := (k+1)^40

lemma stride_poly : Poly stride := Poly.pow 40 (Poly.input.add (Poly.const 1))

/-- Layout at the entrance to the table scans. -/
structure Setup (k : ℕ) (s : State) : Prop where
  zero : s.nat 4 = 0
  one : s.nat 3 = 1
  width : s.nat 9 = stride k
  limit : s.nat 169 = stride k
  base : s.nat 31 = 256 + (k+1)^29 + 96 * stride k
  metric : s.nat 87 = 256 + (k+1)^29 + 87 * stride k

structure Keeps (j : ℕ) (s t : State) : Prop where
  nat : ∀ i, i < 166 ∨ 169 ≤ i → t.nat i = s.nat i
  real : ∀ i, i < 170 ∨ (172 ≤ i ∧ i < j) ∨ 200 ≤ i → t.real i = s.real i
  draws : t.draws = s.draws
  quota : t.remaining = s.remaining

variable {s t v : State} {i j : ℕ}

lemma Keeps.refl (j : ℕ) (s : State) : Keeps j s s :=
  ⟨fun _ _ ↦ rfl,fun _ _ ↦ rfl,rfl,rfl⟩

lemma Keeps.tick (j : ℕ) (s : State) : Keeps j s s.tick := ⟨fun _ _ ↦ rfl,fun _ _ ↦ rfl,rfl,rfl⟩

lemma Keeps.trans (h : Keeps j s t) (g : Keeps j t v) : Keeps j s v :=
  ⟨fun i hi ↦ (g.nat i hi).trans (h.nat i hi),fun i hi ↦ (g.real i hi).trans (h.real i hi),
    g.draws.trans h.draws,g.quota.trans h.quota⟩

lemma Keeps.mono (h : Keeps j s t) (hi : i ≤ j) : Keeps i s t :=
  ⟨h.nat,fun l hl ↦ h.real l (by omega),h.draws,h.quota⟩

lemma Keeps.setup (h : Keeps j s t) (a : Setup k s) : Setup k t :=
  ⟨(h.nat 4 (by decide)).trans a.zero,(h.nat 3 (by decide)).trans a.one,(h.nat 9 (by decide)).trans a.width,
   (h.nat 169 (by decide)).trans a.limit,(h.nat 31 (by decide)).trans a.base,
   (h.nat 87 (by decide)).trans a.metric⟩

lemma Keeps.write (s : State) (j : ℕ) (x : ℝ) (hj : 172 ≤ j) (hu : j < 200) :
    Keeps j s (s.putR j x) :=
  ⟨fun _ _ ↦ rfl,fun _ _ ↦ update_of_ne (by omega) _ _,rfl,rfl⟩

/-- A scalar expression has the same denotation in any state agreeing on
its inputs. Scratch depth starts at j and must fit below register 200. -/
structure Expr where
  val : State → ℝ
  code : ℕ → Cmd
  size : ℕ
  cost : ℕ → ℕ
  cost_poly : Poly cost
  stable : ∀ {s t}, Keeps 182 s t → val t = val s
  spec : ∀ {k T} (p : Ports k T) (s : State) (j : ℕ), Setup k s → 182 ≤ j →
    j + size < 200 → Exec p (code j) s (cost k) (fun t ↦ Keeps j s t ∧ t.real j = val s)

namespace Expr

def fixed (d : ℕ) : Expr where
  val _ := d
  code j := literal 166 d ;; op (.cast j 166)
  size := 0
  cost _ := 3+2*d
  cost_poly := Poly.const _
  stable _ := rfl
  spec p s j _ hj hu := by
    simp [Exec,Cmd.run,run_literal,Op.apply,State.tick,State.putN,State.putR,advance]
    exact ⟨by omega,⟨fun _ _ ↦ update_of_ne (by omega) _ _,fun _ _ ↦ update_of_ne (by omega) _ _,rfl,rfl⟩⟩

def reg (a : ℕ) (ha : a < 170 ∨ 172 ≤ a ∧ a < 182 := by decide) : Expr where
  val s := s.real a
  code j := op (.copyR j a)
  size := 0
  cost _ := 1
  cost_poly := Poly.const _
  stable h := h.real a (by omega)
  spec _ s j _ hj hu :=
    ⟨_,rfl,le_rfl,(Keeps.tick j s).trans (Keeps.write s.tick j _ (by omega) hu),update_self ..⟩

def nat (a : ℕ) (ha : a < 166 := by decide) : Expr where
  val s := s.nat a
  code j := op (.cast j a)
  size := 0
  cost _ := 1
  cost_poly := Poly.const _
  stable h := congrArg Nat.cast (h.nat a (Or.inl ha))
  spec _ s j _ hj hu :=
    ⟨_,rfl,le_rfl,(Keeps.tick j s).trans (Keeps.write s.tick j _ (by omega) hu),update_self ..⟩

structure PairOp where
  eval : ℝ → ℝ → ℝ
  cmd : ℕ → Cmd
  run : ∀ {k T} (p : Ports k T) (s : State) (j : ℕ), Setup k s → 182 ≤ j → j < 200 →
    Exec p (cmd j) s 12 (fun t ↦ Keeps j s t ∧ t.real j = eval (s.real j) (s.real (j+1)))

def pair (op : PairOp) (a b : Expr) : Expr where
  val s := op.eval (a.val s) (b.val s)
  code j := a.code j ;; b.code (j+1) ;; op.cmd j
  size := max a.size (1+b.size)
  cost k := 1+a.cost k+(1+b.cost k+12)
  cost_poly := ((Poly.const 1).add a.cost_poly).add
    (((Poly.const 1).add b.cost_poly).add (Poly.const 12))
  stable h := congrArg₂ op.eval (a.stable h) (b.stable h)
  spec p s j hs hj hu := by
    refine Exec.seq (a.spec p s.tick j ((Keeps.tick j s).setup hs) hj (by omega)) ?_
    rintro r ⟨hr,ha⟩
    refine Exec.seq (b.spec p r.tick (j+1) ((Keeps.tick j r).setup (hr.setup ((Keeps.tick j s).setup hs))) (by omega) (by omega)) ?_
    rintro t ⟨ht,hb⟩
    refine (op.run p t j ?_ hj (by omega)).post ?_
    · exact ht.setup ((Keeps.tick j r).setup (hr.setup ((Keeps.tick j s).setup hs)))
    rintro u ⟨hu,he⟩
    have h₁ := (Keeps.tick j s).trans hr
    have h₂ := (Keeps.tick (j+1) r).trans ht
    refine ⟨(h₁.trans (h₂.mono (by omega))).trans hu,?_⟩
    rw [he,hb,h₂.real j (by omega),b.stable ((h₁.trans (Keeps.tick j r)).mono hj),ha,
      a.stable (Keeps.tick _ s)]

def addPair : PairOp where
  eval := (· + ·)
  cmd j := op (.add j j (j+1))
  run _ s j _ hj hu :=
    ⟨_,rfl,Nat.add_le_add_left (by decide) _,
      (Keeps.tick j s).trans (Keeps.write s.tick j _ (by omega) hu),update_self ..⟩

instance : Add Expr := ⟨pair addPair⟩

def subPair : PairOp where
  eval := (· - ·)
  cmd j := op (.sub j j (j+1))
  run _ s j _ hj hu :=
    ⟨_,rfl,Nat.add_le_add_left (by decide) _,
      (Keeps.tick j s).trans (Keeps.write s.tick j _ (by omega) hu),update_self ..⟩

instance : Sub Expr := ⟨pair subPair⟩

def mulPair : PairOp where
  eval := (· * ·)
  cmd j := op (.mul j j (j+1))
  run _ s j _ hj hu :=
    ⟨_,rfl,Nat.add_le_add_left (by decide) _,
      (Keeps.tick j s).trans (Keeps.write s.tick j _ (by omega) hu),update_self ..⟩

instance : Mul Expr := ⟨pair mulPair⟩

def testPair : PairOp where
  eval a b := if a ≤ b then 1 else 0
  cmd j := branch (.realLE j (j+1)) (op (.cast j 3)) (op (.cast j 4))
  run p s j hs hj hu := by
    simp [Exec,Cmd.run,Test.holds,Op.apply,State.tick,State.putR,hs.one,hs.zero]
    split <;> simp <;>
      exact ⟨fun _ _ ↦ rfl,fun _ _ ↦ update_of_ne (by omega) _ _,rfl,rfl⟩

def le (x y : Expr) := pair testPair x y

structure Unary where
  eval : State → ℝ → ℝ
  stable : ∀ {s t}, Keeps 182 s t → ∀ x, eval t x = eval s x
  cmd : ℕ → Cmd
  time : ℕ → ℕ
  time_poly : Poly time
  run : ∀ {k T} (p : Ports k T) (s : State) (j : ℕ), Setup k s → 182 ≤ j → j < 200 →
    Exec p (cmd j) s (time k) (fun t ↦ Keeps j s t ∧ t.real j = eval s (s.real j))

end Expr

namespace Expr

def map (g : Unary) (a : Expr) : Expr where
  val s := g.eval s (a.val s)
  code j := a.code j ;; g.cmd j
  size := a.size
  cost k := 1+a.cost k+g.time k
  cost_poly := ((Poly.const 1).add a.cost_poly).add g.time_poly
  stable h := by rw [a.stable h,g.stable h]
  spec p s j hs hj hu := by
    refine Exec.seq (a.spec p s.tick j ((Keeps.tick j s).setup hs) hj hu) ?_
    rintro r ⟨hr,ha⟩
    have h := (Keeps.tick j s).trans hr
    refine (g.run p r j (h.setup hs) hj (by omega)).post ?_
    rintro t ⟨ht,hb⟩
    exact ⟨h.trans ht,by rw [hb,ha,g.stable (h.mono hj),a.stable (Keeps.tick _ s)]⟩

def expo : Unary where
  eval _ := exp
  stable _ _ := rfl
  cmd j := op (.exp j j)
  time _ := 1
  time_poly := Poly.const _
  run _ s j _ hj hu :=
    ⟨_,rfl,le_rfl,(Keeps.tick j s).trans (Keeps.write s.tick j _ (by omega) hu),update_self ..⟩

def ln : Unary where
  eval _ x := if 0 < x then log x else 0
  stable _ _ := rfl
  cmd j := op (.cast 170 4) ;; branch (.realLE j 170) (op (.cast j 4)) (op (.log j j))
  time _ := 4
  time_poly := Poly.const _
  run p s j hs hj hu := by
    have h : j ≠ 170 := by omega
    by_cases hp : 0 < s.real j
    · simp [Exec,Cmd.run,Test.holds,Op.apply,State.tick,State.putR,hs.zero,h,hp,hp.not_ge]
      refine ⟨fun _ _ ↦ rfl,?_,rfl,rfl⟩
      intro i hi
      simp [show i ≠ j by omega,show i ≠ 170 by omega]
    simp [Exec,Cmd.run,Test.holds,Op.apply,State.tick,State.putR,hs.zero,h,hp,not_lt.mp hp]
    refine ⟨fun _ _ ↦ rfl,?_,rfl,rfl⟩
    intro i hi
    simp [show i ≠ j by omega,show i ≠ 170 by omega]

def clip (s : State) (x : ℝ) := min (s.nat 9) ⌈x⌉₊

def ceil : Unary where
  eval s x := clip s x
  stable h x := by simp [clip,h.nat 9 (by decide)]
  cmd j := op (.copyR 170 j) ;; roundUp 166 ;; op (.copyR j 171)
  time k := 9 + 5*stride k
  time_poly := (Poly.const 9).add ((Poly.const 5).mul stride_poly)
  run p s j hs hj hu := by
    unfold Exec
    rw [Cmd.run,Cmd.run,Op.apply,Option.bind_some,Cmd.run,run_roundUp _ _ _ (by decide),
      Option.bind_some,Cmd.run,Op.apply]
    refine ⟨_,rfl,?_,?_,?_⟩
    · simp only [advance,State.tick,State.putR,State.putN,hs.limit]; omega
    · refine ⟨fun i hi ↦ ?_,?_,rfl,rfl⟩
      · exact update_of_ne (by omega) _ _
      intro i hi
      simp (disch := omega) only [State.tick,advance,State.putR,State.putN,update_of_ne]
    simp only [State.putR,State.tick,advance,update_self,State.putN,hs.limit,hs.width,clip]

def divide : PairOp where
  eval := (· / ·)
  cmd j :=
    op (.cast 170 4) ;;
    branch (.realLE (j+1) 170)
      (branch (.realLE 170 (j+1)) (op (.cast j 4)) (op (.div j j (j+1))))
      (op (.div j j (j+1)))
  run p s j hs hj hu := by
    rcases lt_trichotomy (s.real (j+1)) 0 with h|h|h
    · simp [Exec,Cmd.run,Test.holds,Op.apply,State.tick,State.putR,hs.zero,
        show j ≠ 170 by omega, show j+1 ≠ 170 by omega,h.le,h.not_ge,h.ne]
      refine ⟨fun _ _ ↦ rfl,?_,rfl,rfl⟩
      intro i hi
      simp (disch := omega) only [update_of_ne]
    · simp [Exec,Cmd.run,Test.holds,Op.apply,State.tick,State.putR,hs.zero,
        show j+1 ≠ 170 by omega,h]
      refine ⟨fun _ _ ↦ rfl,?_,rfl,rfl⟩
      intro i hi
      simp (disch := omega) only [update_of_ne]
    simp [Exec,Cmd.run,Test.holds,Op.apply,State.tick,State.putR,hs.zero,
      show j ≠ 170 by omega,show j+1 ≠ 170 by omega,h.not_ge,h.ne']
    refine ⟨fun _ _ ↦ rfl,?_,rfl,rfl⟩
    intro i hi
    simp (disch := omega) only [update_of_ne]

instance : Div Expr := ⟨pair divide⟩

end Expr

end OnlineMetricMatching.RunningTime.RAM.Geometry
