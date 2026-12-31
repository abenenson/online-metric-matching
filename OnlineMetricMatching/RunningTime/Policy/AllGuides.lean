module

public import OnlineMetricMatching.RunningTime.Policy.OneGuide

/-!
# All local guides on one tape

The number of guide iterations comes from the computed period and
height. The loop uses one-based guide numbers and leaves its completed
rows in chronological order. At each iteration the matrix and matching
storage can be reused without affecting any earlier answer.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM

open Finset Function Cmd SegmentGuides
open Tree.Plan (clamp)
open Scales (L Space levels)
open scoped Classical

local infixr:60 " ;; " => Cmd.seq

open Competition Offers TreeCommands
variable {X S : Type} [MetricSpace X] [Fintype X] [Fintype S] {k T n : ℕ}

open Doubling (slot LocalInput PolicyFrame)
open Geometry (addr stride)
variable {s t r : State}

def nextGuide := op (.succ 230 230) ;; oneGuide
def allGuides := op (.zero 230) ;; loop 163 nextGuide
def allTime (k : ℕ) := 3+(256*(k+1)+1)*(3+oneTime k)

lemma all_poly : Poly allTime := by
  have ht := ((Poly.const 1).add guideMatrixTicks_poly).add optimizeGuide_poly
  have he := ((Poly.const 256).mul (Poly.input.add (Poly.const 1))).add (Poly.const 1)
  exact (Poly.const 3).add (he.mul ((Poly.const 3).add ht))

lemma changeCount (s : State) (v : ℕ) (k : ℕ) :
    Retains k s (s.putN 230 v) := by
  refine ⟨⟨?_,fun _ _ ↦ rfl,rfl,rfl⟩,?_,fun _ _ ↦ rfl⟩
  · intro i _ hi
    unfold fixedCell at hi
    simp [State.putN,show i ≠ 230 by omega]
  · intro i hi
    have := Geometry.addr_large k 33 0
    have := Geometry.addr_large k 169 0
    unfold live at hi
    simp [State.putN,show i ≠ 230 by omega]

lemma Retains.tick (s : State) : Retains k s s.tick :=
  ⟨Safe.tick s,fun _ _ ↦ rfl,fun _ _ ↦ rfl⟩

namespace Job

variable (A : Job k T X S) (ω : Tape T) (x : Fin n → X) (h : n ≤ Fintype.card S)

structure Done (s : State) (i : ℕ) (t : State) : Prop where
  safe : Safe k s t
  board : Board A ω x t
  index : t.nat 230 = i
  advice : ∀ j ∈ guides k, j ≤ i → ∀ l : Fin n,
    t.nat (addr k 30 0 + j*Fintype.card S + l.val) = (A.advice ω x h j l).val

variable {A x h}

lemma run_next (p : Ports k T) (i : ℕ) (hi : i < 1+⌈(L k : ℝ)/m k⌉₊)
    (a : Done A p.tape x h s i r) :
    Exec p nextGuide r.tick (2+oneTime k) (Done A p.tape x h s (i+1)) := by
  let j : ↥(guides k) := ⟨i+1,mem_Icc.mpr ⟨by omega,hi⟩⟩
  let u := r.tick.tick.tick.putN 230 (r.tick.tick.tick.nat 230+1)
  have eu : u.nat 230 = j.val := by simp [u,j,State.tick,State.putN,a.index]
  have g : Retains k r u :=
    (Retains.tick r).trans ((Retains.tick _).trans ((Retains.tick _).trans
      (changeCount r.tick.tick.tick (r.tick.tick.tick.nat 230+1) k)))
  obtain ⟨t,ht,tt,f,y⟩ := run_one j p (a.board.keep h g) h eu
  have e := g.trans f.retains
  refine ⟨t,?_,?_,a.safe.trans e.toSafe,a.board.keep h e,f.control.trans eu,?_⟩
  · rw [nextGuide,Cmd.run,Cmd.run,Op.apply,Option.bind_some]
    exact ht
  · simp only [u,State.putN,State.tick] at tt ⊢
    omega
  · intro l hl le i'
    rcases le.eq_or_lt with he|he
    · subst l
      exact y i'
    have hp := a.advice l hl (Nat.le_of_lt_succ he) i'
    rw [f.earlier (show l < j.val from he) (i'.isLt.trans_le h)]
    have := Geometry.addr_large k 30 0
    exact (update_of_ne (show addr k 30 0+l*Fintype.card S+i'.val ≠ 230 by omega) _ _).trans hp

lemma run_all (p : Ports k T) (b : A.Board p.tape x s) (hn : n ≤ Fintype.card S) :
    Exec p allGuides s (allTime k) (fun t ↦ Safe k s t ∧ A.Board p.tape x t ∧
      A.Answers p.tape x hn t) := by
  let r := s.tick.tick.putN 230 0
  let m' := 1+⌈(L k : ℝ)/m k⌉₊
  have g := (Retains.tick s).trans ((Retains.tick s.tick).trans
    ((changeCount s.tick.tick 0 k).trans (Retains.tick r)))
  have d : A.Done p.tape x hn s 0 r.tick := by
    refine ⟨g.toSafe,b.keep hn g,by simp [r,State.tick,State.putN],?_⟩
    intro l hl he
    have := (mem_Icc.mp hl).1
    omega
  have e : r.nat 163 = m' := d.board.turns
  obtain ⟨t,ht,tt,a⟩ := Exec.loop_const (p := p) (s := r) (reg := 163) (c := nextGuide)
    (A.Done p.tape x hn s) (2+oneTime k) e d (fun i hi _ z ↦ run_next p i hi z)
  refine ⟨t,?_,?_,a.safe,a.board,?_⟩
  · rw [allGuides,Cmd.run,Cmd.run,Op.apply,Option.bind_some]
    exact ht
  · have he := (scales_le A.space.positive).2.2.2.2
    have hl : m' ≤ 256*(k+1)+1 := by unfold m'; unfold scaleLimit at he; omega
    have := Nat.mul_le_mul_right (3+oneTime k) hl
    simp only [r,State.putN,State.tick,allTime] at tt ⊢
    rw [Nat.mul_add m' 3] at this
    rw [Nat.mul_add m' 2] at tt
    omega
  · intro j hj i
    have he := slot_eq k 21 0
    rw [Nat.add_zero] at he
    rw [a.board.pointers.advice,he]
    exact a.advice j hj (mem_Icc.mp hj).2 i

end Job

end OnlineMetricMatching.RunningTime.RAM
