module

public import OnlineMetricMatching.RunningTime.Policy.PolicyFrame

/-!
# Pointer arithmetic for service and advice

Form each row base from the policy scratch pointer and its stride.
The draw cube has side 256(k+1). Computing the offset of the private
tree block uses two integer products, and no integer conversion from
a price or distance.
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

def locate (d j : ℕ) := literal 12 j ;; mul d 12 9 ;; incBy d 31

def locationTime (k j : ℕ) :=
  7 + 2*j + j*(2+2*stride k) + 2*slot k 29 40 96

lemma locate_run (p : Ports k T) (s : State) (d j : ℕ)
    (hd : 12 ≠ d) (h9 : 9 ≠ d) (h31 : 31 ≠ d) :
    (locate d j).run p s =
      some (advance ((s.putN 12 j).putN d (s.nat 31 + j*s.nat 9))
        (7 + 2*j + j*(2+2*s.nat 9) + 2*s.nat 31)) := by
  rw [locate,Cmd.run,run_literal,Option.bind_some,Cmd.run,run_mul _ _ _ _ _ hd h9,
    Option.bind_some,run_incBy]
  simp [State.tick,State.putN,advance,h31]
  rw [Nat.add_comm (j*s.nat 9)]
  simp
  omega

def pointers :=
  locate 21 21 ;; locate 24 24 ;; locate 27 163 ;; locate 28 160 ;; locate 200 200 ;;
  op (.copyN 23 165) ;; mul 26 5 8 ;; mul 12 26 26 ;; mul 13 12 26 ;;
  literal 25 258 ;; incBy 25 13 ;; incBy 25 13

def pointersTime (k : ℕ) :=
  let d := RunningTime.Layout.stride k
  locationTime k 21 + locationTime k 24 + locationTime k 163 + locationTime k 160 +
    locationTime k 200 + 11 + 1 + (3+256*(2+2*(k+1))) + (3+d*(2+2*d)) +
    (3+d^2*(2+2*d)) + 517 + 2*(1+2*d^3)

structure Located (k : ℕ) (s t : State) : Prop where
  frame : ∀ i, (i < 12 ∨ 28 < i) → i ≠ 200 → t.nat i = s.nat i
  real : t.real = s.real
  draws : t.draws = s.draws
  remaining : t.remaining = s.remaining
  pointers : Pointers k t
  height : t.nat 23 = L k+1

lemma Located.safe (h : Located k s t) : Safe k s t :=
  ⟨fun _ _ hi ↦ h.frame _ (by unfold fixedCell at hi; omega) (by unfold fixedCell at hi; omega),
    fun _ _ ↦ congrFun h.real _,h.draws,h.remaining⟩

lemma pointers_spec (p : Ports k T) (s : State)
    (h5 : s.nat 5 = 256) (h8 : s.nat 8 = k+1) (h9 : s.nat 9 = stride k)
    (h31 : s.nat 31 = slot k 29 40 96) (h85 : s.nat 85 = slot k 29 40 85)
    (h88 : s.nat 88 = slot k 29 40 88) (h165 : s.nat 165 = L k+1) :
    Exec p pointers s (pointersTime k) (Located k s) := by
  simp (disch := decide) [Exec,pointers,Cmd.run,Op.apply,advance,State.putN,State.tick,
    locate_run,run_literal,run_mul,run_incBy,h5,h8,h9,h31,h165]
  refine ⟨?_,⟨?_,rfl,rfl,rfl,⟨?_,?_,?_,?_,?_,?_,?_,?_,rfl⟩,rfl⟩⟩
  · simp only [pointersTime,locationTime,RunningTime.Layout.stride]
    exact le_of_eq (by ring)
  · intro i hi he
    simp (disch := omega) only [Function.update_of_ne]
  · simpa using h85
  · simpa using h88
  all_goals simp [slot,stride,treeBase,RunningTime.Layout.stride]
  all_goals ring

theorem pointers_poly : Poly pointersTime := by
  have y := Poly.input.add (Poly.const 1)
  have w := y.pow 40
  have z := ((Poly.const 256).add (y.pow 29)).add ((Poly.const 96).mul w)
  have hp (j : ℕ) : Poly (fun k ↦ locationTime k j) :=
    ((Poly.const (7+2*j)).add ((Poly.const j).mul
      ((Poly.const 2).add ((Poly.const 2).mul w)))).add ((Poly.const 2).mul z)
  have hd := (Poly.const 256).mul y
  have cost (g : ℕ → ℕ) (hg : Poly g) (u : ℕ → ℕ) (hu : Poly u) :
      Poly (fun k ↦ 3 + g k * (2+2*u k)) :=
    (Poly.const 3).add (hg.mul ((Poly.const 2).add ((Poly.const 2).mul hu)))
  have m := ((((hp 21).add (hp 24)).add (hp 163)).add (hp 160)).add (hp 200)
  have n := ((m.add (Poly.const 11)).add (Poly.const 1)).add (cost _ (Poly.const 256) _ y)
  have r := (n.add (cost _ hd _ hd)).add (cost _ (hd.pow 2) _ hd)
  exact (r.add (Poly.const 517)).add
    ((Poly.const 2).mul ((Poly.const 1).add ((Poly.const 2).mul (hd.pow 3))))

end OnlineMetricMatching.RunningTime.RAM
