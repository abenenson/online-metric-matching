module

public import OnlineMetricMatching.RunningTime.Commands.HeapAccess

/-!
# Composing write restrictions

Register and array write restrictions compose separately. The vector
rules specialize the indirect addressing proof to a zero row and
width and expose the loaded value to the next instruction.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM
open Finset Function

open Cmd Paths.Code
variable {k T : ℕ} {p : Ports k T} {L : Layout} {h g : Heap}
    {Q P : Heap → Prop} {c a b : Cmd} {A B D : ℕ}

structure Frame (h g : Heap) (regs arrays : ℕ → Prop) : Prop where
  n : ∀ j, ¬ regs j → g.n j = h.n j
  r : ∀ j, ¬ regs j → g.r j = h.r j
  N : ∀ j, ¬ arrays j → g.N j = h.N j
  R : ∀ j, ¬ arrays j → g.R j = h.R j

namespace Frame
variable {t : Heap} {u v w x : ℕ → Prop}

lemma refl (h : Heap) : Frame h h u v :=
  ⟨fun _ _ ↦ rfl,fun _ _ ↦ rfl,fun _ _ ↦ rfl,fun _ _ ↦ rfl⟩

lemma trans (f : Frame h g u v) (e : Frame g t u v) : Frame h t u v :=
  ⟨fun j hj ↦ (e.n j hj).trans (f.n j hj),fun j hj ↦ (e.r j hj).trans (f.r j hj),
   fun j hj ↦ (e.N j hj).trans (f.N j hj),fun j hj ↦ (e.R j hj).trans (f.R j hj)⟩

lemma widen (f : Frame h g u v) (hu : ∀ j, u j → w j) (hv : ∀ j, v j → x j) :
    Frame h g w x :=
  ⟨fun j hj ↦ f.n j (mt (hu j) hj),fun j hj ↦ f.r j (mt (hu j) hj),
    fun j hj ↦ f.N j (mt (hv j) hj),fun j hj ↦ f.R j (mt (hv j) hj)⟩

lemma set (f : Frame h g u v) {d : ℕ} (hd : u d) (y : ℕ) :
    Frame h (g.set d y) u v :=
  ⟨fun j hj ↦ (update_of_ne (show j ≠ d from fun he ↦ hj (he.symm ▸ hd)) _ _).trans (f.n j hj),f.r,f.N,f.R⟩

lemma real (f : Frame h g u v) {d : ℕ} (hd : u d) (y : ℝ) :
    Frame h (g.real d y) u v :=
  ⟨f.n,fun j hj ↦ (update_of_ne (show j ≠ d from fun he ↦ hj (he.symm ▸ hd)) _ _).trans (f.r j hj),f.N,f.R⟩

lemma put (f : Frame h g u v) {d : ℕ} (hd : v d) (i : ℕ) (y : ℕ) :
    Frame h (g.put d i y) u v :=
  ⟨f.n,f.r,fun j hj ↦ (update_of_ne (show j ≠ d from fun he ↦ hj (he.symm ▸ hd)) _ _).trans (f.N j hj),f.R⟩

lemma store (f : Frame h g u v) {d : ℕ} (hd : v d) (i : ℕ) (y : ℝ) :
    Frame h (g.store d i y) u v :=
  ⟨f.n,f.r,f.N,fun j hj ↦ (update_of_ne (show j ≠ d from fun he ↦ hj (he.symm ▸ hd)) _ _).trans (f.R j hj)⟩

end Frame

def eachTime (n B : ℕ) := 1+1+(1+n+n*(1+B+1))

lemma eachTime_mono {n m : ℕ} (h : n ≤ m) (h' : A ≤ B) : eachTime n A ≤ eachTime m B := by
  unfold eachTime
  exact Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_left h _)
    (Nat.mul_le_mul h (by omega))) _

variable {d j i x : ℕ}

structure VectorAt (L : Layout) (h : Heap) (j i x : ℕ) : Prop where
  live : L.active j
  base : h.n j = L.base j
  zero : h.n 4 = 0
  idx : h.n i = x
  lt : x < L.width

lemma VectorAt.access (a : VectorAt L h j i x) : Access L h j 4 4 i x :=
  ⟨a.live,a.base,by simp [a.zero,a.idx],by simp [a.zero],a.lt⟩

lemma Step.get (hd : d < 256) (hj : Reg j) (hi : Reg i)
    (a : VectorAt L h j i x) {y : ℕ} (hy : h.N j x = y) :
    Step p L (Paths.Code.get d j i) h L.charge (h.set d y) := by
  subst y
  exact Step.readN hd hj ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ hi a.access

lemma Step.put (hd : Reg d) (hj : Reg j) (hi : Reg i)
    (a : VectorAt L h j i x) {y : ℕ} (hy : h.n d = y) :
    Step p L (Paths.Code.put d j i) h L.charge (h.put j x y) := by
  subst y
  exact Step.writeN hd hj ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ hi a.access

lemma Step.getCost (hd : d < 256) (hj : Reg j) (hi : Reg i)
    (a : VectorAt L h j i x) {y : ℝ} (hy : h.R j x = y) :
    Step p L (Paths.Code.getCost d j i) h L.charge (h.real d y) := by
  subst y
  exact Step.readR hd hj ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ hi a.access

lemma Step.putCost (hd : d < 256) (hj : Reg j) (hi : Reg i)
    (a : VectorAt L h j i x) {y : ℝ} (hy : h.r d = y) :
    Step p L (Paths.Code.putCost d j i) h L.charge (h.store j x y) := by
  subst y
  exact Step.writeR hd hj ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ hi a.access

lemma Runs.eachBound {i m n : ℕ} (I : ℕ → Heap → Prop) (B : ℕ)
    (hi : Reg i) (hm : Reg m) (hne : m ≠ i)
    (hn : h.n m = n) (h0 : I 0 (h.set i 0))
    (body : ∀ j < n, ∀ r, I j r → Runs p L c r B
      (fun t ↦ I (j+1) (t.set i (t.n i + 1)))) (hq : ∀ r, I n r → Q r) :
    Runs p L (Paths.Code.each i m c) h (eachTime n B) Q :=
  (Runs.each I B hi.lt hi.ne hm.lt hm.ne hne hn h0 body).post hq

end OnlineMetricMatching.RunningTime.RAM
