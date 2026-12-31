module

public import OnlineMetricMatching.RunningTime.GuideLoop.AugmentRows
public import OnlineMetricMatching.RunningTime.Commands.Capacity

/-!
# Register window for the guide call

`copyBlock` saves or restores both banks of a fixed register interval.
`install` loads the array pointers from the policy base and stride.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM.GuideLoop

open Cmd Function

variable {k T : ℕ} {p : Ports k T} {L : Layout} {h g : Heap}

/-- Copy a block of both banks, in increasing register order. -/
def copyBlock (a d : ℕ) : ℕ → Cmd
  | 0 => Paths.Code.nop
  | m+1 => seq (copyBlock a d m)
      (seq (op (.copyN (d+m) (a+m))) (op (.copyR (d+m) (a+m))))

structure Copied (h : Heap) (a d m : ℕ) (g : Heap) : Prop where
  frame : Frame h g (fun i ↦ d ≤ i ∧ i < d+m) (fun _ ↦ False)
  nat : ∀ i < m, g.n (d+i) = h.n (a+i)
  real : ∀ i < m, g.r (d+i) = h.r (a+i)

theorem copyBlock_spec {a d m : ℕ} (ha : 2 ≤ a) (hu : a+m ≤ 256) (hv : d+m ≤ 256)
    (apart : a+m ≤ d ∨ d+m ≤ a) :
    Runs p L (copyBlock a d m) h (1+4*m) (Copied h a d m) := by
  induction m with
  | zero =>
    exact Step.nop.done ⟨Frame.refl _,fun _ hi ↦ by omega,fun _ hi ↦ by omega⟩
  | succ m ih =>
    rw [copyBlock,show 1+4*(m+1) = 1+(1+4*m)+(1+1+1) by omega]
    apply (ih (by omega) (by omega) (by omega)).seq
    intro t q
    have ne : ¬(d ≤ a+m ∧ a+m < d+m) := by omega
    have f : Frame h t (fun i ↦ d ≤ i ∧ i < d+(m+1)) (fun _ ↦ False) :=
      q.frame.widen (by intros; omega) (fun _ z ↦ z)
    refine Step.seq (Step.copyN (by omega) ⟨by omega,by omega⟩)
      (Step.done (Step.copyR (by omega) (by omega)) ?_)
    have hd : d ≤ d+m ∧ d+m < d+(m+1) := by omega
    refine ⟨(f.set hd _).real hd _,?_,?_⟩
    · intro i hi
      by_cases e : i = m
      · simp [Heap.real,Heap.set,e,q.frame.n _ ne]
      simp [Heap.real,Heap.set,e,q.nat i (by omega)]
    intro i hi
    by_cases e : i = m
    · simp [Heap.real,Heap.set,e,q.frame.r _ ne]
    simp [Heap.real,Heap.set,e,q.real i (by omega)]

/-- The matrix and advice are external. The other pointers use their own slot numbers. -/
def bank (d : ℕ) := if d = 34 then 233 else if d = 47 then 21 else d

def place (d : ℕ) :=
  seq (literal 60 (bank d)) (seq (RAM.mul d 60 9) (incBy d 31))

def placeTime (A W : ℕ) := 1+(1+2*233)+(1+(3+233*(2+2*W))+(1+2*A))

private lemma place_spec {d A W : ℕ} (lo : 34 ≤ d) (hi : d < 48)
    (a : h.n 31 = A) (w : h.n 9 = W) :
    Step p L (place d) h (placeTime A W) ((h.set 60 (bank d)).set d (A + bank d*W)) := by
  intro s hs
  have hw := (hs.n 9 (by decide) (by decide)).trans w
  have ha := (hs.n 31 (by decide) (by decide)).trans a
  have hb : bank d ≤ 233 := by unfold bank; split_ifs <;> omega
  unfold Exec place
  rw [Cmd.run,run_literal,Option.bind_some,Cmd.run,run_mul _ _ _ _ _ (by omega) (by omega),
    Option.bind_some,run_incBy]
  simp only [advance,State.tick,State.putN,update_self,update_of_ne (by omega : 31 ≠ d),
    update_of_ne (by decide : (31 : ℕ) ≠ 60),update_of_ne (by decide : (9 : ℕ) ≠ 60),
    hw,ha]
  refine ⟨_,rfl,?_,?_⟩
  · have := Nat.mul_le_mul_right (2+2*W) hb
    dsimp only [placeTime]
    omega
  have rep := ((hs.set (by decide : 60 < 256) (bank d)).set (by omega : d < 256)
    (A + bank d*W))
  simp only [update_idem, Nat.add_comm (bank d*W) A]
  exact ⟨rep.n,rep.r,rep.N,rep.R,rep.keep,rep.rem,rep.draws⟩

def install : ℕ → Cmd
  | 0 => Paths.Code.nop
  | m+1 => seq (install m) (place (34+m))

def installTime (A W m : ℕ) := 1+m*(1+placeTime A W)

def changing (m i : ℕ) := i = 60 ∨ 34 ≤ i ∧ i < 34+m

structure Installed (h : Heap) (A W m : ℕ) (g : Heap) : Prop where
  frame : Frame h g (changing m) (fun _ ↦ False)
  ptr : ∀ d, 34 ≤ d → d < 34+m → g.n d = A + bank d*W

theorem install_spec {m A W : ℕ} (hm : m ≤ 14) (a : h.n 31 = A) (w : h.n 9 = W) :
    Runs p L (install m) h (installTime A W m) (Installed h A W m) := by
  induction m with
  | zero =>
    rw [installTime,Nat.zero_mul,Nat.add_zero,install]
    exact Step.nop.done ⟨Frame.refl _,fun _ _ _ ↦ by omega⟩
  | succ m ih =>
    rw [install,show installTime A W (m+1) = 1+installTime A W m+placeTime A W by
      unfold installTime; rw [Nat.succ_mul]; omega]
    apply (ih (by omega)).seq
    intro t q
    have f : Frame h t (changing (m+1)) (fun _ ↦ False) :=
      q.frame.widen (by unfold changing; intros; omega) (fun _ z ↦ z)
    refine Step.done (place_spec (d := 34+m) (by omega) (by omega)
      ((q.frame.n 31 (by unfold changing; omega)).trans a)
      ((q.frame.n 9 (by unfold changing; omega)).trans w)) ?_
    refine ⟨(f.set (Or.inl rfl) _).set (by unfold changing; omega) _,?_⟩
    intro d lo hi
    by_cases eq : d = 34+m
    · simp [Heap.set,eq]
    simp [Heap.set,eq,show d ≠ 60 by omega,q.ptr d lo (by omega)]

end OnlineMetricMatching.RunningTime.RAM.GuideLoop
