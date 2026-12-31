module

public import OnlineMetricMatching.RunningTime.Commands.Footprint
public import OnlineMetricMatching.RunningTime.PathOperations

/-!
# Storage of augmenting paths

All copy labels are local to the matching call. Matrix rows represent
chronological assignments and columns are copy numbers. Both local
and global matching calls can use the same proof for arbitrary real
costs and disjoint buffers.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.Paths
open Finset Function

open RAM Cmd Code
variable {k T b n : ℕ} {p : Ports k T} {L : Layout} {h g t : Heap}
attribute [local simp] Heap.set Heap.put Heap.real Heap.store

def buffer (d : ℕ) := 34 ≤ d ∧ d ≤ 36 ∨ 38 ≤ d ∧ d ≤ 45

def temp (d : ℕ) := 48 ≤ d ∧ d ≤ 59

structure Env (L : Layout) (b n : ℕ) (h : Heap) : Prop where
  one : h.n 3 = 1
  zero : h.n 4 = 0
  copies : h.n 32 = b
  rows : h.n 33 = n
  count : n < b
  fits : b*b ≤ L.width
  active : ∀ d, buffer d → L.active d
  ptr : ∀ d, buffer d → h.n d = L.base d

namespace Env

variable {d i j u v : ℕ} {regs arrays : ℕ → Prop}

lemma move (e : Env L b n h) (f : Frame h t regs arrays) (hr : ∀ i, regs i → temp i) :
    Env L b n t := by
  have he (i : ℕ) (hi : i < 48) : t.n i = h.n i :=
    f.n i fun h' ↦ by have := hr i h'; unfold temp at this; omega
  refine ⟨(he _ (by decide)).trans e.one,(he _ (by decide)).trans e.zero,
    (he _ (by decide)).trans e.copies,(he _ (by decide)).trans e.rows,e.count,
    e.fits,e.active,fun d hd ↦ (he _ ?_).trans (e.ptr d hd)⟩
  unfold buffer at hd
  omega

lemma space (e : Env L b n h) : b ≤ L.width := by
  have := e.count
  exact (Nat.le_mul_of_pos_left b (by omega : 0 < b)).trans e.fits

lemma flat (e : Env L b n h) (hu : u < b) (hv : v < b) : u*b+v < L.width := by
  have m : (u+1)*b ≤ b*b := Nat.mul_le_mul_right b hu
  rw [Nat.succ_mul] at m
  exact lt_of_lt_of_le (Nat.add_lt_add_left hv _) (m.trans e.fits)

lemma vec (e : Env L b n h) (hd : buffer d) (hi : h.n i = u) (hu : u < b) :
    VectorAt L h d i u :=
  ⟨e.active _ hd,e.ptr _ hd,e.zero,hi,hu.trans_le e.space⟩

lemma mat (e : Env L b n h) (hd : buffer d) (hi : h.n i = u) (hj : h.n j = v)
    (hu : u < b) (hv : v < b) : Access L h d 32 i j (u*b+v) :=
  ⟨e.active _ hd,e.ptr _ hd,by rw [hi,hj,e.copies],by rw [hi]; exact hu.le.trans e.space,
    e.flat hu hv⟩

end Env

lemma bufReg {d : ℕ} (hd : buffer d) : Reg d := by unfold buffer at hd; constructor <;> omega

def Assigned (h : Heap) (d offset : ℕ) (a : Fin n → Fin b) :=
  ∀ i, h.N d (offset+i.rev.val) = (a i).val

def Stored (h : Heap) (d : ℕ) (a : Fin n → Fin b) := ∀ i, h.N d i.rev.val = (a i).val

lemma Stored.row {a : Fin n → Fin b} {d : ℕ} (ha : Stored h d a) : Assigned h d (0*b) a :=
  fun i ↦ by simpa using ha i

structure Costs (h : Heap) (C : Fin n → Fin b → ℝ) (w : Fin b → ℝ) : Prop where
  old : ∀ i j, h.R 34 (i.rev.val*b+j.val) = C i j
  new : ∀ j, h.R 34 (n*b+j.val) = w j

def copyTemp (j : ℕ) := j = 56 ∨ j = 59

structure Copied (h : Heap) (d off : ℕ) (a : Fin n → Fin b) (t : Heap) : Prop where
  frame : Frame h t copyTemp (· = d)
  value : Assigned t d off a
  other : ∀ i, (i < off ∨ off+n ≤ i) → t.N d i = h.N d i
  reals : t.R = h.R

lemma different_rows {i j u v : ℕ} (hu : u < b) (hv : v < b) (hne : i ≠ j) :
    i*b+v < j*b ∨ j*b+(u+1) ≤ i*b+v := by
  rcases lt_or_gt_of_ne hne with hl|hl
  · have hs := Nat.mul_le_mul_right b hl
    rw [Nat.succ_mul] at hs
    omega
  have hs := Nat.mul_le_mul_right b hl
  rw [Nat.succ_mul] at hs
  omega

lemma Copied.row {a : Fin n → Fin b} {d : ℕ} {i j : Fin b}
    (hc : Copied h d (j.val*b) a t) (hn : n < b) (hne : i ≠ j)
    {v : ℕ} (hv : v < b) : t.N d (i.val*b+v) = h.N d (i.val*b+v) := by
  apply hc.other
  have := different_rows hn hv (mt Fin.ext hne)
  omega

def rowTime (L : Layout) (n : ℕ) := eachTime n (1+L.charge+L.charge)

theorem copyRow_spec {src dst i j u v : ℕ} (e : Env L b n h)
    (hs : buffer src) (hd : buffer dst) (hne : src ≠ dst)
    (hi : Reg i) (hj : Reg j) (hi' : ¬ copyTemp i) (hj' : ¬ copyTemp j)
    (hx : h.n i = u) (hy : h.n j = v) (hu : u < b) (hv : v < b)
    {a : Fin n → Fin b} (ha : Assigned h src (u*b) a) :
    Runs p L (copyRow src i dst j) h (rowTime L n) (Copied h dst (v*b) a) := by
  let I := fun z r ↦ Frame h r copyTemp (· = dst) ∧ r.n 59 = z ∧ r.R = h.R ∧
    (∀ l : Fin n, l.rev.val < z → r.N dst (v*b+l.rev.val) = (a l).val) ∧
    ∀ l, (l < v*b ∨ v*b+z ≤ l) → r.N dst l = h.N dst l
  apply Runs.eachBound I _ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ (by decide) e.rows
  · exact ⟨(Frame.refl _).set (Or.inr rfl) _,by simp,rfl,by simp,fun _ _ ↦ rfl⟩
  · rintro z hz r ⟨f,hr,he,hw,ho⟩
    have er := e.move f (by unfold copyTemp temp; intros; omega)
    have hl := hz.trans e.count
    let l : Fin n := Fin.rev ⟨z,hz⟩
    have hf : r.N src (u*b+z) = (a l).val := by rw [f.N src hne]; simpa [l] using ha l
    have f' : Frame h (r.set 56 (r.N src (u*b+z))) copyTemp (· = dst) := f.set (Or.inl rfl) _
    have et := e.move f' (by unfold copyTemp temp; intros; omega)
    refine Step.seq (Step.readN (by decide) (bufReg hs) ⟨by decide,by decide⟩ hi ⟨by decide,by decide⟩
      (er.mat hs ((f.n i hi').trans hx) hr hu hl)) <|
      Step.done (Step.writeN ⟨by decide,by decide⟩ (bufReg hd) ⟨by decide,by decide⟩ hj ⟨by decide,by decide⟩
        (et.mat hd ((f'.n j hj').trans hy) (by simp [hr]) hv hl)) ?_
    refine ⟨(f'.put rfl _ _).set (Or.inr rfl) _,by simp [hr],he,?_,?_⟩
    · intro m hm
      simp only [Heap.set,Heap.put,update_self]
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hm) with hm|hm
      · have eq : m = l := Fin.rev_injective (by rw [show l = (⟨z,hz⟩ : Fin n).rev from rfl,Fin.rev_rev]; exact Fin.ext hm)
        rw [hm,update_self,hf,eq]
      rw [update_of_ne (by omega : v*b+m.rev.val ≠ v*b+z),hw m hm]
    intro m hm
    simp [show m ≠ v*b+z by omega,ho m (by omega)]
  rintro t ⟨f,_,he,hw,ho⟩
  exact ⟨f,fun i ↦ hw i i.rev.isLt,ho,he⟩

end OnlineMetricMatching.RunningTime.Paths
