module

public import OnlineMetricMatching.RunningTime.PathCommands.Owners

/-!
# Invariants of the two residual tables

Each label occupies three parallel buffers. An absent label requires
only a zero flag. Reachable labels include an entire assignment row,
which is also the row used during the next-copy scan. A sweep replaces
one label at a time and preserves every other row.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.Paths
open Finset Function

open RAM Cmd Code
variable {k T b n : ℕ} {p : Ports k T} {L : Layout} {h g t : Heap}
attribute [local simp] Heap.set Heap.put Heap.real Heap.store

def region (d j : ℕ) := d ≤ j ∧ j ≤ d+2
def inside (j : ℕ) := 50 ≤ j ∧ j ≤ 59 ∧ j ≠ 55
def sweep (j : ℕ) := j = 49 ∨ inside j

def LabelAt (h : Heap) (d : ℕ) (s : Fin b) : Option (Label n b) → Prop
  | none => h.N d s.val = 0
  | some e => h.N d s.val = 1 ∧ h.R d s.val = e.key ∧ h.N (d+1) s.val = e.data.1.val ∧
      Assigned h (d+2) (s.val*b) e.data.2

def Choice (h : Heap) (flag d : ℕ) (s : Fin b) : Option (Label n b) → Prop
  | none => h.n flag = 0
  | some e => h.n flag = 1 ∧ h.r 49 = e.key ∧ h.n 58 = e.data.1.val ∧
      Assigned h (d+2) (s.val*b) e.data.2

def Full (h : Heap) (d : ℕ) (D : Table n b) := ∀ i, LabelAt h d i (D.get i)

structure Same (h t : Heap) (d : ℕ) (s : Fin b) : Prop where
  flag : t.N d s.val = h.N d s.val
  key : t.R d s.val = h.R d s.val
  fresh : t.N (d+1) s.val = h.N (d+1) s.val
  row : ∀ j < b, t.N (d+2) (s.val*b+j) = h.N (d+2) (s.val*b+j)

variable {d : ℕ} {s : Fin b} {q : Option (Label n b)}

lemma Same.trans (f : Same h g d s) (e : Same g t d s) : Same h t d s :=
  ⟨e.flag.trans f.flag,e.key.trans f.key,e.fresh.trans f.fresh,
    fun j hj ↦ (e.row j hj).trans (f.row j hj)⟩

lemma LabelAt.move (a : LabelAt h d s q) (f : Same h t d s) (hn : n < b) :
    LabelAt t d s q := by
  cases q with
  | none => exact f.flag.trans a
  | some l =>
    obtain ⟨hf,hk,he,hr⟩ := a
    exact ⟨f.flag.trans hf,f.key.trans hk,f.fresh.trans he,
      fun i ↦ (f.row _ (i.rev.isLt.trans hn)).trans (hr i)⟩

lemma same_frame {u v : ℕ → Prop} (f : Frame h t u v) (hd : ∀ i, region d i → ¬ v i) :
    Same h t d s :=
  ⟨congrFun (f.N _ (hd _ (by unfold region; omega))) _,
    congrFun (f.R _ (hd _ (by unfold region; omega))) _,
    congrFun (f.N _ (hd _ (by unfold region; omega))) _,
    fun _ _ ↦ congrFun (f.N _ (hd _ (by unfold region; omega))) _⟩

structure Modified (h t : Heap) (d : ℕ) (s : Fin b) : Prop where
  frame : Frame h t sweep (region d)
  counter : t.n 49 = h.n 49
  other : ∀ i : Fin b, i ≠ s → Same h t d i

def Placed (h : Heap) (d : ℕ) (s : Fin b) (q : Option (Label n b)) (t : Heap) :=
  Modified h t d s ∧ LabelAt t d s q

lemma Modified.trans (f : Modified h g d s) (e : Modified g t d s) : Modified h t d s :=
  ⟨f.frame.trans e.frame,e.counter.trans f.counter,fun i hi ↦ (f.other i hi).trans (e.other i hi)⟩

lemma Modified.refl (h : Heap) : Modified h h d s :=
  ⟨Frame.refl _,rfl,fun _ _ ↦ ⟨rfl,rfl,rfl,fun _ _ ↦ rfl⟩⟩

lemma Modified.set (f : Modified h g d s) {i : ℕ} (hi : sweep i) (hne : i ≠ 49) (x : ℕ) :
    Modified h (g.set i x) d s :=
  ⟨f.frame.set hi x,by simp [hne.symm,f.counter],
    fun j hj ↦ ⟨(f.other j hj).flag,(f.other j hj).key,(f.other j hj).fresh,(f.other j hj).row⟩⟩

lemma Modified.key (f : Modified h g d s) (x : ℝ) :
    Frame h (g.real 49 x) sweep (region d) :=
  f.frame.real (Or.inl rfl) _

lemma full_sweep {body : Cmd} {B : ℕ} (e : Env L b n h) (D : Table n b)
    (step : ∀ (s : Fin b) r, Frame h r sweep (region d) → r.n 49 = s.val →
      Runs p L body r B (Placed r d s (D.get s))) :
    Runs p L (each 49 32 body) h (eachTime b B)
      (fun t ↦ Frame h t sweep (region d) ∧ Full t d D) := by
  let I := fun j r ↦ Frame h r sweep (region d) ∧ r.n 49 = j ∧
    ∀ i : Fin b, i.val < j → LabelAt r d i (D.get i)
  apply Runs.eachBound I _ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ (by decide) e.copies
  · exact ⟨(Frame.refl _).set (Or.inl rfl) _,by simp,by simp⟩
  · rintro j hj r ⟨f,hr,hw⟩
    apply (step ⟨j,hj⟩ r f hr).post
    rintro t ⟨m,ht⟩
    refine ⟨(f.trans m.frame).set (Or.inl rfl) _,by simp [m.counter,hr],?_⟩
    intro i hi
    have hm : LabelAt t d i (D.get i) := by
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with hu|hu
      · rw [show i = ⟨j,hj⟩ from Fin.ext hu]
        exact ht
      exact (hw i hu).move (m.other i (mt (congrArg Fin.val) hu.ne)) e.count
    exact hm.move ⟨rfl,rfl,rfl,fun _ _ ↦ rfl⟩ e.count
  rintro t ⟨f,_,hw⟩
  exact ⟨f,fun i ↦ hw i i.isLt⟩

lemma Modified.real (f : Modified h g d s) {i : ℕ} (hi : sweep i) (x : ℝ) :
    Modified h (g.real i x) d s :=
  ⟨f.frame.real hi x,f.counter,fun j hj ↦
    ⟨(f.other j hj).flag,(f.other j hj).key,(f.other j hj).fresh,(f.other j hj).row⟩⟩

lemma Modified.flag (f : Modified h g d s) (x : ℕ) :
    Modified h (g.put d s.val x) d s := by
  refine ⟨f.frame.put (by unfold region; omega) _ _,f.counter,?_⟩
  intro j hj
  apply (f.other j hj).trans
  have ne : j.val ≠ s.val := mt Fin.ext hj
  constructor <;> intros <;> simp [ne]

lemma Modified.fresh (f : Modified h g d s) (x : ℕ) :
    Modified h (g.put (d+1) s.val x) d s := by
  refine ⟨f.frame.put (by unfold region; omega) _ _,f.counter,?_⟩
  intro j hj
  apply (f.other j hj).trans
  have ne : j.val ≠ s.val := mt Fin.ext hj
  constructor <;> intros <;> simp [ne]

lemma Modified.price (f : Modified h g d s) (x : ℝ) :
    Modified h (g.store d s.val x) d s := by
  refine ⟨f.frame.store (by unfold region; omega) _ _,f.counter,?_⟩
  intro j hj
  apply (f.other j hj).trans
  have ne : j.val ≠ s.val := mt Fin.ext hj
  constructor <;> intros <;> simp [ne]

lemma Modified.copied {a : Fin n → Fin b} (f : Modified h g d s)
    (w : Copied g (d+2) (s.val*b) a t) (hn : n < b) : Modified h t d s := by
  refine ⟨f.frame.trans (w.frame.widen (by unfold copyTemp sweep inside; intros; omega)
    (by unfold region; intros; omega)),(w.frame.n 49 (by unfold copyTemp; omega)).trans f.counter,?_⟩
  intro i hi
  apply (f.other i hi).trans
  exact ⟨congrFun (w.frame.N d (by omega)) _,congrFun (congrFun w.reals d) _,
    congrFun (w.frame.N (d+1) (by omega)) _,fun _ hv ↦ w.row hn hi hv⟩

lemma Modified.env (m : Modified h g d s) (e : Env L b n h) : Env L b n g :=
  e.move m.frame (by unfold sweep inside temp; intros; omega)

end OnlineMetricMatching.RunningTime.Paths
