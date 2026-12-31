module

public import OnlineMetricMatching.RunningTime.GuideTables.TableRegions

/-!
# One entry of a row-major pass

A pass writes a natural and a real together. Register 231 names the local
copy, 232 the column and 233 the next output address. The prefix invariant
states the exact contents of every already completed cell.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM.Tables
open Finset Cmd
open SegmentGuides
open Scales (Space levels L ind)
open Tree.Plan (clamp)
open scoped Classical

structure Pass where
  dest : ℕ
  widthReg : ℕ
  realExpr : E
  natExpr : E

variable {X : Type} [MetricSpace X] [Fintype X] {k T a d i j c : ℕ}
  {p₀ : Ports k T} {s t : State} {g : Guide k X} {x : X}
variable {b n m : ℕ} {v : Fin b → X} {u : State}
variable {f : Pass} {w : ℕ} {A : X → ℕ → ℕ} {B : X → ℕ → ℝ}

structure ValidPass (g : Guide k X) (f : Pass) (w : ℕ)
    (A : X → ℕ → ℕ) (B : X → ℕ → ℝ) : Prop where
  lower : 230 ≤ f.dest
  upper : f.dest ≤ 232
  width : w ≤ L k+1
  register : ∀ {b} {v : Fin b → X} {s}, Inputs g v s → s.nat f.widthReg = w
  real : ∀ {x s}, Row g x s → s.nat 232 < w → ∀ {T} (p₀ : Ports k T),
    Gives p₀ g.bound 110 s 110 f.realExpr V (B x (s.nat 232))
  nat : ∀ {x s}, Row g x s → s.nat 232 < w → ∀ {T} (p₀ : Ports k T),
    Gives p₀ g.bound 110 s 111 f.natExpr N (A x (s.nat 232))

def Address (g : Guide k X) (f : Pass) (w i j : ℕ) := slot g f.dest + (i*w+j)

structure Prefix (g : Guide k X) (v : Fin b → X) (f : Pass) (w : ℕ)
    (A : X → ℕ → ℕ) (B : X → ℕ → ℝ) (s : State) (n : ℕ) (t : State) : Prop where
  keep : Kept g f.dest s t
  done : ∀ (i : Fin b) (j : ℕ), j < w → i.val*w+j < n →
    t.nat (Address g f w i j) = A (v i) j ∧ t.real (Address g f w i j) = B (v i) j

structure Cursor (g : Guide k X) (v : Fin b → X) (f : Pass) (w : ℕ)
    (A : X → ℕ → ℕ) (B : X → ℕ → ℝ) (s : State) (i j : ℕ) (t : State) : Prop where
  data : Prefix g v f w A B s (i*w+j) t
  row : t.nat 231 = i
  col : t.nat 232 = j
  ptr : t.nat 233 = Address g f w i j

omit [MetricSpace X] [Fintype X] in
lemma Prefix.move (h : Prefix g v f w A B s n t)
    (hf : ∀ i, Live i → u.nat i = t.nat i)
    (hr : u.real = t.real) (hd : u.draws = t.draws) (hq : u.remaining = t.remaining)
    (hl : 256 ≤ slot g f.dest) : Prefix g v f w A B s n u := by
  refine ⟨⟨fun i hi ho ↦ (hf i hi).trans (h.keep.nat i hi ho),
    fun i hi ho ↦ (congrFun hr i).trans (h.keep.real i hi ho),hd.trans h.keep.draws,
    hq.trans h.keep.remaining⟩,?_⟩
  intro i j hj hn
  rw [hf _ (by unfold Live Address; omega),hr]
  exact h.done i j hj hn

omit [MetricSpace X] [Fintype X] in
lemma Cursor.frame (h : Cursor g v f w A B s i j t) (hf : Frame 110 t u)
    (hl : 256 ≤ slot g f.dest) : Cursor g v f w A B s i j u := by
  have hs (z) (hz : Live z) : Safe 110 z := by unfold Live at hz; unfold Safe; omega
  refine ⟨⟨⟨fun z hz ho ↦ (hf.nat z (hs z hz)).trans (h.data.keep.nat z hz ho),
    fun z hz ho ↦ (hf.real z (hs z hz)).trans (h.data.keep.real z hz ho),
    hf.draws.trans h.data.keep.draws,hf.remaining.trans h.data.keep.remaining⟩,?_⟩,
    (hf.nat _ (by unfold Safe; decide)).trans h.row,
    (hf.nat _ (by unfold Safe; decide)).trans h.col,
    (hf.nat _ (by unfold Safe; decide)).trans h.ptr⟩
  intro l c hc hn
  have he : Safe 110 (Address g f w l c) := by unfold Safe Address; omega
  rw [hf.nat _ he,hf.real _ he]
  exact h.data.done l c hc hn

def writePair :=
  seq (op (.storeN 233 111)) <| seq (op (.storeR 233 110)) <|
    seq (op (.succ 232 232)) (op (.succ 233 233))

lemma pair_ok (h : Inputs g v s) (hv : ValidPass g f w A B) (l : Fin b)
    (hj : j < w) (hc : Cursor g v f w A B s l j t)
    (he : t.nat 111 = A (v l) j) (hr : t.real 110 = B (v l) j) :
    Exec p₀ writePair t 7 (Cursor g v f w A B s l (j+1)) := by
  have hl := h.large f.dest
  have high : 256 ≤ Address g f w l j := by unfold Address; omega
  have ht : l.val*w+j < g.step :=
    (Layout.pack_lt (l.isLt.trans_le h.sizeBound) hj).trans_le
      ((Nat.mul_le_mul_left k hv.width).trans h.toConfig.stride.2)
  have ptr := hc.ptr
  have hu : t.nat 233 ≠ 233 := by omega
  have hu' : t.nat 233 ≠ 232 := by omega
  let r := ((t.tick.tick.putN (t.nat 233) (t.nat 111)).tick.tick.putR
    (t.nat 233) (t.real 110)).tick.tick
  have hn : r.nat 233 = t.nat 233 := by simp [r,State.tick,State.putN,State.putR,Ne.symm hu]
  have hn' : r.nat 232 = j := by simp [r,State.tick,State.putN,State.putR,Ne.symm hu',hc.col]
  have hx : Prefix g v f w A B s (l.val*w+(j+1)) r := by
    refine ⟨⟨?_,?_,hc.data.keep.draws,hc.data.keep.remaining⟩,?_⟩
    · intro z hz ho
      have hne : z ≠ t.nat 233 := by unfold Outside at ho; unfold Address at ptr; omega
      simpa [r,State.tick,State.putN,State.putR,hne] using hc.data.keep.nat z hz ho
    · intro z hz ho
      have hne : z ≠ t.nat 233 := by unfold Outside at ho; unfold Address at ptr; omega
      simpa [r,State.tick,State.putN,State.putR,hne] using hc.data.keep.real z hz ho
    · intro i c hh hm
      by_cases eq : i.val*w+c = l.val*w+j
      · obtain ⟨hi,hc'⟩ := Layout.pack_inj hh hj eq
        rw [Fin.ext hi,hc']
        simp [r,State.tick,State.putN,State.putR,ptr,he,hr]
      have hne : Address g f w i c ≠ t.nat 233 := by unfold Address at *; omega
      simpa [r,State.tick,State.putN,State.putR,hne] using hc.data.done i c hh (by omega)
  refine ⟨(r.putN 232 (r.nat 232+1)).tick.putN 233 (r.nat 233+1),?_,le_rfl,?_,?_,?_,?_⟩
  · simp [writePair,Cmd.run,Op.apply,State.tick,State.putN,State.putR,r,Ne.symm hu]
  · apply hx.move <;> try rfl
    · intro z hz
      unfold Live at hz
      simp [State.tick,State.putN,show z ≠ 232 by omega,show z ≠ 233 by omega]
    · exact hl
  · simp [r,State.tick,State.putN,State.putR,hc.row,show 231 ≠ t.nat 233 by omega]
  · simp [State.tick,State.putN,hn']
  · simp [State.tick,State.putN,hn,ptr,Address,Nat.add_assoc]

def entry (f : Pass) := seq (f.realExpr.code 110) (seq (f.natExpr.code 111) writePair)
def entryTime (f : Pass) (M : ℕ) := 1+f.realExpr.cost M+(1+f.natExpr.cost M+7)

lemma entry_ok (h : Inputs g v s) (hv : ValidPass g f w A B) (l : Fin b)
    (hj : j < w) (hc : Cursor g v f w A B s l j t) :
    Exec p₀ (entry f) t.tick (entryTime f g.bound) (Cursor g v f w A B s l (j+1)) := by
  have r := h.row hc.data.keep hv.lower l hc.row
  have hh : t.nat 232 < w := hc.col.trans_lt hj
  have ht : Frame 110 t t.tick.tick := (Frame.tick _).trans (.tick _)
  apply Exec.seq (hv.real r hh p₀ _ ht)
  rintro u ⟨hu,hx⟩
  have he := ht.trans hu
  apply Exec.seq (hv.nat r hh p₀ _ (he.trans (.tick _)))
  rintro z ⟨hz,hy⟩
  have hf := (Frame.tick _).trans hz
  apply pair_ok h hv l hj (hc.frame (he.trans (hf.lower (by decide))) (h.large _))
  · rw [← hc.col]; exact hy
  · rw [hf.real _ (by unfold Safe; decide),← hc.col]; exact hx

end OnlineMetricMatching.RunningTime.RAM.Tables
