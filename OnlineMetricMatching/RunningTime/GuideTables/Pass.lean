module

public import OnlineMetricMatching.RunningTime.GuideTables.Entries

/-!
# Filling a table in two counted loops

The only variable loop lengths outside the entry command are the local
copy count and the width of the table. Both are bounded before execution.
Even for an empty component, initialization reads only the base and stride.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM.Tables
open Finset Cmd
open SegmentGuides
open Scales (Space levels L ind)
open Tree.Plan (clamp)
open scoped Classical

variable {X : Type} [MetricSpace X] [Fintype X] {k T a d i j c : ℕ}
  {p₀ : Ports k T} {s t : State} {g : Guide k X} {x : X}
variable {b n m : ℕ} {v : Fin b → X} {u : State}
variable {f : Pass} {w : ℕ} {A : X → ℕ → ℕ} {B : X → ℕ → ℝ}

def nextRow := seq (op (.zero 232)) (op (.succ 231 231))
def row (f : Pass) := seq (loop f.widthReg (entry f)) nextRow
def rowTime (f : Pass) (M : ℕ) := 1+(1+M+M*entryTime f M)+3

lemma row_ok (h : Inputs g v s) (hv : ValidPass g f w A B) (l : Fin b)
    (hc : Cursor g v f w A B s l 0 t) :
    Exec p₀ (row f) t.tick (rowTime f g.bound) (Cursor g v f w A B s (l.val+1) 0) := by
  have hb := h.bounds
  have hw : w ≤ g.bound := hv.width.trans (by omega)
  have hr := hv.register (h.move hc.data.keep hv.lower)
  have ht : Frame 110 t t.tick.tick.tick :=
    ((Frame.tick t).trans (.tick _)).trans (.tick _)
  have he : Exec p₀ (loop f.widthReg (entry f)) t.tick.tick (1+g.bound+g.bound*entryTime f g.bound)
      (Cursor g v f w A B s l w) := by
    refine Exec.weaken (Exec.loop_const (Cursor g v f w A B s l) (entryTime f g.bound)
      hr (hc.frame ht (h.large _)) (fun _ hj _ hu ↦ entry_ok h hv l hj hu)) ?_
    have := Nat.mul_le_mul_right (entryTime f g.bound) hw
    omega
  apply Exec.seq he
  intro r hr'
  refine ⟨_,rfl,le_rfl,?_,?_,?_,?_⟩
  · rw [Nat.add_zero,Nat.succ_mul]
    apply hr'.data.move <;> try rfl
    · intro z hz
      unfold Live at hz
      simp [State.putN,State.tick,show z ≠ 231 by omega,show z ≠ 232 by omega]
    · exact h.large _
  · simp [State.tick,State.putN,hr'.row]
  · simp [State.tick,State.putN]
  · simp [State.tick,State.putN,hr'.ptr,Address,Nat.succ_mul]

def beginRows := seq (op (.zero 231)) (seq (op (.zero 232)) (op (.copyN 233 110)))
def fill (f : Pass) :=
  seq ((block f.dest).code 110) (seq beginRows (loop 81 (row f)))
def fillTime (f : Pass) (M : ℕ) :=
  1+(block f.dest).cost M+(1+5+(1+M+M*rowTime f M))

omit [MetricSpace X] [Fintype X] in
lemma begin_ok (ht : Frame 110 s t) (he : t.nat 110 = slot g f.dest) :
    Exec p₀ beginRows t.tick 5 (Cursor g v f w A B s 0 0) := by
  refine ⟨_,rfl,le_rfl,⟨⟨?_,?_,ht.draws,ht.remaining⟩,?_⟩,?_,?_,?_⟩
  · intro i hi _
    unfold Live at hi
    simpa [State.tick,State.putN,show i ≠ 231 by omega,show i ≠ 232 by omega,
      show i ≠ 233 by omega] using ht.nat i (by unfold Safe; omega)
  · intro i hi _
    exact ht.real i (by unfold Live at hi; unfold Safe; omega)
  · simp
  · simp [State.tick,State.putN]
  · simp [State.tick,State.putN]
  · simp [State.tick,State.putN,he,Address]

def Complete (g : Guide k X) (v : Fin b → X) (f : Pass) (w : ℕ)
    (A : X → ℕ → ℕ) (B : X → ℕ → ℝ) (t : State) :=
  ∀ (i : Fin b) (j : ℕ), j < w →
    t.nat (Address g f w i j) = A (v i) j ∧ t.real (Address g f w i j) = B (v i) j

lemma fill_ok (h : Inputs g v s) (hv : ValidPass g f w A B) :
    Exec p₀ (fill f) s (fillTime f g.bound)
      (fun t ↦ Kept g f.dest s t ∧ Complete g v f w A B t) := by
  have hf := hv.upper
  have hb := h.bounds
  have hw : b ≤ g.bound := h.sizeBound.trans (by omega)
  have hh : Gives p₀ g.bound 110 s 110 (block f.dest) N (slot g f.dest) :=
    block_of_regs h.toConfig h.base h.step (by decide) le_rfl (by decide) (by omega)
  apply Exec.seq (hh s.tick (.tick _))
  rintro r ⟨hr,he⟩
  apply Exec.seq (begin_ok (p₀ := p₀) (A := A) (B := B) (w := w) (f := f) (g := g) (v := v)
    ((Frame.tick _).trans hr) he)
  intro t ht
  have hg := h.move ht.data.keep hv.lower
  refine Exec.mono (Exec.loop_const (fun i ↦ Cursor g v f w A B s i 0) (rowTime f g.bound)
    hg.count (ht.frame (.tick _) (h.large _)) (fun i hi _ hu ↦ row_ok h hv ⟨i,hi⟩ hu)) ?_ ?_
  · have := Nat.mul_le_mul_right (rowTime f g.bound) hw
    omega
  · intro u hu
    exact ⟨hu.data.keep,fun i j hj ↦ hu.data.done i j hj
      (by simpa using Layout.pack_lt i.isLt hj)⟩

lemma Complete.keep (h : Inputs g v s) (hv : ValidPass g f w A B)
    (hc : Complete g v f w A B t) (hf : Kept g n t u) (hn : f.dest ≠ n) :
    Complete g v f w A B u := by
  intro i j hj
  have ht : i.val*w+j < g.step :=
    (Layout.pack_lt (i.isLt.trans_le h.sizeBound) hj).trans_le
      ((Nat.mul_le_mul_left k hv.width).trans h.toConfig.stride.2)
  have hl : Live (Address g f w i j) := h.live _ _
  have he : Outside g n (Address g f w i j) := other_slot g hn ht
  rw [hf.nat _ hl he,hf.real _ hl he]
  exact hc i j hj

end OnlineMetricMatching.RunningTime.RAM.Tables
