module

public import OnlineMetricMatching.RunningTime.GuideMatrix.Edge

/-!
# Filling the chronological matrix

The pointer advances once per priced edge. The label cursor resets at
the end of a row. For the optimizer the newest request comes first,
so chronological row i reads the request with history index i.rev.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM.GuideMatrix
open Finset Cmd SegmentGuides Tables
open Scales (Space levels L)
open scoped Classical

variable {X : Type} [MetricSpace X] [Fintype X] {k T n b i j : ℕ}
  {ports : Ports k T} {s t u : State} {g : Guide k X} {v : Fin b → X} {x : Fin n → X}

def location (g : Guide k X) (b i j : ℕ) := slot g 233 + (i*b+j)

structure Cursor (g : Guide k X) (v : Fin b → X) (x : Fin n → X) (s : State)
    (i j : ℕ) (t : State) : Prop where
  kept : Kept g 233 s t
  row : t.nat 231 = i
  col : t.nat 232 = j
  ptr : t.nat 233 = location g b i j
  done : ∀ (r : Fin n) (c : Fin b), r.val*b+c.val < i*b+j →
    t.real (location g b r c) = edge g v (x r.rev) c

lemma Cursor.keep (h : Cursor g v x s i j t) (hf : Keeps t u 96 159) (hc : Config g) :
    Cursor g v x s i j u := by
  refine ⟨h.kept.trans (keeps_live hf),(hf.nat _ (by decide)).trans h.row,
    (hf.nat _ (by decide)).trans h.col,(hf.nat _ (by decide)).trans h.ptr,?_⟩
  intro r c he
  have := hc.large 233
  exact (hf.real _ (.inr (by unfold location; omega))).trans (h.done r c he)

def save := seq (op (.storeR 233 100)) (seq (op (.succ 232 232)) (op (.succ 233 233)))
def step := seq compute save
def stepTime (k M : ℕ) := 1+edgeTime k M+5

lemma matrix_fits (h : Inputs g v x s) (r : Fin n) (c : Fin b) :
    r.val*b+c.val < g.step := by
  have hd := (Layout.dimensions h.tables.space.positive).2.2
  have hb := h.tables.sizeBound.trans hd.le
  have he := h.tables.room
  rw [sq] at he
  exact (Layout.pack_lt r.isLt c.isLt).trans_le
    ((Nat.mul_le_mul (h.data.small.trans hb) hb).trans he)

lemma step_ok (h : Ready g v x s) (r : Fin n) (c : Fin b)
    (hc : Cursor g v x s r c t) :
    Exec ports step t.tick (stepTime k g.bound) (Cursor g v x s r (c.val+1)) := by
  have hk := ((Keeps.refl t 96 159).tick).tick
  apply Exec.seq (compute_ok (h.move (hc.kept.trans (keeps_live hk)))
    (idx := r) (r := c) hc.row hc.col)
  rintro u ⟨hu,he⟩
  have ht := hc.keep (hk.trans hu) h.tables.toConfig
  have hp := ht.ptr
  have fit := matrix_fits h.toInputs r c
  refine ⟨_,rfl,le_rfl,⟨?_,?_,ht.kept.draws,ht.kept.remaining⟩,?_,?_,?_,?_⟩
  · intro z hz ho
    unfold Live at hz
    simpa [State.tick,State.putN,State.putR,show z ≠ 232 by omega,show z ≠ 233 by omega]
      using ht.kept.nat z hz ho
  · intro z hz ho
    have hne : z ≠ u.nat 233 := by unfold location at hp; unfold Outside at ho; omega
    simpa [State.tick,State.putN,State.putR,hne] using ht.kept.real z hz ho
  · simp [State.tick,State.putN,State.putR,ht.row]
  · simp [State.tick,State.putN,State.putR,ht.col]
  · simp [State.tick,State.putN,State.putR,hp,location,Nat.add_assoc]
  · intro r' c' hl
    by_cases hh : r'.val*b+c'.val = r.val*b+c.val
    · obtain ⟨hr,hc'⟩ := Layout.pack_inj c'.isLt c.isLt hh
      rw [Fin.ext hr,Fin.ext hc']
      simp [State.tick,State.putN,State.putR,hp,he]
    have hne : location g b r' c' ≠ u.nat 233 := by unfold location at *; omega
    simpa [State.tick,State.putN,State.putR,hne] using ht.done r' c' (by omega)

def line := seq (loop 81 step) nextRow
def lineTime (k M : ℕ) := 1+(1+M+M*stepTime k M)+3

lemma line_ok (h : Ready g v x s) (r : Fin n) (hc : Cursor g v x s r 0 t) :
    Exec ports line t.tick (lineTime k g.bound) (Cursor g v x s (r.val+1) 0) := by
  have hh := h.tables
  have hb := hh.bounds
  have hw : b ≤ g.bound := hh.sizeBound.trans (by omega)
  have hf := (((Keeps.refl t 96 159).tick).tick).tick
  have he : Exec ports (loop 81 step) t.tick.tick (1+g.bound+g.bound*stepTime k g.bound)
      (Cursor g v x s r b) := by
    refine Exec.weaken (Exec.loop_const (Cursor g v x s r) (stepTime k g.bound)
      (h.move hc.kept).tables.count (hc.keep hf hh.toConfig)
      (fun j hj _ hu ↦ step_ok h r ⟨j,hj⟩ hu)) ?_
    have := Nat.mul_le_mul_right (stepTime k g.bound) hw
    omega
  apply Exec.seq he
  intro u hu
  refine ⟨_,rfl,le_rfl,⟨?_,hu.kept.real,hu.kept.draws,hu.kept.remaining⟩,?_,?_,?_,?_⟩
  · intro z hz ho
    unfold Live at hz
    simpa [State.tick,State.putN,show z ≠ 231 by omega,show z ≠ 232 by omega]
      using hu.kept.nat z hz ho
  · simp [State.tick,State.putN,hu.row]
  · simp [State.tick,State.putN]
  · simp [State.tick,State.putN,location,hu.ptr,Nat.succ_mul]
  · intro r' c' hl
    exact hu.done r' c' (by simpa [Nat.succ_mul] using hl)

def matrix := seq ((block 233).code 110) (seq beginRows (loop 82 line))
def matrixTime (k M : ℕ) := 1+(block 233).cost M+(1+5+(1+M+M*lineTime k M))

def Finished (g : Guide k X) (v : Fin b → X) (x : Fin n → X) (t : State) :=
  ∀ (r : Fin n) (c : Fin b),
    t.real (slot g 233 + r.val*b + c.val) = edge g v (x r.rev) c

lemma matrix_ok (h : Ready g v x s) :
    Exec ports matrix s (matrixTime k g.bound) (fun t ↦ Kept g 233 s t ∧ Finished g v x t) := by
  have hh := h.tables
  have hb := hh.bounds
  have hw : n ≤ g.bound := h.data.small.trans (hh.sizeBound.trans (by omega))
  have he : Gives ports g.bound 110 s 110 (block 233) N (slot g 233) :=
    block_of_regs hh.toConfig hh.base hh.step (by decide) le_rfl (by decide) (by decide)
  apply Exec.seq (he s.tick (.tick _))
  rintro u ⟨hu,hp⟩
  have hf := kept_of_frame ((Frame.tick _).trans hu) (by decide)
  have init : Exec ports beginRows u.tick 5 (Cursor g v x s 0 0) := by
    refine ⟨_,rfl,le_rfl,⟨?_,(keeps_live hf).real,hf.draws,hf.remaining⟩,?_,?_,?_,?_⟩
    · intro z hz _
      unfold Live at hz
      simpa [State.tick,State.putN,show z ≠ 231 by omega,show z ≠ 232 by omega,
        show z ≠ 233 by omega] using hf.nat z hz.1
    · simp [State.tick,State.putN]
    · simp [State.tick,State.putN]
    · simp [State.tick,State.putN,location,show u.nat 110 = slot g 233 from hp]
    · simp
  apply Exec.seq init
  intro t ht
  have hs := (h.move ht.kept).data.rows
  refine Exec.mono (Exec.loop_const (fun i ↦ Cursor g v x s i 0) (lineTime k g.bound)
    hs (ht.keep (Keeps.refl t 96 159).tick hh.toConfig)
    (fun i hi _ hc ↦ line_ok h ⟨i,hi⟩ hc)) ?_ ?_
  · have := Nat.mul_le_mul_right (lineTime k g.bound) hw
    omega
  · intro z hz
    refine ⟨hz.kept,fun r c ↦ ?_⟩
    rw [Nat.add_assoc]
    exact hz.done r c (by simpa using Layout.pack_lt r.isLt c.isLt)

end OnlineMetricMatching.RunningTime.RAM.GuideMatrix
