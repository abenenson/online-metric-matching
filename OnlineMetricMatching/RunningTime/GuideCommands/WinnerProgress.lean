module

public import OnlineMetricMatching.RunningTime.GuideCommands.WinnerWrites

/-!
# Partial tables in level and copy order

The prefix invariant records rows before the current level and copies
before the current copy. Distinct copies at one site share the same
score cell. Injectivity of ranks proves equal addresses there require
equal scores, so the repeated writes preserve the invariant.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime
open Finset MeasureTheory Function Filter SegmentGuides
open Scales (Space levels L ind)
open Tree.Plan (clamp)
open scoped Classical

namespace RAM
open Direction
variable {k t j r : ℕ} {X : Type} [MetricSpace X] [Fintype X] {u : ℝ} {σ : Offset k}
  {N : Nets X} {x y : X}
open Competition
namespace Winners
open Geometry (Input Tables addr stride)
open TreeCommands (Chosen winnerID)
variable {S : Type} [Fintype S] (D : Input k X S) (N : Nets X) (z : Colors)
  {s w : State} {ω : Tape t}
open Cmd
local infixr:60 " ;; " => Cmd.seq

def Entry (j : ℕ) (i : S) (w : State) :=
  w.nat (addr k 33 (idOffset D i j)) =
    winnerID k D.u D.σ (center D N z) D.onto D.order j (D.v i) ∧
  w.real (addr k 36 (D.row (D.v i) j)) = F k D.u D.σ N z j (D.v i)

def Filled (j n : ℕ) (w : State) :=
  ∀ l ≤ L k, ∀ i, l < j ∨ l = j ∧ D.label i < n → Entry D N z l i w

structure Progress (s : State) (j n : ℕ) (w : State) : Prop where
  frame : Frame k s w
  level : w.nat 126 = j
  filled : Filled D N z j n w

def Copies (s : State) (j n : ℕ) (w : State) := Progress D N z s j n w ∧ w.nat 127 = n

variable {D N z} {l n : ℕ} {i a : S} {v : State}

lemma Filled.keep (h : Filled D N z j n s) (hf : Keeps s w 96 127) :
    Filled D N z j n w := by
  intro l hl i hi
  have hn := Geometry.addr_large k 33 (idOffset D i l)
  have hr := Geometry.addr_large k 36 (D.row (D.v i) l)
  exact ⟨(hf.nat _ (.inr (lt_of_lt_of_le (by decide) hn))).trans (h l hl i hi).1,
    (hf.real _ (.inr (lt_of_lt_of_le (by decide) hr))).trans (h l hl i hi).2⟩

lemma Filled.next (h : Filled D N z j (Fintype.card S) s) : Filled D N z (j+1) 0 s := by
  intro l hl i hi
  apply h l hl i
  have : D.label i < Fintype.card S := (D.order i).isLt
  omega

lemma addr_inj {q a b : ℕ} (h : addr k q a = addr k q b) : a = b :=
  Nat.add_left_cancel h

lemma id_eq (h : addr k 33 (idOffset D a l) = addr k 33 (idOffset D i j)) : l = j ∧ a = i := by
  have hh := Layout.pack_inj (i := l) (i' := j) (D.order a).isLt (D.order i).isLt (addr_inj h)
  exact ⟨hh.1,D.order.injective (Fin.ext hh.2)⟩

lemma score_eq (hl : l ≤ L k) (hj : j ≤ L k)
    (h : addr k 36 (D.row (D.v a) l) = addr k 36 (D.row (D.v i) j)) :
    D.v a = D.v i ∧ l = j := by
  have hh := Layout.pack_inj (i := D.rank (D.v a)) (i' := D.rank (D.v i))
    (Nat.lt_succ_of_le hl) (Nat.lt_succ_of_le hj) (addr_inj h)
  exact ⟨siteRank_injective D.onto D.order hh.1,hh.2⟩

lemma Filled.write (h : Filled D N z j n s) (hj : j ≤ L k) (hi : D.label i = n)
    (hw : Writes s w (addr k 33 (idOffset D i j)) (addr k 36 (D.row (D.v i) j))
      (winnerID k D.u D.σ (center D N z) D.onto D.order j (D.v i))
      (F k D.u D.σ N z j (D.v i))) :
    Filled D N z j (n+1) w := by
  intro l hl a ha
  have old (hne : ¬ (l = j ∧ a = i)) : Entry D N z l a s := by
    apply h l hl a
    by_cases he : D.label a = D.label i
    · have : a = i := D.order.injective (Fin.ext he)
      have hlj : l ≠ j := fun h' ↦ hne ⟨h',this⟩
      omega
    omega
  constructor
  · rw [hw.nat _ (.inr (lt_of_lt_of_le (by decide) (Geometry.addr_large ..))),update_apply]
    split_ifs with he
    · obtain ⟨rfl,rfl⟩ := id_eq he
      rfl
    exact (old (by rintro ⟨rfl,rfl⟩; exact he rfl)).1
  rw [hw.real _ (.inr (lt_of_lt_of_le (by decide) (Geometry.addr_large ..))),update_apply]
  split_ifs with he
  · obtain ⟨hx,rfl⟩ := score_eq hl hj he
    rw [hx]
  exact (old (by rintro ⟨rfl,rfl⟩; exact he rfl)).2

variable (p : Ports k t) (hv : Valid k D.u D.σ N) (hp : ∀ g : Groups k, count N g ≤ k)
    (e : Coord k N (Private k) ↪ Fin t) (he : ∀ d, (e d).val = Layout.guideIndex d)

include hv hp he in
lemma copies_step (h : Inputs D N ω s) (hj : j ≤ L k) (hn : n < Fintype.card S)
    (hw : Copies D N (colors (drawBlock e rates ω)) s j n w) :
    Exec p step w.tick (stepTicks k)
      (Copies D N (colors (drawBlock e rates ω)) s j (n+1)) := by
  obtain ⟨i,hi⟩ := D.atLabel hn
  have ht := (h.keep hw.1.frame).tick
  apply (step_spec p hv hp e he ht i hj hw.1.level (hw.2.trans hi.symm)).post
  intro y hy
  have hz := hy.pre (Keeps.refl w 96 125).tick
  exact ⟨⟨hw.1.frame.trans (hz.frame (id_lt D i hj) (D.row_small _ hj)),
    hz.level.trans hw.1.level,hw.1.filled.write hj hi hz⟩,
    hz.next.trans (congrArg (·+1) hw.2)⟩

end Winners

end RAM

end OnlineMetricMatching.RunningTime
