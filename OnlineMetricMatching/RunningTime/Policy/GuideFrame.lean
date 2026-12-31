module

public import OnlineMetricMatching.RunningTime.Policy.Board
public import OnlineMetricMatching.RunningTime.GuideLoop.Optimize

/-!
# Memory shared across the guide loop

The matrix pass and the matching pass use different scratch regions.
Their common protected cells include the next guide index and all
earlier rows of advice. The proof uses the fixed stride to separate
the complete table of advice from both workspaces.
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

variable {j b : ℕ}

def untouched (k b j i : ℕ) :=
  (i < 96 ∨ 159 < i) ∧ (i < 231 ∨ 233 < i) ∧
  (i < addr k 30 0 + j*b ∨ (addr k 31 0 ≤ i ∧ i < addr k 44 0) ∨
    (addr k 55 0 ≤ i ∧ i < addr k 239 0))

structure Unchanged (k b j : ℕ) (s t : State) : Prop where
  nat : ∀ i, i ≠ 1 → untouched k b j i → t.nat i = s.nat i
  real : ∀ i, untouched k b j i → t.real i = s.real i
  draws : t.draws = s.draws
  remaining : t.remaining = s.remaining

lemma advice_room (hk : 1 ≤ k) (hb : b ≤ k) (hj : j ≤ 256*(k+1)+1) :
    j*b + b ≤ stride k := by
  have he : j+1 ≤ Geometry.dim k := by have := Geometry.dim_large hk; omega
  rw [← Nat.succ_mul]
  exact (Nat.mul_le_mul he (hb.trans (by have := Geometry.dim_large hk; omega))).trans
    (Geometry.dim_square k)

lemma fixed_untouched (i : ℕ) (hi : fixedCell k i) : untouched k b j i := by
  have he := fixed_below k i hi
  unfold fixedCell at hi
  refine ⟨by omega,by omega,.inl ?_⟩
  unfold addr at *
  omega

lemma live_untouched (i : ℕ) (hi : live k i) : i ≠ 1 ∧ untouched k b j i := by
  unfold live at hi
  unfold untouched
  simp only [addr] at hi ⊢
  omega

namespace Unchanged

lemma trans (a : Unchanged k b j s r) (c : Unchanged k b j r t) : Unchanged k b j s t :=
  ⟨fun i h l ↦ (c.nat i h l).trans (a.nat i h l),fun i hi ↦ (c.real i hi).trans (a.real i hi),
    c.draws.trans a.draws,c.remaining.trans a.remaining⟩

lemma retains (a : Unchanged k b j s t) : Retains k s t :=
  ⟨⟨fun i hi h ↦ a.nat i hi (fixed_untouched i h),fun i h ↦ a.real i (fixed_untouched i h),
    a.draws,a.remaining⟩,fun i hi ↦ a.nat i (live_untouched (b := b) (j := j) i hi).1 (live_untouched i hi).2,
    fun i hi ↦ a.real i (live_untouched i hi).2⟩

lemma control (a : Unchanged k b j s t) : t.nat 230 = s.nat 230 :=
  a.nat _ (by decide) ⟨by decide,by decide,.inl (by have := Geometry.addr_large k 30 0; omega)⟩

lemma earlier (a : Unchanged k b j s t) {l i : ℕ} (hl : l < j) (hi : i < b) :
    t.nat (addr k 30 0+l*b+i) = s.nat (addr k 30 0+l*b+i) := by
  have := Geometry.addr_large k 30 0
  have := Geometry.packed_lt hl hi
  exact a.nat _ (by omega) ⟨by omega,by omega,.inl (by omega)⟩

lemma matrix (hk : 1 ≤ k) (hb : b ≤ k) (hj : j ≤ 256*(k+1)+1)
    (hn : ∀ i, GuideMatrix.Preserved k i → t.nat i = s.nat i)
    (hr : ∀ i, GuideMatrix.Preserved k i → t.real i = s.real i)
    (hd : t.draws = s.draws) (hq : t.remaining = s.remaining) :
    Unchanged k b j s t := by
  have he := advice_room hk hb hj
  have hold (i) (h : untouched k b j i) : GuideMatrix.Preserved k i := by
    refine ⟨h.1,h.2.1,.inl ?_⟩
    have := h.2.2
    unfold addr at *
    omega
  exact ⟨fun i _ h ↦ hn _ (hold i h),fun i h ↦ hr _ (hold i h),hd,hq⟩

lemma optimize (hk : 1 ≤ k) (hb : b ≤ k) (hj : j ≤ 256*(k+1)+1) (hn : n ≤ b)
    (h31 : s.nat 31 = slot k 29 40 96) (h9 : s.nat 9 = stride k)
    (a : OptimizeFrame s j b n t) : Unchanged k b j s t := by
  have he := advice_room hk hb hj
  have ok (i) (h : untouched k b j i) :
      (i < 96 ∨ 127 < i) ∧ (i < guideBase s 35 ∨ guideBase s 46 ≤ i) ∧
      (i < guideBase s 21+j*b ∨ guideBase s 21+j*b+n ≤ i) := by
    have := h.2.2
    have hl := h.1
    simp only [guideBase,h31,h9,slot,addr,stride] at this he ⊢
    omega
  exact ⟨fun i hi h ↦ a.nat i hi (ok i h).1 (ok i h).2.1 (ok i h).2.2,
    fun i h ↦ a.real i (ok i h).1 (ok i h).2.1,a.draws,a.remaining⟩

end Unchanged

end OnlineMetricMatching.RunningTime.RAM
