module

public import OnlineMetricMatching.RunningTime.GuideTables.Sums
public import OnlineMetricMatching.RunningTime.UniformCoins.RectangularLayout
public import OnlineMetricMatching.RunningTime.GuideCommands.DrawCoin
public import OnlineMetricMatching.RunningTime.GuideCommands.HingeSum

/-!
# Inputs to the guide calculations

A local copy points to its site rank. The geometry uses ranks, whereas
the guide matrix has a separate row for every local copy. A repeated
site therefore gets exactly the same geometry and coins each time.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM.Tables
open Finset Cmd
open SegmentGuides
open Scales (Space levels L ind)
open Tree.Plan (clamp)
open scoped Classical

structure Guide (k : ℕ) (X : Type) where
  base : ℕ
  step : ℕ
  u : ℝ
  σ : Offset k
  nets : Nets X
  r : ↥(guides k)
  rank : X → ℕ
  head : X → ℕ → ℕ
  coins : Coins
  tape : ℕ → ℝ

variable {X : Type} [MetricSpace X] [Fintype X] {k T a d i j c : ℕ}
  {p₀ : Ports k T} {s t : State} {g : Guide k X} {x : X}

def slot (g : Guide k X) (n : ℕ) := g.base + n*g.step
def pos (g : Guide k X) (x : X) (j : ℕ) := g.rank x * (L k+1) + j
def scalar (g : Guide k X) (i : ℕ) :=
  256 + (2 + Layout.stride k ^ 3 + g.r.val * Layout.stride k + i)

def limit (k step : ℕ) := 256 + 250*step + 4 * Layout.stride k ^ 3
abbrev Guide.bound (g : Guide k X) := limit k g.step

structure Config (g : Guide k X) : Prop where
  space : Space k X
  high : 256 + (k+1)^29 ≤ g.base
  room : Layout.stride k ^ 2 ≤ g.step
  size : ∀ x, g.rank x < k
  tilt : ∀ j ∈ levels k, g.coins.tilt j = uniformToCoin (rate k 1) (g.tape (j+1))
  stop : g.coins.stop = uniformToCoin (rate k 1) (g.tape 0)

structure Row (g : Guide k X) (x : X) (s : State) : Prop extends Config g where
  one : s.nat 3 = 1
  zero : s.nat 4 = 0
  step : s.nat 9 = g.step
  stride : s.nat 26 = Layout.stride k
  base : s.nat 31 = g.base
  period : s.nat 161 = SegmentGuides.period k
  window : s.nat 162 = q k
  logSize : s.nat 164 = 10 + bits k
  count : s.nat 165 = L k + 1
  guide : s.nat 230 = g.r.val
  label : s.nat 231 < k
  rank : s.nat (slot g 160 + s.nat 231) = g.rank x
  exponent : ∀ j ∈ levels k, s.nat (slot g 161 + pos g x j) = SegmentGuides.index k g.u j x
  bit : ∀ j ∈ levels k, s.nat (slot g 162 + pos g x j) = if cut k g.u g.σ j x then 1 else 0
  turn : ∀ j ∈ levels k, s.nat (slot g 163 + pos g x j) = ordinal k g.u g.σ j x
  header : ∀ j ∈ levels k, s.nat (slot g 164 + pos g x j) = g.head x j
  score : ∀ j ∈ levels k, s.real (slot g 27 + pos g x j) = F k g.u g.σ g.nets g.coins.color j x
  cache : ∀ i ≤ L k+1, s.real (scalar g i) = clamp (g.tape i)

lemma Config.highSlot (h : Config g) (n m : ℕ) : 159 < slot g n + m := by
  have := h.high
  unfold slot
  omega

lemma Config.bounds (h : Config g) :
    250 ≤ g.bound ∧ g.step ≤ g.bound ∧ Layout.stride k ^ 3 ≤ g.bound ∧
    Layout.stride k ^ 2 ≤ g.bound ∧ Layout.stride k ≤ g.bound ∧ k ≤ g.bound ∧
    L k + 1 ≤ g.bound ∧ hingeCount k ≤ g.bound ∧ q k ≤ g.bound := by
  have hd := Layout.dimensions h.space.positive
  have hd₁ : 1 ≤ Layout.stride k := by unfold Layout.stride; omega
  have hh := Nat.pow_le_pow_right hd₁ (show 2 ≤ 3 by decide)
  have hh' : Layout.stride k ≤ Layout.stride k ^ 2 := Nat.le_self_pow (by decide) _
  have hq : q k ≤ Layout.stride k := by
    have hs := Real.log_le_sub_one_of_pos (show (0:ℝ) < k by exact_mod_cast h.space.positive)
    have hu := K_upper h.space.positive
    unfold Scales.K at hu
    unfold Layout.stride
    have : (q k : ℝ) ≤ 256 * ((k : ℝ)+1) := by
      linarith [q_bound k,Real.log_le_sub_one_of_pos (K_pos k)]
    exact_mod_cast this
  unfold Guide.bound limit hingeCount
  omega

lemma Config.pos_lt (h : Config g) (x : X) (hj : j ∈ levels k) :
    pos g x j < Layout.stride k ^ 2 := by
  have hd := Layout.dimensions h.space.positive
  unfold pos
  rw [sq]
  exact (Layout.pack_lt ((h.size x).trans hd.2.2) (mem_range.mp hj)).trans_le
    (Nat.mul_le_mul_left _ hd.1.le)

lemma Row.move (h : Row g x s) (hf : Frame a s t) (ha : 106 ≤ a) : Row g x t := by
  have lo (i) (hi : i < 96) := hf.nat i (by unfold Safe; omega)
  have up (i) (hi : 159 < i) := hf.nat i (by unfold Safe; omega)
  refine ⟨h.toConfig,(lo _ (by decide)).trans h.one,(lo _ (by decide)).trans h.zero,
    (lo _ (by decide)).trans h.step,(lo _ (by decide)).trans h.stride,
    (lo _ (by decide)).trans h.base,(up _ (by decide)).trans h.period,
    (up _ (by decide)).trans h.window,(up _ (by decide)).trans h.logSize,
    (up _ (by decide)).trans h.count,(up _ (by decide)).trans h.guide,
    (up _ (by decide)).trans_lt h.label,?_,fun j hj ↦ ?_,fun j hj ↦ ?_,fun j hj ↦ ?_,
    fun j hj ↦ ?_,fun j hj ↦ ?_,fun i hi ↦ ?_⟩
  · rw [up 231 (by decide),up _ (h.highSlot _ _),h.rank]
  · exact (up _ (h.highSlot _ _)).trans (h.exponent j hj)
  · exact (up _ (h.highSlot _ _)).trans (h.bit j hj)
  · exact (up _ (h.highSlot _ _)).trans (h.turn j hj)
  · exact (up _ (h.highSlot _ _)).trans (h.header j hj)
  · exact (hf.real _ (by have := h.highSlot 27 (pos g x j); unfold Safe; omega)).trans
      (h.score j hj)
  · exact (hf.real _ (by unfold Safe scalar; omega)).trans (h.cache i hi)

def block (n : ℕ) := plus (reg 31) (times (lit n) (reg 9))
def site := load (plus (block 160) (reg 231))
def cell (n j : ℕ) := plus (block n) (plus (times site (reg 165)) (reg j))

lemma block_of_regs (h : Config g) (hbase : s.nat 31 = g.base) (hstep : s.nat 9 = g.step)
    (ha : 106 ≤ a) (hl : a ≤ d) (hd : d+2 ≤ 159)
    (hi : i ≤ 250) : Gives p₀ g.bound a s d (block i) N (slot g i) := by
  have hb := h.bounds
  have hs : i*g.step ≤ g.bound := by
    have ht := Nat.mul_le_mul hi (show g.step ≤ g.step by rfl)
    unfold Guide.bound limit
    omega
  unfold slot
  rw [← hbase,← hstep]
  refine plus_ok (reg_ok (by omega) (by unfold Safe; omega))
    (times_ok (lit_ok (by omega) hi) (reg_ok (by omega) (by unfold Safe; omega))
      (by omega) (by omega) (by omega) (by omega) ?_) hl (by omega) (by omega) ?_
  · rw [hstep]; omega
  · rw [hstep]; exact hs

lemma block_ok (h : Row g x s) (ha : 106 ≤ a) (hl : a ≤ d) (hd : d+2 ≤ 159)
    (hi : i ≤ 250) : Gives p₀ g.bound a s d (block i) N (slot g i) :=
  block_of_regs h.toConfig h.base h.step ha hl hd hi

lemma site_ok (h : Row g x s) (ha : 106 ≤ a) (hl : a ≤ d) (hd : d+2 ≤ 159) :
    Gives p₀ g.bound a s d site N (g.rank x) := by
  have hb := h.bounds
  have hh := h.label
  rw [← h.rank]
  exact load_ok (plus_ok (block_ok h ha hl hd (by decide))
    (reg_ok (by omega) (by unfold Safe; omega)) hl (by omega) (by omega) (by omega))
    hl (by omega) (by have := h.highSlot 160 (s.nat 231); unfold Safe; omega)

lemma cell_ok (h : Row g x s) (ha : 106 ≤ a) (hl : a ≤ d) (hd : d+3 ≤ 159)
    (hn : i ≤ 250) (hj : s.nat c ∈ levels k) (hs : Safe a c) :
    Gives p₀ g.bound a s d (cell i c) N (slot g i + pos g x (s.nat c)) := by
  have hb := h.bounds
  have hr := h.size x
  have hp := h.pos_lt x hj
  have hc := mem_range.mp hj
  apply plus_ok (block_ok h ha hl (by omega) hn) _ hl (by omega) (by omega) (by omega)
  unfold pos
  rw [← h.count]
  refine plus_ok (times_ok (site_ok h ha (by omega) (by omega))
    (reg_ok (by omega) (by unfold Safe; omega)) (by omega) (by omega)
    (by omega) (by omega) ?_) (reg_ok (by omega) hs) (by omega) (by omega) (by omega) (by omega)
  rw [h.count]; omega

end OnlineMetricMatching.RunningTime.RAM.Tables
