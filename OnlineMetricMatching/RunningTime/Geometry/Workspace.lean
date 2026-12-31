module

public import OnlineMetricMatching.RunningTime.Geometry.CenterData

/-!
# The geometry workspace

Geometry has twelve table slots, beginning at policy slot 160. The
scale registers, the local distance matrix and every other component's
workspace are preserved. The commands consume no draws or request queries.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM.Geometry

open Cmd Function Real
local infixr:60 " ;; " => Cmd.seq
variable {k T : ℕ}

open Expr SegmentGuides
open Scales (L)
open scoped Classical
variable {X S : Type} [MetricSpace X] [Fintype X] [Fintype S]
variable {D : Input k X S} {s t : State}

def External (k i : ℕ) := 200 ≤ i ∧ (i < addr k 169 0 ∨ addr k 181 0 ≤ i)

structure Frame (k : ℕ) (s t : State) : Prop where
  nat : ∀ i, i < 166 ∨ External k i → t.nat i = s.nat i
  real : ∀ i, i < 170 ∨ External k i → t.real i = s.real i
  draws : t.draws = s.draws
  remaining : t.remaining = s.remaining

lemma Frame.refl : Frame k s s := ⟨fun _ _ ↦ rfl,fun _ _ ↦ rfl,rfl,rfl⟩

lemma Frame.trans {u : State} (h : Frame k s t) (g : Frame k t u) : Frame k s u :=
  ⟨fun i hi ↦ (g.nat i hi).trans (h.nat i hi),fun i hi ↦ (g.real i hi).trans (h.real i hi),
    g.draws.trans h.draws,g.remaining.trans h.remaining⟩

lemma External.outside {i r : ℕ} (h : External k i) (hr : 169 ≤ r) (hu : r ≤ 180) :
    Outside k r i := by
  rcases h.2 with hh|hh
  · have := Nat.mul_le_mul_right (stride k) hr
    left
    unfold addr at *
    omega
  have := Nat.mul_le_mul_right (stride k) (show r+1 ≤ 181 by omega)
  rw [Nat.succ_mul] at this
  right
  unfold addr at *
  omega

lemma Pass.frame {r : ℕ} {w : Kind} (h : Pass k r w s t) (hr : 169 ≤ r) (hu : r ≤ 180) :
    Frame k s t := by
  refine ⟨?_,?_,h.draws,h.quota⟩
  · rintro i (hi|hi)
    · exact h.low i hi
    exact h.nat i (.inr (le_trans (by decide) hi.1)) (.inr (hi.outside hr hu))
  rintro i (hi|hi)
  · exact h.real i (.inl hi) (.inr (outside_low (by omega) _ _))
  exact h.real i (.inr hi.1) (.inr (hi.outside hr hu))

lemma Frame.slot (h : Frame k s t) {r i : ℕ} (hr : r < 169 ∨ 181 ≤ r) (hi : i < stride k) :
    t.nat (addr k r i) = s.nat (addr k r i) ∧ t.real (addr k r i) = s.real (addr k r i) := by
  have he : External k (addr k r i) := by
    refine ⟨le_trans (by decide) (addr_large ..),hr.imp (fun hl ↦ addr_lt hi hl 0) ?_⟩
    intro hu
    have := Nat.mul_le_mul_right (stride k) hu
    unfold addr
    omega
  exact ⟨h.nat _ (.inr he),h.real _ (.inr he)⟩

lemma Loaded.tick (h : Loaded D s) : Loaded D s.tick :=
  ⟨⟨h.zero,h.one,h.width,h.limit,h.base,h.metric⟩,h.k_eq,h.b_eq,h.m_eq,h.q_eq,h.w_eq,h.offset,
    h.threshold,h.dist_eq⟩

lemma Ranked.tick (h : Ranked D s) : Ranked D s.tick := fun i ↦ h i
lemma Rows.tick {r F} (h : Rows D r F s) : Rows D r F s.tick := fun _ _ ↦ h _ _
lemma Groups.tick (h : Groups D s) : Groups D s.tick :=
  ⟨h.toLoaded.tick,h.ranked.tick,h.classIndex.tick,h.cutBit.tick⟩
lemma Painted.tick (h : Painted D s) : Painted D s.tick := ⟨h.toGroups.tick,h.marks.tick⟩
lemma Positioned.tick (h : Positioned D s) : Positioned D s.tick := ⟨h.toPainted.tick,h.pos.tick⟩

lemma chain {p : Ports k T} {a b : Cmd} {A B r : ℕ} {w : Kind} {P Q : State → Prop}
    (f : Frame k s t)
    (step : Exec p a t.tick A (fun u ↦ Pass k r w t.tick u ∧ P u))
    (hr : 169 ≤ r) (hu : r ≤ 180)
    (next : ∀ u, Frame k s u → Pass k r w t u → P u → Exec p b u B Q) :
    Exec p (a ;; b) t (1+A+B) Q := by
  refine Exec.seq step ?_
  rintro u ⟨h,hp⟩
  have ht : Pass k r w t u := ⟨h.nat,h.real,h.draws,h.quota⟩
  exact next u (f.trans (ht.frame hr hu)) ht hp

end OnlineMetricMatching.RunningTime.RAM.Geometry
