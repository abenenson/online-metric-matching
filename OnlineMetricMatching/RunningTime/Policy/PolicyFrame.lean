module

public import OnlineMetricMatching.RunningTime.Policy.Chronology

/-!
# The replay data preserved by policy computation

A component call may reuse selected registers and the whole bank
above the scratch boundary. The stronger invariant used until the
final service pass preserves even the output buffer. It carries the
projected rows, the normalized distance matrix and the random cache
through every pass.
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

def fixedCell (k i : ℕ) :=
  (i < 10 ∨ 30 < i) ∧ (i < 96 ∨ 256 ≤ i) ∧ i < slot k 29 40 96

structure Safe (k : ℕ) (s t : State) : Prop where
  nat : ∀ i, i ≠ 1 → fixedCell k i → t.nat i = s.nat i
  real : ∀ i, fixedCell k i → t.real i = s.real i
  draws : t.draws = s.draws
  remaining : t.remaining = s.remaining

namespace Safe

lemma refl (s : State) : Safe k s s := ⟨fun _ _ _ ↦ rfl,fun _ _ ↦ rfl,rfl,rfl⟩

lemma tick (s : State) : Safe k s s.tick := ⟨fun _ _ _ ↦ rfl,fun _ _ ↦ rfl,rfl,rfl⟩

lemma trans (f : Safe k s r) (g : Safe k r t) : Safe k s t :=
  ⟨fun i h l ↦ (g.nat i h l).trans (f.nat i h l),fun i h ↦ (g.real i h).trans (f.real i h),
    g.draws.trans f.draws,g.remaining.trans f.remaining⟩

lemma reg (f : Safe k s t) (j : ℕ) (hj : j < 10 ∧ j ≠ 1 ∨ 30 < j ∧ j < 96) :
    t.nat j = s.nat j :=
  f.nat j (by omega) (by unfold fixedCell slot; omega)

omit [Fintype X] in
lemma input {v : S → X} {e : S ≃ Fin (Fintype.card S)} {ω : Tape T} {x : Fin n → X}
    (f : Safe k s t) (h : LocalInput v e k ω x s) (hn : n ≤ Fintype.card S)
    (hs : Fintype.card S ≤ k) :
    LocalInput v e k ω x t := by
  have hpow : (k+1)^2 ≤ (k+1)^40 := Nat.pow_le_pow_right (by omega) (by decide)
  have hl : k*k < (k+1)^40 := lt_of_lt_of_le (by nlinarith) hpow
  have hw : k < (k+1)^40 := lt_of_lt_of_le (by nlinarith) hpow
  refine ⟨⟨(f.reg _ (by decide)).trans h.size,(f.reg _ (by decide)).trans h.one,
    (f.reg _ (by decide)).trans h.zero,(f.reg _ (by decide)).trans h.base,
    (f.reg _ (by decide)).trans h.free,(f.reg _ (by decide)).trans h.len,
    (f.reg _ (by decide)).trans h.width,(f.reg _ (by decide)).trans h.stride,
    f.draws.trans h.draws,?_⟩,(f.reg _ (by decide)).trans h.scratch,
    (f.reg _ (by decide)).trans h.copies,(f.reg _ (by decide)).trans h.rows,?_,?_,?_⟩
  · intro i hi
    exact (f.real _ (by unfold fixedCell slot; omega)).trans (h.cache i hi)
  · intro j hj
    exact (f.reg _ (by omega)).trans (h.pointers j hj)
  · intro i
    obtain ⟨z,hz,he⟩ := h.requests i
    have ha := h.pointers 85 (by decide)
    unfold slot at ha
    refine ⟨z,hz,?_⟩
    rw [f.reg 85 (by decide)]
    exact (f.nat _ (by omega) (by unfold fixedCell slot; omega)).trans he
  · intro i j
    have hp := Geometry.packed_lt (e i).isLt (e j).isLt
    have he := hp.trans_le (Nat.mul_le_mul hs hs)
    have ha := h.pointers 87 (by decide)
    unfold slot at ha
    rw [f.reg 87 (by decide)]
    exact (f.real _ (by unfold fixedCell slot; omega)).trans (h.metric i j)

lemma finish (f : Safe k s r) (h : PolicyFrame r t) (a : s.nat 31 = slot k 29 40 96) :
    PolicyFrame s t := by
  have hr := (f.reg 31 (by decide)).trans a
  refine ⟨?_,?_,h.draws.trans f.draws,h.remaining.trans f.remaining⟩
  · intro i hi l u z v
    rw [a] at v
    rw [h.nat i hi l u (by rwa [f.reg 88 (by decide),f.reg 82 (by decide)]) (by rwa [hr])]
    exact f.nat i hi ⟨l,u,v⟩
  · intro i l u v
    rw [a] at v
    exact (h.real i l u (by rwa [hr])).trans (f.real i ⟨l,u,v⟩)

end Safe

lemma fixed_below (k i : ℕ) (hi : fixedCell k i) : i < addr k 9 0 := by
  have := hi.2.2
  unfold slot at this
  unfold addr stride
  omega

lemma safe_winners (f : Winners.Frame k s t) : Safe k s t := by
  refine ⟨fun i _ hi ↦ f.nat _ ?_ (.inl ?_),fun i hi ↦ f.real _ ?_ (.inl ?_),f.draws,f.remaining⟩
  all_goals
    have := fixed_below k i hi
    unfold fixedCell at hi
    unfold addr at *
    omega

end OnlineMetricMatching.RunningTime.RAM
