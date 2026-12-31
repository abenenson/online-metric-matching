module

public import OnlineMetricMatching.RunningTime.GeometryScales
public import OnlineMetricMatching.RunningTime.Assembly.ComponentKernel

/-!
# Threshold and residue from the first two cached draws

The threshold is read directly. The first eligible residue is the
predecessor of the upper integer endpoint, with truncated subtraction at
zero. A bounded loop of comparisons implements the endpoint operation
even on grid boundaries and at both ends of the tape interval.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM

open Finset Function Cmd SegmentGuides
open Tree.Plan (clamp)
open Scales (L Space levels)
open scoped Classical

local infixr:60 " ;; " => Cmd.seq

variable {k T : ℕ} {p : Ports k T} {s t : State}

lemma offset_val {u : ℝ} (hu : u ≤ 1) (k : ℕ) :
    (offset k u).val = ⌈u * m k⌉₊ - 1 := by
  let n := ⌈u * m k⌉₊
  have hl : n ≤ period k := Nat.ceil_le.mpr (mul_le_of_le_one_left (m_pos k).le hu)
  have hm := period_pos k
  let j : Offset k := ⟨n-1,by omega⟩
  have mem (i : Offset k) : i ∈ eligible k u ↔ n ≤ i.val+1 := by
    simp [eligible,n,Nat.ceil_le]
  have hj : j ∈ eligible k u := (mem _).2 (by dsimp [j]; omega)
  have he : (eligible k u).Nonempty := ⟨j,hj⟩
  rw [offset,dite_eq_left he]
  have ha := (mem _).1 (min'_mem _ he)
  have hb : ((eligible k u).min' he).val ≤ n-1 := min'_le _ j hj
  change _ = n-1
  omega

def firstDraws :=
  op (.loadR 10 5) ;; op (.succ 11 5) ;; op (.loadR 170 11) ;; op (.cast 171 161) ;;
  op (.mul 170 170 171) ;; op (.copyN 169 161) ;; Geometry.roundUp 11 ;; op (.pred 11 11)

structure Outer (k : ℕ) (u : ℝ) (σ : Offset k) (s t : State) : Prop where
  threshold : t.real 10 = u
  residue : t.nat 11 = σ.val
  nat : ∀ j, j ≠ 11 → j ≠ 169 → t.nat j = s.nat j
  real : ∀ j, j ≠ 10 → j ≠ 170 → j ≠ 171 → t.real j = s.real j
  draws : t.draws = s.draws
  remaining : t.remaining = s.remaining

lemma firstDraws_spec (p : Ports k T) (s : State) (hb : s.nat 5 = 256)
    (hm : s.nat 161 = period k) {u y : ℝ} (hu : s.real 256 = u) (hy : s.real 257 = y)
    (hle : y ≤ 1) :
    Exec p firstDraws s (19+5*period k) (Outer k u (offset k y) s) := by
  have hmin : ⌈y * (period k : ℝ)⌉₊ ≤ period k := by
    rw [Nat.ceil_le]
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) hle
  simp [Exec,firstDraws,Cmd.run,Op.apply,State.tick,State.putN,State.putR,advance,
    Geometry.run_roundUp _ _ 11 (by decide),hb,hm,hu,hy,min_eq_right hmin,-Nat.cast_min]
  refine ⟨?_,⟨?_,?_,?_,?_,rfl,rfl⟩⟩
  · omega
  · simp
  · simp [offset_val hle,m]
  · intro j h1 h2
    simp [h1,h2]
  · intro j h1 h2 h3
    simp [h1,h2,h3]

lemma read_outer (p : Ports k T) {d a : ℕ} (hk : 1 ≤ k) (h : Ready k d a p.tape s)
    (hd : 1 ≤ d) (i j : Fin T) (hi : i.val = 0) (hj : j.val = 1)
    (g : GeometryScales k s t) :
    Exec p firstDraws t (19+5*period k)
      (Outer k (clamp (p.tape i)) (offset k (clamp (p.tape j))) t) := by
  have he : k+1 ≤ (k+1)^d := le_self_pow₀ (by omega) (by omega)
  apply firstDraws_spec p t ((g.nat 5 (by decide)).trans h.base) g.period_eq
  · rw [g.real _ (by decide)]
    simpa only [hi,clamp] using h.cache i (by omega)
  · rw [g.real _ (by decide)]
    simpa only [hj,clamp] using h.cache j (by omega)
  · exact max_le zero_le_one (min_le_left _ _)

end OnlineMetricMatching.RunningTime.RAM
