module

public import OnlineMetricMatching.RunningTime.Commands.Capacity
public import OnlineMetricMatching.GrowthAndCuts.BallGrowth

/-!
# Scale registers before the offset draw

Round logarithms by comparing against a natural counter. The same fixed
linear iteration budget suffices for all the scale parameters. No distance
or random draw enters these computations.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM

open Cmd SegmentGuides Real
open Scales (L log2_pos)

variable {k T : ℕ}

def scaleLimit (k : ℕ) := 256 * (k+1)

lemma scales_le (hk : 1 ≤ k) :
    bits k ≤ scaleLimit k ∧ L k ≤ scaleLimit k ∧ ell k ≤ scaleLimit k ∧
    period k ≤ scaleLimit k ∧ ⌈(L k : ℝ) / m k⌉₊ ≤ scaleLimit k := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hK : K k ≤ 20 + 2 * k := by
    have h := K_upper hk
    unfold Scales.K at h
    linarith [log_le_sub_one_of_pos hk']
  have hb : bits k ≤ 10 + 2*k := by
    unfold K at hK
    exact_mod_cast (show (bits k : ℝ) ≤ 10 + 2 * k by linarith)
  have hL : L k ≤ 256 * (k+1) := by
    exact_mod_cast (show (L k : ℝ) ≤ 256 * (k+1 : ℝ) by
      linarith [SegmentGuides.L_bound hk])
  have he : ell k ≤ 256 * (k+1) := by
    have h := q_bound k
    unfold q at h
    push_cast at h
    exact_mod_cast (show (ell k : ℝ) ≤ 256 * (k+1 : ℝ) by
      linarith [log_le_sub_one_of_pos (SegmentGuides.K_pos k)])
  have hm : m k ≤ 256 * (k+1 : ℝ) := by
    have hp : m k ≤ m k ^ 3 := le_self_pow₀ (m_ge k) (by decide)
    linarith [(cube k).2]
  unfold m at hm
  unfold scaleLimit
  refine ⟨by omega, hL, he, by exact_mod_cast hm, Nat.ceil_le.mpr ?_⟩
  exact (div_le_self (Nat.cast_nonneg _) (m_ge k)).trans (by exact_mod_cast hL)

namespace Geometry

/-- The input is real 170, and natural 169 bounds the count. -/
def ceilStep (d : ℕ) :=
  seq (op (.cast 171 d)) (branch (.realLE 170 171) (op (.copyN d d)) (op (.succ d d)))

def roundUp (d : ℕ) :=
  seq (op (.zero d)) (seq (loop 169 (ceilStep d)) (op (.cast 171 d)))

private lemma ceil_step (p : Ports k T) (s : State) (d : ℕ) :
    (ceilStep d).run p s =
      some (advance ((s.putR 171 (s.nat d)).putN d
        (if ⌈s.real 170⌉₊ ≤ s.nat d then s.nat d else s.nat d + 1)) 4) := by
  simp [ceilStep, Cmd.run, Op.apply, Test.holds, State.tick, State.putR, State.putN,
    advance, Nat.ceil_le]
  split <;> simp_all

private lemma ceil_iters (p : Ports k T) (d : ℕ) (s : State) (n : ℕ) :
    (iterations ((ceilStep d).run p) n s).map (fun t ↦ t.putR 171 (t.nat d)) =
      let a := min (s.nat d + n) (max (s.nat d) ⌈s.real 170⌉₊)
      some (advance ((s.putN d a).putR 171 a) (5*n)) := by
  induction n generalizing s with
  | zero => simp [iterations, State.putR, State.putN, advance]
  | succ n ih =>
    rw [iterations, ceil_step, Option.bind_some, ih]
    simp only [advance, State.tick, State.putN, State.putR, Function.update_self,
      Function.update_idem, Function.update_of_ne (by decide : 170 ≠ 171)]
    rw [show s.ticks + 1 + 4 + 5*n = s.ticks + 5*(n+1) by omega]
    by_cases h : ⌈s.real 170⌉₊ ≤ s.nat d
    · simp [h]
    · have h' : s.nat d + 1 ≤ ⌈s.real 170⌉₊ := by omega
      simp [h,max_eq_right h',max_eq_right (Nat.le_of_succ_le h'),
        Nat.add_assoc,Nat.add_comm 1]

lemma run_roundUp (p : Ports k T) (s : State) (d : ℕ) (hd : 169 ≠ d) :
    (roundUp d).run p s =
      let a := min (s.nat 169) ⌈s.real 170⌉₊
      some (advance ((s.putN d a).putR 171 a) (5 + 5*s.nat 169)) := by
  let r := (s.tick.tick.putN d 0).tick.tick
  have h := ceil_iters p d r (s.nat 169)
  simp only [roundUp,Cmd.run,Op.apply,Option.bind_some]
  rw [show (s.tick.tick.putN d 0).tick.nat 169 = s.nat 169 by simp [State.tick,State.putN,hd]]
  cases he : iterations ((ceilStep d).run p) (s.nat 169) r with
  | none => simp [he] at h
  | some t =>
    rw [he] at h
    simp only [Option.map_some, Option.some.injEq] at h
    change some (t.putR 171 (t.nat d)).tick = _
    rw [h]
    simp [r,State.tick,State.putN,State.putR,advance,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    omega

end Geometry

open Geometry
local infixr:60 " ;; " => Cmd.seq

structure ScaleFrame (s t : State) : Prop where
  nat : ∀ i, (i < 160 ∨ 199 < i) → t.nat i = s.nat i
  real : ∀ i, (i < 160 ∨ 199 < i) → t.real i = s.real i
  draws : t.draws = s.draws
  remaining : t.remaining = s.remaining

lemma ScaleFrame.trans {s t v : State} (a : ScaleFrame s t) (b : ScaleFrame t v) :
    ScaleFrame s v :=
  ⟨fun i hi ↦ (b.nat i hi).trans (a.nat i hi), fun i hi ↦ (b.real i hi).trans (a.real i hi),
    b.draws.trans a.draws, b.remaining.trans a.remaining⟩

def initScales :=
  literal 168 256 ;; mul 169 168 8 ;; literal 166 2 ;; op (.cast 166 166) ;;
  op (.log 167 166) ;; op (.cast 168 2) ;; op (.log 168 168) ;;
  op (.mul 170 166 168) ;; op (.div 170 170 167) ;; roundUp 160 ;;
  op (.succ 165 160) ;; op (.div 170 168 167) ;; roundUp 164 ;;
  literal 168 10 ;; incBy 164 168

structure InitializedScales (k : ℕ) (s t : State) extends ScaleFrame s t where
  limit : t.nat 169 = scaleLimit k
  log2 : t.real 167 = log 2
  levels : t.nat 160 = L k
  width : t.nat 165 = L k + 1
  rounded : t.nat 164 = 10 + bits k

lemma initScales_spec (p : Ports k T) (s : State) (hk : 1 ≤ k) (hs : s.nat 2 = k)
    (hw : s.nat 8 = k+1) :
    Exec p initScales s (10000*(k+1)) (InitializedScales k s) := by
  obtain ⟨hb,hL,_⟩ := scales_le hk
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  unfold bits scaleLimit at hb
  unfold L scaleLimit at hL
  unfold Exec
  simp [initScales, Cmd.run, Op.apply, run_literal, run_incBy,
    run_mul _ _ 169 168 8 (by decide) (by decide),
    run_roundUp _ _ 160 (by decide),run_roundUp _ _ 164 (by decide),
    advance,State.tick,State.putN,State.putR,hs,hw,log2_pos.ne',show 0 < k from hk,
    min_eq_right hb,min_eq_right hL]
  constructor
  · omega
  refine ⟨⟨?_,?_,rfl,rfl⟩,rfl,rfl,rfl,rfl,add_comm ..⟩
  all_goals
    intro i hi
    simp (disch := omega) only [Function.update_of_ne]

def finishScales :=
  literal 168 3 ;; op (.cast 168 168) ;; op (.cast 170 164) ;; op (.log 170 170) ;;
  op (.div 170 170 167) ;; op (.div 170 170 168) ;; roundUp 166 ;;
  mul 162 168 166 ;; op (.cast 170 166) ;; op (.mul 170 170 167) ;;
  op (.exp 170 170) ;; roundUp 161 ;; op (.cast 170 160) ;;
  op (.cast 168 161) ;; op (.div 170 170 168) ;; roundUp 163 ;; op (.succ 163 163)

/-- Six scale outputs, with all registers outside the geometry bank preserved. -/
structure GeometryScales (k : ℕ) (s t : State) extends ScaleFrame s t where
  levels : t.nat 160 = L k
  period_eq : t.nat 161 = period k
  reach : t.nat 162 = q k
  turns : t.nat 163 = 1 + ⌈(L k : ℝ) / m k⌉₊
  rounded : t.nat 164 = 10 + bits k
  width : t.nat 165 = L k + 1

lemma finishScales_spec (p : Ports k T) (s t : State) (hk : 1 ≤ k)
    (h : InitializedScales k s t) :
    Exec p finishScales t (10000*(k+1)) (GeometryScales k s) := by
  obtain ⟨_,_,he,hp,hg⟩ := scales_le hk
  have hE : exp ((ell k : ℝ) * log 2) = (period k : ℝ) := by
    rw [← log_pow,exp_log (by positivity)]
    simp [period]
  have he' : min (scaleLimit k) ⌈log (10 + (bits k : ℝ)) / log 2 / 3⌉₊ = ell k :=
    min_eq_right he
  have hpos : scaleLimit k ≠ 0 := by unfold scaleLimit; omega
  unfold m at hg
  unfold Exec
  simp [finishScales,Cmd.run,Op.apply,advance,State.tick,State.putN,State.putR,
    run_literal,run_roundUp _ _ 166 (by decide), run_roundUp _ _ 161 (by decide),
    run_roundUp _ _ 163 (by decide),run_mul _ _ 162 168 166 (by decide) (by decide),
    -Nat.cast_min,h.levels,h.rounded,h.limit,h.log2,log2_pos.ne',he',hE,min_eq_right hp,
    min_eq_right hg,(period_pos k).ne',hpos]
  constructor
  · unfold scaleLimit at he ⊢
    omega
  refine ⟨h.toScaleFrame.trans ?_,h.levels,rfl,rfl,add_comm ..,h.rounded,h.width⟩
  refine ⟨?_,?_,rfl,rfl⟩
  all_goals
    intro i hi
    simp (disch := omega) only [Function.update_of_ne]

def geometryScales := seq initScales finishScales

theorem geometryScales_spec (p : Ports k T) (s : State) (hk : 1 ≤ k)
    (hs : s.nat 2 = k) (hw : s.nat 8 = k+1) :
    Exec p geometryScales s (20001*(k+1)) (GeometryScales k s) := by
  refine Exec.mono (Exec.seq (s := s) (initScales_spec p s.tick hk hs hw)
    (fun r h ↦ finishScales_spec p s.tick r hk h)) (by omega) ?_
  intro t h
  exact ⟨⟨h.nat,h.real,h.draws,h.remaining⟩,h.levels,h.period_eq,h.reach,h.turns,h.rounded,h.width⟩

end OnlineMetricMatching.RunningTime.RAM
