module

public import OnlineMetricMatching.PathAllocation.Execution.Marks.ArrayMarkProgramLevel
public import OnlineMetricMatching.PathAllocation.Execution.Language.LocalArraysOutput

/-!
# Chronological marks between the two passes

`program_spec` starts from arbitrary memory containing the first pass copy numbers.
The same odd addresses in the real bank receive the scales for the second pass.
`budget_poly` bounds the common address and loop budget.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayMarkProgram

open LocalArrays
open ArraySites (Reads)
open TwoPass

open Finset

section Run
variable {X : Type} [MetricSpace X] [Nonempty X] {n b : ℕ} {u : Input}
  (E : Env X n u b) {m : Mem} {F : Fin n → ℕ} {Y : Fin n → ℝ}

/-- The maximum after processing the first p levels. -/
def Env.running : ℕ → Fin n → ℝ
  | 0 => E.a
  | p + 1 => E.advance p (Env.running p)

/-- Batches in the finite chronological indexing of the mathematical marker. -/
def Env.batches := onlineBatches (K₀ u.k) (markTop u.k) E.a E.x

/-- The final scale of each chronological row. -/
def Env.output := rowScale u.k (K₀ u.k) (markTop u.k) E.a E.batches

theorem running_le (i : Fin n) (p : ℕ) (z : ℝ) :
    E.running p i ≤ z ↔ E.a i ≤ z ∧
      ∀ l < p, i.val ∈ E.batch l i.val → threshold u.k l ≤ z := by
  induction p with
  | zero => simp [Env.running]
  | succ p ih =>
    rw [Env.running, Env.advance]
    by_cases mem : i.val ∈ E.batch p i.val
    · rw [ite_eq_left mem, max_le_iff, ih]
      exact ⟨fun ⟨⟨a, prev⟩, cur⟩ ↦ ⟨a, fun l hl h ↦
        (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hl)).elim (fun e ↦ prev l e h)
          (fun e ↦ e.symm ▸ cur)⟩,
        fun ⟨a, all⟩ ↦ ⟨⟨a, fun l hl ↦ all l (by omega)⟩, all p (by omega) mem⟩⟩
    rw [ite_eq_right mem, ih]
    exact ⟨fun ⟨a, prev⟩ ↦ ⟨a, fun l hl h ↦
      prev l (by have : l ≠ p := by rintro rfl; contradiction
                 omega) h⟩,
      fun ⟨a, all⟩ ↦ ⟨a, fun l hl ↦ all l (by omega)⟩⟩

/-- Identify the maximum with the supremum over all charges, including zero charges. -/
theorem running_end (i : Fin n) :
    E.running (markTop u.k + 1) i =
      max (E.a i) (univ.sup' univ_nonempty (markCharge (K₀ u.k) (markTop u.k) E.batches i)) := by
  have mem (l : Fin (markTop u.k + 1)) : i ∈ E.batches l i ↔ i.val ∈ E.batch l.val i.val :=
    mem_levelBatches ..
  apply le_antisymm
  · refine (running_le E i _ _).mpr ⟨le_max_left .., ?_⟩
    intro l hl h
    let j : Fin (markTop u.k + 1) := ⟨l, hl⟩
    apply le_trans _ (le_max_right ..)
    apply le_trans _ (le_sup' _ (mem_univ j))
    rw [markCharge, ite_eq_left ((mem j).mpr h)]
    exact le_rfl
  have h := (running_le E i (markTop u.k + 1) _).mp le_rfl
  refine max_le h.1 (sup'_le _ _ fun l _ ↦ ?_)
  unfold markCharge
  split
  · rename_i hit
    exact h.2 l.val l.isLt ((mem l).mp hit)
  exact (E.nonneg i).trans h.1

theorem levels_spec (h : Tables E m F E.a) :
    (count.traverse 4 0 oneLevel).Safe u b m ∧
      ∃ G, Tables E ((count.traverse 4 0 oneLevel).run u m) G
        (E.running (markTop u.k+1)) := by
  let I := fun p a ↦ ∃ G, Tables E a G (E.running p)
  have step : ∀ p < markTop u.k + 1, ∀ a : Mem, a.nat (2*0) = p → I p a →
      oneLevel.Safe u b a ∧ Keep 1 a (oneLevel.run u a) ∧ I (p+1) (oneLevel.run u a) := by
    rintro p hp a idx ⟨G, tab⟩
    obtain ⟨hs, k, next⟩ := oneLevel_spec E tab (Nat.le_of_lt_succ hp) idx
    exact ⟨hs, k, _, by rw [Env.running]; exact next⟩
  obtain ⟨hs, _, out⟩ := traverse (by decide : 0 < 4) (count_read E) (levelCount_le E)
    (scratch E (by unfold scratchSize; omega)) I
    (fun ⟨G, tab⟩ f ↦ ⟨G, tab.frame f⟩) ⟨F, by rw [Env.running]; exact h⟩ step
  exact ⟨hs, out⟩

theorem finish_read (h : Tables E m F Y) {t : Fin n} (ht : m.nat 2 = t.val)
    (val : Y t = E.running (markTop u.k + 1) t) :
    Reads u m () 4 b finishScore (E.output t) := by
  have f := factor_read E (m := m)
  have old := old_read E h ht
  have len := room E
  let lo : RealE := (Expr.lit 1).cast / Expr.k.cast
  let hi : RealE := factor ^ 6 * oldScore
  have floor : Reads u m () 4 b lo (u.k : ℝ)⁻¹ := by
    refine ⟨⟨⟨show 1 ≤ b by omega, trivial⟩, ⟨trivial, trivial⟩, ?_⟩, ?_⟩
    · intro _
      change (u.k : ℝ) ≠ 0
      exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt E.pos)
    change (↑(1 : ℕ) : ℝ) / u.k = _
    rw [Nat.cast_one, one_div]
  have upper : Reads u m () 4 b hi ((K₀ u.k)⁻¹ ^ 6 * E.running (markTop u.k + 1) t) := by
    refine ⟨⟨⟨by omega, f.ok, show 6 ≤ b by omega, show 6 ≤ b by omega⟩,
      old.ok, by intro eq; cases eq⟩, ?_⟩
    change factor.eval u m () ^ 6 * oldScore.eval u m () = _
    rw [old.eval, val, f.eval]
  refine ⟨⟨floor.ok, upper.ok, fun _ ↦ upper.ok, fun _ ↦ floor.ok⟩, ?_⟩
  change (if lo.eval u m () ≤ hi.eval u m () then hi.eval u m () else lo.eval u m ()) = _
  rw [← max_def, floor.eval, upper.eval, running_end, Env.output, rowScale]

/-- Run on arbitrary initial storage. The first pass answer cells are preserved. -/
theorem run (ans : ∀ i : Fin n, m.nat (2*(8+i.val)+1) = E.ans i) :
    program.Safe u b m ∧ ∃ G, Tables E (program.run u m) G E.output := by
  let flags₀ := fun i : Fin n ↦ m.nat (2*(8+u.k+i.val)+1)
  let scores₀ := fun i : Fin n ↦ m.real (2*(8+i.val)+1)
  have start : Tables E m flags₀ scores₀ := ⟨ans, fun _ ↦ rfl, fun _ ↦ rfl⟩
  obtain ⟨hs, tab⟩ := sweep_spec E start E.a (cost time) (by unfold scratchSize; omega)
    (fun t m idx h ↦ cost_read E h ⟨show 1 < 4 by decide, idx⟩)
  obtain ⟨hl, G, maxes⟩ := levels_spec E tab
  obtain ⟨hf, out⟩ := sweep_spec E maxes E.output finishScore (by unfold scratchSize; omega)
    (fun t m idx h ↦ finish_read E h idx (by simp [mix]))
  rw [program, Stmt.Safe, Stmt.Safe, Stmt.run, Stmt.run]
  exact ⟨⟨hs, hl, hf⟩, G, out⟩

end Run

variable {X S : Type} [MetricSpace X] [Fintype S] {n b k T : ℕ}
  {u : Input} {m : Mem} {v : S → X} {f : S ≃ Fin (Fintype.card S)}
  {x : Fin n → X} {a : Fin n → S}

/-- Package an integer realization of a metric for the array lookup interface. -/
def integerMetric (d : X → X → ℕ) (agree : ∀ p q, (d p q : ℝ) = dist p q) : SiteMetric X where
  dist := d
  refl p := by exact_mod_cast (agree p p).trans (dist_self p)
  sep p q h := dist_eq_zero.mp (by rw [← agree, h, Nat.cast_zero])
  symm p q := Nat.cast_injective (R := ℝ) (by rw [agree, agree, dist_comm])
  triangle p q r := by
    have h := dist_triangle p q r
    simp only [← agree] at h
    exact_mod_cast h

variable [Nonempty X]

/-- Interface for an integer metric context, independent of the chosen site enumeration. -/
theorem context_spec [Fintype X] {e : Fin (Fintype.card X) ≃ X} {D : SiteMetric X}
    (ctx : ArrayMetric.Context u b v f x e D)
    (agree : ∀ p q, (D.dist p q : ℝ) = dist p q)
    (rows : u.n = n) (size : n ≤ u.k) (pos : 1 ≤ u.k) (bound : budget u.k ≤ b)
    (ans : ∀ i : Fin n, m.nat (2*(8+i.val)+1) = (f (a i.rev)).val) :
    program.Safe u b m ∧ ∀ i : Fin n,
      (program.run u m).real (2*(8+i.val)+1) = (onlineMarker u.k v f).marks x a i.rev := by
  let A := auxLengths (v ∘ f.symm) (x ∘ Fin.rev) (f ∘ a ∘ Fin.rev)
  let E : Env X n u b := {
    x := x ∘ Fin.rev
    a := A
    ans := fun i ↦ (f (a i.rev)).val
    nonneg := fun _ ↦ dist_nonneg
    rows := rows
    size := size
    pos := pos
    bound := bound
    copy := by
      intro Γ m z i j t hi hj
      have h := ctx.requestCopy (r := t.rev) (c := a t.rev)
        (by rw [Fin.rev_rev]; exact hi) hj (i := i) (j := j) (a := m) (s := 4) (z := z)
      refine ⟨⟨h.ok, trivial⟩, ?_⟩
      change ((ArrayMetric.requestCopy i j).eval u m z : ℝ) = A t
      rw [h.eval, agree]
      simp [A, auxLengths]
    pair := by
      intro Γ m z i j t r hi hj
      have h := ctx.requests (r := t.rev) (t := r.rev) (i := i) (j := j) (a := m) (s := 4)
        (z := z) (by rw [Fin.rev_rev]; exact hi) (by rw [Fin.rev_rev]; exact hj)
      refine ⟨⟨h.ok, trivial⟩, ?_⟩
      change ((ArrayMetric.requests i j).eval u m z : ℝ) = _
      rw [h.eval, agree]
      rfl }
  obtain ⟨hs, _, tab⟩ := run E ans
  refine ⟨hs, fun i ↦ (tab.score i).trans ?_⟩
  exact (congrFun (onlineMarker_chronological u.k v f x a) i).symm

/-- The complete marker between the two passes. Input and output vectors are
newest first, while both tables are chronological. No condition is imposed on
the initial memory outside the copy numbers, or on repetitions in `a`. -/
theorem program_spec {ω : RunningTime.Tape T} (desc : u.Describes v f k ω x)
    (g : Geometry X k) (hv : Function.Surjective v) (hk : 1 ≤ k)
    (hn : u.n ≤ u.m) (hm : u.m ≤ k) (hb : budget k ≤ b)
    (ans : ∀ i : Fin n, m.nat (2*(8+i.val)+1) = (f (a i.rev)).val) :
    program.Safe u b m ∧ ∀ i : Fin n,
      (program.run u m).real (2*(8+i.val)+1) =
        (letI := rounded X hk
         (onlineMarker k v f).marks x a i.rev) := by
  classical
  have sz := desc.size
  subst k
  let := Fintype.ofSurjective v hv
  have d : ArraySites.Describes u v f := ⟨desc.copies, hm, desc.metric⟩
  have room : ArraySites.budget u.k ≤ b := by
    unfold budget at hb
    unfold ArraySites.budget
    omega
  let raw := fun p q : X ↦ ⌈min (dist p q) ((u.k : ℝ) ^ 2)⌉₊
  let D : SiteMetric X :=
    letI := rounded X hk
    integerMetric raw (fun _ _ ↦ rfl)
  have ctx := ArrayMetric.context hk g room d hv desc.rows
    (by rw [← desc.copies, ← desc.rows]; exact hn) desc.requests (D := D) (fun _ _ ↦ rfl)
  have rows := desc.rows
  let := rounded X hk
  exact context_spec ctx (fun _ _ ↦ rfl) rows (rows.symm.trans_le (hn.trans hm)) hk hb ans

end OnlineMetricMatching.PathAllocation.ArrayMarkProgram
