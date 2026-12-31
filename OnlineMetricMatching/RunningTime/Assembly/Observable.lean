module

public import OnlineMetricMatching.RunningTime.Assembly.ComponentKernel
public import OnlineMetricMatching.RunningTime.Measurable
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Observable local policies

For each fixed history choose one representative copy for each request and
write the entire local metric into memory. Only the cached tape varies.
`Plays.observable` reads each output label from the resulting measurable run.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.Doubling

open Function RAM
open scoped Classical

variable {X S : Type} [MetricSpace X] [Fintype S] {v : S → X}
    {f : S ≃ Fin (Fintype.card S)} {k T n : ℕ}

/-- The row-major metric addresses are distinct, including for colocated copies. -/
private lemma metric_injective (base : ℕ) (f : S ≃ Fin (Fintype.card S)) :
    Injective fun p : S × S ↦ base + (f p.1).val * Fintype.card S + (f p.2).val := by
  intro p q e
  simp only [Nat.add_assoc, Nat.add_left_cancel_iff] at e
  have h : finProdFinEquiv (f p.1, f p.2) = finProdFinEquiv (f q.1, f q.2) := by
    apply Fin.ext
    change (f p.2).val + Fintype.card S * (f p.1).val =
      (f q.2).val + Fintype.card S * (f q.1).val
    simpa only [Nat.add_comm, Nat.mul_comm] using e
  exact (f.prodCongr f).injective (finProdFinEquiv.injective h)

private lemma banks (L : ℕ) (ht : L ≤ T) (header labels : ℕ → ℕ) (metric : ℕ → ℝ) :
    ∃ s : Tape T → State, Measurable s ∧ ∀ ω,
      (∀ j, j < 256 → (s ω).nat j = header j) ∧
      (∀ j, 256 ≤ j → (s ω).nat j = labels j) ∧
      (∀ j, 256 + L ≤ j → (s ω).real j = metric j) ∧
      (s ω).draws = L ∧ Cached ω L (s ω) := by
  let N (i : ℕ) := if i < 256 then header i else labels i
  let R (ω : Tape T) (i : ℕ) := if hi : 256 ≤ i ∧ i - 256 < L then
    max 0 (min 1 (ω ⟨i - 256, hi.2.trans_le ht⟩)) else metric i
  let s (ω : Tape T) : State := ⟨N, R ω, 0, L, 0⟩
  refine ⟨s, State.measurable_iff.mpr ⟨measurable_const, ?_, measurable_const,
    measurable_const, measurable_const⟩, ?_⟩
  · apply Measurable.of_eval
    intro i
    change Measurable fun ω ↦ R ω i
    unfold R
    split
    · fun_prop
    · exact measurable_const
  intro ω
  refine ⟨fun _ h ↦ ite_eq_left h, fun _ h ↦ ite_eq_right (not_lt.mpr h), ?_, rfl, ?_⟩
  · intro i hi
    exact dite_eq_right (show ¬(256 ≤ i ∧ i - 256 < L) by omega)
  · intro i hi
    change R ω (256 + i.val) = _
    simp [R,hi]

private lemma measurable_input (hv : Surjective v) (ht : (k+1)^29 ≤ T)
    (f : S ≃ Fin (Fintype.card S)) (x : Fin n → X) :
    ∃ s : Tape T → State, Measurable s ∧ ∀ ω, LocalInput v f k ω x (s ω) := by
  choose rep hrep using fun r ↦ hv (x r)
  let row (r : Fin n) := slot k 29 40 85 + r.rev.val
  have hrow : Injective row := fun _ _ e ↦
    Fin.rev_injective (Fin.ext (Nat.add_left_cancel e))
  let addr (p : S × S) := slot k 29 40 87 + (f p.1).val * Fintype.card S + (f p.2).val
  have haddr : Injective addr := metric_injective _ _
  let labels := extend row (fun r ↦ (f (rep r)).val) (fun _ ↦ 0)
  let metric := extend addr (fun p ↦ dist (v p.1) (v p.2)) (fun _ ↦ 0)
  let header (i : ℕ) := match i with
    | 2 => k
    | 3 => 1
    | 4 => 0
    | 5 => 256
    | 6 => 256 + (k+1)^29
    | 7 => (k+1)^29
    | 8 => k+1
    | 9 => (k+1)^40
    | 31 => slot k 29 40 96
    | 81 => Fintype.card S
    | 82 => n
    | _ => slot k 29 40 i
  obtain ⟨s,hs,h⟩ := banks _ ht header labels metric
  refine ⟨s,hs,fun ω ↦ ?_⟩
  obtain ⟨lo,hi,real,draws,cache⟩ := h ω
  have ptr (j : ℕ) (hj : j = 85 ∨ j = 87 ∨ j = 88) : (s ω).nat j = slot k 29 40 j := by
    rcases hj with rfl | rfl | rfl <;> exact lo _ (by decide)
  refine ⟨⟨lo 2 (by decide),lo 3 (by decide),lo 4 (by decide),lo 5 (by decide),
    lo 6 (by decide),lo 7 (by decide),lo 8 (by decide),lo 9 (by decide),draws,cache⟩,
    lo 31 (by decide),lo 81 (by decide),lo 82 (by decide),ptr,?_,?_⟩
  · intro r
    refine ⟨rep r, hrep r, ?_⟩
    rw [ptr 85 (by decide)]
    have hr : 256 ≤ row r := by unfold row slot; omega
    exact (hi (row r) hr).trans (hrow.extend_apply _ _ r)
  · intro i j
    rw [ptr 87 (by decide)]
    have ha : 256 + (k+1)^29 ≤ addr (i,j) := by unfold addr slot; omega
    exact (real (addr (i,j)) ha).trans (haddr.extend_apply _ _ (i,j))

/-- Every policy realized on all local inputs has measurable label events. -/
theorem Plays.observable {cmd : Cmd} {B : ℕ} {G : Tape T → Rule X S}
    (h : Plays v f k cmd B G) (_hk : 1 ≤ k) (_hS : Fintype.card S ≤ k)
    (hv : Function.Surjective v) (ht : (k+1)^29 ≤ T) : ObservableRule G := by
  -- The size bounds from the kernel interface are unnecessary for observation.
  intro n x hn i a
  obtain ⟨s,hs,hi⟩ := measurable_input hv ht f x
  let p (ω : Tape T) : Ports k T := ⟨fun _ _ ↦ 0, none, ω⟩
  let t (ω : Tape T) := (cmd.run (p ω) (s ω)).getD (initial 0)
  have hm : Measurable t :=
    State.measurable_result (cmd.measurable_run (k := k) (fun _ _ ↦ 0) none hs)
  let j := slot k 29 40 88 + i.rev.val
  have he : (fun ω ↦ (f ((G ω).run x hn i)).val) = fun ω ↦ (t ω).nat j := by
    funext ω
    obtain ⟨u,hu,_,_,out⟩ := h (p ω) x hn (s ω) (hi ω)
    have e := out i
    rw [(hi ω).pointers 88 (by decide)] at e
    unfold t
    rw [hu]
    exact e.symm
  have m : Measurable fun ω ↦ (f ((G ω).run x hn i)).val := by
    rw [he]
    exact (State.measurable_iff.mp hm).1.eval
  simpa only [Fin.val_inj, Equiv.apply_eq_iff_eq] using
    measurableSet_eq_fun m (measurable_const (a := (f a).val))

end OnlineMetricMatching.RunningTime.Doubling
