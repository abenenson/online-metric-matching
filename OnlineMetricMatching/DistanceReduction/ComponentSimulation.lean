module

public import OnlineMetricMatching.DistanceReduction.ComponentHistories
public import OnlineMetricMatching.DistanceReduction.BudgetComponents
public import OnlineMetricMatching.DistanceReduction.IndependentLotteries

/-!
# Concurrent simulation on disjoint components

For each affordable prefix, the optimal assignment witnesses that every local
history is feasible. The simulation itself sees only the component histories. The bounded
aspect comparison uses the sum of the component costs.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.Local
open Finset Function Slice
open scoped Classical

variable {X S : Type} [MetricSpace X] [Fintype S] {v : S → X} {n : ℕ} {B : ℝ}

abbrev Part (X : Type) [MetricSpace X] (B : ℝ) := (graph X B).ConnectedComponent
abbrev label (B : ℝ) (x : X) := (graph X B).connectedComponentMk x
abbrev Index (v : S → X) (c : Part X B) := {i : S // label B (v i) = c}
abbrev Point (S : Type) [Fintype S] (c : Part X B) := Cell c (Fintype.card S)
abbrev Policies (v : S → X) (B : ℝ) := ∀ c : Part X B, Rule (Point S c) (Index v c)

variable (v) in
def supply (c : Part X B) (i : Index v c) : Point S c := ⟨v i.val, i.property⟩

abbrev rows (x : Fin n → X) (c : Part X B) := select c (label B ∘ x)

def input (S : Type) [Fintype S] (x : Fin n → X) (c : Part X B) :
    Fin (rows x c).len → Point S c :=
  fun j ↦ ⟨x ((rows x c).atPos j), color c _ j⟩

/-- The restriction of any affordable offline matching. -/
def restrict {x : Fin n → X} {a : Fin n → S} (ha : cost v x a ≤ B) (c : Part X B) :
    Fin (rows x c).len → Index v c :=
  fun j ↦ ⟨a ((rows x c).atPos j), (within_component ha _).symm.trans (color c _ j)⟩

omit [Fintype S] in
theorem restrict_inj {x : Fin n → X} {a : Fin n → S} (ha : cost v x a ≤ B)
    (hi : Injective a) (c : Part X B) : Injective (restrict ha c) :=
  fun _ _ h ↦ (rows x c).inj (hi (congrArg Subtype.val h))

theorem fits {x : Fin n → X} (h : n ≤ Fintype.card S) (hb : opt v x ≤ B)
    (c : Part X B) : (rows x c).len ≤ Fintype.card (Index v c) := by
  obtain ⟨a, hi, he, _⟩ := exists_optimal v x h
  simpa only [Fintype.card_fin] using
    Fintype.card_le_of_injective _ (restrict_inj (he.le.trans hb) hi c)

/-- A global answer agrees with a local run on the indicated rows. -/
def Agrees {c : Part X B} (p : Rule (Point S c) (Index v c))
    (x : Fin n → X) (a : Fin n → S) (s : Slice n) : Prop :=
  ∃ (z : Fin s.len → Point S c) (h : s.len ≤ Fintype.card (Index v c)),
    (∀ j, (z j).point = x (s.atPos j)) ∧ ∀ j, a (s.atPos j) = (p.run z h j).val

theorem Agrees.skip {c : Part X B} {p : Rule (Point S c) (Index v c)}
    {x : Fin n → X} {y : X} {a : Fin (n + 1) → S} {s : Slice n}
    (h : Agrees p (push y x) a s.skip) : Agrees p x (Fin.tail a) s := by
  obtain ⟨z, hz, hx, ha⟩ := h
  exact ⟨z, hz, hx, ha⟩

theorem Agrees.keep {c : Part X B} {p : Rule (Point S c) (Index v c)}
    {x : Fin n → X} {y : X} {a : Fin (n + 1) → S} {s : Slice n}
    (h : Agrees p (push y x) a s.keep) : Agrees p x (Fin.tail a) s := by
  obtain ⟨z, hz, hx, ha⟩ := h
  change Fin (s.len + 1) → Point S c at z
  obtain ⟨w, z, rfl⟩ := Fin.exists_cons z
  refine ⟨z, Nat.le_of_succ_le hz, fun j ↦ hx j.succ, fun j ↦ ?_⟩
  exact (ha j.succ).trans (congrArg Subtype.val (congrFun (p.past z w hz) j))

variable (p : Policies v B) {x : Fin n → X} (h : n ≤ Fintype.card S) (hb : opt v x ≤ B)

/-- Run each local rule from time zero in its own metric. -/
def play (p : Policies v B) (x : Fin n → X) (h : n ≤ Fintype.card S)
    (hb : opt v x ≤ B) : Fin n → S :=
  (assemble (label B ∘ x) (fun c j ↦ ((p c).run (input S x c) (fits h hb c) j).val)).choose

theorem play_eq (c : Part X B) (j : Fin (rows x c).len) :
    play p x h hb ((rows x c).atPos j) = ((p c).run (input S x c) (fits h hb c) j).val :=
  (assemble (label B ∘ x) (fun c j ↦ ((p c).run (input S x c) (fits h hb c) j).val)).choose_spec c j

theorem legal : Injective (play p x h hb) := by
  intro i j hij
  obtain ⟨s, hs⟩ := (occurs (label B (x i)) (label B ∘ x) i).mpr rfl
  have hc (r : Fin n) : label B (v (play p x h hb r)) = label B (x r) := by
    let c := label B (x r)
    obtain ⟨u, hu⟩ := (occurs c (label B ∘ x) r).mpr rfl
    change label B (v (play p x h hb r)) = c
    conv_lhs => rw [← hu, play_eq]
    exact ((p c).run (input S x c) (fits h hb c) u).property
  obtain ⟨u, hu⟩ := (occurs (label B (x i)) (label B ∘ x) j).mpr
    (by change label B (x j) = _; rw [← hc j, ← hij, hc])
  have he := (congrArg (play p x h hb) hs).trans
    (hij.trans (congrArg (play p x h hb) hu).symm)
  rw [play_eq, play_eq] at he
  exact hs.symm.trans ((congrArg _ ((p _).legal _ _ (Subtype.ext he))).trans hu)

theorem past (y : X) (h' : n + 1 ≤ Fintype.card S) (hb' : opt v (push y x) ≤ B) :
    Fin.tail (play p (push y x) h' hb') = play p x h hb := by
  have hag (c : Part X B) :
      Agrees (p c) x (Fin.tail (play p (push y x) h' hb')) (rows x c) := by
    have ht : Agrees (p c) (push y x) (play p (push y x) h' hb') (rows (push y x) c) :=
      ⟨input S _ c, fits h' hb' c, fun _ ↦ rfl, play_eq _ _ _ _⟩
    have he : rows (push y x) c = if label B y = c then (rows x c).keep
        else (rows x c).skip := by
      unfold rows push
      rw [Fin.comp_cons, select_push]
    rw [he] at ht
    split at ht
    · exact ht.keep
    · exact ht.skip
  funext i
  let c := label B (x i)
  obtain ⟨j, hj⟩ := (occurs c (label B ∘ x) i).mpr rfl
  obtain ⟨z, hz, hx, ha⟩ := hag c
  have he : z = input S x c := funext fun r ↦ Cell.ext_point (hx r)
  subst z
  exact (congrArg _ hj.symm).trans ((ha j).trans
    ((play_eq p h hb c j).symm.trans (congrArg _ hj)))

end OnlineMetricMatching.Local
