module

public import OnlineMetricMatching.PathAllocation.Rounding.EnsembleEquations

/-!
# Array semantics of row moves

Keep the full count matrix and only one row of token locations. The
sampled index is a read-only parameter. Neither array stores charges.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.EnsembleScript
open Finset Function
open scoped Classical

variable {D n : ℕ} {X : Type}

structure State (D : ℕ) (X : Type) (n : ℕ) where
  rows : Rows D X
  tokens : Fin n → X

def Valid (r : Fin D) (s : State D X n) : Prop := inventory s.tokens = s.rows r

abbrev Move := Instruction

def scan {α : Type} [ScanOrder α] (p : α → Prop) : Option α :=
  (ScanOrder.slots α).find? fun x ↦ decide (p x)

def first {α : Type} [ScanOrder α] (fallback : α) (p : α → Prop) : α :=
  (scan p).getD fallback

theorem scan_eq {α : Type} [ScanOrder α] (p : α → Prop) (test : α → Bool)
    (ok : ∀ x, test x = true ↔ p x) : scan p = (ScanOrder.slots α).find? test := by
  have eq : (fun x ↦ decide (p x)) = test := by
    funext x
    exact Bool.eq_iff_iff.mpr (by simp [ok])
  rw [scan, eq]

theorem scan_pick {α : Type} [ScanOrder α] {p : α → Prop} (h : ∃ x, p x) :
    scan p = some (pick h).val :=
  pick_scan h _ (fun _ ↦ by simp)

theorem first_pick {α : Type} [ScanOrder α] (fallback : α)
    {p : α → Prop} (h : ∃ x, p x) : first fallback p = (pick h).val := by
  rw [first, scan_pick h]
  rfl

/-- A failing scan returns the supplied fallback. -/
theorem first_default {α : Type} [ScanOrder α] (fallback : α)
    {p : α → Prop} (miss : ∀ x, ¬ p x) : first fallback p = fallback := by
  have empty : ∀ l : List α, (l.find? fun x ↦ decide (p x)) = none := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih => simp [List.find?, miss x, ih]
  rw [first, scan, empty]
  rfl

/-- To replace a scan by an array loop, prove that its answer passes
and that every strictly earlier slot fails. -/
theorem first_eq {α : Type} [ScanOrder α] (fallback : α) {p : α → Prop} {x : α}
    (ok : p x) (before : ∀ z, ScanOrder.index z < ScanOrder.index x → ¬ p z) :
    first fallback p = x := by
  rw [first_pick fallback (show ∃ z, p z from ⟨x, ok⟩)]
  exact (pick_eq_iff _ x).mpr ⟨ok, before⟩

/-- Update the least live token in the sampled row. On an invalid move
from a missing source the token vector stays unchanged. -/
def token (r : Fin D) (y : Fin n → X) (t : Move D X) : Fin n → X :=
  if r = t.row then
    match scan (fun j ↦ y j = t.src) with
    | some j => update y j t.dst
    | none => y
  else y

def exec (r : Fin D) (s : State D X n) (t : Move D X) : State D X n :=
  ⟨move s.rows t.row t.src t.dst, token r s.tokens t⟩

def execute (r : Fin D) (s : State D X n) (ts : List (Move D X)) : State D X n :=
  ts.foldl (exec r) s

variable [MetricSpace X] {R S T : Rows D X} {c d : Fin D → ℝ} {k l : ℕ}

/-- Erase the proof fields of a trace. Its endpoint is already known. -/
def play (r : Fin D) (w : Walk R S c k) (y : Fin n → X) : State D X n :=
  ⟨S, w.script.val.foldl (token r) y⟩

theorem play_join (r : Fin D) (p : Walk R S c k) (q : Walk S T d l) (y : Fin n → X) :
    play r (p.join q) y = play r q (play r p y).tokens := by
  have eq : (p.join q).script.val = p.script.val ++ q.script.val := rfl
  simp only [play, eq, List.foldl_append]

theorem play_relax (r : Fin D) (p : Walk R S c k) (e : k ≤ l) (y : Fin n → X) :
    play r (p.relax e) y = play r p y := rfl

theorem play_step (r i : Fin D) (a b : X) (live : 0 < R i a) (y : Fin n → X) :
    play r (.step R i a b live) y = exec r ⟨R, y⟩ ⟨i, a, b⟩ := rfl

theorem execute_script (r : Fin D) (w : Walk R S c k) (y : Fin n → X) :
    execute r ⟨R, y⟩ w.script.val = play r w y := by
  induction w generalizing y with
  | stay | step => rfl
  | relax _ _ ih => exact ih y
  | join p q ih jh =>
    have eq : (p.join q).script.val = p.script.val ++ q.script.val := rfl
    rw [eq, play_join, execute, List.foldl_append, ← execute, ← execute, ih]
    exact jh _

theorem play_route (r : Fin D) (w : Walk R S c k) (y : Fin n → X) (e : inventory y = R r) :
    play r w y = ⟨S, (w.route r y e).val⟩ := by
  induction w generalizing y with
  | stay => rfl
  | relax _ _ ih => exact ih y e
  | join p q ih jh =>
    rw [play_join, ih _ e, Walk.route_join]
    exact jh _ (p.route r y e).property.1
  | step R i a b live =>
    rw [play_step]
    by_cases eq : r = i
    · subst i
      rw [Walk.route_step]
      have nz : (∑ j, unitAt (y j) a) ≠ 0 := by
        change inventory y a ≠ 0
        rw [e]
        exact live.ne'
      have hit : scan (fun j ↦ y j = a) =
          some (pick (exists_ne_zero_of_sum_ne_zero nz)).val := by
        apply pick_scan
        intro j
        simp [unitAt, eq_comm]
      simp only [exec, token, ↓reduceIte, hit]
    · rw [Walk.route_other R eq]
      simp [exec, token, eq]

theorem execute_route (r : Fin D) (w : Walk R S c k) (y : Fin n → X) (e : inventory y = R r) :
    execute r ⟨R, y⟩ w.script.val = ⟨S, (w.route r y e).val⟩ :=
  (execute_script r w y).trans (play_route r w y e)

theorem play_valid (r : Fin D) (w : Walk R S c k) (y : Fin n → X) (e : inventory y = R r) :
    Valid r (play r w y) := by
  rw [play_route _ _ _ e]
  exact (w.route r y e).property.1

end OnlineMetricMatching.PathAllocation.EnsembleScript
