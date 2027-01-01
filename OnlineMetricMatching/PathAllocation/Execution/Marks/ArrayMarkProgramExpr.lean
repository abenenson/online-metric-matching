module

public import OnlineMetricMatching.PathAllocation.Execution.Marks.ArrayMarkProgramCode

/-!
# Reading a marker snapshot

`Env` isolates the two distance lookups. The stored copy numbers, current flags
and current maxima are tracked independently in `Tables`.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayMarkProgram

open LocalArrays
open ArraySites (Reads)
open TwoPass

open Finset

/-- The permanent data in chronological coordinates. The two lookups follow
from the rounded metric context in the final driver. -/
structure Env (X : Type) [MetricSpace X] (n : ℕ) (u : Input) (b : ℕ) where
  x : Fin n → X
  a : Fin n → ℝ
  ans : Fin n → ℕ
  nonneg : ∀ i, 0 ≤ a i
  rows : u.n = n
  size : n ≤ u.k
  pos : 1 ≤ u.k
  bound : budget u.k ≤ b
  copy : ∀ {Γ : Scope} {m : Mem} {z : Γ.Val} {i j : Expr Γ ℕ} {t : Fin n},
    Reads u m z 4 b i t.val → Reads u m z 4 b j (ans t) →
    Reads u m z 4 b (ArrayMetric.requestCopy i j).cast (a t)
  pair : ∀ {Γ : Scope} {m : Mem} {z : Γ.Val} {i j : Expr Γ ℕ} {t r : Fin n},
    Reads u m z 4 b i t.val → Reads u m z 4 b j r.val →
    Reads u m z 4 b (ArrayMetric.requests i j).cast (dist (x t) (x r))

variable {X : Type} [MetricSpace X] [Nonempty X] {n b : ℕ} {u : Input}
  (E : Env X n u b) {m : Mem} {F : Fin n → ℕ} {Y : Fin n → ℝ}

/-- The live portion of odd memory. -/
structure Tables (m : Mem) (F : Fin n → ℕ) (Y : Fin n → ℝ) : Prop where
  answer : ∀ i : Fin n, m.nat (2*(8+i.val)+1) = E.ans i
  flag : ∀ i : Fin n, m.nat (2*(8+u.k+i.val)+1) = F i
  score : ∀ i : Fin n, m.real (2*(8+i.val)+1) = Y i

def radius (k l : ℕ) := (K₀ k)⁻¹ ^ 3 * 2 ^ l
def threshold (k l : ℕ) := (K₀ k)⁻¹ ^ 10 * 2 ^ l

def Env.points := markPad E.x (Classical.arbitrary X)
def Env.lengths := markPad E.a 0
def Env.used (l t : ℕ) :=
  MarkScan.spent E.points E.lengths (radius u.k l) (threshold u.k l) t
def Env.batch (l t : ℕ) :=
  MarkScan.batch E.points E.lengths (radius u.k l) (threshold u.k l) t

/-- Numerical encoding of the complete spending set. -/
def Env.bits (l t : ℕ) (j : Fin n) : ℕ := if j.val ∈ E.used l t then 1 else 0

/-- The resources required by a single search. -/
def Env.trial (m : Mem) (l : ℕ) (t : Fin n) :=
  ArrayMarkTrial.Models operands u m () E.points E.lengths (radius u.k l)
    (threshold u.k l) (E.used l t.val) t.val

include E
section
omit [Nonempty X]

theorem room : 32 + 4*u.k ≤ b := by
  have h := E.bound
  unfold budget at h
  omega

theorem levelCount_le : markTop u.k + 1 ≤ b := by
  have h := E.bound
  unfold budget at h
  unfold markTop
  rw [show u.k ^ 3 = u.k * u.k * u.k by ring]
  have h' : Nat.clog 2 (2 * (u.k * u.k * u.k)) ≤ 2 * (u.k * u.k * u.k) :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_self (by decide : 1 < 2)).le
  omega

theorem count_read : Reads u m () 4 b count (markTop u.k + 1) := by
  have h := E.bound
  unfold budget at h
  have k : u.k ≤ b := by omega
  have two : 2 ≤ b := by omega
  have sq : u.k * u.k ≤ b := by omega
  have cube : u.k * u.k * u.k ≤ b := by omega
  refine ⟨⟨Expr.ceilLog_ok 2 _ ⟨two, ⟨⟨trivial, trivial, k, k⟩, trivial, sq, k⟩, two,
    cube⟩ (show 2 * (u.k * u.k * u.k) ≤ b by omega) (by decide) two, trivial⟩, ?_⟩
  unfold markTop
  rw [show u.k ^ 3 = u.k * u.k * u.k by ring]
  rfl

theorem factor_read : Reads u m () 4 b factor (K₀ u.k)⁻¹ := by
  have h := E.bound
  unfold budget at h
  have k : u.k ≤ b := by omega
  have sq : u.k * u.k ≤ b := by omega
  have c : Nat.clog 2 (u.k * u.k) ≤ b :=
    le_trans (Nat.clog_le_of_le_pow (Nat.lt_pow_self (by decide : 1 < 2)).le) sq
  refine ⟨⟨⟨show 1 ≤ b by omega, trivial⟩, ⟨⟨show 10 ≤ b by omega,
    Expr.ceilLog_ok 2 _ ⟨trivial, trivial, k, k⟩ sq (by decide) (by omega), c⟩, trivial⟩, ?_⟩, ?_⟩
  · intro _
    change ((10 + Nat.clog 2 (u.k * u.k) : ℕ) : ℝ) ≠ 0
    positivity
  change (↑(1 : ℕ) : ℝ) / (↑(10 + Nat.clog 2 (u.k * u.k) : ℕ) : ℝ) = _
  rw [← markParameter_cast, markParameter, _root_.sq, Nat.cast_one, one_div]

theorem scale_read {l p : ℕ} (hl : l ≤ markTop u.k) (reg : m.nat 0 = l) (hp : p ≤ 10) :
    Reads u m () 4 b (scale p) ((K₀ u.k)⁻¹ ^ p * 2 ^ l) := by
  have := room E
  have len := levelCount_le E
  have f := factor_read (m := m) E
  have idx : level.eval u m () = l := reg
  refine ⟨⟨⟨by omega, f.ok, show p ≤ b by omega, show p ≤ b by omega⟩,
    ⟨by omega, ⟨show 2 ≤ b by omega, trivial⟩, show 0 < 4 by decide, by rw [idx]; omega⟩,
    by intro eq; cases eq⟩, ?_⟩
  change factor.eval u m () ^ p * (↑(2 : ℕ) : ℝ) ^ level.eval u m () = _
  rw [f.eval, idx, Nat.cast_ofNat]

variable {Γ : Scope} {z : Γ.Val} {i : Expr Γ ℕ} {t : Fin n}

theorem row_read (hi : Reads u m z 4 b i t.val) :
    Reads u m z 4 b (row i) (8+t.val) ∧ 2*(8+t.val)+1 ≤ b := by
  have := room E
  have := E.size
  exact ⟨⟨⟨show 8 ≤ b by omega, hi.ok, hi.eval.trans_le (by omega)⟩,
    congrArg (8 + ·) hi.eval⟩, by omega⟩

theorem flag_read (hi : Reads u m z 4 b i t.val) :
    Reads u m z 4 b (flag i) (8+u.k+t.val) ∧ 2*(8+u.k+t.val)+1 ≤ b := by
  have := room E
  have := E.size
  exact ⟨⟨⟨⟨show 8 ≤ b by omega, trivial, show u.k ≤ b by omega⟩,
    hi.ok, hi.eval.trans_le (by omega)⟩, congrArg (8 + u.k + ·) hi.eval⟩, by omega⟩

theorem cost_read (h : Tables E m F Y) (hi : Reads u m z 4 b i t.val) :
    Reads u m z 4 b (cost i) (E.a t) := by
  obtain ⟨p, hb⟩ := row_read E hi
  refine E.copy hi ⟨⟨p.ok, ?_⟩, ?_⟩
  · rw [p.eval]; exact hb
  change m.nat (2*(row i).eval u m z+1) = _
  rw [p.eval, h.answer]

theorem bit_read (h : Tables E m F Y) (hi : Reads u m z 4 b i t.val) :
    Reads u m z 4 b (Expr.table ℕ (flag i)) (F t) := by
  obtain ⟨p, hb⟩ := flag_read E hi
  refine ⟨⟨p.ok, ?_⟩, ?_⟩
  · rw [p.eval]; exact hb
  change m.nat (2*(flag i).eval u m z+1) = _
  rw [p.eval, h.flag]

end

variable {l : ℕ} {t : Fin n}

section
omit [Nonempty X]

theorem old_read (h : Tables E m F Y) (ht : m.nat 2 = t.val) :
    Reads u m () 4 b oldScore (Y t) := by
  obtain ⟨p, hb⟩ := row_read E (t := t)
    (show Reads u m () 4 b time t.val from ⟨show 1 < 4 by decide, ht⟩)
  refine ⟨⟨p.ok, ?_⟩, ?_⟩
  · rw [p.eval]; exact hb
  change m.real (2*(row time).eval u m ()+1) = _
  rw [p.eval, h.score]

theorem candidate (h : Tables E m F Y) (hl : l ≤ markTop u.k) (reg : m.nat 0 = l)
    (ht : m.nat 2 = t.val) (j : Fin n) :
    Reads u m ((), j.val) 4 b operands.spent (F j) ∧
    Reads u m ((), j.val) 4 b operands.near
      (if dist (E.x j) (E.x t) ≤ radius u.k l then 1 else 0) ∧
    Reads u m ((), j.val) 4 b operands.cost (E.a j) := by
  have idx : Reads u m ((), j.val) 4 b (Expr.idx (Γ := Scope.empty)) j.val := ⟨trivial, rfl⟩
  have tm : Reads u m () 4 b time t.val := ⟨show 1 < 4 by decide, ht⟩
  have pair := E.pair (t := j) (r := t) idx (tm.outer j.val)
  have rad := scale_read E hl reg (p := 3) (by decide)
  have one : 1 ≤ b := by have := room E; omega
  refine ⟨bit_read E h idx, ⟨⟨pair.ok, rad.ok, fun _ ↦ one, fun _ ↦ Nat.zero_le _⟩, ?_⟩,
    cost_read E h idx⟩
  change (if (ArrayMetric.requests Expr.idx time.outer).cast.eval u m ((), j.val) ≤
    (scale 3).eval u m () then (1 : ℕ) else 0) = _
  rw [rad.eval]
  exact congrArg (fun w ↦ if w ≤ radius u.k l then (1 : ℕ) else 0) pair.eval

end

/-- Snapshot certification for the complete trial, including safety. -/
theorem snapshot (h : Tables E m (E.bits l t.val) Y) (hl : l ≤ markTop u.k)
    (reg : m.nat 0 = l) (ht : m.nat 2 = t.val) :
    ArrayMarkTrial.Safe operands u m () 4 b ∧ E.trial m l t := by
  have tm : Reads u m () 4 b time t.val := ⟨show 1 < 4 by decide, ht⟩
  have c := cost_read E h tm
  have r := scale_read E hl reg (p := 3) (by decide)
  have d := scale_read E hl reg (p := 10) (by decide)
  have row (j : ℕ) (hj : j < t.val) := candidate E h hl reg ht ⟨j, hj.trans t.isLt⟩
  have eq : operands.t.eval u m () = t.val := ht
  refine ⟨⟨?_, tm.ok, r.ok, d.ok, c.ok, ?_⟩, eq, r.eval, d.eval, ?_, ?_, ?_, ?_⟩
  · rw [eq]
    have := room E
    have := E.size
    omega
  · rw [eq]
    exact fun j hj ↦ ⟨(row j hj).1.ok, (row j hj).2.1.ok, (row j hj).2.2.ok⟩
  · rw [Env.lengths, markPad_val]
    exact c.eval
  · exact fun j hj ↦ (row j hj).1.eval
  · intro j hj
    simp only [Env.points, markPad, dite_eq_left t.isLt, dite_eq_left (hj.trans t.isLt)]
    exact (row j hj).2.1.eval
  · intro j hj
    rw [Env.lengths, markPad, dite_eq_left (hj.trans t.isLt)]
    exact (row j hj).2.2.eval

/-- A saved cut carries the specification of the original memory through the writes. -/
def Decision (l : ℕ) (t : Fin n) (q : ℕ) : Prop :=
  ∃ m : Mem, E.trial m l t ∧ (ArrayMarkTrial.chosen operands).eval u m () = q

theorem self_iff {q : ℕ} (d : Decision E l t q) :
    t.val ∈ E.batch l t.val ↔ q ≤ t.val := by
  obtain ⟨m, h, rfl⟩ := d
  exact ArrayMarkTrial.mem_takeRows_self operands h

end OnlineMetricMatching.PathAllocation.ArrayMarkProgram
