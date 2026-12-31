module

public import OnlineMetricMatching.RunningTime.Paths.CycleDeletion

/-!
# Relaxing the residual graph from free copies

Each table is materialized once before the next round. Entries store
the cost increment, the free terminal label, and the updated assignment.
A round tries all next copies for each occupied copy. The incumbent wins
ties, so a path using fewer edges is preferred at every level.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.Paths
open Finset Function

variable {n k : ℕ} {a b : Fin n → Fin k} {s t f : Fin k} {i j : Fin n}
  {r : ℕ} {C : Fin n → Fin k → ℝ}

abbrev Label (n k : ℕ) := Entry (Fin k × (Fin n → Fin k))
abbrev Table (n k : ℕ) := Vector (Option (Label n k)) k

def advance (C : Fin n → Fin k → ℝ) (a : Fin n → Fin k) (i : Fin n) (t : Fin k)
    (e : Label n k) : Label n k :=
  ⟨e.key + (C i t - C i (a i)),e.data.1,update e.data.2 i t⟩

def row (C : Fin n → Fin k → ℝ) (a : Fin n → Fin k) (D : Table n k) (i : Fin n) :=
  scan fun t ↦ (D.get t).map (advance C a i t)

def relax (C : Fin n → Fin k → ℝ) (a : Fin n → Fin k) (D : Table n k) (s : Fin k) :=
  match owner a s with
  | none => D.get s
  | some l => prefer (D.get s) (row C a D l.data)

def initial (a : Fin n → Fin k) (s : Fin k) : Option (Label n k) :=
  if (owner a s).isSome then none else some ⟨0,s,a⟩

def table (C : Fin n → Fin k → ℝ) (a : Fin n → Fin k) : ℕ → Table n k
  | 0 => Vector.ofFn (initial a)
  | r + 1 => Vector.ofFn (relax C a (table C a r))

lemma table_zero (C : Fin n → Fin k → ℝ) (a : Fin n → Fin k) (s : Fin k) :
    (table C a 0).get s = initial a s := by simp [table,Vector.get]; rfl

lemma table_next (C : Fin n → Fin k → ℝ) (a : Fin n → Fin k) (s : Fin k) (r : ℕ) :
    (table C a (r+1)).get s = relax C a (table C a r) s := by simp [table,Vector.get]; rfl

lemma relax_le {D : Table n k} {d : ℝ} (h : Beats (D.get s) d) :
    Beats (relax C a D s) d := by
  unfold relax
  split
  · exact h
  exact prefer_left h

lemma relax_edge {D : Table n k} {d : ℝ} (ha : Injective a) (i : Fin n)
    (h : Beats (D.get t) d) :
    Beats (relax C a D (a i)) (d + (C i t - C i (a i))) := by
  obtain ⟨l,hl,he⟩ := owner_at ha i
  simp only [relax,hl,he]
  apply prefer_right
  unfold row
  apply scan_le _ t
  obtain ⟨e,hget,hle⟩ := h
  rw [hget,Option.map_some]
  exact ⟨_,rfl,add_le_add_left hle _⟩

lemma relax_cases {D : Table n k} {e : Label n k} (h : relax C a D s = some e) :
    D.get s = some e ∨ ∃ i t q, a i = s ∧ D.get t = some q ∧
      advance C a i t q = e ∧ ¬ Beats (D.get s) e.key := by
  unfold relax at h
  split at h
  · exact Or.inl h
  next l hl =>
    rcases prefer_cases h with h|⟨hr,hlt⟩
    · exact Or.inl h
    obtain ⟨t,ht⟩ := scan_source hr
    obtain ⟨q,hq,he⟩ := Option.map_eq_some_iff.mp ht
    exact Or.inr ⟨_,t,q,owner_some hl,hq,he,hlt⟩

end OnlineMetricMatching.RunningTime.Paths
