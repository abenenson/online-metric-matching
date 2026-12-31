module

public import OnlineMetricMatching.RunningTime.Paths.ShortestLabels

/-!
# Cheapest augmentation of a prefix optimum

Each round's final scan adds the edge of the arriving request to each residual
distance. Every competing injection has a tail avoiding its first copy,
and the residual table bounds this tail. The chosen terminal is precisely
the label to report online. Earlier rounds win ties across first copies.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.Paths
open Finset Function

variable {n k : ℕ} {a b : Fin n → Fin k} {s t f : Fin k} {i j : Fin n}
  {r : ℕ} {C : Fin n → Fin k → ℝ}

structure Output (n k : ℕ) where
  best : Fin (n+1) → Fin k
  fresh : Fin k

variable (C : Fin n → Fin k → ℝ) (w : Fin k → ℝ) (a : Fin n → Fin k)

def finish (s : Fin k) (q : Label n k) : Entry (Output n k) :=
  ⟨w s + q.key,push s q.data.2,q.data.1⟩

def lastScan (D : Table n k) := scan fun s ↦ (D.get s).map (finish w s)

def layers : ℕ → Table n k × Option (Entry (Output n k))
  | 0 =>
    let D := Vector.ofFn (initial a)
    (D,lastScan w D)
  | r+1 =>
    let prev := layers r
    let D := Vector.ofFn (relax C a prev.1)
    (D,prefer prev.2 (lastScan w D))

def solve := (layers C w a n).2

lemma layers_table (r : ℕ) : (layers C w a r).1 = table C a r := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [layers,table,ih]

lemma layers_next (r : ℕ) :
    (layers C w a (r+1)).2 = prefer (layers C w a r).2 (lastScan w (table C a (r+1))) := by
  simp only [layers,table,layers_table]

lemma layers_source {e : Entry (Output n k)} (he : (layers C w a r).2 = some e) :
    ∃ l ≤ r, lastScan w (table C a l) = some e ∧
      ∀ m < l, ¬ Beats (layers C w a m).2 e.key := by
  have back (l : ℕ) (h : ¬ Beats (layers C w a l).2 e.key) :
      ∀ m ≤ l, ¬ Beats (layers C w a m).2 e.key := by
    induction l with
    | zero => intro m hm; rwa [Nat.eq_zero_of_le_zero hm]
    | succ l ih =>
      intro m hm
      rcases eq_or_lt_of_le hm with rfl|hl
      · exact h
      rw [layers_next] at h
      exact ih (fun he ↦ h (prefer_left he)) m (Nat.le_of_lt_succ hl)
  induction r with
  | zero => exact ⟨0,le_rfl,he,by simp⟩
  | succ r ih =>
    rw [layers_next] at he
    rcases prefer_cases he with he|⟨he,h⟩
    · obtain ⟨l,hl,he,hh⟩ := ih he
      exact ⟨l,Nat.le_succ_of_le hl,he,hh⟩
    exact ⟨_,le_rfl,he,fun m hm ↦ back r h m (Nat.le_of_lt_succ hm)⟩

lemma score_push (s : Fin k) (b : Fin n → Fin k) :
    score (push w C) (push s b) = w s + score C b := by
  simp [score,Fin.sum_univ_succ,push]

lemma layers_bound (ho : Optimal C a) (b : Fin (n+1) → Fin k) (hb : Injective b)
    (hr : (changed a (Fin.tail b)).card ≤ r) :
    Beats (layers C w a r).2 (score (push w C) b - score C a) := by
  suffices Beats (lastScan w (table C a r)) (score (push w C) b - score C a) by
    cases r with
    | zero => exact this
    | succ r => rw [layers_next]; exact prefer_right this
  obtain ⟨s,b,rfl⟩ := Fin.exists_cons b
  obtain ⟨hs,hb⟩ := inj_push.mp hb
  obtain ⟨q,hq,hv⟩ := table_bound ho hb hs hr
  rw [score_push]
  apply scan_le _ s
  rw [hq,Option.map_some]
  refine ⟨_,rfl,?_⟩
  simp only [finish]
  linarith

lemma solve_bound (ho : Optimal C a) (b : Fin (n+1) → Fin k) (hb : Injective b) :
    Beats (solve C w a) (score (push w C) b - score C a) :=
  layers_bound C w a ho b hb (by simpa using card_le_univ (changed a (Fin.tail b)))

lemma solve_some (ho : Optimal C a) (hk : n < k) : (solve C w a).isSome := by
  obtain ⟨b,hb⟩ := feasible (S := Fin k) (n := n+1) (by simpa)
  obtain ⟨q,hq,_⟩ := solve_bound C w a ho b hb
  simp [hq]

structure Correct (e : Entry (Output n k)) : Prop where
  optimal : Optimal (push w C) e.data.best
  fresh : e.data.fresh ∉ used a
  occupied : used e.data.best = insert e.data.fresh (used a)
  path : Path a e.data.fresh (e.data.best 0) (Fin.tail e.data.best)
  increment : e.key = score (push w C) e.data.best - score C a

lemma solve_correct (ho : Optimal C a) {e : Entry (Output n k)} (he : solve C w a = some e) :
    Correct C w a e := by
  have hmin (b : Fin (n+1) → Fin k) (hb : Injective b) :
      e.key ≤ score (push w C) b - score C a := by
    obtain ⟨q,hq,hv⟩ := solve_bound C w a ho b hb
    rw [he] at hq
    cases hq
    exact hv
  obtain ⟨l,_,hl,_⟩ := layers_source C w a he
  obtain ⟨s,hs⟩ := scan_source hl
  obtain ⟨q,hq,rfl⟩ := Option.map_eq_some_iff.mp hs
  obtain ⟨hp,_,hv⟩ := table_path ho hq
  obtain ⟨hi,hf,ht,hu⟩ := hp.legal ho.1
  have hc : (finish w s q).key = score (push w C) (push s q.data.2) - score C a := by
    rw [score_push]
    simp only [finish,hv]
    ring
  refine ⟨⟨inj_push.mpr ⟨hf,hi⟩,?_⟩,ht,(used_push ..).trans hu,?_,hc⟩
  · intro b hb
    exact sub_le_sub_iff_right _ |>.mp (hc.symm.trans_le (hmin b hb))
  simpa only [finish,push,Fin.cons_zero,Fin.tail_cons] using hp

theorem fewest_changes (ho : Optimal C a) {e : Entry (Output n k)}
    (he : solve C w a = some e) (b : Fin (n+1) → Fin k) (hb : Injective b)
    (ht : score (push w C) b = score (push w C) e.data.best) :
    (changed a (Fin.tail e.data.best)).card ≤ (changed a (Fin.tail b)).card := by
  have hv := (solve_correct C w a ho he).increment
  obtain ⟨l,_,hl,hh⟩ := layers_source C w a he
  obtain ⟨s,hs⟩ := scan_source hl
  obtain ⟨q,hq,rfl⟩ := Option.map_eq_some_iff.mp hs
  have ht' := (table_path ho hq).2.1
  apply le_trans (show (changed a (Fin.tail (finish w s q).data.best)).card ≤ l by
    simpa [finish,push] using ht')
  apply le_of_not_gt
  intro h
  apply hh _ h
  rw [hv,← ht]
  exact layers_bound C w a ho b hb le_rfl

def augment (ho : Optimal C a) (hk : n < k) : Output n k :=
  ((solve C w a).get (solve_some C w a ho hk)).data

theorem augment_spec (ho : Optimal C a) (hk : n < k) :
    let q := augment C w a ho hk
    Optimal (push w C) q.best ∧ q.fresh ∉ used a ∧
      used q.best = insert q.fresh (used a) ∧
      Path a q.fresh (q.best 0) (Fin.tail q.best) := by
  have he := solve_correct C w a ho (Option.some_get (solve_some C w a ho hk)).symm
  exact ⟨he.optimal,he.fresh,he.occupied,he.path⟩

end OnlineMetricMatching.RunningTime.Paths
