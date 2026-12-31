module

public import OnlineMetricMatching.RunningTime.TreeCommands.TreeClock
public import OnlineMetricMatching.RunningTime.Redirection.Route

/-!
# Memory shared by routing and private service

A batch stores requests and answers chronologically. The advice,
ordinal, rank and winner tables lie above the answer vector and below
the reserved tree matrix. Only the used entries have to be present.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM.TreeCommands
open Finset Function OnlineMetricMatching.Tree PrivateTree
open scoped Classical

variable {X S : Type} [Fintype X] [Fintype S] {b T n : ℕ} (D : Data X S b T)
variable {k M : ℕ} {s t u : State} (p : Ports k T)
variable {D} {A : Table D}
variable {x : Fin n → X} {y : X} {l : ℕ}

/-- Registers outside the low scratch cells and the indirect address register. -/
abbrev safe (i : ℕ) := i ≠ 1 ∧ (i < 12 ∨ 20 < i) ∧ i ≠ 22 ∧ i ≠ 29 ∧ i ≠ 30

/-- The combined loop may write only scratch, the matrix and the answer vector. -/
structure Preserves (D : Data X S b T) (n : ℕ) (s t : State) : Prop where
  nat : ∀ i, safe i → i < 201 ∨ 229 < i → i < s.nat 88 ∨ s.nat 88+n ≤ i →
    i < s.nat 200 ∨ s.nat 200 + cells D ≤ i → t.nat i = s.nat i
  real : ∀ i, i < 96 ∨ 105 < i → i < 201 ∨ 229 < i → t.real i = s.real i
  draws : t.draws = s.draws
  remaining : t.remaining = s.remaining

/-- Command input at a single time. The last four fields bound the reads that
must survive earlier answers and tree updates. -/
structure Advice (d : Route.Data b) (M n : ℕ) (s : State) : Prop where
  route : Route.Stored d M ((s.putN 12 d.row).putN 13 d.request.val)
  bases : ∀ a, a = 21 ∨ a = 24 ∨ a = 27 ∨ a = 28 → s.nat 88+n ≤ s.nat a
  rank : s.nat 28 + d.request.val < s.nat 200
  ordinal : ∀ j < d.height, s.nat 27 + d.rank d.request * d.height + j < s.nat 200
  target : ∀ j < d.height, s.nat 21 + d.guide j * b + d.row < s.nat 200
  ids : s.nat 24 + d.height*b ≤ s.nat 200

/-- The assembly supplies one advice column per request. -/
structure Batch (A : Table D) (M : ℕ) (ds : Fin n → Route.Data b) (s : State) : Prop where
  ready : Ready A M s
  length : s.nat 82 = n
  feasible : n ≤ Fintype.card S
  low : 256 ≤ s.nat 85
  req : s.nat 85 ≤ M
  below : s.nat 85+n ≤ s.nat 88
  out : s.nat 88 ≤ M
  room : s.nat 88+n ≤ s.nat 200
  requests : ∀ i : Fin n, s.nat (s.nat 85+i.val) = (ds i).request.val
  rows : ∀ i : Fin n, (ds i).row = i.val
  advice : ∀ i : Fin n, Advice (ds i) M n s

variable {ds : Fin n → Route.Data b}

lemma Batch.len (h : Batch A M ds s) : n ≤ M := by
  have he := Fintype.card_congr D.f
  rw [Fintype.card_fin] at he
  exact h.feasible.trans (he.le.trans h.ready.bound)

lemma Batch.high (h : Batch A M ds s) : 256 ≤ s.nat 88 :=
  h.low.trans ((Nat.le_add_right ..).trans h.below)

lemma Preserves.get (f : Preserves D n s t) (lo : 256 ≤ s.nat 88) (hi : 230 ≤ s.nat 200)
    (a : ℕ) (e : safe a := by decide) (h : a < 201 := by decide) : t.nat a = s.nat a :=
  f.nat a e (.inl h) (.inl (by omega)) (.inl (by omega))

lemma Preserves.trans (f : Preserves D n s t) (g : Preserves D n t u)
    (lo : 256 ≤ s.nat 88) (hi : 230 ≤ s.nat 200) : Preserves D n s u := by
  refine ⟨?_,fun a h j ↦ (g.real a h j).trans (f.real a h j),
    g.draws.trans f.draws,g.remaining.trans f.remaining⟩
  intro a e h j l
  rw [g.nat a e h (by rwa [f.get lo hi 88]) (by rwa [f.get lo hi 200]),f.nat a e h j l]

lemma Frame.outer (f : Frame D s t) (n : ℕ) : Preserves D n s t :=
  ⟨fun i e h _ j ↦ f.nat i e.1 e.2.2.1 h j,f.real,f.draws,f.remaining⟩

lemma Preserves.middle (g : Preserves D n s t) (lo : 256 ≤ s.nat 88)
    {i : ℕ} (h : s.nat 88+n ≤ i) (hi : i < s.nat 200) : t.nat i = s.nat i :=
  g.nat i (by unfold safe; omega) (.inr (by omega)) (.inr h) (.inl hi)

/-- Recover the complete routing contract after any earlier rows have been written. -/
lemma Advice.read {d : Route.Data b} (a : Advice d M n s) (g : Preserves D n s t)
    (lo : 256 ≤ s.nat 88) (hi : 230 ≤ s.nat 200)
    (hr : t.nat 12 = d.row) (hq : t.nat 13 = d.request.val) :
    Route.Stored d M t := by
  let v := (s.putN 12 d.row).putN 13 d.request.val
  have get (i : ℕ) (e : safe i) (h : i < 201) : t.nat i = v.nat i := by
    rw [g.get lo hi i e h]
    unfold safe at e
    simp [v,State.putN,show i ≠ 12 by omega,show i ≠ 13 by omega]
  have mid (i : ℕ) (h : s.nat 88+n ≤ i) (h' : i < s.nat 200) :
      t.nat i = v.nat i := by
    rw [g.middle lo h h']
    simp [v,State.putN,show i ≠ 12 by omega,show i ≠ 13 by omega]
  have r : Route.Stored d M v := a.route
  refine ⟨(get 4 (by decide) (by decide)).trans r.zero,hr,hq,
    (get 23 (by decide) (by decide)).trans r.height,
    (get 81 (by decide) (by decide)).trans r.width,?_,r.width_le,r.height_le,r.row_le,
    r.rank_le,r.guide_le,?_,?_,?_,?_⟩
  · intro i h
    rw [get i (by unfold safe; omega) (by omega)]
    exact r.bases _ h
  · rw [g.get lo hi 28,mid _ ((a.bases 28 (by decide)).trans (Nat.le_add_right ..)) a.rank]
    simpa [v,State.putN] using r.rank
  · intro j hj
    have hb := a.bases 27 (by decide)
    rw [g.get lo hi 27,mid _ (by omega) (a.ordinal _ hj)]
    simpa [v,State.putN] using r.ordinal j hj
  · intro j hj
    have hb := a.bases 21 (by decide)
    rw [g.get lo hi 21,mid _ (by omega) (a.target _ hj)]
    simpa [v,State.putN] using r.target j hj
  intro j hj y
  have hb := a.bases 24 (by decide)
  have := a.ids
  have := row_lt hj y
  rw [g.get lo hi 24,mid _ (by omega) (by omega)]
  simpa [v,State.putN] using r.ids j hj y

end OnlineMetricMatching.RunningTime.RAM.TreeCommands
