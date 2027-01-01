module

public import OnlineMetricMatching.PathAllocation.Execution.Hierarchy.ArrayRaw
public import OnlineMetricMatching.PathAllocation.Execution.Randomness.SeedOrder

/-!
# Correctness of the hierarchy scans on a finite draw

`context` connects the array computations to a single relabeled hierarchy. The first
scan keeps a site inside the ball whose rank is at most that of every eligible site
already visited. The second scan keeps the conjunction over the visited suffix.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayRaw

open LocalArrays
open LocalArrays.Expr (index acc lit ifLE)
open ArraySites (Reads siteCount)
open scoped Classical

variable {Γ : Scope} {u : Input} {a : Mem} {z : Γ.Val} {s b : ℕ}
  {r i x y : Expr Γ ℕ}

private theorem liftRead {v : ℕ} (h : Reads u a z s b x v) (j w : ℕ) :
    Reads u a (Γ := Γ.push ℕ) (z, j, w) s b (x.lift ℕ) v := ⟨h.ok, h.eval⟩

private theorem branch {yes no : Expr Γ ℕ} {p q t f : ℕ}
    (hx : Reads u a z s b x p) (hy : Reads u a z s b y q)
    (ht : Reads u a z s b yes t) (hf : Reads u a z s b no f) :
    Reads u a z s b (ifLE x y yes no) (if p ≤ q then t else f) := by
  refine ⟨⟨hx.ok, hy.ok, fun _ ↦ ht.ok, fun _ ↦ hf.ok⟩, ?_⟩
  change (if x.eval u a z ≤ y.eval u a z then yes.eval u a z else no.eval u a z) = _
  rw [hx.eval, hy.eval, ht.eval, hf.eval]

private theorem scanRead {count seed : Expr Γ ℕ} {body : Expr (Γ.push ℕ) ℕ}
    {n v : ℕ} (hc : Reads u a z s b count n) (hb : n ≤ b) (hs : Reads u a z s b seed v)
    (I : ℕ → ℕ → Prop) (init : I 0 v)
    (step : ∀ (j : Fin n) w, I j.val w →
      ∃ t, Reads u a (Γ := Γ.push ℕ) (z, j.val, w) s b body t ∧ I (j.val + 1) t) :
    ∃ t, Reads u a z s b (count.fold seed body) t ∧ I n t := by
  have inv (j : ℕ) (hj : j ≤ n) : I j (seed.scan body u a z j) := by
    induction j with
    | zero => rw [Expr.scan, hs.eval]; exact init
    | succ j ih =>
      obtain ⟨t, ht, hit⟩ := step ⟨j, hj⟩ _ (ih (Nat.le_of_succ_le hj))
      rw [Expr.scan, ht.eval]
      exact hit
  refine ⟨_, ⟨⟨hs.ok, hc.ok, hc.eval.trans_le hb, ?_⟩, ?_⟩, inv n le_rfl⟩
  · intro j hj
    have h := hj.trans_eq hc.eval
    exact (step ⟨j, h⟩ _ (inv j h.le)).choose_spec.1.ok
  change seed.scan body u a z (count.eval u a z) = _
  rw [hc.eval]

variable {X : Type} [Fintype X] {e : Fin (Fintype.card X) ≃ X} {D : SiteMetric X}
  {run : Fin 2} {l t : Fin (Fintype.card X)}

private theorem minimumRead {n : ℕ} {seed count : Expr Γ ℕ} {body : Expr (Γ.push ℕ) ℕ}
    {start : Fin n} (hc : Reads u a z s b count n) (hb : n ≤ b)
    (hs : Reads u a z s b seed start.val) (dist rank : Fin n → ℕ) (rad : ℕ)
    (inside : dist start ≤ rad)
    (step : ∀ j w : Fin n, Reads u a (Γ := Γ.push ℕ) (z, j.val, w.val) s b body
      (if dist j ≤ rad then if rank w ≤ rank j then w.val else j.val else w.val)) :
    ∃ w : Fin n, Reads u a z s b (count.fold seed body) w.val ∧ dist w ≤ rad ∧
      ∀ j, dist j ≤ rad → rank w ≤ rank j := by
  let I := fun (m v : ℕ) ↦ ∃ w : Fin n, v = w.val ∧ dist w ≤ rad ∧
    ∀ j : Fin n, j.val < m → dist j ≤ rad → rank w ≤ rank j
  have init : I 0 start.val := ⟨start, rfl, inside, fun j hj ↦ (Nat.not_lt_zero _ hj).elim⟩
  have nextStep (j : Fin n) (v : ℕ) (h : I j.val v) :
      ∃ t, Reads u a (Γ := Γ.push ℕ) (z, j.val, v) s b body t ∧ I (j.val + 1) t := by
    obtain ⟨w, rfl, hw, hm⟩ := h
    refine ⟨_, step j w, ?_⟩
    have keep (hkeep : dist j ≤ rad → rank w ≤ rank j) : I (j.val + 1) w.val := by
      refine ⟨w, rfl, hw, fun p hp hd ↦ ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hp) with hlt | heq
      · exact hm p hlt hd
      obtain rfl : p = j := Fin.ext heq
      exact hkeep hd
    split
    · rename_i hj
      split
      · exact keep fun _ ↦ by assumption
      rename_i hr
      refine ⟨j, rfl, hj, fun p hp hd ↦ ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hp) with hlt | heq
      · exact (le_of_not_ge hr).trans (hm p hlt hd)
      exact le_of_eq (congrArg rank (Fin.ext heq).symm)
    exact keep fun h ↦ by contradiction
  obtain ⟨_, h, w, rfl, hw, hm⟩ := scanRead hc hb hs I init nextStep
  exact ⟨w, h, hw, fun j ↦ hm j j.isLt⟩

private theorem compareRead {p q : X} (hb : 1 ≤ b)
    (hx : Reads u a z s b x (e.symm p).val) (hy : Reads u a z s b y (e.symm q).val) :
    Reads u a z s b (ifLE x y (Expr.indicator y x) (lit 0)) (if p = q then 1 else 0) := by
  have zero : Reads u a z s b (lit 0) 0 := ⟨Nat.zero_le _, rfl⟩
  have one : Reads u a z s b (lit 1) 1 := ⟨hb, rfl⟩
  simpa only [Expr.indicator, ← ite_and, ← le_antisymm_iff, Fin.val_injective.eq_iff,
    e.symm.injective.eq_iff] using branch hx hy (branch hy hx one zero) zero

private theorem suffixRead {start : ℕ} (hb : budget u.k ≤ b)
    (hi : Reads u a z s b i start) (P : Fin (topLevel u.k + 1) → Prop)
    (test : ∀ (j : Fin (topLevel u.k + 1)) (w : ℕ),
      Reads u a (Γ := Γ.push ℕ) (z, j.val, w) s b
        (sameRaw (r.lift ℕ) (index ℕ) (x.lift ℕ) (y.lift ℕ)) (if P j then 1 else 0)) :
    Reads u a z s b (sameRefined r i x y)
      (if ∀ j, start ≤ j.val → P j then 1 else 0) := by
  let agree := fun m ↦ ∀ j : Fin (topLevel u.k + 1), j.val < m → start ≤ j.val → P j
  let I := fun m w ↦ w = (if agree m then 1 else 0 : ℕ)
  have one := (one_le _).trans hb
  have init : I 0 1 := by simp [I, agree]
  suffices h : ∃ w, Reads u a z s b (sameRefined r i x y) w ∧ I (topLevel u.k + 1) w by
    obtain ⟨w, hw, eq⟩ := h
    simpa only [show w = _ from eq, agree, Fin.isLt, true_implies] using hw
  refine scanRead (levels_spec hb) ((levels_le _).trans hb)
    (show Reads u a z s b (lit 1) 1 from ⟨one, rfl⟩) I init ?_
  intro j w hw
  have hn : agree (j.val + 1) ↔ agree j.val ∧ (start ≤ j.val → P j) := by
    constructor
    · exact fun h ↦ ⟨fun l hl ↦ h l (Nat.lt_succ_of_lt hl), h j (Nat.lt_succ_self _)⟩
    rintro ⟨hp, hj⟩ l hl
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hl) with h | h
    · exact hp l h
    exact (Fin.ext h : l = j).symm ▸ hj
  have hacc : Reads u a (Γ := Γ.push ℕ) (z, j.val, w) s b (acc ℕ) w := ⟨trivial, rfl⟩
  refine ⟨_, branch (liftRead hi j.val w) (y := index ℕ) (q := j.val) ⟨trivial, rfl⟩
    (branch (x := lit 1) (p := 1) ⟨one, rfl⟩ (test j w) hacc
      (no := lit 0) (f := 0) ⟨Nat.zero_le _, rfl⟩) hacc, ?_⟩
  unfold I at hw ⊢
  by_cases h : start ≤ j.val <;> by_cases hp : P j <;> simp [hw, hn, h, hp]

section Draw

variable {S : Type} [Fintype S] {v : S → X} {f : S ≃ Fin (Fintype.card S)}
  {n T : ℕ} {rows : Fin n → X} {ω : RunningTime.Tape T}
  (metric : ArrayMetric.Context u b v f rows e D) (hb : budget u.k ≤ b)
  (hk : 0 < u.k) (hn : Fintype.card X ≤ u.k) (hN : topLevel u.k + 1 ≤ 3*u.k)
  (ht : (u.k+1)^29 ≤ T)
  (hc : ∀ t : Fin T, t.val < (u.k+1)^29 → u.cache t.val = max 0 (min 1 (ω t)))
  (run : Fin 2)

include metric hb hc in
private theorem rawRead {j : Fin (topLevel u.k + 1)}
    (hr : Reads u a z s b r run.val) (hi : Reads u a z s b i j.val)
    (hx : Reads u a z s b x l.val) :
    Reads u a z s b (raw r i x)
      (e.symm (D.raw (SeedOrder.tape e (FiniteCoins.draw hk hn hN ht e ω run).2)
        j (e l))).val := by
  let tape := (FiniteCoins.draw hk hn hN ht e ω run).2
  let rank := fun p ↦ (e.symm ((tape j).2 (e p))).val
  let dist := fun p ↦ D.dist (e l) (e p)
  let rad := SiteMetric.radius (tape j)
  have bd : ArrayDraw.budget u.k ≤ b := by unfold budget at hb; omega
  have len : Fintype.card X ≤ b := by
    unfold budget ArrayDraw.budget Expr.scaleBudget at hb
    omega
  suffices h : ∃ w : Fin (Fintype.card X), Reads u a z s b (raw r i x) w.val ∧
      dist w ≤ rad ∧ ∀ p, dist p ≤ rad → rank w ≤ rank p by
    obtain ⟨w, hw, hd, hm⟩ := h
    have eq := (SeedOrder.raw_eq_site_iff e tape j D (e l) w).mpr ⟨hd, hm⟩
    change Reads u a z s b _ (e.symm (D.raw (SeedOrder.tape e tape) j (e l))).val
    rw [eq, e.symm_apply_apply]
    exact hw
  refine minimumRead metric.count len hx dist rank rad (by simp [dist, D.refl]) ?_
  intro p w
  let z' : (Γ.push ℕ).Val := (z, p.val, w.val)
  have hr' := liftRead hr p.val w.val
  have hi' := liftRead hi p.val w.val
  have er := hr'.eval.trans_lt run.isLt
  have ei := hi'.eval.trans_le (Nat.le_of_lt_succ j.isLt)
  have radius : Reads u a z' s b (ArrayDraw.radius (r.lift ℕ) (i.lift ℕ)) rad :=
    ⟨ArrayDraw.radius_ok hk bd hr'.ok hi'.ok er ei,
      ArrayDraw.radius_eval hk hn hN ht e rfl hc run j hr'.eval hi'.eval⟩
  have image {q : Fin (Fintype.card X)} {d : Expr (Γ.push ℕ) ℕ}
      (hd : Reads u a z' s b d q.val) :
      Reads u a z' s b (ArrayDraw.rank (r.lift ℕ) (i.lift ℕ) d siteCount) (rank q) := by
    have count : Reads u a z' s b siteCount (Fintype.card X) := metric.count
    exact ⟨ArrayDraw.rank_ok hk bd hr'.ok hi'.ok er ei hd.ok count.ok (count.eval.trans_le hn),
      ArrayDraw.rank_eval hk hn hN ht e rfl hc run j (e q) hr'.eval hi'.eval
        (by rw [e.symm_apply_apply]; exact hd.eval) count.eval⟩
  have hp : Reads u a z' s b (index ℕ) p.val := ⟨trivial, rfl⟩
  have hw : Reads u a z' s b (acc ℕ) w.val := ⟨trivial, rfl⟩
  exact branch (metric.table (liftRead hx p.val w.val) hp) radius
    (branch (image hw) (image hp) hw hp) hw

end Draw

/-- Construct the hierarchy interface from the rounded table and the cache for this run.
The size equality transports only the tape's length index. -/
theorem context {S : Type} [Fintype S] {v : S → X} {f : S ≃ Fin (Fintype.card S)}
    {n k T : ℕ} {rows : Fin n → X} {ω : RunningTime.Tape T}
    (metric : ArrayMetric.Context u b v f rows e D) (hb : budget u.k ≤ b)
    (hk : 0 < k) (hn : Fintype.card X ≤ k) (hN : topLevel k + 1 ≤ 3*k)
    (ht : (k+1)^29 ≤ T) (hu : u.k = k)
    (hc : ∀ t : Fin T, t.val < (k+1)^29 → u.cache t.val = max 0 (min 1 (ω t)))
    (run : Fin 2) :
    Context u b e D run (cast (congrArg (fun m ↦ Tape X (topLevel m + 1)) hu.symm)
      (SeedOrder.tape e (FiniteCoins.draw hk hn hN ht e ω run).2)) := by
  subst k
  let Ω := SeedOrder.tape e (FiniteCoins.draw hk hn hN ht e ω run).2
  have same {Γ : Scope} {a : Mem} {z : Γ.Val} {s : ℕ} {r i x y : Expr Γ ℕ}
      {j : Fin (topLevel u.k + 1)} {l t : Fin (Fintype.card X)}
      (hr : Reads u a z s b r run.val) (hi : Reads u a z s b i j.val)
      (hx : Reads u a z s b x l.val) (hy : Reads u a z s b y t.val) :
      Reads u a z s b (sameRaw r i x y) (if D.raw Ω j (e l) = D.raw Ω j (e t) then 1 else 0) :=
    compareRead ((one_le _).trans hb)
      (rawRead metric hb hk hn hN ht hc run hr hi hx)
      (rawRead metric hb hk hn hN ht hc run hr hi hy)
  have suffix {Γ : Scope} {a : Mem} {z : Γ.Val} {s : ℕ} {r i x y : Expr Γ ℕ}
      {start : ℕ} {l t : Fin (Fintype.card X)}
      (hr : Reads u a z s b r run.val) (hi : Reads u a z s b i start)
      (hx : Reads u a z s b x l.val) (hy : Reads u a z s b y t.val) :
      Reads u a z s b (sameRefined r i x y)
        (if ∀ j, start ≤ j.val → D.raw Ω j (e l) = D.raw Ω j (e t) then 1 else 0) :=
    suffixRead hb hi (fun j ↦ D.raw Ω j (e l) = D.raw Ω j (e t))
      fun j w ↦ same (j := j) (liftRead hr j.val w) ⟨trivial, rfl⟩
        (liftRead hx j.val w) (liftRead hy j.val w)
  change Context u b e D run Ω
  refine ⟨hb, hn, metric.dist_le, metric.count, metric.table,
    rawRead metric hb hk hn hN ht hc run, same, ?_, ?_⟩
  · intro Γ a z s r i x y j l t hr hi hx hy
    simpa only [D.refined_eq_iff, Fin.le_def] using suffix hr hi hx hy
  intro Γ a z s r i x y l t hr hi hx hy
  have h := suffix hr hi hx hy
  rw [ite_eq_left (fun j hj ↦ False.elim (Nat.not_le.mpr j.isLt hj))] at h
  exact h

end OnlineMetricMatching.PathAllocation.ArrayRaw
