module

public import OnlineMetricMatching.PathAllocation.Execution.Policy.TapePolicy

/-!
# Fair words for the uniform replay driver

`transcript` shows that the returned labels depend on the real tape only through
its threshold bits. The state may still contain the original draws. `bounds`
gives both cost guarantees for the same program and the same time budget.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.FairTape

open Finset Function Local MeasureTheory RunningTime RunningTime.Doubling RunningTime.RAM
open scoped Classical BigOperators

variable {k T N e n : ℕ} {C : ℝ} {policy : Cmd} {clock : ℕ → ℕ}
  {X S : Type} [MetricSpace X]

/-- Use the two endpoints of the unit interval as machine draws. -/
def embed (w : Fin T → Fin 2) : RunningTime.Tape T := fun i ↦ (w i).val

/-- Threshold every coordinate, including those the program never consults. -/
def pack (ω : RunningTime.Tape T) : Fin T → Fin 2 :=
  FiniteCoins.bits (Embedding.refl _) ω

private lemma bit_cast (b : Fin 2) : FiniteCoins.bit (b.val : ℝ) = b := by
  fin_cases b <;> norm_num [FiniteCoins.bit, Tree.Plan.clamp]

/-- Every word is recovered exactly, including words on tapes of length zero. -/
theorem pack_embed (w : Fin T → Fin 2) : pack (embed w) = w :=
  funext fun i ↦ bit_cast (w i)

private lemma bits_embed_pack {ι : Type} (l : ι ↪ Fin T) (ω : RunningTime.Tape T) :
    FiniteCoins.bits l (embed (pack ω)) = FiniteCoins.bits l ω :=
  funext fun i ↦ congrFun (pack_embed (pack ω)) (l i)

/-- The choice of sites, the two services and the marker precede the tape.
Both runs use the same layout before and after thresholding. -/
private lemma plays [Fintype X] [Fintype S] (h : TapePolicy.Implementation N e C policy clock)
    (hk : 1 ≤ k) (ht : (k + 1)^29 ≤ T) (v : S → X) (hv : Surjective v)
    (hs : 0 < Fintype.card S) (hm : Fintype.card S ≤ k) (g : TwoPass.Geometry X k)
    (f : S ≃ Fin (Fintype.card S)) :
    ∃ G : (Fin T → Fin 2) → Rule X S, Plays v f k policy (clock k)
      (fun ω : RunningTime.Tape T ↦ G (pack ω)) := by
  have hp := h k T hk ht v hv hs hm g f
  split at hp
  · exact ⟨fun w ↦ TapePolicy.small v f (embed w), hp⟩
  obtain ⟨u, σ, M, _, hp⟩ := hp
  have hn := (Fintype.card_le_of_surjective v hv).trans hm
  let G := TapePolicy.large hk hn ht v f u σ M
  have he : (fun ω ↦ G (embed (pack ω))) = G := by
    funext ω
    unfold G TapePolicy.large TapePolicy.virtualRule FiniteCoins.draw
    rw [bits_embed_pack]
  refine ⟨fun w ↦ G (embed w), ?_⟩
  rw [he]
  exact hp

/-- Each component has one word-indexed rule valid for every request port and numbering. -/
lemma cell [Fintype X] (h : TapePolicy.Implementation N e C policy clock)
    (hk : 1 ≤ k) (ht : (k + 1)^29 ≤ T) {v : Fin k → X} (hv : Surjective v)
    (b : Budgets v) (c : Part X b.val) :
    ∃ G : (Fin T → Fin 2) → Rule (Point (Fin k) c) (Index v c),
      ∀ (p : Ports k T), 0 < b.val → ∀ f : Numbering v c, 0 < Fintype.card (Index v c) →
        ∀ {m : ℕ} (x : Fin m → Point (Fin k) c)
          (hx : m ≤ Fintype.card (Index v c)) (s : State), PolicyInput 29 40 p.tape f x s →
          Exec p policy s (clock k) (fun t ↦ PolicyFrame s t ∧
            ∀ r, t.nat (s.nat 88 + r.rev.val) = (f ((G (pack p.tape)).run x hx r)).val) := by
  by_cases he : 0 < b.val ∧ 0 < Fintype.card (Index v c)
  · let Y := Point (Fin k) c
    let _ : Fintype Y := Fintype.ofFinite _
    let f : Numbering v c := (monoEquivOfFin _ rfl).symm
    have hs : Surjective (supply v c) := by
      intro x
      obtain ⟨i, hi⟩ := hv x.point
      exact ⟨⟨i, by rw [hi]; exact x.inside⟩, Cell.ext_point hi⟩
    have hm : Fintype.card (Index v c) ≤ k := by
      simpa only [Fintype.card_fin] using
        Fintype.card_le_of_injective _ (Subtype.val_injective (p := fun i ↦ label b.val (v i) = c))
    have hu : 0 < b.val / (k : ℝ) := div_pos he.1 (by positivity)
    have hd (x y : Y) (hne : x ≠ y) :
        1 ≤ dist x y / (b.val / k) ∧ dist x y / (b.val / k) ≤ (k : ℝ) ^ 2 := by
      rw [le_div_iff₀ hu, one_mul, div_le_iff₀ hu]
      simpa only [Fintype.card_fin] using
        aspect (Fintype.card_le_of_surjective v hv) he.1 x y hne
    let _ : MetricSpace Y := rescaled Y hu
    obtain ⟨G, hG⟩ := plays (X := Y) h hk ht (supply v c) hs he.2 hm hd f.toEquiv
    refine ⟨G, ?_⟩
    intro p _ a _ m x hx s hi
    rw [Subsingleton.elim a f] at hi ⊢
    exact hG p x hx s
      ⟨hi.toReady, hi.scratch, hi.copies, hi.rows, hi.pointers, hi.requests, hi.metric⟩
  exact ⟨fun _ ↦ orderedRule _ _, fun _ hp _ hn ↦ (he ⟨hp, hn⟩).elim⟩

/-- Index the entire replay by a word, using the actual real tape in the machine. -/
private theorem finite [Finite X] (h : TapePolicy.Implementation N e C policy clock)
    (hk : 1 ≤ k) (ht : (k + 1)^29 ≤ T) (hw : total k 29 40 (responseTime k (clock k)) ≤ T)
    (v : Fin k → X) :
    ∃ R : (Fin T → Fin 2) → Rule X (Fin k), ∀ ω : RunningTime.Tape T,
      Realizes (driver 29 40 (respondCmd policy)) v ω (R (pack ω)) := by
  let _ := Fintype.ofFinite (Set.range v)
  have hv : Surjective (sites v) := by
    rintro ⟨_, i, rfl⟩
    exact ⟨i, rfl⟩
  choose G he using cell h hk ht hv
  let F (w : Fin T → Fin 2) : Doubling.Family (sites v) := fun b c ↦ G b c w
  refine ⟨fun w ↦ (replay (ordered (F w))).rule.pull (nearest v hk), ?_⟩
  intro ω
  let f := F (pack ω)
  apply driver_realizes v ω _ _ ht hw (fun x hn ↦ Persistent v hk f 29 40 ω x hn)
  · intro x _ s hs
    exact Persistent.init hk f (fun _ _ ↦ rfl) hs x
  · intro m x y hn s hs
    have hp : PolicySpec (request v ω y) policy f 29 40 (clock k) :=
      fun b hb c ↦ he b c (request v ω y) hb
    have step := respond_spec k T policy (clock k) v hk f (request v ω y) y
      (fun _ _ ↦ rfl) rfl hp x hn _ hs.receive rfl
    exact step.post fun _ q ↦ ⟨q.1.tick, q.2⟩

private lemma run_subspace {s : Set X} (P : Program) (w : Fin k → s)
    (ω : RunningTime.Tape T) (x : Fin n → s) :
    P.run w ω x = P.run (fun i ↦ (w i : X)) ω (fun i ↦ (x i : X)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Program.run, Program.run, ih (Fin.tail x)]
    rfl

/-- On every feasible history the driver returns the same transcript on any
two tapes with the same threshold bits, even in an infinite ambient space. -/
theorem transcript (h : TapePolicy.Implementation N e C policy clock)
    (hk : 1 ≤ k) (ht : (k + 1)^29 ≤ T) (hw : total k 29 40 (responseTime k (clock k)) ≤ T)
    (v : Fin k → X) (x : Fin n → X) (hn : n ≤ Fintype.card (Fin k))
    {ω η : RunningTime.Tape T} (he : pack ω = pack η) :
    let P := driver 29 40 (respondCmd policy)
    (P.run v ω x).map Prod.snd = (P.run v η x).map Prod.snd := by
  intro P
  let s := Set.range v ∪ Set.range x
  let : Finite s := ((Set.finite_range v).union (Set.finite_range x)).to_subtype
  let w : Fin k → s := fun i ↦ ⟨v i, Or.inl ⟨i, rfl⟩⟩
  let z : Fin n → s := fun i ↦ ⟨x i, Or.inr ⟨i, rfl⟩⟩
  obtain ⟨R, hr⟩ := finite h hk ht hw w
  have answer (u : RunningTime.Tape T) :
      (P.run v u x).map Prod.snd = some (fun i ↦ ((R (pack u)).run z hn i).val) := by
    obtain ⟨t, ht', _⟩ := hr u z hn
    have eq : P.run v u x = _ := (run_subspace P w u z).symm.trans ht'
    exact congrArg (Option.map Prod.snd) eq
  rw [answer, answer, he]

/-- The word-indexed rules are restrictions of the real-tape solution. The
expectation identity uses pointwise agreement, including at null tapes. -/
private theorem fair (h : TapePolicy.Implementation N e C policy clock)
    (hk : 1 ≤ k) (ht : (k + 1)^29 ≤ T) (hw : total k 29 40 (responseTime k (clock k)) ≤ T)
    (v : Fin k → X) {ratio : ℝ} (hs : Solves (driver 29 40 (respondCmd policy)) v T ratio) :
    ∃ R : (Fin T → Fin 2) → Rule X (Fin k),
      (∀ w, Realizes (driver 29 40 (respondCmd policy)) v (embed w) (R w)) ∧
      ∀ {m : ℕ} (x : Fin m → X) (hn : m ≤ Fintype.card (Fin k)),
        (𝔼 w, cost v x ((R w).run x hn)) ≤ ratio * opt v x := by
  obtain ⟨G, hr, hc⟩ := hs
  refine ⟨fun w ↦ G (embed w), fun w ↦ hr (embed w), ?_⟩
  intro m x hn
  have eq (ω : RunningTime.Tape T) :
      (G (embed (pack ω))).run x hn = (G ω).run x hn := by
    have ha := transcript h hk ht hw v x hn (η := ω) (pack_embed (pack ω))
    obtain ⟨_, h₁, _⟩ := hr (embed (pack ω)) x hn
    obtain ⟨_, h₂, _⟩ := hr ω x hn
    dsimp only at ha
    rw [h₁, h₂] at ha
    exact funext fun i ↦ Fin.ext (congrFun (Option.some.inj ha) i)
  rw [← FiniteCoins.bits_integral (Embedding.refl (Fin T))
    (fun w ↦ cost v x ((G (embed w)).run x hn))]
  refine le_trans (le_of_eq (integral_congr_ae (Filter.Eventually.of_forall ?_))) (hc x hn).2.2
  exact fun ω ↦ congrArg (cost v x) (eq ω)

/-- One program and one polynomial budget give both the real-tape guarantee
and a uniform finite expectation with exactly the same cost coefficient. -/
theorem bounds (hp : Poly clock) (hC : 0 ≤ C) (h : TapePolicy.Implementation N 12 C policy clock) :
    ∃ (A d : ℕ) (C' : ℝ), 0 < C' ∧
      ∀ (X : Type) [MetricSpace X] (k : ℕ), 1 ≤ k → ∀ v : Fin k → X,
        let P := driver 29 40 (respondCmd policy)
        let T := A * (k + 1)^d
        let ratio := C' * (10 + Real.log k) * (1 + Real.log (10 + Real.log k)) ^ logLogPower
        Solves P v T ratio ∧ ∃ R : (Fin T → Fin 2) → Rule X (Fin k),
          (∀ w, Realizes P v (embed w) (R w)) ∧
          ∀ {n : ℕ} (x : Fin n → X) (hn : n ≤ Fintype.card (Fin k)),
            (𝔼 w, cost v x ((R w).run x hn)) ≤ ratio * opt v x := by
  obtain ⟨D, hD, localBound⟩ := TapePolicy.normalizedPolicy hC h
  obtain ⟨A, d, hd⟩ := driver_budget (responseTime_poly hp) 29 40
  refine ⟨A, d, 1 + 24 * D, by positivity, ?_⟩
  intro Y _ k hk v P T ratio
  obtain ⟨ht, hw⟩ := hd k
  suffices hs : Solves P v T ratio from ⟨hs, fair h hk ht hw v hs⟩
  refine solves_of_finite ?_ v
  intro Z _ _ w
  have hK := (TwoPass.scales hk).star_one
  have hL := (TwoPass.scales hk).ell_one
  have hf := one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ (n := logLogPower) hL)
  obtain ⟨G, hr, hc⟩ := ComponentPolicy.solves
    (NormalizedPolicy.componentPolicy (localBound k T hk ht)) hk (by positivity) ht hw w
  refine ⟨G, hr, ?_⟩
  intro m x hx
  obtain ⟨hm, hi, he⟩ := hc x hx
  refine ⟨hm, hi, he.trans (mul_le_mul_of_nonneg_right ?_ (opt_nonneg hx))⟩
  change 1 + 24 * (D * TwoPass.star k * TwoPass.ell k ^ logLogPower) ≤
    (1 + 24 * D) * TwoPass.star k * TwoPass.ell k ^ logLogPower
  rw [mul_assoc (1 + 24 * D), add_mul 1, one_mul, mul_assoc 24, mul_assoc D]
  exact add_le_add hf le_rfl

end OnlineMetricMatching.PathAllocation.FairTape
