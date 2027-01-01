module

public import OnlineMetricMatching.PathAllocation.Execution.Passes.ArrayPassSpec

/-!
# From two chronological passes to the virtual transcript

`large` and `checks` project the same execution proof. The auxiliary labels
determine the marks on every prefix, including prefixes shorter than the
number of copies. Only the second pass supplies the final transcript.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayPassSpec

open LocalArrays TwoPass TapePolicy
open ArrayPolicy (sigma marker)
open RunningTime.RAM (Poly)
open scoped Classical

variable {Q : ℕ → ScalarChecks} {pass : Fin 2 → Stmt} {cost : ℕ → ℕ}

/-- A polynomial pass bound suffices for the entire command. -/
theorem budget_poly (h : Poly cost) : Poly (budget cost) :=
  h.add ArrayMarkProgram.budget_poly

/-- Unrestricted checks need no additional proof for the marker. -/
theorem markerOK_free : MarkerOK (fun _ ↦ Watch.free) := by
  intro k T hk ht bounds X S _ _ _ _ v hv hm hs g f D hd hb ω n x hn u d m b room a ans
  exact Watch.free_checks u m _

/-- Every prefix admits the same pointwise bounds as a complete history.
The numbered auxiliary labels may even repeat. -/
theorem marker_valid {X S : Type} [MetricSpace X] [Nonempty X] [Fintype S]
    {k n : ℕ} (hk : 1 ≤ k) (v : S → X) (f : S ≃ Fin (Fintype.card S))
    (hm : 1 ≤ Fintype.card S) (hs : Fintype.card S ≤ k)
    (upper : ∀ p q : X, (rounded X hk).dist p q ≤ (k : ℝ)^2)
    (x : Fin n → X) (hn : n ≤ Fintype.card S) (a : Fin n → S) :
    TwoPass.Valid k ((marker hk v f).marks x a) := by
  let := rounded X hk
  have h := (onlineMarks_bound k (K₀ k) (v ∘ f.symm) (x ∘ Fin.rev)
    (f ∘ a ∘ Fin.rev) hm hs hn (K₀_eq_clog k).ge upper).1
  rw [← onlineMarker_chronological] at h
  intro i
  simpa only [marker, Function.comp_apply, Fin.rev_rev, one_div] using
    And.intro (h.floor i.rev) (h.upper i.rev)

private theorem execute (hp : Passes Q pass cost) (hmk : MarkerOK Q)
    (k T : ℕ) (hk : 1 ≤ k) (ht : (k+1)^29 ≤ T) (bounds : SampleParameters.Bounds k)
    {X S : Type} [MetricSpace X] [Fintype X] [Nonempty X] [Fintype S]
    (v : S → X) (hv : Function.Surjective v) (hm : 1 ≤ Fintype.card S)
    (hs : Fintype.card S ≤ k) (g : Geometry X k)
    (f : S ≃ Fin (Fintype.card S)) (D : SiteMetric X)
    (hd : ∀ x y, (rounded X hk).dist x y = (D.dist x y : ℝ))
    (hb : ∀ x y, D.dist x y ≤ k^2)
    (ω : RunningTime.Tape T) {n : ℕ} (x : Fin n → X) (hn : n ≤ Fintype.card S)
    (u : Input) (d : u.Describes v f k ω x) (a : Mem) (b : ℕ) (room : budget cost k ≤ b) :
    ((command pass).Safe u b a ∧ ∀ i : Fin n,
      ((command pass).run u a).nat (2*(8+i.rev.val)+1) =
        (f ((virtualRule hk ((Fintype.card_le_of_surjective v hv).trans hs) ht
          (ArraySites.enum f hv) (sigma hk v hv f D) (marker hk v f) ω).run x hn i)).val) ∧
    (command pass).checks (Q k) u a := by
  have pc : cost k ≤ b := (Nat.le_add_right _ _).trans room
  have mc : ArrayMarkProgram.budget k ≤ b := (Nat.le_add_left _ _).trans room
  have run := hp k T hk ht bounds v hv hm hs g f D hd hb ω x hn u d
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have initial : TwoPass.Valid k (fun _ : Fin n ↦ 1 / (k : ℝ)) :=
    fun _ ↦ ⟨le_rfl, (div_le_one_of_le₀ hk' (by positivity)).trans (one_le_pow₀ hk')⟩
  obtain ⟨s₀, c₀, out₀⟩ := run a b pc 0 _ initial (by
    intro i
    simp [ArrayGameInput.markAt, d.size])
  let draw := FiniteCoins.draw hk ((Fintype.card_le_of_surjective v hv).trans hs)
    (FiniteCoins.levels_le hk) ht (ArraySites.enum f hv) ω
  let aux := (simulation k (sigma hk v hv f D (draw 0))).run x hn
  let m := (pass 0).run u a
  have codes (i : Fin n) : m.nat (2*(8+i.val)+1) = (f (aux i.rev)).val := by
    have h := out₀ i.rev
    rw [Fin.rev_rev] at h
    exact h
  obtain ⟨sm, outm⟩ := ArrayMarkProgram.program_spec d g hv hk
    (by rw [d.rows, d.copies]; exact hn) (d.copies.trans_le hs) mc codes
  have cm := hmk k T hk ht bounds v hv hm hs g f D hd hb ω x hn u d m b mc aux codes
  have upper (p q : X) : (rounded X hk).dist p q ≤ (k : ℝ)^2 := by
    rw [hd]
    exact_mod_cast hb p q
  have valid := marker_valid hk v f hm hs upper x hn aux
  obtain ⟨s₁, c₁, out₁⟩ := run (ArrayMarkProgram.program.run u m) b pc 1 _ valid (by
    intro i
    have h := outm i.rev
    rw [Fin.rev_rev] at h
    exact h.symm)
  rw [command, Stmt.Safe, Stmt.Safe, Stmt.run, Stmt.run, Stmt.checks, Stmt.checks]
  exact ⟨⟨⟨s₀, sm, s₁⟩, out₁⟩, c₀, cm, c₁⟩

/-- The command realizes the two sampled rules with the rounded marker. -/
theorem large (hp : Passes Q pass cost) (hmk : MarkerOK Q) :
    ArrayPolicy.Large (command pass) (budget cost) := by
  intro k T hk ht bounds X S _ _ _ _ v hv hm hs g f D hd hb ω n x hn u d a b room
  exact (execute hp hmk k T hk ht bounds v hv hm hs g f D hd hb ω x hn u d a b room).1

/-- Each scalar check holds in the actual memory at the corresponding step. -/
theorem checks (hp : Passes Q pass cost) (hmk : MarkerOK Q) :
    Checks Q (command pass) (budget cost) := by
  intro k T hk ht bounds X S _ _ _ _ v hv hm hs g f D hd hb ω n x hn u d a b room
  exact (execute hp hmk k T hk ht bounds v hv hm hs g f D hd hb ω x hn u d a b room).2

end OnlineMetricMatching.PathAllocation.ArrayPassSpec
