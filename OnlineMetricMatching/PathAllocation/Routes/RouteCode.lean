module

public import OnlineMetricMatching.PathAllocation.Routes.RouteCodeEdges

/-!
# Reference codes for the routed row charge

`route_code` gives the code test of a single new offer. It needs only
eligibility on the positive entries, so the extension destination may
be selected after the reference weights are fixed. `routed_code` applies
this to any feasible plan. `LiftRoutes.sum_pay` identifies the sum of
the resulting payments with the lift objective.
-/

@[expose] public section
noncomputable section

open Finset Real
open scoped Classical

namespace OnlineMetricMatching.PathAllocation

/-- Positive extension mass forces positive collapsed mass and eligibility.
This applies also when old and new offers are indexed by a sum type. -/
theorem Routed.edge_of_pos {O T D : Type*} [Fintype O] [Fintype T] [Fintype D]
    {edge : O → T → Prop} {s : O → ℝ} {q : T → ℝ} {allowed : O → T → D → Prop}
    {z : O → T → D → ℝ} (hz : Routed edge s q allowed z) {o t d}
    (hp : 0 < z o t d) : edge o t := by
  by_contra h
  have hc : 0 < collapse z o t :=
    hp.trans_le (single_le_sum (fun y _ ↦ hz.nonneg o t y) (mem_univ d))
  exact hc.ne' (hz.feasible.support o t h)

namespace RouteTree

variable {X C O : Type} {N : ℕ} {H : RouteTree X C N} {J : ℕ} {v : H.Vertex}
  [Fintype X] {P : H.Offers O} {S : Finset X} {δ M B K : ℝ} {f : H.Vertex → ℝ}

local notation "R" => H.routes J P S v
local notation "E" => LiftRoutes.paid (H.routes J P S v) δ f
local notation "m" => min J (H.ht v)

/-- The factor M applies only to the levels that can be traversed.
One unit of incoming scale pays for padding, and one more (times M)
covers the possible last jump. The same weights work for all allocations. -/
theorem PrefixWeights.code {eligible : H.Vertex → Prop} {A : ℝ}
    (a : H.PrefixWeights J v eligible B A)
    (hd : 0 < δ) (hu : δ < 1) (hf : (R).Fits f)
    (cap : ∀ j ≤ J+1, liftCoeff δ j ≤ M)
    (jump : log (Fintype.card X) ≤ (4 : ℝ)^J)
    (size : (J : ℝ) + 1 ≤ A) (budget : 1 + M * (A + 1) ≤ K) :
    ∃ b, ∀ y : H.Vertex → H.Vertex → ℝ, (∀ t d, 0 < y t d → eligible t) →
      RowCharge.Code (E) y b K (H.len v) B := by
  have hr := H.len_pos v
  have hm := (liftCoeff_pos hd hu 0).le.trans (cap 0 (by omega))
  have coeff (i) : 0 < (E).coeff i := by
    apply mul_pos (liftCoeff_pos hd hu _)
    cases i with
    | inl w => exact H.len_pos w
    | inr x => exact H.len_pos (H.terminal J v x)
  have : Nonempty X := ⟨H.site v⟩
  obtain ⟨b, pos, same, kraft⟩ := pad coeff a.raw_nn hr
  have total : ((J : ℝ) + 2) * (M * H.len v) + H.len v ≤ K * H.len v := by
    have h : (J : ℝ) + 2 ≤ A + 1 := by linarith
    calc
      _ = (1 + M * ((J : ℝ) + 2)) * H.len v := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((add_le_add_right (mul_le_mul_of_nonneg_left h hm) _).trans budget) hr.le
  have step (j : ℕ) (hj : j ≤ m) (z : X) :
      (E).coeff (.inl (H.node (H.ht v - j) z)) = liftCoeff δ j * H.scale v j :=
    base_coeff _ j hj (H.ht_node _ _ ((Nat.sub_le _ _).trans (H.present v).1))
  have endstep (x : X) (hl : (R).level (.inr x) = J+1)
      (he : (R).len (.inr x) = H.scale v J) :
      (E).coeff (.inr x) ≤ M * H.scale v J := by
    change liftCoeff δ ((R).level (.inr x)) * (R).len (.inr x) ≤ _
    rw [hl, he]
    exact mul_le_mul_of_nonneg_right (cap _ le_rfl) (H.scale_pos v J).le
  -- Keep the membership decision used by Code abstract during reindexing.
  have decompose (t d : H.Vertex) (g : H.Vertex ⊕ X → ℝ)
      (dec : ∀ i, Decidable ((t,d) ∈ (E).path i)) :
      ∑ i, @ite ℝ ((t,d) ∈ (E).path i) (dec i) (g i) 0 =
        (∑ w, if (t,d) ∈ (R).path (.inl w) then g (.inl w) else 0) +
        (∑ x, if (t,d) ∈ (R).path (.inr x) then g (.inr x) else 0) := by
    rw [Fintype.sum_sum_type]
    congr 1 <;> refine sum_congr rfl fun i _ ↦ ?_ <;> congr 1
  refine ⟨b, fun y hy ↦ ⟨fun i ↦ (coeff i).le, hf, pos,
    kraft.trans ((add_le_add_left (a.kraft (P := P) (S := S) (f := f) hm cap) _).trans total),
    ?_, ?_⟩⟩
  · rintro ⟨t,d⟩ hp
    obtain ⟨ht, _, z, hz, _, _⟩ := a.route t (hy t d hp)
    refine le_trans (decompose t d (E).coeff _).le ?_
    rw [sum_base ht hz]
    have le : ((J : ℝ) + 1) * (M * H.len v) + M * H.len v ≤ K * H.len v := by
      apply le_trans _ total
      linarith
    refine le_trans (add_le_add ?_ ?_) le
    · refine le_trans (sum_le_card_nsmul _ _ (M * H.len v) fun j hj ↦ ?_) ?_
      · have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
        rw [step j hj']
        exact mul_le_mul (cap j (by omega)) (H.scale_le v j) (H.scale_pos v j).le hm
      · rw [nsmul_eq_mul, card_range, Nat.cast_add, Nat.cast_one]
        exact mul_le_mul_of_nonneg_right (by gcongr; exact min_le_left _ _) (by positivity)
    · exact sum_jump_le (P := P) (S := S) (d := d) ht _ (by positivity) fun x _ hl he ↦
        (endstep x hl he).trans (mul_le_mul_of_nonneg_left (H.scale_le v J) hm)
  · rintro ⟨t,d⟩ hp
    obtain ⟨ht, hb, z, hz, hp', loss⟩ := a.route t (hy t d hp)
    refine le_trans (decompose t d (fun i ↦ (E).coeff i * RowCharge.loss (b i)) _).le ?_
    rw [sum_base ht hz]
    have le : M * (A * B) + M * H.len v ≤ K * B := by
      calc
        _ ≤ M * (A * B) + M * B := by gcongr
        _ = M * (A + 1) * B := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (hr.le.trans hb)
    refine le_trans (add_le_add ?_ ?_) le
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left loss hm)
      rw [mul_sum]
      refine sum_le_sum fun j hj ↦ ?_
      have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
      let w := H.node (H.ht v - j) z
      have raw : a.raw (.inl w) = a.p j w :=
        a.base_eq j hj' w (H.ht_node _ _ ((Nat.sub_le _ _).trans (H.present v).1))
      have bw := (same _ ((hp' j hj').trans_eq raw.symm)).trans raw
      have unit : a.p j w ≤ 1 :=
        (single_le_sum (fun u _ ↦ a.nn j hj' u) (mem_univ w)).trans (a.mass j hj')
      rw [step j hj', bw, mul_assoc]
      exact mul_le_mul_of_nonneg_right (cap j (by omega))
        (mul_nonneg (H.scale_pos v j).le (RowCharge.loss_nonneg ⟨(hp' j hj').le, unit⟩))
    · refine sum_jump_le (P := P) (S := S) (d := d) ht _ (by positivity) ?_
      intro x lt hl he
      have raw : a.raw (.inr x) = (Fintype.card X : ℝ)⁻¹ := ite_eq_left lt
      have bw := (same _ (lt_of_lt_of_eq (by positivity) raw.symm)).trans raw
      rw [bw, RowCharge.loss, log_inv, neg_neg]
      refine le_trans (mul_le_mul (endstep x hl he) jump (log_natCast_nonneg _)
        (mul_nonneg hm (H.scale_pos v J).le)) ?_
      rw [mul_assoc, scale, div_mul_cancel₀ _ (by positivity)]

variable {U : Type} [Fintype U] [MetricSpace X] {D : CellData X U} {x : X}

/-- A single offer at v. Only the positive entries have to use eligible
terminals. No hypothesis on their relative masses is needed. -/
theorem route_code (o : O) (hd : 0 < δ) (hu : δ < 1) (hf : (R).Fits f)
    (cap : ∀ j ≤ J+1, liftCoeff δ j ≤ M)
    (jump : log (Fintype.card X) ≤ (4 : ℝ)^J)
    (budget : 1 + M * (3 + log D.radii.card + 4 * J) ≤ K)
    (ds : D.Scales) (hr : D.r = H.len v) (hq : D.Q = H.finer J v)
    (names : H.Determines J v D)
    (witness : ∀ t, P.edge v o t → t ∈ H.terminals J v ∧
      ∃ z u, D.Witness x z u B ∧ H.Above t (H.leaf z))
    {y : H.Vertex → H.Vertex → ℝ} (support : ∀ t d, 0 < y t d → P.edge v o t) :
    ∃ b, RowCharge.Code (E) y b K (H.len v) B := by
  obtain ⟨a⟩ := prefix_weights ds hr hq names witness
  obtain ⟨b,h⟩ := a.code hd hu hf cap jump (by linarith [log_natCast_nonneg D.radii.card])
    (K := K) (by linarith)
  exact ⟨b,h y support⟩

/-- Specialization to the actual lift plans, with no optimality requirement. -/
theorem routed_code [Fintype O] (o : O) (hd : 0 < δ) (hu : δ < 1) (hf : (R).Fits f)
    (cap : ∀ j ≤ J+1, liftCoeff δ j ≤ M)
    (jump : log (Fintype.card X) ≤ (4 : ℝ)^J)
    (budget : 1 + M * (3 + log D.radii.card + 4 * J) ≤ K)
    (ds : D.Scales) (hr : D.r = H.len v) (hq : D.Q = H.finer J v)
    (names : H.Determines J v D)
    (witness : ∀ t, P.edge v o t → t ∈ H.terminals J v ∧
      ∃ z u, D.Witness x z u B ∧ H.Above t (H.leaf z))
    {q : H.Vertex → ℝ} {z : O → H.Vertex → H.Vertex → ℝ} (hz : z ∈ (R).Plans q) :
    ∃ b, RowCharge.Code (E) (z o) b K (H.len v) B :=
  route_code o hd hu hf cap jump budget ds hr hq names witness
    (fun _ _ hp ↦ Routed.edge_of_pos hz hp)

end RouteTree
end OnlineMetricMatching.PathAllocation
