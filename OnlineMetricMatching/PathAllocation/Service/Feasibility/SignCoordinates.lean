module

public import OnlineMetricMatching.PathAllocation.Routes.RouteTree
public import OnlineMetricMatching.PathAllocation.Solver.Updates.ProbabilityUpdatesRegret

/-!
# Two sign probabilities per tree vertex

`signPrice_lip` and `signPrice_encode` identify the image of the product of
two-point simplexes with the root-normalized Lipschitz prices. Shared edges
cancel at each scale. The root block is unused. `signPrice_pullback` and
`signPrice_quote` give the coefficients in vertex-major, sign-minor order.
-/

@[expose] public section
noncomputable section

open Finset
open scoped Classical

namespace OnlineMetricMatching.PathAllocation.RouteTree

variable {X C : Type*} {N : ℕ} (H : RouteTree X C N)

/-- The positive sign increases the price from parent to child. -/
def signMean (p : Bool → ℝ) := p true - p false

theorem abs_signMean_le {p : Bool → ℝ} (hp : Updates.IsProb p) : |signMean p| ≤ 1 := by
  have e := hp.2
  rw [Fintype.sum_bool] at e
  unfold signMean
  exact abs_le.mpr ⟨by linarith [hp.1 true], by linarith [hp.1 false]⟩

/-- A missing scale contributes no increment. -/
def readSign {V : Type*} (u : V → Bool → ℝ) : Option V → ℝ
  | none => 0
  | some w => signMean (u w)

/-- Sum the signed increments on the root path, with absent scales worth zero. -/
def signPrice (u : H.Vertex → Bool → ℝ) (v : H.Vertex) :=
  ∑ i : Fin N, (4 : ℝ) ^ i.val * readSign u (H.atScale v i)

variable (u : H.Vertex → Bool → ℝ)

/-- Only one scale changes when passing to the parent. -/
theorem signPrice_edge {v : H.Vertex} (hv : H.ht v < N) :
    H.signPrice u v - H.signPrice u (H.parent v) = H.len v * signMean (u v) := by
  unfold signPrice
  rw [← sum_sub_distrib, sum_eq_single_of_mem (⟨H.ht v, hv⟩ : Fin N) (mem_univ _)]
  · simp [atScale, H.ht_parent hv, readSign, len]
  · intro i _ hi
    have ne : i.val ≠ H.ht v := fun e ↦ hi (Fin.ext e)
    unfold parent
    rw [H.scale_node hv]
    by_cases h : H.ht v ≤ i.val
    · simp [atScale, h, show H.ht v + 1 ≤ i.val by omega]
    · simp [atScale, h, show ¬H.ht v + 1 ≤ i.val by omega]

variable [Nonempty X]

@[simp] theorem signPrice_root : H.signPrice u H.root = 0 := by
  apply sum_eq_zero
  intro i _
  simp [atScale, not_le.mpr i.isLt, readSign]

/-- The signed mean is exactly the slope used by the tail value. -/
theorem signPrice_slope [Fintype X] {K : Type*} (mass : ℝ) (tail : H.Vertex → K → ℝ)
    (p : H.Vertex → Bool → ℝ) {v : H.Vertex} (hv : v ∈ (H.tree mass tail).edges) :
    (H.tree mass tail).slope (H.signPrice p) v = signMean (p v) := by
  change (H.signPrice p v - H.signPrice p (H.parent v)) / H.len v = _
  rw [H.signPrice_edge p (H.mem_edges.mp hv), mul_div_cancel_left₀ _ (H.len_pos v).ne']

variable {u}

omit [Nonempty X] in
private theorem price_bound {d : ℝ} (hu : ∀ w, |signMean (u w)| ≤ d) (v w : H.Vertex) :
    H.signPrice u v - H.signPrice u w ≤ d * H.dist v w := by
  unfold signPrice dist
  rw [← sum_sub_distrib, mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  rw [← mul_sub, mul_left_comm d]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  cases H.atScale v i with
  | none =>
    cases H.atScale w i with
    | none => simp [apart, readSign]
    | some y => simpa [apart, readSign] using neg_le_abs (signMean (u y)) |>.trans (hu y)
  | some x =>
    cases H.atScale w i with
    | none => simpa [apart, readSign] using (le_abs_self _).trans (hu x)
    | some y =>
      by_cases e : x = y
      · simp [e, apart]
      · simp only [apart, Option.some.injEq, e, ↓reduceIte, reduceCtorEq, or_self, readSign]
        linarith [(abs_le.mp (hu x)).2, (abs_le.mp (hu y)).1]

omit [Nonempty X] in
/-- Every product point induces a Lipschitz price on all occupied cells. -/
theorem signPrice_lip (hu : ∀ w, Updates.IsProb (u w)) : PriceLip H.dist (H.signPrice u) :=
  fun v w ↦ by simpa using H.price_bound (fun x ↦ abs_signMean_le (hu x)) v w

/-- Root value and incoming differences determine the whole price. -/
private theorem signPrice_eq (p : H.Vertex → Bool → ℝ) (g : H.Vertex → ℝ)
    (hr : g H.root = 0)
    (he : ∀ v, H.ht v < N → g v - g (H.parent v) = H.len v * signMean (p v))
    (v : H.Vertex) : H.signPrice p v = g v := by
  have aux (x : X) (k : ℕ) (hk : k ≤ N) : H.signPrice p (H.node k x) = g (H.node k x) := by
    induction hk using Nat.decreasingInduction with
    | self => simp [hr]
    | of_succ k hk ih =>
      have hv : H.ht (H.node k x) < N := by rw [H.ht_node _ _ hk.le]; exact hk
      have e := (H.signPrice_edge p hv).trans (he _ hv).symm
      rw [H.parent_node x hk.le, ih] at e
      exact sub_left_injective e
  simpa only [H.node_site] using aux (H.site v) _ (H.present v).1

/-- The two masses are (1 ± slope)/2. Use the fair coin at the root. -/
def signEncode (f : H.Vertex → ℝ) (v : H.Vertex) (b : Bool) :=
  if v = H.root then 1 / 2 else
    let t := (f v - f (H.parent v)) / H.len v
    if b then (1 + t) / 2 else (1 - t) / 2

@[simp] theorem signEncode_root (f : H.Vertex → ℝ) (b : Bool) :
    H.signEncode f H.root b = 1 / 2 := by simp [signEncode]

/-- Even slopes of absolute value one give valid (possibly degenerate) laws. -/
theorem signEncode_prob {f : H.Vertex → ℝ} (hf : PriceLip H.dist f) (v : H.Vertex) :
    Updates.IsProb (H.signEncode f v) := by
  by_cases h : v = H.root
  · subst v
    simp [Updates.IsProb]
  have e := H.dist_parent ((H.ne_root v).mp h)
  obtain ⟨hl, hu⟩ := priceRange_of_dist hf (H.len_pos v) e.le
    ((H.dist_symm _ _).trans e).le
  constructor
  · intro b
    cases b <;> simp only [signEncode, h, ↓reduceIte, Bool.false_eq_true] <;> linarith
  · rw [Fintype.sum_bool]
    simp only [signEncode, h, ↓reduceIte, Bool.false_eq_true]
    ring

/-- Reconstruction subtracts exactly the original root price. -/
theorem signPrice_encode (f : H.Vertex → ℝ) (v : H.Vertex) :
    H.signPrice (H.signEncode f) v = f v - f H.root := by
  refine H.signPrice_eq _ (fun w ↦ f w - f H.root) (sub_self _) ?_ v
  intro w hw
  simp only [signMean, signEncode, (H.ne_root w).mpr hw, ↓reduceIte, Bool.false_eq_true]
  have := (H.len_pos w).ne'
  field_simp
  ring

/-- Normalization preserves every quote, including direct extensions. -/
theorem signEncode_quote {O I : Type*} (f : H.Vertex → ℝ) (R : LiftRoutes H.Vertex O I)
    (i : I) : R.quote (H.signPrice (H.signEncode f)) i = R.quote f i := by
  rw [LiftRoutes.quote, LiftRoutes.quote, H.signPrice_encode, H.signPrice_encode,
    sub_sub_sub_cancel_right]

/-- Encoding a realized price recovers every active block, including zero entries. -/
theorem signEncode_price (hu : ∀ w, Updates.IsProb (u w)) {v : H.Vertex} (hv : H.ht v < N) :
    H.signEncode (H.signPrice u) v = u v := by
  have e := (hu v).2
  rw [Fintype.sum_bool] at e
  funext b
  simp only [signEncode, (H.ne_root v).mpr hv, ↓reduceIte, H.signPrice_edge u hv,
    mul_div_cancel_left₀ _ (H.len_pos v).ne', signMean]
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith

private theorem abs_price_bound {d : ℝ} (hu : ∀ w, |signMean (u w)| ≤ d) (v : H.Vertex) :
    |H.signPrice u v| ≤ d * H.dist v H.root := by
  have h := H.price_bound hu H.root v
  rw [H.signPrice_root, H.dist_symm] at h
  refine abs_le.mpr ⟨by linarith, ?_⟩
  simpa only [H.signPrice_root, sub_zero] using H.price_bound hu v H.root

/-- The perturbation estimate holds on the full ambient coordinate space. -/
theorem signPrice_close {p : H.Vertex → Bool → ℝ} {ε : ℝ}
    (h : ∀ w b, |u w b - p w b| ≤ ε) (v : H.Vertex) :
    |H.signPrice u v - H.signPrice p v| ≤ 2 * ε * H.dist v H.root := by
  have e : H.signPrice (u - p) v = H.signPrice u v - H.signPrice p v := by
    refine H.signPrice_eq _ (fun w ↦ H.signPrice u w - H.signPrice p w) (by simp) ?_ v
    intro w hw
    rw [sub_sub_sub_comm, H.signPrice_edge u hw, H.signPrice_edge p hw, ← mul_sub]
    simp only [signMean, Pi.sub_apply, sub_sub_sub_comm]
  rw [← e]
  apply H.abs_price_bound
  intro w
  simp only [signMean, Pi.sub_apply]
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add (h w true) (h w false))

variable [Fintype X]

/-- Diameter over all occupied vertices, including the root and internal cells. -/
def vertexDiameter : ℝ :=
  univ.sup' ⟨(H.root, H.root), mem_univ _⟩ (fun p : H.Vertex × H.Vertex ↦ H.dist p.1 p.2)

theorem dist_le_vertexDiameter (v w : H.Vertex) : H.dist v w ≤ H.vertexDiameter :=
  le_sup' (fun p : H.Vertex × H.Vertex ↦ H.dist p.1 p.2) (mem_univ (v, w))

theorem vertexDiameter_le {D : ℝ} (h : ∀ v w, H.dist v w ≤ D) : H.vertexDiameter ≤ D :=
  sup'_le _ _ fun p _ ↦ h p.1 p.2

/-- A uniform bound on every normalized price. -/
theorem abs_signPrice_le (hu : ∀ w, Updates.IsProb (u w)) (v : H.Vertex) :
    |H.signPrice u v| ≤ H.vertexDiameter := by
  have h := H.abs_price_bound (fun w ↦ abs_signMean_le (hu w)) v
  rw [one_mul] at h
  exact h.trans (H.dist_le_vertexDiameter _ _)

/-- Sup norm on both the vertex prices and the arrays of sign coordinates. -/
theorem norm_signPrice_sub_le (p q : H.Vertex → Bool → ℝ) :
    ‖H.signPrice p - H.signPrice q‖ ≤ 2 * ‖p - q‖ * H.vertexDiameter := by
  have hd := (H.dist_nonneg H.root H.root).trans (H.dist_le_vertexDiameter _ _)
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro v
  rw [Pi.sub_apply, Real.norm_eq_abs]
  refine (H.signPrice_close (ε := ‖p - q‖) ?_ v).trans
    (mul_le_mul_of_nonneg_left (H.dist_le_vertexDiameter _ _) (by positivity))
  intro w b
  simpa only [Pi.sub_apply, Real.norm_eq_abs] using
    (norm_le_pi_norm ((p - q) w) b).trans (norm_le_pi_norm (p - q) w)

/-- Coefficient of block w, sign b, in the price at v. -/
def signCoeff (v w : H.Vertex) (b : Bool) : ℝ :=
  if H.ht w < N ∧ H.Above w v then (if b then H.len w else -H.len w) else 0

omit [Fintype X] in
@[simp] theorem signCoeff_root (v : H.Vertex) (b : Bool) : H.signCoeff v H.root b = 0 := by
  simp [signCoeff]

/-- The inactive root entry contributes zero even though its formal length is positive. -/
theorem abs_signCoeff_le (v w : H.Vertex) (b : Bool) :
    |H.signCoeff v w b| ≤ H.vertexDiameter := by
  unfold signCoeff
  split
  · next h =>
      have he := H.dist_le_vertexDiameter w (H.parent w)
      rw [H.dist_parent h.1] at he
      cases b <;> simpa [abs_of_pos (H.len_pos w)] using he
  · rw [abs_zero]
    exact (H.dist_nonneg v w).trans (H.dist_le_vertexDiameter _ _)

omit [Fintype X] [Nonempty X] in
private theorem above_unchanged {v w : H.Vertex} (hv : H.ht v < N) (hne : w ≠ v) :
    H.Above w v ↔ H.Above w (H.parent v) := by
  refine ⟨fun h ↦ H.above_parent h (lt_of_le_of_ne h.1 ?_),
    fun h ↦ H.above_trans h (H.parent_above hv)⟩
  exact fun e ↦ hne (H.above_unique h (H.above_self v) e.symm)

variable (u)

/-- Vertex-major, sign-minor expansion, valid even off the product of simplexes. -/
theorem signPrice_sum (v : H.Vertex) :
    H.signPrice u v = ∑ w, ∑ b, H.signCoeff v w b * u w b := by
  refine H.signPrice_eq u (fun x ↦ ∑ w, ∑ b, H.signCoeff x w b * u w b) ?_ ?_ v
  · refine sum_eq_zero fun w _ ↦ ?_
    have h : ¬(H.ht w < N ∧ H.Above w H.root) := by
      rintro ⟨hw, ha⟩
      exact hw.not_ge (H.ht_root.ge.trans ha.1)
    simp [signCoeff, h]
  · intro x hx
    rw [← sum_sub_distrib, sum_eq_single_of_mem x (mem_univ x)]
    · have h : ¬H.Above x (H.parent x) := by
        intro ha
        have := ha.1
        rw [H.ht_parent hx] at this
        omega
      simp [signCoeff, H.above_self, hx, h, signMean, mul_add, sub_eq_add_neg]
    · intro w _ hne
      simp only [signCoeff, H.above_unchanged hx hne, sub_self]

/-- Altering the dummy root block has no effect, even off the simplexes. -/
theorem signPrice_congr {p : H.Vertex → Bool → ℝ}
    (h : ∀ w, H.ht w < N → u w = p w) : H.signPrice u = H.signPrice p := by
  funext v
  rw [H.signPrice_sum u, H.signPrice_sum p]
  refine sum_congr rfl fun w _ ↦ ?_
  by_cases hw : w = H.root
  · simp [hw]
  · rw [h w ((H.ne_root w).mp hw)]

/-- Pull back a linear price functional to the individual sign blocks. -/
theorem signPrice_pullback (a : H.Vertex → ℝ) :
    ∑ v, a v * H.signPrice u v =
      ∑ w, ∑ b, (∑ v, a v * H.signCoeff v w b) * u w b := by
  simp only [H.signPrice_sum u, mul_sum, sum_mul, mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_comm

/-- Subtract the two path coefficients before multiplying by a probability. -/
theorem signPrice_sub_sum (x y : H.Vertex) :
    H.signPrice u x - H.signPrice u y =
      ∑ w, ∑ b, (H.signCoeff x w b - H.signCoeff y w b) * u w b := by
  simp only [H.signPrice_sum u, sub_mul, sum_sub_distrib]

/-- Every route step uses source minus destination, including direct jumps. -/
theorem signPrice_quote {O I : Type*} (R : LiftRoutes H.Vertex O I) (i : I) :
    R.quote (H.signPrice u) i =
      ∑ w, ∑ b, ((H.signCoeff (R.src i) w b - H.signCoeff (R.dst i) w b) / R.len i) *
        u w b := by
  rw [LiftRoutes.quote, H.signPrice_sub_sum]
  simp only [sum_div, div_mul_eq_mul_div]

variable {O : Type*} (J : ℕ) (P : H.Offers O) (S : Finset X) (v : H.Vertex)

omit [Nonempty X] in
/-- A downward step reverses the sign of the child slope. -/
theorem signPrice_quote_edge {w : H.Vertex} (hw : H.ht w < N) :
    (H.routes J P S v).quote (H.signPrice u) (.inl w) = -signMean (u w) := by
  change (H.signPrice u (H.parent w) - H.signPrice u w) / H.len w = _
  rw [← neg_sub, H.signPrice_edge u hw, neg_div, mul_div_cancel_left₀ _ (H.len_pos w).ne']

omit [Nonempty X] in
/-- Every index has an admissible quote, independently of offers and flow. -/
theorem signPrice_fits {p : H.Vertex → Bool → ℝ} (hp : ∀ w, Updates.IsProb (p w)) :
    (H.routes J P S v).Fits (H.signPrice p) := by
  intro i
  have h := H.routes_bound J P S v i
  refine priceRange_of_dist (H.signPrice_lip hp) ?_ h ((H.dist_symm _ _).le.trans h)
  cases i with
  | inl w => exact H.len_pos w
  | inr x => exact H.len_pos (H.terminal J v x)

end OnlineMetricMatching.PathAllocation.RouteTree
