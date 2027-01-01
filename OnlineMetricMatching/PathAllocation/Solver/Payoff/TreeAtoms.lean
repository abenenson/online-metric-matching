module

public import OnlineMetricMatching.PathAllocation.Solver.Payoff.AffineTests
public import OnlineMetricMatching.PathAllocation.Solver.SampleGameData

/-!
# Count tails and service as a sum of atoms

Each edge has two slots per threshold. The first pays the discounted tail reward,
the second subtracts the corresponding part of the mean. The remaining slots
read the inventory, row charges and one service reply. The root price vanishes.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.TreeAtoms

open Finset Updates Planes Smooth AffineTests
open SampleParameters (beta rho)
open SampleTree (depth)
open scoped Classical

variable {X R : Type} [Fintype X] [Nonempty X] [MetricSpace X] [Fintype R]
  {n k : ℕ} (G : SampleGame.Data X R n k)

/-- Nonroot vertices of the fixed geometry. -/
abbrev Edge := ↥(SampleLift.base G.D G.ω G.m).edges

/-- Tail, mean correction, inventory, row charge and service slots. -/
abbrev Ix := (Edge G × (Fin G.m ⊕ Fin G.m)) ⊕ X ⊕ (R × X) ⊕ Unit

/-- The loss count depends only on geometry and the live set. -/
def discount (v : G.H.Vertex) := rho k ^ (G.H.lost G.S v).card

/-- The count block entries above a threshold. -/
def mask (v : G.H.Vertex) (i : Fin G.m) : Finset (G.I (.count v)) :=
  (univ : Finset (CountIndex G.cap (G.H.cell v) (Fintype.card R))).filter
    fun b ↦ i.val < b.val.val

/-- Probability of crossing the threshold. -/
def prob (v : G.H.Vertex) (i : Fin G.m) (u : Point G.I) :=
  ∑ b ∈ mask G v i, u (.count v) b

/-- The slope is a difference of two entries even on short edges. -/
def inc (v : G.H.Vertex) (u : Point G.I) := RouteTree.signMean (GameProduct.sign u v)

/-- Signed inventory contribution at a leaf. -/
def inventory (x : X) (u : Point G.I) :=
  -(G.z x * G.H.signPrice (GameProduct.sign u) (G.H.leaf x))

/-- One summand of a negated row average. -/
def cost (r : R) (x : X) (u : Point G.I) := -(GameProduct.common u r x * G.charge r x)

/-- Nonnegative multipliers. The minus signs are inside the affine forms. -/
def c : Ix G → ℝ
  | .inl (v, .inl _) => discount G v * G.H.len v
  | .inl (v, .inr _) => (1 - discount G v) * G.H.len v
  | .inr _ => 1

/-- Only the last atom reads the selected service site. -/
def a (s : ↥G.S) : Ix G → Atom G.I
  | .inl (v, .inl i) => .tail (beta k) (canonical (prob G v i)) (canonical (inc G v))
  | .inl (v, .inr i) => .affine (canonical fun u ↦ -prob G v i u)
  | .inr (.inl x) => .affine (canonical (inventory G x))
  | .inr (.inr (.inl (r,x))) => .affine (canonical (cost G r x))
  | .inr (.inr (.inr _)) => .affine (canonical fun u ↦ G.slope u s)

theorem affine_prob (v : G.H.Vertex) (i : Fin G.m) : Affine (prob G v i) :=
  Affine.mask (I := G.I) (.count v) (mask G v i)

theorem affine_inc (v : G.H.Vertex) : Affine (inc G v) :=
  (Affine.coord (I := G.I) (.price v) true).sub (Affine.coord (I := G.I) (.price v) false)

/-- Each present scale reads a single sign block. -/
theorem affine_price (v : G.H.Vertex) :
    Affine (I := G.I) (fun u ↦ G.H.signPrice (GameProduct.sign u) v) := by
  unfold RouteTree.signPrice
  refine Affine.sum univ (f := fun i u ↦ (4 : ℝ) ^ i.val *
    RouteTree.readSign (GameProduct.sign u) (G.H.atScale v i)) fun i _ ↦ ?_
  apply Affine.smul
  cases G.H.atScale v i with
  | none => exact Affine.const 0
  | some w => exact affine_inc G w

theorem affine_inventory (x : X) : Affine (inventory G x) :=
  ((affine_price G (G.H.leaf x)).smul (G.z x)).neg

theorem affine_cost (r : R) (x : X) : Affine (cost G r x) :=
  ((Affine.coord (I := G.I) (.common r) x).mul_const (G.charge r x)).neg

theorem affine_service (s : ↥G.S) : Affine (I := G.I) (fun u ↦ G.slope u s) :=
  (affine_price G (G.H.leaf s)).add
    (Affine.const (G.H.dist (G.H.leaf (G.xs G.r)) (G.H.leaf s) / 2))

variable {u : Point G.I}

theorem prob_eq (hu : IsPoint u) (v : G.H.Vertex) (i : Fin G.m) :
    prob G v i u = (GameProduct.counts u hu).tails v i.val := by
  let p := (GameProduct.counts u hu).count v
  change (∑ b ∈ univ.filter (fun b : CountIndex G.cap (G.H.cell v) (Fintype.card R) ↦
    i.val < b.val.val), p.p b) = countTail p i.val
  unfold countTail
  rw [sum_filter]
  refine sum_congr rfl fun b _ ↦ ?_
  simp [mark, mul_ite]

variable [∀ b, Nonempty (G.I b)]

/-- Sum both threshold families at one vertex. -/
theorem edge_eq (s : ↥G.S) (hu : IsPoint u) (v : Edge G) :
    let T := (GameProduct.counts u hu).tree (SampleLift.base G.D G.ω G.m)
    (∑ j : Fin G.m ⊕ Fin G.m, c G (.inl (v,j)) * (a G s (.inl (v,j))).eval u) =
      T.term (beta k) (discount G v) (G.H.signPrice (GameProduct.sign u)) v := by
  intro T
  have hv : v.val ∈ T.edges := v.property
  have hs : T.slope (G.H.signPrice (GameProduct.sign u)) v = inc G v u :=
    G.H.signPrice_slope T.mass T.tail (GameProduct.sign u) hv
  rw [Fintype.sum_sum_type, LiftTree.term, LiftTree.mean_edge hv, hs]
  simp only [c, a, Atom.eval, (affine_inc G v).eval_canonical hu,
    fun i ↦ (affine_prob G v i).neg.eval_canonical hu,
    fun i ↦ (affine_prob G v i).eval_canonical hu, prob_eq G hu, mul_neg,
    sum_neg_distrib, ← mul_sum, sub_eq_add_neg]
  rfl

/-- The complete tree and service payoff, excluding route rewards and penalties. -/
theorem value_eq (s : ↥G.S) (hu : IsPoint u) :
    let C := GameProduct.counts u hu
    let T := C.tree (SampleLift.base G.D G.ω G.m)
    let A := G.H.state (depth k) (SampleMenu.treeOffers G.D G.ω k (depth k) G.xs C.μ) G.S
    let f := G.H.signPrice (GameProduct.sign u)
    value (c G) (a G s) u =
      T.mass * f T.root + (∑ v ∈ T.edges, T.term (beta k) (rho k ^ A.count v) f v) -
        (∑ x, G.z x * f (G.H.leaf x)) - (∑ r, (C.μ r).avg (G.charge r)) + G.slope u s := by
  intro C T A f
  have hr : f T.root = 0 := G.H.signPrice_root _
  rw [hr, mul_zero, zero_add, ← sum_coe_sort, value, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fintype.sum_unique (fun t : Unit ↦
      c G (.inr (.inr (.inr t))) * (a G s (.inr (.inr (.inr t)))).eval u)]
  simp only [edge_eq G s hu]
  simp only [c, a, Atom.eval, one_mul,
    fun x ↦ (affine_inventory G x).eval_canonical hu,
    fun r x ↦ (affine_cost G r x).eval_canonical hu, (affine_service G s).eval_canonical hu,
    inventory, cost, sum_neg_distrib, sub_eq_add_neg, add_assoc]
  rfl

variable {P : ℕ} {U : ℝ}

omit [∀ b, Nonempty (G.I b)] in
/-- The index set has at most quadratic size before rounding to the common cap. -/
theorem card_le (hP : 1000 ≤ P) (hm : G.m ≤ P) (hV : Fintype.card G.H.Vertex ≤ P)
    (hX : Fintype.card X ≤ P) (hR : Fintype.card R ≤ P) :
    Fintype.card (Ix G) ≤ P ^ 10 := by
  have he : Fintype.card (Edge G) ≤ P := (Fintype.card_subtype_le _).trans hV
  simp only [Ix, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  calc
    _ ≤ P * (P + P) + (P + (P * P + 1)) := by gcongr
    _ ≤ 5 * P ^ 2 := by nlinarith
    _ ≤ P * P ^ 2 := Nat.mul_le_mul_right _ (by omega)
    _ = P ^ 3 := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)

omit [∀ b, Nonempty (G.I b)] in
/-- Discounted lengths and complementary discounted lengths share the length cap. -/
theorem weight_mem (hP : 1000 ≤ P) (hK : SampleParameters.Bounds k)
    (hlen : ∀ v, G.H.len v ≤ P) (j : Ix G) : c G j ∈ Set.Icc 0 ((P : ℝ) ^ 50) := by
  have h1 : 1 ≤ (P : ℝ) := by exact_mod_cast (show 1 ≤ P by omega)
  have hp : (P : ℝ) ≤ (P : ℝ) ^ 50 := le_self_pow₀ h1 (by decide)
  rcases j with ⟨v,i⟩ | j
  · have hd : 0 ≤ discount G v := pow_nonneg hK.lift.rho.le _
    have hl : discount G v ≤ 1 := pow_le_one₀ hK.lift.rho.le hK.unit
    have bound (d : ℝ) (hd : 0 ≤ d) (hu : d ≤ 1) :
        d * G.H.len v ∈ Set.Icc 0 ((P : ℝ) ^ 50) :=
      ⟨mul_nonneg hd (G.H.len_pos v).le,
        (mul_le_of_le_one_left (G.H.len_pos v).le hu).trans ((hlen v).trans hp)⟩
    cases i with
    | inl => exact bound _ hd hl
    | inr => exact bound _ (sub_nonneg.mpr hl) (sub_le_self _ hd)
  exact ⟨zero_le_one, h1.trans hp⟩

omit [∀ b, Nonempty (G.I b)] in
theorem prob_mem (hu : IsPoint u) (v : G.H.Vertex) (i : Fin G.m) :
    prob G v i u ∈ Set.Icc 0 1 := by
  have h := hu (.count v)
  exact ⟨sum_nonneg fun b _ ↦ h.1 b,
    (sum_le_sum_of_subset_of_nonneg (subset_univ (mask G v i))
      (fun b _ _ ↦ h.1 b)).trans_eq h.2⟩

/-- A valid point gives the full tail domain without consistency across vertices. -/
theorem valid (s : ↥G.S) (hK : SampleParameters.Bounds k) (j : Ix G) :
    (a G s j).Valid := by
  rcases j with ⟨v,i | i⟩ | x | ⟨r,x⟩ | t
  · have h1 : 1 ≤ (SampleTree.L k : ℝ) := by linarith [hK.large]
    have hb : beta k ≤ 1 := by
      simpa [beta] using one_div_le_one_div_of_le one_pos (one_le_pow₀ (n := 5) h1)
    refine ⟨hK.lift.beta, hb, fun w hw ↦ ?_⟩
    rw [(affine_prob G v i).eval_canonical hw, (affine_inc G v).eval_canonical hw]
    exact ⟨prob_mem G hw v i, abs_le.mp (RouteTree.abs_signMean_le (GameProduct.sign_prob hw v))⟩
  all_goals trivial

omit [∀ b, Nonempty (G.I b)] in
theorem price_le (hdist : ∀ v w, G.H.dist v w ≤ P) (hu : IsPoint u) (v : G.H.Vertex) :
    |G.H.signPrice (GameProduct.sign u) v| ≤ P := by
  have h := G.H.signPrice_lip (GameProduct.sign_prob hu)
  have h₁ := (h v G.H.root).trans (hdist _ _)
  have h₂ := (h G.H.root v).trans (hdist _ _)
  rw [G.H.signPrice_root, sub_zero] at h₁
  rw [G.H.signPrice_root, zero_sub] at h₂
  exact abs_le.mpr ⟨neg_le.mp h₂, h₁⟩

/-- Every form uses valid observations. Both uniform tail bounds use the size of
the feasible count block, even for thresholds above the capacity. -/
theorem capped (s : ↥G.S) (hP : 1000 ≤ P) (hU : (P : ℝ) ^ 60 ≤ U)
    (hcap : ∑ x, G.cap x ≤ P) (hβ : (beta k)⁻¹ ≤ P)
    (hdist : ∀ v w, G.H.dist v w ≤ P) (hz : ∀ x, |G.z x| ≤ P)
    (hcharge : ∀ r x, |G.charge r x| ≤ (P : ℝ) ^ 10)
    (j : Ix G) : Capped U (a G s j) := by
  have h2 : 2 ≤ (P : ℝ) := by exact_mod_cast (show 2 ≤ P by omega)
  have h1 : 1 ≤ (P : ℝ) := by linarith
  have hp : (P : ℝ) ≤ (P : ℝ) ^ 10 := le_self_pow₀ h1 (by decide)
  have hbig : 2 * (P : ℝ) ^ 10 ≤ U := calc
    _ ≤ (P : ℝ) * (P : ℝ) ^ 10 := by gcongr
    _ = (P : ℝ) ^ 11 := by ring
    _ ≤ (P : ℝ) ^ 60 := pow_le_pow_right₀ h1 (by decide)
    _ ≤ U := hU
  have small {F : Point G.I → ℝ} (h : ∀ w, IsPoint w → |F w| ≤ (P : ℝ) ^ 10) :
      Small U (canonical F) := fun b i ↦ (small_canonical h b i).trans hbig
  have prob_le (v : G.H.Vertex) (i : Fin G.m) (w : Point G.I) (hw : IsPoint w) :
      |prob G v i w| ≤ (P : ℝ) ^ 10 := by
    obtain ⟨hn,hl⟩ := prob_mem G hw v i
    rw [abs_of_nonneg hn]
    exact hl.trans (h1.trans hp)
  rcases j with ⟨v,i | i⟩ | x | ⟨r,x⟩ | t
  · have hc : (Fintype.card (G.I (.count v)) : ℝ) ≤ U := by
      have hn : Fintype.card (G.I (.count v)) ≤ P + 1 :=
        (CountIndex.card_le G.cap (G.H.cell v) (Fintype.card R)).trans
          (Nat.add_le_add_right ((cellCap_le G.cap _).trans hcap) 1)
      have hc' : (Fintype.card (G.I (.count v)) : ℝ) ≤ (P : ℝ) + 1 := by exact_mod_cast hn
      exact hc'.trans (le_trans (by linarith) hbig)
    refine ⟨hβ.trans (le_trans (by linarith) hbig), small (prob_le v i),
      small (F := inc G v) ?_, separated_sum (I := G.I) (.count v) (mask G v i) hc,
      separated_compl_sum (I := G.I) (.count v) (mask G v i) hc⟩
    exact fun w hw ↦ (RouteTree.abs_signMean_le (GameProduct.sign_prob hw v)).trans (h1.trans hp)
  · exact small (F := fun w ↦ -prob G v i w) fun w hw ↦ by
      rw [abs_neg]
      exact prob_le v i w hw
  · refine small (F := inventory G x) fun w hw ↦ ?_
    rw [inventory, abs_neg, abs_mul]
    exact (mul_le_mul (hz x) (price_le G hdist hw _) (abs_nonneg _) (by positivity)).trans
      (by rw [← sq]; exact pow_le_pow_right₀ h1 (by decide))
  · refine small (F := cost G r x) fun w hw ↦ ?_
    have h := (GameProduct.counts w hw).common_mem r x
    rw [cost, abs_neg, abs_mul, abs_of_nonneg (show 0 ≤ GameProduct.common w r x from h.1)]
    exact (mul_le_of_le_one_left (abs_nonneg _) h.2).trans (hcharge r x)
  · refine small (F := fun w ↦ G.slope w s) fun w hw ↦ ?_
    unfold SampleGame.Data.slope
    apply (abs_add_le _ _).trans
    rw [abs_of_nonneg (div_nonneg (G.H.dist_nonneg _ _) (by norm_num : (0 : ℝ) ≤ 2))]
    apply le_trans _ (pow_le_pow_right₀ h1 (show 2 ≤ 10 by decide))
    have hd := hdist (G.H.leaf (G.xs G.r)) (G.H.leaf s)
    nlinarith [price_le G hdist hw (G.H.leaf s)]

end OnlineMetricMatching.PathAllocation.TreeAtoms
