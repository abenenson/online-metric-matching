module

public import OnlineMetricMatching.PathAllocation.Service.Feasibility.CountCoordinatesBlocks
public import OnlineMetricMatching.PathAllocation.Service.Feasibility.SignCoordinates
public import OnlineMetricMatching.PathAllocation.Service.Feasibility.FlowCoordinates
public import Mathlib.Data.Fintype.Sum

/-!
# Coordinates of the prefix game

Each vertex has the same kinds of blocks, including the root. The raw projections
are coordinate reads on the full vector space. Only the passage to laws requires
simplex constraints. A joint row stores count and site together, so reading an
entry never requires conditioning on a positive count probability.
-/

@[expose] public section
namespace OnlineMetricMatching.PathAllocation.GameProduct

/-- Offers include the row they belong to. -/
inductive Block (R V O : Type)
  | price (v : V)
  | common (r : R)
  | count (v : V)
  | branch (v : V) (r : R)
  | route (v : V) (o : O)
  deriving DecidableEq

variable {X R V O : Type}

/-- Enumerate the five families without any assignment index. -/
def blockEquiv : Block R V O ≃ V ⊕ R ⊕ V ⊕ (V × R) ⊕ (V × O) where
  toFun
    | .price v => .inl v
    | .common r => .inr (.inl r)
    | .count v => .inr (.inr (.inl v))
    | .branch v r => .inr (.inr (.inr (.inl (v,r))))
    | .route v o => .inr (.inr (.inr (.inr (v,o))))
  invFun
    | .inl v => .price v
    | .inr (.inl r) => .common r
    | .inr (.inr (.inl v)) => .count v
    | .inr (.inr (.inr (.inl (v,r)))) => .branch v r
    | .inr (.inr (.inr (.inr (v,o)))) => .route v o
  left_inv b := by cases b <;> rfl
  right_inv b := by rcases b with v | r | v | ⟨v,r⟩ | ⟨v,o⟩ <;> rfl

instance [Fintype R] [Fintype V] [Fintype O] : Fintype (Block R V O) :=
  Fintype.ofEquiv _ blockEquiv.symm

variable [Fintype X]

/-- The route block retains the dummy and every pair even at zero weight. -/
def I (cap : X → ℕ) (cell : V → X → Prop) (R O : Type) [Fintype R] :
    Block R V O → Type
  | .price _ => Bool
  | .common _ => X
  | .count v => CountIndex cap (cell v) (Fintype.card R)
  | .branch v _ => CountIndex cap (cell v) (Fintype.card R) × X
  | .route _ _ => Option (V × V)

abbrev Point (cap : X → ℕ) (cell : V → X → Prop) (R O : Type) [Fintype R] :=
  Updates.Point (I cap cell R O)

variable [Fintype R] {cap : X → ℕ} {cell : V → X → Prop}

def sign (u : Point cap cell R O) (v : V) : Bool → ℝ := u (.price v)

def common (u : Point cap cell R O) (r : R) : X → ℝ := u (.common r)

def count (u : Point cap cell R O) (v : V) :
    CountIndex cap (cell v) (Fintype.card R) → ℝ := u (.count v)

def branch (u : Point cap cell R O) (v : V) (r : R) :
    CountIndex cap (cell v) (Fintype.card R) × X → ℝ := u (.branch v r)

def flow (u : Point cap cell R O) : FlowCoordinates.Point V O := fun v o ↦ u (.route v o)

/-- Assemble arbitrary real arrays, including arrays of affine coefficients. -/
def pack (cap : X → ℕ) (cell : V → X → Prop) (s : V → Bool → ℝ) (μ : R → X → ℝ)
    (p : ∀ v, CountIndex cap (cell v) (Fintype.card R) → ℝ)
    (a : ∀ v, R → CountIndex cap (cell v) (Fintype.card R) × X → ℝ)
    (f : FlowCoordinates.Point V O) : Point cap cell R O
  | .price v => s v
  | .common r => μ r
  | .count v => p v
  | .branch v r => a v r
  | .route v o => f v o

section
variable (s : V → Bool → ℝ) (μ : R → X → ℝ)
    (p : ∀ v, CountIndex cap (cell v) (Fintype.card R) → ℝ)
    (a : ∀ v, R → CountIndex cap (cell v) (Fintype.card R) × X → ℝ)
    (f : FlowCoordinates.Point V O)

@[simp] theorem sign_pack : sign (pack cap cell s μ p a f) = s := rfl
@[simp] theorem common_pack : common (pack cap cell s μ p a f) = μ := rfl
@[simp] theorem count_pack : count (pack cap cell s μ p a f) = p := rfl
@[simp] theorem branch_pack : branch (pack cap cell s μ p a f) = a := rfl
@[simp] theorem flow_pack : flow (pack cap cell s μ p a f) = f := rfl

@[simp] theorem pack_projections (u : Point cap cell R O) :
    pack cap cell (sign u) (common u) (count u) (branch u) (flow u) = u := by
  funext b
  cases b <;> rfl
end

open scoped Classical
variable [Fintype V]

noncomputable instance instFintypeI (b : Block R V O) : Fintype (I cap cell R O b) := by
  cases b <;> unfold I <;> infer_instance

variable {u : Point cap cell R O}

/-- Membership is exactly the independent simplex constraints, before repair. -/
theorem isPoint_iff : Updates.IsPoint u ↔
    (∀ v, Updates.IsProb (sign u v)) ∧ (∀ r, Updates.IsProb (common u r)) ∧
    (∀ v, Updates.IsProb (count u v)) ∧ (∀ v r, Updates.IsProb (branch u v r)) ∧
    FlowCoordinates.IsPoint (flow u) := by
  constructor
  · exact fun h ↦ ⟨fun v ↦ h (.price v), fun r ↦ h (.common r), fun v ↦ h (.count v),
      fun v r ↦ h (.branch v r), fun v o ↦ h (.route v o)⟩
  · rintro ⟨hs,hm,hp,ha,hf⟩ b
    cases b with
    | price v => exact hs v
    | common r => exact hm r
    | count v => exact hp v
    | branch v r => exact ha v r
    | route v o => exact hf v o

theorem sign_prob (hu : Updates.IsPoint u) (v : V) : Updates.IsProb (sign u v) :=
  hu (.price v)

theorem flow_point (hu : Updates.IsPoint u) : FlowCoordinates.IsPoint (flow u) :=
  fun v o ↦ hu (.route v o)

/-- Read the three families of laws with their original entries. -/
def counts (u : Point cap cell R O) (hu : Updates.IsPoint u) : CountCoordinates cap cell R :=
  CountCoordinates.ofProb (common u) (count u) (branch u)
    (fun r ↦ hu (.common r)) (fun v ↦ hu (.count v)) (fun v r ↦ hu (.branch v r))

@[simp] theorem counts_common (hu : Updates.IsPoint u) (r : R) :
    ((counts u hu).μ r).mass = common u r := rfl

@[simp] theorem counts_count (hu : Updates.IsPoint u) (v : V) :
    ((counts u hu).count v).p = count u v := rfl

@[simp] theorem counts_branch (hu : Updates.IsPoint u) (v : V) (r : R) :
    ((counts u hu).branch v r).p = branch u v r := rfl

theorem matrix_eq (hu : Updates.IsPoint u) (v : V) (i) (r : R) (x : X) :
    (counts u hu).matrix v i r x = branch u v r (i,x) := rfl

omit [Fintype V] in
/-- Eligibility depends only on the routes. Forbidden coordinates act as dummy mass. -/
theorem decode_eq {J : Type} (A : LiftState V O J) (v : V) (o : O) (t d : V) :
    FlowCoordinates.decode A (flow u) v o t d =
      if FlowCoordinates.eligible A v o t d then
        2 * (A.routes v).weight o * u (.route v o) (some (t,d)) else 0 := rfl

def ofComponents (C : CountCoordinates cap cell R) (s : V → Bool → ℝ)
    (f : FlowCoordinates.Point V O) : Point cap cell R O :=
  pack cap cell s (fun r ↦ (C.μ r).mass) (fun v ↦ (C.count v).p)
    (fun v r ↦ (C.branch v r).p) f

variable (C : CountCoordinates cap cell R) {s : V → Bool → ℝ} {f : FlowCoordinates.Point V O}

theorem ofComponents_isPoint (hs : ∀ v, Updates.IsProb (s v)) (hf : FlowCoordinates.IsPoint f) :
    Updates.IsPoint (ofComponents C s f) :=
  isPoint_iff.mpr ⟨hs,C.blocks.1,C.blocks.2.1,C.blocks.2.2,hf⟩

@[simp] theorem counts_ofComponents (hs : ∀ v, Updates.IsProb (s v))
    (hf : FlowCoordinates.IsPoint f) :
    counts (ofComponents C s f) (ofComponents_isPoint C hs hf) = C := rfl

omit [Fintype V] in
@[simp] theorem sign_ofComponents : sign (ofComponents C s f) = s := rfl
omit [Fintype V] in
@[simp] theorem flow_ofComponents : flow (ofComponents C s f) = f := rfl

@[simp] theorem ofComponents_counts (hu : Updates.IsPoint u) :
    ofComponents (counts u hu) (sign u) (flow u) = u :=
  pack_projections u

end OnlineMetricMatching.PathAllocation.GameProduct
