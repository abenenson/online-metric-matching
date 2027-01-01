module

public import OnlineMetricMatching.PathAllocation.Execution.Policy.TapePolicyLaw

/-!
# Numerical ranks in the caller's site order

`tape` changes the output labels of each permutation so that `SiteMetric.rank` reads the
array index. `raw_eq_site_iff` characterizes the resulting center using only indices.
Precompose the service with `seed` in both calls of the tape policy. Only the ideal mean
is reindexed, so `large_law` retains the existing error bound for finite words.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.SeedOrder

open SiteMetric TapePolicy TwoPass
open scoped Classical

variable {X : Type} [Fintype X] (sites : Fin (Fintype.card X) ≃ X) {N k : ℕ}

/-- Relabel the output of a permutation, keeping its argument fixed. -/
def perm : Equiv.Perm (Equiv.Perm X) :=
  (Equiv.refl X).equivCongr (sites.symm.trans (Fintype.equivFin X).symm)

/-- Change the ranking independently at each level and retain the radius draw. -/
def tape : Equiv.Perm (Tape X N) :=
  Equiv.piCongrRight fun _ ↦ (Equiv.refl _).prodCongr (perm sites)

/-- Reindex a service seed without changing the ensemble member. -/
def seed : Equiv.Perm (Seed X k) :=
  (Equiv.refl _).prodCongr (tape sites)

@[simp] theorem seed_fst (s : Seed X k) : (seed sites s).1 = s.1 := rfl

@[simp] theorem seed_snd (s : Seed X k) : (seed sites s).2 = tape sites s.2 := rfl

variable (ω : Tape X N) (i : Fin N)

/-- Each radius is preserved pointwise, even for a nonuniform input tape. -/
@[simp] theorem radius_tape : radius (tape sites ω i) = radius (ω i) := rfl

/-- Abstract rank after relabeling is the array index of the original output. -/
@[simp] theorem rank_tape (x : X) :
    rank (tape sites ω i).2 x = sites.symm ((ω i).2 x) := (Fintype.equivFin X).apply_symm_apply _

/-- For a permutation transported from an array, recover the exact entry at index `y`. -/
theorem rank_tape_index (p : Equiv.Perm (Fin (Fintype.card X)))
    (hp : (ω i).2 = sites.permCongr p) (y : Fin (Fintype.card X)) :
    rank (tape sites ω i).2 (sites y) = p y := by
  simp [hp, Equiv.permCongr]

variable (D : SiteMetric X)

/-- The raw center minimizes the numerical rank in the original closed ball. -/
theorem raw_eq_iff (x y : X) :
    D.raw (tape sites ω) i x = y ↔
      y ∈ D.ball x (radius (ω i)) ∧
      ∀ z ∈ D.ball x (radius (ω i)), sites.symm ((ω i).2 y) ≤ sites.symm ((ω i).2 z) := by
  rw [raw, radius_tape, center]
  simp only [← rank_tape sites ω i]
  constructor
  · rintro rfl
    exact first_spec _ _ _
  · rintro ⟨hy, hmin⟩
    exact first_eq _ _ _ hy hmin

/-- The same test with the candidate and all competitors addressed by array index. -/
theorem raw_eq_site_iff (x : X) (y : Fin (Fintype.card X)) :
    D.raw (tape sites ω) i x = sites y ↔
      D.dist x (sites y) ≤ radius (ω i) ∧
      ∀ z : Fin (Fintype.card X), D.dist x (sites z) ≤ radius (ω i) →
        sites.symm ((ω i).2 (sites y)) ≤ sites.symm ((ω i).2 (sites z)) := by
  simp only [raw_eq_iff, mem_ball]
  exact and_congr_right fun _ ↦ sites.forall_congr_right.symm

/-- With the level permutation supplied as an array, the scan compares its entries directly. -/
theorem raw_eq_index_iff (p : Equiv.Perm (Fin (Fintype.card X)))
    (hp : (ω i).2 = sites.permCongr p) (x y : Fin (Fintype.card X)) :
    D.raw (tape sites ω) i (sites x) = sites y ↔
      D.dist (sites x) (sites y) ≤ radius (ω i) ∧
      ∀ z, D.dist (sites x) (sites z) ≤ radius (ω i) → p y ≤ p z := by
  rw [raw_eq_site_iff]
  simp only [← rank_tape sites ω i, rank_tape_index sites ω i p hp]

variable {S : Type} [Fintype S] {e T : ℕ} {C : ℝ} {v : S → X} {M : Marker X S}
  {hk : 1 ≤ k} {σ : Seed X k → Rule (X × ℝ) S}

/-- Reindexing the ideal uniform seed preserves every real-valued statistic of a rule. -/
theorem ideal_mean_seed (hk : 1 ≤ k) (σ : Seed X k → Rule (X × ℝ) S)
    (f : Rule (X × ℝ) S → ℝ) :
    (ideal hk (σ ∘ seed sites)).mean f = (ideal hk σ).mean f := by
  let : NeZero k := ⟨Nat.ne_of_gt hk⟩
  unfold ideal
  rw [mean_uniform, mean_uniform]
  exact Fintype.expect_equiv (seed sites) _ _ fun _ ↦ rfl

variable [MetricSpace X]

/-- The primitive estimate transfers with the same constant and exponent. -/
theorem primitive_seed (h : Primitive k e C v (ideal hk σ)) :
    Primitive k e C v (ideal hk (σ ∘ seed sites)) := by
  intro x hx r hr b hb
  rw [ideal_mean_seed]
  exact h x hx r hr b hb

/-- Transfer on rounded distances leaves the marker and its guarantees unchanged. -/
theorem estimates_seed (h : Estimates hk e C v σ M) :
    Estimates hk e C v (σ ∘ seed sites) M := by
  exact ⟨@primitive_seed X _ sites k S _ e C v hk σ (rounded X hk) h.1, h.2⟩

/-- The actual two-pass rule uses the relabeled service on both finite-word draws. -/
theorem large_law (f : S ≃ Fin (Fintype.card S)) (hn : Fintype.card X ≤ k)
    (ht : (k + 1)^29 ≤ T) (hm : Fintype.card S ≤ k) (g : Geometry X k) (hC : 0 ≤ C)
    (hp : Estimates hk e C v σ M) (hs : L k ^ e ≤ K₀ k ^ 3) :
    LawBound v (large hk hn ht v f sites (σ ∘ seed sites) M)
      (2 * ((TwoPass.factor C e + 8) * TwoPass.star k * ell k ^ (e + 1))) := by
  exact TapePolicy.large_law v f hk hn ht sites _ M hm g hC (estimates_seed sites hp) hs

end OnlineMetricMatching.PathAllocation.SeedOrder
