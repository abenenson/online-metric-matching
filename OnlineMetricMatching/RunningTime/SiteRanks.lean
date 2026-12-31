module

public import OnlineMetricMatching.RunningTime.GeometryScales

/-!
# A common order of occupied sites

Number copies in the order supplied by replay. A site's rank is the first
label of a copy there, leaving gaps for repeated copies. The same order
selects node representatives, net centers and the last tie breaker.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM

open Finset Function
open scoped Classical

variable {X S : Type} [Fintype S] {k : ℕ} {v : S → X}
  (hv : Surjective v) (f : S ≃ Fin (Fintype.card S))

include hv in
lemma hasLabel (x : X) : ∃ n : ℕ, ∃ i, v i = x ∧ (f i).val = n :=
  let i := (hv x).choose
  ⟨_,i,(hv x).choose_spec,rfl⟩

def siteRank (x : X) := Nat.find (hasLabel hv f x)

lemma siteRank_spec (x : X) : ∃ i, v i = x ∧ (f i).val = siteRank hv f x :=
  Nat.find_spec (hasLabel hv f x)

lemma siteRank_lt (x : X) : siteRank hv f x < Fintype.card S := by
  obtain ⟨i,_,he⟩ := siteRank_spec hv f x
  exact he ▸ (f i).isLt

lemma siteRank_le (i : S) : siteRank hv f (v i) ≤ (f i).val :=
  Nat.find_min' (hasLabel hv f (v i)) ⟨i,rfl,rfl⟩

lemma siteRank_injective : Injective (siteRank hv f) := by
  intro x y h
  obtain ⟨i,rfl,hi⟩ := siteRank_spec hv f x
  obtain ⟨j,rfl,hj⟩ := siteRank_spec hv f y
  exact congrArg v (f.injective (Fin.ext (hi.trans (h.trans hj.symm))))

def siteIndex (h : Fintype.card S ≤ k) : X ↪ Fin k :=
  ⟨fun x ↦ ⟨siteRank hv f x, (siteRank_lt hv f x).trans_le h⟩,
    fun _ _ e ↦ siteRank_injective hv f (congrArg Fin.val e)⟩

def pickSite (A : Finset X) (h : A.Nonempty) : ↥A :=
  let e := exists_min_image A (siteRank hv f) h
  ⟨e.choose,e.choose_spec.1⟩

lemma pickSite_min (A : Finset X) (h : A.Nonempty) (x : X) (hx : x ∈ A) :
    siteRank hv f (pickSite hv f A h) ≤ siteRank hv f x :=
  (exists_min_image A (siteRank hv f) h).choose_spec.2 x hx

end OnlineMetricMatching.RunningTime.RAM
