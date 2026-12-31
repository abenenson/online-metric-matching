module

public import OnlineMetricMatching.RunningTime.Commands.Driver

/-!
# One polynomial for the entire run

Pointwise sums, products and fixed powers of operation counts are
dominated by monomials in k + 1. This applies also to setup and to
the tape prefix needed by the uniform draws. No input distances occur
in these bounds.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM

open Finset

def Poly (f : ℕ → ℕ) : Prop := ∃ A d : ℕ, ∀ k, f k ≤ A*(k+1)^d

namespace Poly

variable {f g : ℕ → ℕ}

theorem const (x : ℕ) : Poly (fun _ ↦ x) := ⟨x,0,by simp⟩

theorem input : Poly (fun k ↦ k) := ⟨1,1,by simp⟩

theorem add (hf : Poly f) (hg : Poly g) : Poly (fun k ↦ f k + g k) := by
  obtain ⟨A,d,h⟩ := hf
  obtain ⟨B,e,l⟩ := hg
  refine ⟨A+B,d+e,fun k ↦ ?_⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add ((h k).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
    (by omega)))) ((l k).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))))

theorem mul (hf : Poly f) (hg : Poly g) : Poly (fun k ↦ f k * g k) := by
  obtain ⟨A,d,h⟩ := hf
  obtain ⟨B,e,l⟩ := hg
  refine ⟨A*B,d+e,fun k ↦ ?_⟩
  rw [pow_add,mul_mul_mul_comm]
  exact Nat.mul_le_mul (h k) (l k)

theorem pow (e : ℕ) (hf : Poly f) : Poly (fun k ↦ f k ^ e) := by
  obtain ⟨A,d,h⟩ := hf
  refine ⟨A^e,d*e,fun k ↦ ?_⟩
  rw [pow_mul,← mul_pow]
  exact Nat.pow_le_pow_left (h k) e

theorem mono (hf : Poly f) (h : ∀ k, g k ≤ f k) : Poly g := by
  obtain ⟨A,d,l⟩ := hf
  exact ⟨A,d,fun k ↦ (h k).trans (l k)⟩

end Poly

theorem setup_poly (d a : ℕ) : Poly (fun k ↦ setupTime k d a) := by
  unfold setupTime prepareTime allocTime collectTime powerTime
  repeat' first | exact Poly.input | apply Poly.const | apply Poly.add | apply Poly.mul | apply Poly.pow

theorem driver_budget {f : ℕ → ℕ} (hf : Poly f) (d a : ℕ) :
    ∃ A e : ℕ, ∀ k, (k+1)^d ≤ A*(k+1)^e ∧ total k d a (f k) ≤ A*(k+1)^e := by
  have h₁ : Poly (fun k ↦ (k+1)^d) := Poly.pow d (Poly.input.add (Poly.const _))
  have h₂ : Poly (fun k ↦ total k d a (f k)) :=
    ((Poly.const 1).add (setup_poly d a)).add (Poly.input.mul (hf.add (Poly.const _)))
  obtain ⟨A,e,h⟩ := h₁.add h₂
  exact ⟨A,e,fun k ↦ ⟨(Nat.le_add_right _ _).trans (h k),(Nat.le_add_left _ _).trans (h k)⟩⟩

end OnlineMetricMatching.RunningTime.RAM
