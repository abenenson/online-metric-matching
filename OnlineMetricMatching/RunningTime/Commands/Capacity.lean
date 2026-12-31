module

public import OnlineMetricMatching.RunningTime.Commands.Indices

/-!
# Fixed powers for table sizes

The program contains only a fixed number of multiplications. Register 8
holds k + 1 and register 3 holds one. The temporary product occupies
register 10. The time bound includes every iteration used to multiply.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM

open Finset

variable {k T : ℕ} {p : Ports k T} {s t : State}

open Cmd

def literal (d : ℕ) : ℕ → Cmd
  | 0 => op (.zero d)
  | n + 1 => seq (literal d n) (op (.succ d d))

lemma run_literal (p : Ports k T) (s : State) (d n : ℕ) :
    (literal d n).run p s = some (advance (s.putN d n) (1+2*n)) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [literal,Cmd.run,ih,Option.bind_some,Cmd.run,Op.apply]
    simp [State.putN,State.tick,advance,Nat.mul_succ,Nat.add_assoc]
    omega

def power (d : ℕ) : ℕ → Cmd
  | 0 => op (.copyN d 3)
  | e + 1 => seq (power d e) (seq (mul 10 d 8) (op (.copyN d 10)))

def powerTime (k e : ℕ) := 1 + e * (6 + 4 * (k+1)^e)

structure PowerResult (s : State) (d v : ℕ) (t : State) : Prop where
  value : t.nat d = v
  nat : ∀ j, j ≠ d → j ≠ 10 → t.nat j = s.nat j
  real : t.real = s.real
  draws : t.draws = s.draws
  remaining : t.remaining = s.remaining

lemma power_spec (p : Ports k T) (s : State) (d e : ℕ) (h₁ : s.nat 3 = 1)
    (h₈ : s.nat 8 = k+1) (hd : d ≠ 10) (hd' : 8 ≠ d) :
    Exec p (power d e) s (powerTime k e) (PowerResult s d ((k+1)^e)) := by
  induction e generalizing s with
  | zero =>
    refine ⟨_,rfl,le_rfl,?_⟩
    exact ⟨by simp [State.putN,State.tick,h₁],fun j hj _ ↦ Function.update_of_ne hj _ _,
      rfl,rfl,rfl⟩
  | succ e ih =>
    obtain ⟨r,hr,ht,h⟩ := ih s.tick h₁ h₈
    have hr₈ : r.nat 8 = k+1 := (h.nat 8 hd' (by decide)).trans h₈
    rw [power]
    unfold Exec
    rw [Cmd.run,hr,Option.bind_some,Cmd.run,run_mul _ _ _ _ _ hd (by decide),
      Option.bind_some,Cmd.run,Op.apply]
    refine ⟨_,rfl,?_,?_⟩
    · simp only [advance,State.tick,State.putN,h.value,hr₈,powerTime] at *
      have he : (k+1)^e ≤ (k+1)^(e+1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hm := Nat.mul_le_mul_left e he
      rw [pow_succ] at he hm ⊢
      nlinarith
    · refine ⟨?_,?_,h.real,h.draws,h.remaining⟩
      · simp [advance,State.tick,State.putN,h.value,hr₈,pow_succ]
      · intro j hj hj'
        simpa [advance,State.tick,State.putN,hj,hj'] using h.nat j hj hj'

end OnlineMetricMatching.RunningTime.RAM
