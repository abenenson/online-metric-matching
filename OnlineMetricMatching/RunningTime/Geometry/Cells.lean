module

public import OnlineMetricMatching.RunningTime.Geometry.Arithmetic

/-!
# Addressing the component and geometry tables

Use the distance matrix as the origin of a row of equally spaced slots.
The address calculation only counts bounded indices. All reads preserve
the tables and every enclosing loop variable.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM.Geometry

open Cmd Function Real
local infixr:60 " ;; " => Cmd.seq
variable {k T : ℕ}

open Expr

def cell (s : State) (q : ℕ) (x : ℝ) :=
  max 256 (s.nat 87) + q * s.nat 9 + clip s x

lemma cell_large (s : State) (q : ℕ) (x : ℝ) : 256 ≤ cell s q x := by unfold cell; omega

lemma Keeps.cell_eq {s t : State} {j : ℕ} (h : Keeps j s t) (q : ℕ) (x : ℝ) :
    cell t q x = cell s q x := by
  simp [cell,clip,h.nat 87 (by decide),h.nat 9 (by decide)]

def locate (j q : ℕ) :=
  op (.copyR 170 j) ;; roundUp 166 ;; literal 167 q ;; mul 168 167 9 ;;
  incBy 168 87 ;; incBy 168 166

def locateCost (q k : ℕ) := 600 + 4*q + (200 + 2*q)*stride k + 2*(k+1)^29

lemma locate_poly (q : ℕ) : Poly (locateCost q) :=
  ((Poly.const (600 + 4*q)).add ((Poly.const (200 + 2*q)).mul stride_poly)).add
    ((Poly.const 2).mul (Poly.pow 29 (Poly.input.add (Poly.const 1))))

theorem locate_spec (p : Ports k T) (s : State) (j q : ℕ) (hs : Setup k s) :
    Exec p (locate j q) s (locateCost q k)
      (fun t ↦ Keeps 200 s t ∧ t.nat 168 = cell s q (s.real j)) := by
  unfold Exec locate
  rw [Cmd.run,Cmd.run,Op.apply,Option.bind_some,Cmd.run,run_roundUp _ _ _ (by decide),
    Option.bind_some,Cmd.run,run_literal,Option.bind_some,Cmd.run,
    run_mul _ _ _ _ _ (by decide) (by decide),Option.bind_some,Cmd.run,
    run_incBy,Option.bind_some,run_incBy]
  refine ⟨_,rfl,?_,⟨?_,?_,rfl,rfl⟩,?_⟩
  · simp only [State.tick,State.putR,State.putN,advance,update_self,hs.limit,
      update_of_ne (by decide : 9 ≠ 166), update_of_ne (by decide : 9 ≠ 167),
      update_of_ne (by decide : 87 ≠ 168), update_of_ne (by decide : 87 ≠ 167),
      update_of_ne (by decide : 87 ≠ 166), update_of_ne (by decide : 166 ≠ 168),
      update_of_ne (by decide : 166 ≠ 167),hs.width,hs.metric,locateCost]
    rw [Nat.mul_add q, Nat.add_mul 200,Nat.mul_comm q 2, ← Nat.mul_assoc, Nat.mul_comm q 2]
    omega
  · intro i hi
    simp (disch := omega) only [State.tick,State.putR,State.putN,advance,update_of_ne]
  · intro i hi
    simp (disch := omega) only [State.tick,State.putR,State.putN,advance,update_of_ne]
  · have h : 256 ≤ s.nat 87 := by rw [hs.metric]; omega
    simp (disch := decide) only [State.tick,State.putN,State.putR,advance,cell,clip,
      max_eq_right h,hs.limit,hs.width,update_self,update_of_ne]
    omega

def fetchN (q : ℕ) : Expr.Unary where
  eval s x := s.nat (cell s q x)
  stable {s t} h x := by rw [h.cell_eq,h.nat _ (by have := cell_large s q x; omega)]
  cmd j := locate j q ;; op (.loadN 166 168) ;; op (.cast j 166)
  time k := 1 + locateCost q k + 3
  time_poly := ((Poly.const 1).add (locate_poly q)).add (Poly.const 3)
  run p s j hs hj hu := by
    refine Exec.seq (locate_spec p s.tick j q ((Keeps.tick j s).setup hs)) ?_
    rintro r ⟨hr,ha⟩
    have h := (Keeps.tick 200 s).trans hr
    have he : r.nat (r.nat 168) = s.nat (cell s q (s.real j)) := by
      rw [ha]
      exact h.nat _ (by have := cell_large s.tick q (s.tick.real j); omega)
    simp [Exec,Cmd.run,Op.apply,State.tick,State.putN,State.putR,he]
    refine (h.mono (show j ≤ 200 by omega)).trans ⟨?_,?_,rfl,rfl⟩
    · exact fun _ _ ↦ update_of_ne (by omega) _ _
    exact fun _ _ ↦ update_of_ne (by omega) _ _

def fetchR (q : ℕ) : Expr.Unary where
  eval s x := s.real (cell s q x)
  stable {s t} h x := by rw [h.cell_eq,h.real _ (by have := cell_large s q x; omega)]
  cmd j := locate j q ;; op (.loadR j 168)
  time k := 1 + locateCost q k + 1
  time_poly := ((Poly.const 1).add (locate_poly q)).add (Poly.const 1)
  run p s j hs hj hu := by
    refine Exec.seq (locate_spec p s.tick j q ((Keeps.tick j s).setup hs)) ?_
    rintro r ⟨hr,ha⟩
    have h := (Keeps.tick 200 s).trans hr
    refine ⟨_,rfl,le_rfl,(h.mono (by omega)).trans
      ((Keeps.tick j r).trans (Keeps.write r.tick j _ (by omega) hu)),?_⟩
    simp only [State.tick,State.putR,update_self,ha]
    exact h.real (cell s q (s.real j)) (by have := cell_large s q (s.real j); omega)

end OnlineMetricMatching.RunningTime.RAM.Geometry
