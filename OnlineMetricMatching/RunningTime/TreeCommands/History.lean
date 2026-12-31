module

public import OnlineMetricMatching.RunningTime.TreeCommands.Answers
public import OnlineMetricMatching.RunningTime.Redirection.Execute

/-!
# Serving a chronological component history

The loop redirects and serves each request once. The result is exactly
the chosen ranked rule on the reversed sequence of redirected sites.
No hypothesis about uniqueness of winning centers is used.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM.TreeCommands
open Finset Function OnlineMetricMatching.Tree PrivateTree
open scoped Classical

variable {X S : Type} [Fintype X] [Fintype S] {b T n : ℕ} (D : Data X S b T)
variable {k M : ℕ} {s t u : State} (p : Ports k T)
variable {D} {A : Table D}
variable {x : Fin n → X} {y : X} {l : ℕ}

variable {ds : Fin n → Route.Data b}

/-- One fresh tree and one forward pass through the advice columns. -/
def history : Cmd :=
  .seq init (.seq (.op (.zero 12)) (.loop 82 rowCmd))

/-- Cost of one initialization and at most M chronological rows. -/
def historyCost (M : ℕ) := 1+initCost M+(1+1+(1+M+M*rowCost M))

/-- Output for all local requests, including the empty history. -/
theorem history_of_routing (rr : Routing (b := b) p M) (h : Batch A M ds s) :
    Exec p history s (historyCost M) (fun t ↦ Preserves D n s t ∧
      ∀ i : Fin n, t.nat (s.nat 88+i.val) =
        (D.f (D.rule.run (fun j ↦ D.site (ds j.rev).result) h.feasible i.rev)).val) := by
  have lo := h.high
  have hi := h.ready.baseBit
  have fs := (Keep.tick s 201).frame D
  refine Exec.seq (init_spec p (h.ready.frame fs)) ?_
  rintro t ⟨f,rt,wt⟩
  have gt := (fs.trans f hi).outer n
  let v := t.tick.tick.putN 12 0
  have g : Light 1 t v := ((Light.tick t).simple (Light.tick _)).simple
    (Light.load _ 0 12 (by decide))
  have gv := gt.trans (g.outer (.inl rfl)) lo hi
  have e := (gv.get lo hi 82).trans h.length
  refine Exec.seq (I := fun u ↦ u = v) (Exec.op rfl rfl rfl) ?_
  rintro _ rfl
  refine (Exec.loop_const (Done A M ds s) (rowCost M) e ?_
    (fun _ hj _ w ↦ row_spec p rr h hj w)).mono ?_ ?_
  · have ft := g.simple (Light.tick _)
    refine ⟨Nat.zero_le _,Nat.zero_le _,gt.trans (ft.outer (.inl rfl)) lo hi,
      ft.ready rt (.inl rfl) (by have := rt.base; omega),
      by simp [v,State.tick,State.putN],?_,fun i ↦ i.elim0⟩
    rw [show prefixSites D ds (Nat.zero_le _) = Fin.elim0 from funext fun i ↦ i.elim0]
    exact ft.stored rt wt (.inl rfl) (by have := rt.baseBit; omega)
  · have := h.len
    have := Nat.mul_le_mul_right (rowCost M) h.len
    omega
  intro u w
  exact ⟨w.kept,w.answers⟩

/-- The actual route interpreter discharges the per-row routing contract. -/
theorem history_spec (h : Batch A M ds s) :
    Exec p history s (historyCost M) (fun t ↦ Preserves D n s t ∧
      ∀ i : Fin n, t.nat (s.nat 88+i.val) =
        (D.f (D.rule.run (fun j ↦ D.site (ds j.rev).result) h.feasible i.rev)).val) :=
  history_of_routing p (fun _ t ht ↦ Route.redirect_spec p t ht) h

lemma route_poly {m : ℕ → ℕ} (hm : Poly m) : Poly (fun k ↦ Route.redirectTime (m k)) := by
  unfold Route.redirectTime Route.tryTime Route.highestTime Route.inspectTime Route.accessTime
  repeat' first | exact hm | apply Poly.const | apply Poly.add | apply Poly.mul

/-- Polynomiality for any polynomial memory and dimension bound. -/
theorem history_poly {m : ℕ → ℕ} (hm : Poly m) : Poly (fun k ↦ historyCost (m k)) := by
  have acc : Poly (fun k ↦ access (m k)) := by
    unfold access
    repeat' first | exact hm | apply Poly.const | apply Poly.add | apply Poly.mul
  have route := route_poly hm
  have service := serve_poly hm
  have start := init_poly hm
  have add {f : ℕ → ℕ} (n : ℕ) (h : Poly f) := (Poly.const n).add h
  have guide := (add 1 acc).add route
  have step := (add 1 guide).add service
  have row := (add 1 step).add ((add 1 acc).add (Poly.const 1))
  exact (add 1 start).add (add 2 ((add 1 hm).add (hm.mul row)))

/-- Polynomiality at the assembly’s chosen memory bound. -/
theorem history_clock : Poly (fun k ↦ historyCost ((k+1)^50)) :=
  history_poly (Poly.pow 50 (Poly.input.add (Poly.const 1)))

end OnlineMetricMatching.RunningTime.RAM.TreeCommands
