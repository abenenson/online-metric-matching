module

public import OnlineMetricMatching.RunningTime.TreeCommands.Descendants

/-!
# One discounted private draw

A depth uses the rectangular tape index (split, depth, first label).
The logarithm sees a positive count. The inverse draw is valid on
the closed unit interval and the discount denominator is positive.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM.TreeCommands
open Finset Function OnlineMetricMatching.Tree PrivateTree
open scoped Classical

variable {X S : Type} [Fintype X] [Fintype S] {b T n : ℕ} (D : Data X S b T)
variable {k M : ℕ} {s t u : State} (p : Ports k T)
variable {D} {A : Table D}

/-- Load the cached draw using split, depth and representative. -/
def pack : Cmd :=
  .seq (address 4 26 207 208) <|
  .seq (.op (.copyN 222 1)) (readR 97 25 26 222 223)

/-- Cost of forming the packed index and reading its real cell. -/
def packCost (M : ℕ) := 1+access M+(1+1+access (M+M*M))

lemma pack_spec (h : Inputs A M s) {j d c : ℕ}
    (hj : s.nat 207 = j) (hd : s.nat 208 = d) (hc : s.nat 223 = c)
    (bj : j ≤ M) (bd : d ≤ M) (bc : c ≤ M) :
    Exec p pack s (packCost M) (fun t ↦ Keep 222 s t ∧
      t.real 97 = s.real (s.nat 25 + (j*A.width+d)*A.width + c)) := by
  have hw := h.width.le.trans h.dim
  have ha := access_le (h.zero.le.trans (Nat.zero_le M)) hw (hj.le.trans bj) (hd.le.trans bd)
  have hb : s.nat 25 ≤ M+M*M := h.tape.trans (Nat.le_add_right ..)
  have hi : j*A.width+d ≤ M+M*M := by have := Nat.mul_le_mul bj h.dim; omega
  have hb' := access_le (s := s.putN 222 (j*A.width+d)) (base := 25) (width := 26)
    (row := 222) (col := 223) (by simpa [State.putN] using hb)
    (by simp [State.putN]; omega) (by simpa [State.putN] using hi)
    (by simp [State.putN]; omega)
  unfold Exec pack
  rw [Cmd.run,run_address _ _ (by decide) (by decide) (by decide) (by decide),
    Option.bind_some,Cmd.run,Cmd.run,Op.apply,Option.bind_some,
    run_readR _ _ (by decide) (by decide) (by decide) (by decide)]
  simp only [Option.some.injEq,exists_eq_left']
  refine ⟨?_,⟨?_,?_,rfl,rfl⟩,?_⟩
  · simp [State.putN,State.putR,State.tick,advance,packCost,addressTicks,index,
      h.zero,h.width,hj,hd] at ha hb' ⊢
    omega
  · intro i h₁ hh
    simp [State.putN,State.putR,State.tick,advance,h₁,show i ≠ 222 by omega]
  · intro i h₁ _
    simp [State.putN,State.putR,State.tick,advance,show i ≠ 97 by omega]
  simp [State.putN,State.putR,State.tick,advance,index,h.zero,h.width,hj,hd,hc]

/-- Compute one plus the logarithm of the descendant count. -/
def makeRate : Cmd :=
  .seq (.op (.cast 96 211)) <|
  .seq (.op (.log 96 96)) <|
  .seq (.op (.cast 212 3)) (.op (.add 96 212 96))

lemma rate_spec {N : ℕ} (h₁ : s.nat 3 = 1) (hn : s.nat 211 = N) (hp : 1 ≤ N) :
    Exec p makeRate s 7 (fun t ↦ Keep 212 s t ∧ t.real 96 = rate N ∧ t.real 97 = s.real 97) := by
  have hpos : (0 : ℝ) < N := by exact_mod_cast hp
  unfold Exec
  simp only [makeRate,Cmd.run,Op.apply,State.tick,State.putR,Option.bind_some,
    Function.update_self,hn,ite_eq_left hpos,Option.some.injEq,exists_eq_left']
  refine ⟨le_rfl,⟨fun _ _ _ ↦ rfl,?_,rfl,rfl⟩,by simp [rate,h₁],by simp⟩
  intro i h₁' hi
  simp [show i ≠ 96 by omega,show i ≠ 212 by omega]

/-- Subtract the draw divided by the square of (depth + 2). -/
def discount : Cmd :=
  .seq (.op (.cast 212 3)) <|
  .seq (.op (.cast 213 208)) <|
  .seq (.op (.add 213 213 212)) <|
  .seq (.op (.add 213 213 212)) <|
  .seq (.op (.mul 213 213 213)) <|
  .seq (.op (.div 213 212 213)) <|
  .seq (.op (.mul 213 213 100)) (.op (.sub 206 206 213))

lemma discount_spec {d : ℕ} (h₁ : s.nat 3 = 1) (hd : s.nat 208 = d) :
    Exec p discount s 15 (fun t ↦ Keep 206 s t ∧ t.nat = s.nat ∧
      t.real 206 = s.real 206 - tilt d * s.real 100) := by
  have ne : ((d : ℝ)+1+1) ≠ 0 := by positivity
  unfold Exec
  simp [discount,Cmd.run,Op.apply,State.tick,State.putR,h₁,hd,ne,tilt]
  refine ⟨⟨fun _ _ _ ↦ rfl,fun i _ hi ↦ by
        simp [show i ≠ 206 by omega,show i ≠ 212 by omega,show i ≠ 213 by omega],rfl,rfl⟩,Or.inl ?_⟩
  rw [show (d : ℝ)+1+1 = d+2 by ring,← inv_pow,sq]

/-- Accumulate one discounted draw for this split. -/
def termCmd : Cmd :=
  .seq countCmd <|
  .seq (repCmd 209 204) <|
  .seq pack <|
  .seq makeRate <|
  .seq drawCoin discount

/-- Tick bound for one depth of a price. -/
def termCost (M : ℕ) :=
  1+countCost M+(1+repCost M+(1+packCost M+(1+7+(1+19+15))))

/-- One positive-sign summand before negating the price. -/
def Data.term (D : Data X S b T) (i : Fin b) (j : ℕ) (hj : j ≤ D.H.J) (d : Fin (j+1)) :=
  tilt d.val * uniformToCoin (rate (D.H.count j (D.H.cell (j+1) (D.site i)) d))
    (D.ω (D.e.positions (⟨j,Nat.lt_succ_of_le hj⟩,Fin.castLE (Nat.succ_le_succ hj) d,
      D.e.pick (D.H.cell (j-d.val) (D.site i)) ⟨_,D.H.mem _ _⟩)))

lemma term_spec (h : Inputs A M s) {j : ℕ} (i : Fin b) (hj : j ≤ D.H.J) (d : Fin (j+1))
    (hl : s.nat 202 = j+1) (hi : s.nat 204 = i.val) (ej : s.nat 207 = j)
    (ed : s.nat 208 = d.val) (ez : s.nat 209 = j-d.val) :
    Exec p termCmd s (termCost M) (fun t ↦ Keep 206 s t ∧
      (∀ a < 211, a ≠ 1 → t.nat a = s.nat a) ∧
      t.real 206 = s.real 206 - D.term i j hj d) := by
  have hb : j+1 ≤ M := by have := h.high; omega
  refine Exec.seq (count_spec p (h.keep (Keep.tick s 211)) i hl ez hi
    (Nat.succ_le_succ hj) (by omega)) ?_
  rintro r ⟨f,e⟩
  have g := (Keep.tick _ _).trans f
  have hp := D.H.positive (show D.H.Node (j+1) (D.H.cell (j+1) (D.site i)) from ⟨_,rfl⟩) d
  refine Exec.seq (rep_spec p (h.keep (g.trans (Keep.tick _ _))) i ((g.get 209).trans ez)
    (by omega) ((g.get 204).trans hi) (by decide) (by decide) (by decide) (by decide)) ?_
  rintro v ⟨f',e'⟩
  have gv := (Keep.tick _ _).trans f'
  have g' := g.trans (gv.lower (by decide))
  refine Exec.seq (pack_spec p (h.keep (g'.trans (Keep.tick _ _)))
    ((g'.get 207).trans ej) ((g'.get 208).trans ed) e' (by omega) (by omega)
    ((A.rep _ _).isLt.le.trans h.bound)) ?_
  rintro u ⟨fu,eu⟩
  have gu := (Keep.tick _ _).trans fu
  have g'' := g'.trans (gu.lower (by decide))
  refine Exec.seq (rate_spec (s := u.tick) p ((g''.get 3).trans h.one)
    ((gu.get 211).trans ((gv.get 211).trans e)) hp) ?_
  rintro w ⟨fw,ew,uw⟩
  have gw := g''.trans (((Keep.tick _ _).trans fw).lower (by decide))
  refine Exec.seq (exec_drawCoin p w.tick ((gw.get 3).trans h.one) ((gw.get 4).trans h.zero)
    (rate_pos hp) ew (uw.trans (eu.trans ((h.keep g').coins j hj d i)))) ?_
  rintro q ⟨eq,qn,qd,qr,qs⟩
  have gq : Keep 211 w q := ⟨fun a _ _ ↦ congrFun qn a,fun a e _ ↦ qs a (by omega),qd,qr⟩
  have gf := gw.trans gq
  refine (discount_spec p ((gf.get 3).trans h.one) ((gf.get 208).trans ed)).post ?_
  rintro t ⟨ft,tn,te⟩
  exact ⟨(gf.lower (by decide)).trans ft,fun a ha ea ↦ (congrFun tn a).trans
    (gf.get a ea ha),by rw [te,eq,gf.getR 206]; rfl⟩

end OnlineMetricMatching.RunningTime.RAM.TreeCommands
