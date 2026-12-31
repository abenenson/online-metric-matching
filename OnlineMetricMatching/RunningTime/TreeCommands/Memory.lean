module

public import OnlineMetricMatching.RunningTime.TreeCommands.Gain
public import OnlineMetricMatching.RunningTime.Commands.Arrays
public import OnlineMetricMatching.RunningTime.GuideCommands.DrawCoin

/-!
# Read-only data and scratch registers for the private tree

The height, label count and bases are bounded by M. A suffix of the
scratch interval is available during each nested loop. The loop rule
includes index initialization, increments and interpreter dispatch.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM.TreeCommands
open Finset Function OnlineMetricMatching.Tree PrivateTree
open scoped Classical

variable {X S : Type} [Fintype X] [Fintype S] {b T n : ℕ} (D : Data X S b T)
variable {k M : ℕ} {s t u : State} (p : Ports k T)

/-- Scratch from d to 229, natural cell 1 and the draw workspace may change. -/
structure Keep (d : ℕ) (s t : State) : Prop where
  nat : ∀ i, i ≠ 1 → i < d ∨ 229 < i → t.nat i = s.nat i
  real : ∀ i, (i < 96 ∨ 105 < i) → i < d ∨ 229 < i → t.real i = s.real i
  draws : t.draws = s.draws
  rem : t.remaining = s.remaining

variable {d a : ℕ}

lemma Keep.tick (s : State) (d : ℕ) : Keep d s s.tick :=
  ⟨fun _ _ _ ↦ rfl,fun _ _ _ ↦ rfl,rfl,rfl⟩

lemma Keep.three (s : State) (d : ℕ) : Keep d s s.tick.tick.tick :=
  ⟨fun _ _ _ ↦ rfl,fun _ _ _ ↦ rfl,rfl,rfl⟩

lemma Keep.refl (s : State) (d : ℕ) : Keep d s s :=
  ⟨fun _ _ _ ↦ rfl,fun _ _ _ ↦ rfl,rfl,rfl⟩

lemma Keep.trans (h : Keep d s t) (g : Keep d t u) : Keep d s u :=
  ⟨fun i e f ↦ (g.nat i e f).trans (h.nat i e f),
   fun i e f ↦ (g.real i e f).trans (h.real i e f),g.draws.trans h.draws,g.rem.trans h.rem⟩

lemma Keep.lower (h : Keep d s t) (e : a ≤ d) : Keep a s t :=
  ⟨fun i f _ ↦ h.nat i f (by omega),fun i f _ ↦ h.real i f (by omega),h.draws,h.rem⟩

lemma Keep.get (h : Keep d s t) (i : ℕ) (h₁ : i ≠ 1 := by decide)
    (hi : i < d := by decide) : t.nat i = s.nat i := h.nat i h₁ (.inl hi)

lemma Keep.getR (h : Keep d s t) (i : ℕ) (h₁ : 105 < i := by decide)
    (hi : i < d := by decide) : t.real i = s.real i := h.real i (.inr h₁) (.inl hi)

lemma Keep.put (s : State) (i v : ℕ) (hd : d ≤ i) (hi : i ≤ 229) :
    Keep d s (s.putN i v) :=
  ⟨fun j _ _ ↦ Function.update_of_ne (by omega : j ≠ i) _ _,fun _ _ _ ↦ rfl,rfl,rfl⟩

lemma Keep.putR (s : State) (i : ℕ) (v : ℝ) (hd : d ≤ i) (hi : i ≤ 229) :
    Keep d s (s.putR i v) :=
  ⟨fun _ _ _ ↦ rfl,fun j _ _ ↦ Function.update_of_ne (by omega : j ≠ i) _ _,rfl,rfl⟩

/-- A row-major address costs at most this much, including the memory instruction. -/
def access (M : ℕ) := 9 + M * (2+2*M) + 2*M + 2*M

lemma access_le {base width row col : ℕ} (hb : s.nat base ≤ M) (hw : s.nat width ≤ M)
    (hr : s.nat row ≤ M) (hc : s.nat col ≤ M) :
    addressTicks s base width row col + 2 ≤ access M := by
  unfold addressTicks access
  have := Nat.mul_le_mul hr (show 2+2*s.nat width ≤ 2+2*M by omega)
  omega

lemma read {base width row col : ℕ} (hb : 230 ≤ s.nat base) (hb' : s.nat base ≤ M)
    (hw : s.nat width ≤ M) (hr : s.nat row ≤ M) (hc : s.nat col ≤ M)
    (hd : d ≤ 229) (eb : base ≠ 1) (ew : width ≠ 1) (er : row ≠ 1) (ec : col ≠ 1) :
    Exec p (readN d base width row col) s (access M)
      (fun t ↦ Keep d s t ∧ t.nat d = s.nat (index s base width row col)) := by
  have hi : index s base width row col ≠ 1 := by unfold index; omega
  refine ⟨_,run_readN p s eb ew er ec d hi,Nat.add_le_add_left
    (access_le hb' hw hr hc) _,⟨?_,fun _ _ _ ↦ rfl,rfl,rfl⟩,by simp [advance,State.putN]⟩
  intro i h₁ hl
  simp [advance,State.putN,h₁,show i ≠ d by omega]

/-- Iterate the body with an ascending index, starting at zero. -/
def scan (count i : ℕ) (body : Cmd) : Cmd :=
  .seq (.op (.zero i)) (.loop count (.seq body (.op (.succ i i))))

/-- Ticks for at most M iterations costing at most B each, including loop overhead. -/
def scanCost (M B : ℕ) := 3 + M + M * (1+B+1)

lemma scan_spec {count i m B : ℕ} {c : Cmd} (I : ℕ → State → Prop)
    (hc : s.nat count = m) (hm : m ≤ M) (hi : count ≠ i) (di : d ≤ i) (iu : i ≤ 229)
    (init : I 0 ((s.tick.tick.putN i 0).tick))
    (step : ∀ j < m, ∀ r, Keep d s r → r.nat i = j → I j r →
      Exec p c r.tick.tick B (fun t ↦ Keep d r t ∧ t.nat i = j ∧
        I (j+1) (t.tick.putN i (j+1)))) :
    Exec p (scan count i c) s (scanCost M B) (fun t ↦ Keep d s t ∧ t.nat i = m ∧ I m t) := by
  let J := fun j t ↦ Keep d s t ∧ t.nat i = j ∧ I j t
  have h : (s.tick.tick.putN i 0).nat count = m := by simp [State.tick,State.putN,hi,hc]
  refine Exec.weaken (Exec.seq (I := fun t ↦ t = s.tick.tick.putN i 0)
    (Exec.op rfl rfl rfl) (B := 1+m+m*(1+B+1)) ?_) ?_
  · rintro _ rfl
    refine Exec.loop_const J _ h ⟨?_,by simp [State.tick,State.putN],init⟩ ?_
    · exact ((Keep.tick s d).trans (Keep.tick _ _)).trans
        ((Keep.put _ _ _ di iu).trans (Keep.tick _ _))
    rintro j hj r ⟨g,e,w⟩
    refine Exec.seq (step j hj r g e w) ?_
    rintro t ⟨f,a,u⟩
    refine Exec.op (t := t.tick.putN i (j+1)) ?_ rfl
      ⟨(g.trans f).trans ((Keep.tick _ _).trans (Keep.put _ _ _ di iu)),
        by simp [State.putN],u⟩
    simp [Op.apply,State.tick,a]
  unfold scanCost
  have := Nat.mul_le_mul_right (1+B+1) hm
  omega

/-- The winning identifiers, and the choice of least label for each cell. -/
structure Table (D : Data X S b T) where
  win : ℕ → Fin b → ℕ
  same : ∀ l ≤ D.H.J+1, ∀ i j : Fin b, D.H.cell l (D.site i) = D.H.cell l (D.site j) ↔
    ∀ r < D.H.J+1, l ≤ r → win r i = win r j
  rep : ℕ → Fin b → Fin b
  inside : ∀ l ≤ D.H.J+1, ∀ i, D.H.cell l (D.site (rep l i)) = D.H.cell l (D.site i)
  least : ∀ l ≤ D.H.J+1, ∀ i j, D.H.cell l (D.site j) = D.H.cell l (D.site i) →
    (rep l i).val ≤ j.val
  width : ℕ

variable {D} (A : Table D)

/-- Read-only layout for winner identifiers and the cached rectangular tree block. -/
structure Inputs (A : Table D) (M : ℕ) (s : State) : Prop where
  one : s.nat 3 = 1
  zero : s.nat 4 = 0
  size : s.nat 81 = b
  height : s.nat 23 = D.H.J+1
  bound : b ≤ M
  high : D.H.J+2 ≤ M
  base : 230 ≤ s.nat 24
  top : s.nat 24 ≤ M
  wins : ∀ r < D.H.J+1, ∀ i : Fin b, s.nat (s.nat 24 + r*b + i.val) = A.win r i
  width : s.nat 26 = A.width
  dim : A.width ≤ M
  tape : s.nat 25 ≤ M
  coins : ∀ j (hj : j ≤ D.H.J) (z : Fin (j+1)) (i : Fin b),
    s.real (s.nat 25 + (j*A.width+z.val)*A.width + (A.rep (j-z.val) i).val) =
    Plan.clamp (D.ω (D.e.positions (⟨j,Nat.lt_succ_of_le hj⟩,Fin.castLE (Nat.succ_le_succ hj) z,
      D.e.pick (D.H.cell (j-z.val) (D.site i)) ⟨_,D.H.mem _ _⟩)))
  start : 230 ≤ s.nat 25

variable {A}
lemma Inputs.keep (h : Inputs A M s) (f : Keep d s t) (hd : 200 ≤ d := by decide) :
    Inputs A M t := by
  have g := f.lower hd
  refine ⟨(g.get 3).trans h.one,(g.get 4).trans h.zero,(g.get 81).trans h.size,
    (g.get 23).trans h.height,h.bound,h.high,by rw [g.get 24]; exact h.base,
    by rw [g.get 24]; exact h.top,?_,(g.get 26).trans h.width,h.dim,
    by rw [g.get 25]; exact h.tape,?_,by rw [g.get 25]; exact h.start⟩
  · intro r hr i
    rw [g.get 24,g.nat _ (by have := h.base; omega) (.inr (by have := h.base; omega))]
    exact h.wins r hr i
  intro j hj z i
  rw [g.get 25,g.real _ (.inr (by have := h.start; omega)) (.inr (by have := h.start; omega))]
  exact h.coins j hj z i

end OnlineMetricMatching.RunningTime.RAM.TreeCommands
