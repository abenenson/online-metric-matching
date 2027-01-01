module

public import OnlineMetricMatching.PathAllocation.Execution.Expressions.ArrayExpr

/-!
# Direct real writes

`Direct` inspects both arms and every loop body, independently of the input.
`Direct.checks` transfers this syntactic restriction to the executed instructions.
`Expr.Direct` imposes it at every placement of an expression's scratch space.
-/

@[expose] public section
namespace OnlineMetricMatching.PathAllocation.LocalArrays

/-- Every real write has a literal even destination. Reads are unrestricted. -/
def Direct : Stmt → Prop
  | .setN _ _ => True
  | .setR d _ => ∃ j, d = .direct (2*j)
  | .seq c d | .branch _ c d => Direct c ∧ Direct d
  | .loop _ c => Direct c

/-- A bank copies into an even scalar slot using only direct real writes. -/
class DirectCopy (α : Type) [Bank α] : Prop where
  copy : ∀ t src, Direct (Bank.copy α (.direct (2*t)) src)

/-- Uniform in the local bindings and the first scratch slot. -/
def Expr.Direct {Γ : Scope} {α : Type} [Bank α] (x : Expr Γ α) : Prop :=
  ∀ p t, LocalArrays.Direct (x.code p t)

/-- Test the value written whenever the resolved destination belongs to the odd table. -/
def ScalarChecks.oddValues (P : ℝ → Prop) : ScalarChecks where
  nat _ _ _ _ := True
  real u m d e := ∀ j, d.get m = 2*j+1 → P (e.eval u m)
  branch _ _ _ := True
  loop _ _ _ := True

namespace Direct
variable {c d : Stmt}

theorem setN {a : Addr} {e : N} : Direct (.setN a e) := by
  rw [Direct]
  trivial

theorem setR {j : ℕ} {e : R} : Direct (.setR (.direct (2*j)) e) := by
  rw [Direct]
  exact ⟨j, rfl⟩

theorem seq (hc : Direct c) (hd : Direct d) : Direct (.seq c d) := by
  rw [Direct]
  exact ⟨hc, hd⟩

theorem branch {g : Guard} (hc : Direct c) (hd : Direct d) : Direct (.branch g c d) := by
  rw [Direct]
  exact ⟨hc, hd⟩

theorem loop {i : ℕ} (hc : Direct c) : Direct (.loop i c) := by
  rw [Direct]
  exact hc

/-- Any policy accepting arbitrary natural operations and even direct real writes
holds throughout execution, starting in any memory. -/
theorem checks (hc : Direct c) {P : ScalarChecks} {u : Input} {m : Mem}
    (hn : ∀ a d e, P.nat u a d e)
    (hr : ∀ a j e, P.real u a (.direct (2*j)) e)
    (hg : ∀ a g, P.branch u a g)
    (hl : ∀ a i, P.loop u a i) : c.checks P u m := by
  induction c generalizing m with
  | setN => rw [Stmt.checks]; exact hn ..
  | setR =>
    rw [Direct] at hc
    obtain ⟨j, rfl⟩ := hc
    rw [Stmt.checks]
    exact hr ..
  | seq _ _ ih jh =>
    rw [Direct] at hc
    rw [Stmt.checks]
    exact ⟨ih hc.1, jh hc.2⟩
  | branch _ _ _ ih jh =>
    rw [Direct] at hc
    rw [Stmt.checks]
    exact ⟨hg .., fun _ ↦ ih hc.1, fun _ ↦ jh hc.2⟩
  | loop _ _ ih =>
    rw [Direct] at hc
    rw [Stmt.checks]
    exact ⟨hl .., fun _ _ ↦ ih hc⟩

/-- In particular any bound on values written to the odd table holds vacuously. -/
theorem oddValues (hc : Direct c) (P : ℝ → Prop) {u : Input} {m : Mem} :
    c.checks (.oddValues P) u m := by
  refine hc.checks (by intros; trivial) ?_ (by intros; trivial) (by intros; trivial)
  intro a j e i h
  change 2*j = 2*i+1 at h
  omega

end Direct

instance : DirectCopy ℕ where
  copy _ _ := Direct.setN

instance : DirectCopy ℝ where
  copy _ _ := Direct.setR

end OnlineMetricMatching.PathAllocation.LocalArrays
