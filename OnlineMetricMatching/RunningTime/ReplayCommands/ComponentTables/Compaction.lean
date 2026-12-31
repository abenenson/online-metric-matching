module

public import OnlineMetricMatching.RunningTime.ReplayCommands.ComponentTables.Ranks

/-!
# A bounded filter with indexed writes

Both local buffers are formed by filtering a global enumeration.
The proof distinguishes a skipped position from a selected one and
shows that the counter at the instant of a write is exactly the local
index. Unselected entries never need initialization.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.Doubling
open Finset Function

open RAM Cmd Paths.Code
variable {k n T : ℕ} {p : Ports k T} {L : Layout} {h g : Heap}
open Code
attribute [local simp] Heap.set Heap.put Heap.real Heap.store
open Local
open scoped Classical
variable {X : Type} [MetricSpace X] {v : Fin k → X} {H : ℝ}

variable {m ctr : ℕ} {slots : ℕ → Prop}

def countReg (ctr i : ℕ) := i = ctr ∨ loopReg i

lemma Vecs.frame {u v : ℕ → Prop} (a : Vecs L k h) (f : Frame h g u v)
    (h2 : ¬u 2) (h4 : ¬u 4) (hu : ∀ i, uses i → ¬u i) : Vecs L k g :=
  ⟨(f.n _ h2).trans a.size,(f.n _ h4).trans a.zero,a.space,a.active,
    fun i hi ↦ (f.n _ (hu i hi)).trans (a.base _ hi)⟩

lemma Vecs.count (a : Vecs L k h) (f : Frame h g (countReg ctr) slots)
    (hc : ctr = 81 ∨ ctr = 82) : Vecs L k g :=
  a.frame f (by unfold countReg loopReg; omega) (by unfold countReg loopReg; omega)
    (by unfold uses countReg loopReg; intros; omega)

lemma equal_spec {i j B : ℕ} {body : Cmd} {Q : Heap → Prop}
    (hi : Reg i) (hj : Reg j) (hb : 1 ≤ B)
    (yes : h.n i = h.n j → Runs p L body h B Q) (no : h.n i ≠ h.n j → Q h) :
    Runs p L (Code.equal i j body) h (1+(1+B)) Q := by
  apply Runs.ifN hi.lt hi.ne hj.lt hj.ne
  · intro h1
    apply Runs.ifN hj.lt hj.ne hi.lt hi.ne
    · intro h2
      exact yes (le_antisymm h1 h2)
    intro h2
    exact (Step.nop.done (no (by omega))).weaken hb
  intro h1
  exact (Step.nop.done (no (by omega))).weaken (by omega)

def PackInv (h : Heap) (f : Fin m → Fin n) (ctr : ℕ) (slots : ℕ → Prop)
    (P : Fin m → Heap → Prop) (j : ℕ) (t : Heap) :=
  Frame h t (countReg ctr) slots ∧ t.n 89 = j ∧ t.n ctr = before f j ∧
    ∀ i, (f i).val < j → P i t

def PackStep (h : Heap) (f : Fin m → Fin n) (ctr : ℕ) (slots : ℕ → Prop)
    (P : Fin m → Heap → Prop) (j : Fin n) (t : Heap) :=
  PackInv h f ctr slots P (j.val+1) (t.set 89 (t.n 89+1))

def packTime (n B : ℕ) := 1+1+eachTime n B

lemma compact {width B : ℕ} {body : Cmd} (hc : ctr = 81 ∨ ctr = 82) (hw : Reg width)
    (hw' : width ≠ 89) (hw'' : width ≠ ctr) (hn : h.n width = n)
    (f : Fin m → Fin n) (P : Fin m → Heap → Prop)
    (step : ∀ (j : Fin n) r, PackInv h f ctr slots P j.val r →
      Runs p L body r B (PackStep h f ctr slots P j)) :
    Runs p L (seq (op (.zero ctr)) (each 89 width body)) h (packTime n B)
      (fun t ↦ Frame h t (countReg ctr) slots ∧ t.n ctr = m ∧ ∀ i, P i t) := by
  have hz : Step p L (.op (.zero ctr)) h 1 (h.set ctr 0) :=
    fun _ hs ↦ ⟨_,rfl,le_rfl,hs.tick.set (by omega) _⟩
  apply hz.seq
  apply Runs.eachBound (PackInv h f ctr slots P) B ⟨by decide,by decide⟩ hw hw'
    (by simp [hw'',hn])
  · refine ⟨((Frame.refl _).set (Or.inl rfl) _).set (by unfold countReg loopReg; omega) _,
      by simp,by simp [show ctr ≠ 89 by omega,before_zero],by simp⟩
  · exact fun i hi ↦ step ⟨i,hi⟩
  rintro t ⟨f',_,ht,hp⟩
  exact ⟨f',by rwa [before_end] at ht,fun i ↦ hp i (f i).isLt⟩

lemma skipped {f : Fin m → Fin n} {P : Fin m → Heap → Prop}
    (hc : ctr = 81 ∨ ctr = 82) (j : Fin n) (hj : j ∉ Set.range f)
    (hf : Frame h g (countReg ctr) slots) (hg : g.n 89 = j.val)
    (ht : g.n ctr = before f j.val)
    (hp : ∀ i, (f i).val < j.val → P i (g.set 89 (g.n 89+1))) :
    PackStep h f ctr slots P j g := by
  refine ⟨hf.set (by unfold countReg loopReg; omega) _,by simp [hg],
    by simp [show ctr ≠ 89 by omega,ht,before_skip j hj],?_⟩
  intro i hi
  have hn : (f i).val ≠ j.val := fun he ↦ hj ⟨i,Fin.ext he⟩
  exact hp i (by omega)

lemma earlier {f : Fin m → Fin n} (hf : StrictMono f) {i l : Fin m}
    (hl : (f l).val < (f i).val+1) (hne : l ≠ i) : l < i :=
  (hf.le_iff_le.mp (Nat.le_of_lt_succ hl)).lt_of_ne hne

end OnlineMetricMatching.RunningTime.Doubling
