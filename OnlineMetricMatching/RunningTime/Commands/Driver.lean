module

public import OnlineMetricMatching.RunningTime.Commands.Setup

/-!
# The chronological driver and its total cost

An invariant on the stored prefix relates the response command to the
next label of a fixed rule. Induction uses irrevocability for earlier
labels. The resulting bound includes the input register, setup, and
the driver's receipt and output ticks on each request.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM

open Finset

variable {k T : ℕ} {p : Ports k T} {s t : State}

variable {X : Type} [MetricSpace X] {d a B : ℕ}

def source (v : Fin k → X) (ω : Tape T) : Ports k T :=
  ⟨fun i j ↦ dist (v i) (v j),none,ω⟩

def request (v : Fin k → X) (ω : Tape T) (y : X) : Ports k T :=
  ⟨fun i j ↦ dist (v i) (v j),some fun i ↦ dist y (v i),ω⟩

def driver (d a : ℕ) (respond : Cmd) : Program := ⟨setup d a,respond⟩

def total (k d a B : ℕ) := 1 + setupTime k d a + k * (B+2)

abbrev Invariant (X : Type) (k : ℕ) :=
  ∀ {n : ℕ}, (Fin n → X) → n ≤ Fintype.card (Fin k) → State → Prop

theorem driver_realizes (v : Fin k → X) (ω : Tape T) (R : Rule X (Fin k)) (respond : Cmd)
    (hT : (k+1)^d ≤ T) (ht : total k d a B ≤ T) (I : Invariant X k)
    (start : ∀ (x : Fin 0 → X) h s, Initialized (source v ω) d a s → I x h s)
    (step : ∀ {n} (x : Fin n → X) (y : X) (h : n+1 ≤ Fintype.card (Fin k)) s,
      I x (Nat.le_of_succ_le h) s →
        Exec (request v ω y) respond {s.tick with remaining := k} B
          (fun t ↦ I (push y x) h t.tick ∧ t.nat 0 = (R.run (push y x) h 0).val)) :
    Realizes (driver d a respond) v ω R := by
  have runs {n} (x : Fin n → X) (h : n ≤ Fintype.card (Fin k)) :
      ∃ s, (driver d a respond).run v ω x = some (s,fun i ↦ (R.run x h i).val) ∧
        I x h s ∧ s.ticks ≤ 1 + setupTime k d a + n*(B+2) := by
    induction n with
    | zero =>
      obtain ⟨s,hs,ts,hq⟩ := setup_spec (source v ω) d a hT
      refine ⟨s,?_,start x h s hq,by simpa [initial] using ts⟩
      rw [Program.run]
      change ((setup d a).run (source v ω) (initial k)).bind _ = _
      rw [hs,Option.bind_some]
      exact congrArg (fun f ↦ some (s,f)) (funext fun i ↦ Fin.elim0 i)
    | succ n ih =>
      let z := Fin.tail x
      let y := x 0
      obtain ⟨s,hs,hI,ts⟩ := ih z (Nat.le_of_succ_le h)
      obtain ⟨t,hr,tr,hi,ho⟩ := step z y h s hI
      have he : push y z = x := Fin.cons_self_tail x
      rw [he] at hi ho
      have hh : Fin.tail (R.run x h) = R.run z (Nat.le_of_succ_le h) := by
        simpa only [he] using R.past z y h
      have ha : (driver d a respond).arrive v ω y s = some t.tick := by
        unfold Program.arrive
        change (respond.run (request v ω y) _).bind _ = _
        rw [hr]
        rfl
      refine ⟨t.tick,?_,hi,?_⟩
      · rw [Program.run]
        simp [show Fin.tail x = z from rfl,show x 0 = y from rfl,hs,ha]
        funext i
        cases i using Fin.cases with
        | zero => simpa only [Fin.cons_zero,State.tick] using ho
        | succ j => exact congrArg Fin.val (congrFun hh.symm j)
      · simp only [State.tick,Nat.succ_mul] at tr ⊢
        omega
  intro n x h
  obtain ⟨s,hs,_,ts⟩ := runs x h
  rw [Fintype.card_fin] at h
  exact ⟨s,hs,ts.trans ((Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _).trans ht)⟩

end OnlineMetricMatching.RunningTime.RAM
