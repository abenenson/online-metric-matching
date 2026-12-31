module

public import OnlineMetricMatching.RunningTime.Commands.ServerTable
public import OnlineMetricMatching.RunningTime.Commands.Clock

/-!
# Initial state of the replay program

The setup command runs once, before any requests. It computes the
capacities, saves the common random block, assigns replay buffers and
queries the distances. The postcondition records every input required
by the empty replay invariant.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM

open Finset

variable {k T : ℕ} {p : Ports k T} {s t : State}

open Cmd

structure Initialized (p : Ports k T) (d a : ℕ) (s : State) : Prop extends Ready k d a p.tape s where
  scratch : s.nat 31 = RAM.base k d a 96
  copies : s.nat 32 = k
  rows : s.nat 33 = 0
  length : s.nat 68 = 0
  prior : s.nat 71 = 0
  amount : s.real 32 = 0
  budget : s.real 64 = 0
  pointers : ∀ j, 34 ≤ j → j < 96 → j ≠ 68 → j ≠ 71 → s.nat j = RAM.base k d a j
  identity : ∀ i < k, s.nat (RAM.base k d a 74+i) = i
  metric : ∀ i j : Fin k, s.real (RAM.base k d a 70+i.val*k+j.val) = p.sites i j

def counters := seq (op (.copyN 31 12)) <| seq (op (.copyN 32 2)) <|
  seq (op (.zero 33)) <| seq (op (.zero 68)) (op (.zero 71))

def setup (d a : ℕ) := seq (prepare d a) <| seq allocate <| seq counters collect

def setupTime (k d a : ℕ) := 3 + prepareTime k d a + allocTime k d a + 9 + collectTime k

structure Reset (k d a : ℕ) (s t : State) : Prop where
  low : ∀ j, j < 10 → t.nat j = s.nat j
  real : t.real = s.real
  draws : t.draws = s.draws
  scratch : t.nat 31 = RAM.base k d a 96
  copies : t.nat 32 = k
  rows : t.nat 33 = 0
  length : t.nat 68 = 0
  prior : t.nat 71 = 0
  pointers : ∀ j, 34 ≤ j → j < 96 → j ≠ 68 → j ≠ 71 → t.nat j = RAM.base k d a j

lemma counters_spec (p : Ports k T) {d a : ℕ} (h : Assigning k d a s 64 t) (hs : s.nat 2 = k) :
    Exec p counters t.tick 9 (Reset k d a s) := by
  simp [Exec,counters,Cmd.run,Op.apply,State.tick,State.putN]
  refine ⟨?_,h.real,h.draws,h.ptr,(h.low 2 (by decide)).trans hs,rfl,rfl,rfl,?_⟩
  · intro j hj
    simpa [show j ≠ 31 by omega,show j ≠ 32 by omega,show j ≠ 33 by omega,
      show j ≠ 68 by omega,show j ≠ 71 by omega] using h.low j (by omega)
  · intro j hl hu h68 h71
    simpa [show j ≠ 31 by omega,show j ≠ 32 by omega,show j ≠ 33 by omega,h68,h71]
      using h.table j (by omega) hu

lemma initialized_of_collect {d a : ℕ} {b r : State} (h : Ready k d a p.tape b)
    (hz : ∀ j, j < 256 → j ≠ 1 → b.real j = 0)
    (g : Reset k d a b r) (c : Collected p r k 0 t) :
    Initialized p d a t := by
  have hm := g.pointers 70 (by decide) (by decide) (by decide) (by decide)
  have hl : 256 ≤ r.nat 70 := by rw [hm]; unfold base; omega
  have low (j : ℕ) (hj : j < 10) : t.nat j = b.nat j :=
    (c.nat j (by omega) (by omega)).trans (g.low j hj)
  refine ⟨⟨(low _ (by decide)).trans h.size,(low _ (by decide)).trans h.one,
    (low _ (by decide)).trans h.zero,(low _ (by decide)).trans h.base,
    (low _ (by decide)).trans h.free,(low _ (by decide)).trans h.len,
    (low _ (by decide)).trans h.width,(low _ (by decide)).trans h.stride,
    c.draws.trans (g.draws.trans h.draws),?_⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j hj
    have lt : 256+j.val < r.nat 70 := by rw [hm]; unfold base; omega
    rw [c.real _ (by omega) lt,g.real,h.cache j hj]
  · exact (c.nat _ (by decide) (by decide)).trans g.scratch
  · exact (c.nat _ (by decide) (by decide)).trans g.copies
  · exact (c.nat _ (by decide) (by decide)).trans g.rows
  · exact (c.nat _ (by decide) (by decide)).trans g.length
  · exact (c.nat _ (by decide) (by decide)).trans g.prior
  · rw [c.real _ (by decide) (by omega),g.real,hz _ (by decide) (by decide)]
  · rw [c.real _ (by decide) (by omega),g.real,hz _ (by decide) (by decide)]
  · intro j l u h68 h71
    exact (c.nat j (by omega) (by omega)).trans (g.pointers j l u h68 h71)
  · rw [← g.pointers 74 (by decide) (by decide) (by decide) (by decide)]
    exact c.identity
  · intro i j
    rw [← hm]
    apply c.matrix
    have he := Nat.mul_le_mul_right k i.isLt
    rw [Nat.succ_mul] at he
    omega

lemma setup_spec (p : Ports k T) (d a : ℕ) (hT : (k+1)^d ≤ T) :
    Exec p (setup d a) (initial k) (setupTime k d a) (Initialized p d a) := by
  obtain ⟨b,hb,tb,h,_,hz⟩ := prepare_spec p d a hT
  obtain ⟨u,hu,tu,g⟩ := allocate_spec p h
  obtain ⟨r,hr,tr,l⟩ := counters_spec p g h.size
  have hl (j : ℕ) (hj : 34 ≤ j) (hu : j < 96) (h68 : j ≠ 68) (h71 : j ≠ 71) :
      256 ≤ r.nat j := by rw [l.pointers j hj hu h68 h71]; unfold base; omega
  obtain ⟨t,ht,tt,c⟩ := collect_spec p r (hl _ (by decide) (by decide) (by decide) (by decide))
    (hl _ (by decide) (by decide) (by decide) (by decide)) ((l.low 2 (by decide)).trans h.size)
  refine ⟨t.tick.tick,?_,?_,?_⟩
  · rw [setup,Cmd.run,run_tick hb,Option.bind_some,Cmd.run,run_tick (run_tick hu),Option.bind_some,
      Cmd.run,run_tick (run_tick hr),Option.bind_some,run_tick (run_tick ht)]
  · simp only [State.tick,setupTime] at tb tu tr ⊢
    omega
  · have z := initialized_of_collect h hz l c
    exact ⟨⟨z.size,z.one,z.zero,z.base,z.free,z.len,z.width,z.stride,z.draws,z.cache⟩,
      z.scratch,z.copies,z.rows,z.length,z.prior,z.amount,z.budget,z.pointers,z.identity,z.metric⟩

end OnlineMetricMatching.RunningTime.RAM
