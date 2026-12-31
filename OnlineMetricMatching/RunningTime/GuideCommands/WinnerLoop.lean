module

public import OnlineMetricMatching.RunningTime.GuideCommands.PreferNear

/-!
# One scan for the winning index

The loop invariant retains the best score, distance and index on the
visited prefix. Each step has access to one cached uniform, indexed
only by the family base and the color of the next center.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime
open Finset MeasureTheory Function Filter SegmentGuides
open Scales (Space levels L ind)
open Tree.Plan (clamp)
open scoped Classical

namespace RAM
open Direction
variable {k t j r : ℕ} {X : Type} [MetricSpace X] [Fintype X] {u : ℝ} {σ : Offset k}
  {N : Nets X} {x y : X}
open Competition

def Row.Best (A : Row) (f : ℕ → ℝ) (i : ℕ) (s : State) :=
  0 < i → A.Wins f i (s.nat 100) ∧ s.real 106 = f (s.nat 100) ∧
    s.real 107 = A.gap (s.nat 100)

variable {A : Row} {s w z : State} {f : ℕ → ℝ}

lemma Row.Best.copy {i : ℕ} (hs : A.Best f i s) (hn : z.nat 100 = s.nat 100)
    (hf : z.real 106 = s.real 106) (hg : z.real 107 = s.real 107) : A.Best f i z := by
  simp only [Best,hn,hf,hg]
  exact hs

lemma Row.Best.step {i : ℕ} (hs : A.Best f i s) (hn : s.nat 111 = i)
    (hf : s.real 105 = f i) (hg : s.real 104 = A.gap i) (he : bestAfter s z) :
    A.Best f (i+1) z := by
  intro _
  have h : prefers s ↔ winsTest i (f i) (A.gap i) (f (s.nat 100)) (A.gap (s.nat 100)) := by
    by_cases hi : i = 0
    · simp [prefers,winsTest,hn,hi]
    obtain ⟨_,ha,hb⟩ := hs (Nat.pos_of_ne_zero hi)
    rw [prefers,hn,hf,hg,ha,hb]
  rw [he.1,he.2.1,he.2.2.1,hn,hf,hg,h]
  refine ⟨wins_next (fun hi ↦ (hs hi).1),?_⟩
  split_ifs with hw
  · exact ⟨rfl,rfl⟩
  exact (hs (Nat.pos_of_ne_zero fun h₀ ↦ hw (Or.inl h₀))).2

def winInv (A : Row) (s : State) (b : ℝ) (base : ℕ) (f : ℕ → ℝ) (i : ℕ) (r : State) :=
  r.nat 110 = s.nat 97+2+i ∧ r.nat 111 = i ∧ r.real 96 = b ∧ r.nat 108 = base ∧
    A.Best f i r ∧ Keeps s r 96 111

def winStep : Cmd :=
  .seq scoreColor <| .seq preferNear <|
    .seq (.op (.succ 110 110)) (.op (.succ 111 111))

def cacheScore (A : Row) (s : State) (b : ℝ) (base : ℕ) (i : ℕ) :=
  A.gap i - clamp (uniformToCoin b (s.real (base + A.color i)))

lemma increment_winner (p : Ports k t) (s : State) :
    Exec p (.seq (.op (.succ 110 110)) (.op (.succ 111 111))) s 3 (fun z ↦
      z.nat 110 = s.nat 110+1 ∧ z.nat 111 = s.nat 111+1 ∧ Keeps s z 110 111) := by
  unfold Exec
  simp [Cmd.run,Op.apply,State.putN,State.tick,Nat.add_assoc]
  refine ⟨?_,fun _ _ ↦ rfl,rfl,rfl⟩
  intro i hi
  simp only [Function.update_of_ne (show i ≠ 110 by omega),
    Function.update_of_ne (show i ≠ 111 by omega)]

lemma run_winStep (p : Ports k t) (s : State) (ha : A.Read s (s.nat 97))
    (h₁ : s.nat 3 = 1) (h₀ : s.nat 4 = 0) {b : ℝ} (hb : 0 < b) {base : ℕ} (hl : 256 ≤ base)
    (hu₀ : ∀ i < A.len, s.real (base + A.color i) ∈ Set.Icc (0:ℝ) 1)
    (hc : ∀ i < A.len, A.color i ≤ k) (i : ℕ) (hi : i < A.len)
    (r : State) (hr : winInv A s b base (cacheScore A s b base) i r) :
    Exec p winStep r.tick (45+2*k) (winInv A s b base (cacheScore A s b base) (i+1)) := by
  rcases hr with ⟨hptr,hn,hb',hl',hbest,hf⟩
  have hh := ha.high
  have hd := ha.keep hf (by omega)
  have he : r.nat (r.nat 110) = A.color i := hptr.symm ▸ hd.color i hi
  have hg : r.real (r.nat 110) = A.gap i := hptr.symm ▸ hd.gap i hi
  let a := s.real (base + A.color i)
  have hcache : r.real (r.nat 108 + r.nat (r.nat 110)) = clamp a := by
    rw [hl',he,hf.real (base + A.color i) (by omega)]
    exact (Tree.Plan.clamp_eq (hu₀ i hi)).symm
  apply Exec.weaken (A := 1+(31+2*k)+(1+9+3)) _ (by omega)
  apply Exec.seq (run_scoreColor p r.tick.tick (he.le.trans (hc i hi)) (by
    change 256 ≤ r.nat 110
    omega) ((hf.nat 3 (by omega)).trans h₁)
      ((hf.nat 4 (by omega)).trans h₀) hb hb' hcache)
  rintro w ⟨hw,hg',hj,hw'⟩
  have hu := hw'.untick.untick
  have ht := hf.trans (hu.widen (by omega) (by omega))
  apply Exec.seq (run_preferNear p w.tick ((ht.nat 4 (by omega)).trans h₀))
  rintro z hz
  have hnew := (hbest.copy hj (hu.real 106 (by omega)) (hu.real 107 (by omega))).step
    ((hu.nat 111 (by omega)).trans hn) (by
      rw [hw]
      change r.real (r.nat 110) - _ = _
      rw [hg]
      rfl) (hg'.trans hg) hz.untick
  have hf' := hu.widen (l' := 97) (h' := 107) le_rfl (by omega) |>.trans
    (hz.untick.2.2.2.widen (by omega) le_rfl)
  apply (increment_winner p z).post
  rintro y ⟨hy,hy',hyf⟩
  refine ⟨by rw [hy,hf'.nat 110 (by omega),hptr]; rfl,
    by rw [hy',hf'.nat 111 (by omega),hn],?_,?_,?_,?_⟩
  · exact (hyf.real 96 (by omega)).trans ((hf'.real 96 (by omega)).trans hb')
  · exact (hyf.nat 108 (by omega)).trans ((hf'.nat 108 (by omega)).trans hl')
  · exact hnew.copy (hyf.nat 100 (by omega)) (hyf.real 106 (by omega)) (hyf.real 107 (by omega))
  exact (hf.trans (hf'.widen (by omega) (by omega))).trans (hyf.widen (by omega) le_rfl)

def winningCenter : Cmd :=
  .seq prepareColors <| .seq (.loop 109 winStep) (.op (.copyR 100 106))

def winningTicks (k : ℕ) := 42 + addressCost k + k + k*(45+2*k)

lemma winningTicks_le (k : ℕ) : winningTicks k ≤ 10^12 * (k+1)^3 := by
  unfold winningTicks addressCost Layout.stride
  nlinarith [Nat.zero_le (k^3)]

lemma run_winnerLoop (p : Ports k t) (s : State) {n : ℕ}
    (h₁ : s.nat 3 = 1) (h₀ : s.nat 4 = 0) (hK : s.nat 164 = 10 + bits k)
    (hp : 1 ≤ n) (hn : s.nat 98 = n)
    (ha : A.Read s (s.nat 97)) (hb : s.nat 5 = 256) (hk : s.nat 8 = k+1)
    (he : s.nat 96 = j) (hj : j < Layout.stride k) (hg : A.tag < Layout.stride k)
    (hu : ∀ i < A.len, s.real (colorBase k j A.tag + A.color i) ∈ Set.Icc (0:ℝ) 1)
    (hc : ∀ i < A.len, A.color i ≤ k) (hl : A.len ≤ k) (hpos : 0 < A.len) :
    Exec p winningCenter s (winningTicks k) (fun z ↦
      let f := cacheScore A s (rate k n) (colorBase k j A.tag)
      A.Wins f A.len (z.nat 100) ∧ z.real 100 = f (z.nat 100) ∧ Keeps s z 96 111) := by
  apply Exec.weaken (A := 1+(38+addressCost k)+(1+(1+A.len+A.len*(45+2*k))+1))
    _ (by unfold winningTicks; have := Nat.mul_le_mul_right (45+2*k) hl; omega)
  have ha' : A.Read s.tick (s.tick.nat 97) := ha.keep (Keeps.refl s 1 1).tick (by omega)
  apply Exec.seq (run_prepareColors p s.tick h₁ hK hp hn ha' hb hk he hj hg)
  rintro w ⟨hw,hc',hi,hr,hd,hf⟩
  have hinit : winInv A s (rate k n) (colorBase k j A.tag)
      (cacheScore A s (rate k n) (colorBase k j A.tag)) 0 w.tick.tick :=
    ⟨hc',hi,hr,hd,fun h ↦ (Nat.lt_irrefl _ h).elim,hf.untick.tick.tick⟩
  have hcost := run_winStep (b := rate k n) p s ha h₁ h₀ (zero_lt_one.trans_le (Integration.rate_ge n))
    (base := colorBase k j A.tag) (by unfold colorBase; omega) hu hc
  apply Exec.seq (Exec.loop_const _ _ (show w.tick.nat 109 = A.len from hw) hinit hcost)
  rintro z ⟨_,_,_,_,hz,ht⟩
  apply Exec.op rfl rfl
  refine ⟨(hz hpos).1,?_,ht.trans ?_⟩
  · simpa [State.putR,State.tick] using (hz hpos).2.1
  exact ⟨fun _ _ ↦ rfl,fun _ h ↦ Function.update_of_ne (by omega) _ _,rfl,rfl⟩

end RAM

end OnlineMetricMatching.RunningTime
