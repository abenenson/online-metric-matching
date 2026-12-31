module

public import OnlineMetricMatching.RunningTime.Geometry.Cells

/-!
# Counted folds inside a geometry expression

A scan binds two consecutive real registers to the index and running
answer. It saves the old values on the expression stack and restores them
even for an empty scan. The count is read once, before the first iteration.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM.Geometry

open Cmd Function Real
local infixr:60 " ;; " => Cmd.seq
variable {k T : ℕ}

open Expr

def bindPair (s : State) (d i : ℕ) (x : ℝ) := (s.putR d i).putR (d+1) x

def foldVal (s : State) (d : ℕ) (a : Expr) : ℕ → ℝ
  | 0 => 0
  | n+1 => a.val (bindPair s d n (foldVal s d a n))

lemma foldVal_stable {s t : State} (h : Keeps 182 s t) (d : ℕ) (a : Expr) (n : ℕ) :
    foldVal t d a n = foldVal s d a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [foldVal,foldVal,ih]
    refine a.stable ⟨h.nat,?_,h.draws,h.quota⟩
    intro l hl
    by_cases e : l = d+1
    · simp [bindPair,State.putR,e]
    by_cases f : l = d
    · simp [bindPair,State.putR,f]
    simp [bindPair,State.putR,e,f,h.real l hl]

def savePair (d j : ℕ) :=
  op (.copyR j d) ;; op (.copyR (j+1) (d+1)) ;;
  op (.cast d 4) ;; op (.cast (d+1) 4)

def stepPair (d j : ℕ) (a : Expr) :=
  a.code (j+2) ;; op (.copyR (d+1) (j+2)) ;; op (.cast 170 3) ;; op (.add d d 170)

def restorePair (d j : ℕ) :=
  op (.copyR 170 (d+1)) ;; op (.copyR d j) ;; op (.copyR (d+1) (j+1)) ;; op (.copyR j 170)

structure Scanning (s : State) (d j : ℕ) (a : Expr) (i : ℕ) (t : State) : Prop where
  keep : Keeps (j+2) (((bindPair s d i (foldVal s d a i)).putR j (s.real d)).putR (j+1)
    (s.real (d+1))) t

variable {s t : State} {d j : ℕ} {a : Expr} {i : ℕ}

lemma savePair_spec (p : Ports k T) (hs : Setup k s)
    (hd : 172 ≤ d) (hd' : d+1 < 182) (hj : 182 ≤ j) (hj' : j+1 < 200) (a : Expr) :
    Exec p (savePair d j) s 7 (Scanning s d j a 0) := by
  simp [Exec,savePair,Cmd.run,Op.apply,State.tick,State.putR,hs.zero,show d+1 ≠ j by omega]
  refine ⟨⟨fun _ _ ↦ rfl,?_,rfl,rfl⟩⟩
  intro l _
  by_cases e : l = d+1
  · simp [bindPair,foldVal,State.putR,e,show d+1 ≠ j by omega,show d ≠ j by omega]
  by_cases f : l = d
  · simp [bindPair,foldVal,State.putR,f,show d ≠ j by omega,show d ≠ j+1 by omega]
  simp [bindPair,State.putR,update_apply,e,f]

lemma stepPair_spec (p : Ports k T) (hs : Setup k s) (hd : 172 ≤ d)
    (hd' : d+1 < 182) (hj : 182 ≤ j) (hj' : j+2+a.size < 200)
    (h : Scanning s d j a i t) :
    Exec p (stepPair d j a) t.tick (1+a.cost k+5) (Scanning s d j a (i+1)) := by
  have ht : Setup k t := h.keep.setup ⟨hs.zero,hs.one,hs.width,hs.limit,hs.base,hs.metric⟩
  have hh := h.keep.trans ((Keeps.tick _ t).trans (Keeps.tick _ t.tick))
  refine Exec.seq (a.spec p t.tick.tick (j+2)
    ⟨ht.zero,ht.one,ht.width,ht.limit,ht.base,ht.metric⟩ (by omega) hj') ?_
  rintro r ⟨hr,ha⟩
  have hf := hh.trans hr
  have hm : Keeps 182 (bindPair s d i (foldVal s d a i)) t.tick.tick := by
    refine ⟨hh.nat,?_,hh.draws,hh.quota⟩
    intro l hl
    rw [hh.real l (by omega)]
    simp (disch := omega) only [State.putR,update_of_ne]
  have hv : r.real (j+2) = foldVal s d a (i+1) := ha.trans (a.stable hm)
  have hi : r.real d = i := by
    rw [hf.real d (by omega)]
    simp [bindPair,State.putR,show d ≠ j by omega,show d ≠ j+1 by omega]
  have h₁ : r.nat 3 = 1 := (hf.nat 3 (by decide)).trans hs.one
  simp [Exec,Cmd.run,Op.apply,State.tick,State.putR,hv,h₁,hi,show d ≠ 170 by omega]
  refine ⟨⟨hf.nat,?_,hf.draws,hf.quota⟩⟩
  intro l hl
  by_cases e : l = d
  · simp [bindPair,State.putR,e,show d ≠ j by omega,show d ≠ j+1 by omega]
  by_cases f : l = d+1
  · simp [bindPair,State.putR,f,show d+1 ≠ j by omega,show d ≠ j by omega,show d+1 ≠ 170 by omega]
  simp only [update_of_ne e,update_of_ne f,update_of_ne (show l ≠ 170 by omega)]
  rw [hf.real l hl]
  simp [bindPair,State.putR,update_apply,e,f]

lemma restorePair_spec (p : Ports k T) (hd : 172 ≤ d) (hd' : d+1 < 182)
    (hj : 182 ≤ j) (hj' : j+1 < 200) (h : Scanning s d j a i t) :
    Exec p (restorePair d j) t 7 (fun u ↦ Keeps j s u ∧ u.real j = foldVal s d a i) := by
  have hdv : t.real (d+1) = foldVal s d a i := by
    rw [h.keep.real _ (by omega)]
    simp [bindPair,State.putR,show d+1 ≠ j by omega,show d ≠ j by omega]
  have hjv : t.real j = s.real d := by
    rw [h.keep.real _ (by omega)]
    simp [State.putR]
  have hjv' : t.real (j+1) = s.real (d+1) := by
    rw [h.keep.real _ (by omega)]
    simp [State.putR]
  simp [Exec,restorePair,Cmd.run,Op.apply,State.tick,State.putR,hdv,hjv,hjv',
    show j ≠ 170 by omega,show j+1 ≠ 170 by omega,show j+1 ≠ d by omega,
    show 170 ≠ d by omega,show 170 ≠ d+1 by omega]
  refine ⟨h.keep.nat,?_,h.keep.draws,h.keep.quota⟩
  intro l hl
  by_cases e : l = d
  · simp [e,show d ≠ j by omega]
  by_cases f : l = d+1
  · simp [f,show d+1 ≠ j by omega]
  simp only [update_of_ne e,update_of_ne f,update_of_ne (show l ≠ 170 by omega),
    update_of_ne (show l ≠ j by omega)]
  rw [h.keep.real l (by omega)]
  simp (disch := omega) only [bindPair,State.putR,update_of_ne]

def readCount (r : ℕ) := op (.cast 170 r) ;; roundUp 166

lemma readCount_spec (p : Ports k T) (s : State) (hs : Setup k s) (r : ℕ) :
    Exec p (readCount r) s (7+5*stride k) (fun t ↦ Keeps 200 s t ∧
      t.nat 166 = min (s.nat 9) (s.nat r)) := by
  unfold Exec readCount
  rw [Cmd.run,Cmd.run,Op.apply,Option.bind_some,run_roundUp _ _ _ (by decide)]
  refine ⟨_,rfl,?_,⟨?_,?_,rfl,rfl⟩,?_⟩
  · simp only [advance,State.tick,State.putR,State.putN,hs.limit]; omega
  · intro i hi
    exact update_of_ne (by omega) _ _
  · intro i hi
    simp (disch := omega) only [advance,State.tick,State.putN,State.putR,update_of_ne]
  simp only [advance,State.tick,State.putN,State.putR,update_self,hs.limit,hs.width,Nat.ceil_natCast]

def Expr.scan (r d : ℕ) (a : Expr) (hr : r < 166 := by decide)
    (hd : 172 ≤ d := by decide) (hd' : d+1 < 182 := by decide) : Expr where
  val s := foldVal s d a (min (s.nat 9) (s.nat r))
  code j := readCount r ;; savePair d j ;; loop 166 (stepPair d j a) ;; restorePair d j
  size := 2+a.size
  cost k := 1+(7+5*stride k)+(1+7+(1+(1+stride k+stride k*(1+a.cost k+5))+7))
  cost_poly :=
    ((Poly.const 1).add ((Poly.const 7).add ((Poly.const 5).mul stride_poly))).add
      ((Poly.const (1+7)).add (((Poly.const 1).add (((Poly.const 1).add stride_poly).add
        (stride_poly.mul (((Poly.const 1).add a.cost_poly).add (Poly.const 5))))).add
          (Poly.const 7)))
  stable h := by rw [h.nat 9 (by decide),h.nat r (.inl hr),foldVal_stable h]
  spec p s j hs hj hu := by
    refine Exec.seq (readCount_spec p s.tick ((Keeps.tick j s).setup hs) r) ?_
    rintro b ⟨hb,hcount⟩
    have h₁ := (Keeps.tick 200 s).trans hb
    have h₂ := h₁.trans (Keeps.tick 200 b)
    refine Exec.seq ((savePair_spec p (h₂.setup hs) hd hd' hj (by omega) a).frame
      (I := fun u ↦ u.nat = b.nat) ?_) ?_
    · intro u hr'
      simp only [savePair,Cmd.run,Op.apply,Option.bind_some,Option.some.injEq] at hr'
      rw [← hr']; rfl
    rintro u ⟨hu',hn⟩
    have hc : u.tick.nat 166 = min (s.nat 9) (s.nat r) :=
      (congrFun hn 166).trans hcount
    have hle : min (s.nat 9) (s.nat r) ≤ stride _ := (min_le_left ..).trans_eq hs.width
    have go := Exec.loop_const (Scanning b.tick d j a) (1+a.cost _+5) hc
      (c := stepPair d j a) (p := p)
      ⟨hu'.keep.trans ((Keeps.tick _ u).trans (Keeps.tick _ u.tick))⟩
      (fun _ _ _ h ↦ stepPair_spec p (h₂.setup hs) hd hd' hj (by omega) h)
    refine Exec.seq (go.weaken (Nat.add_le_add (Nat.add_le_add_left hle 1)
      (Nat.mul_le_mul_right _ hle))) ?_
    intro v hv
    refine (restorePair_spec p hd hd' hj (by omega) hv).post ?_
    rintro t ⟨ht,he⟩
    exact ⟨(h₂.mono (by omega)).trans ht,he.trans (foldVal_stable (h₂.mono (by omega)) ..)⟩

end OnlineMetricMatching.RunningTime.RAM.Geometry
