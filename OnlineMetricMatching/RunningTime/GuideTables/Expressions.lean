module

public import OnlineMetricMatching.RunningTime.Commands.Capacity

/-!
# Scratch registers for guide table expressions

Expressions start at register d and may use higher registers through 159,
plus the fixed arithmetic workspace 96 through 105. The snapshot used for
inputs can itself contain indices of enclosing sums. The bound M limits
loop counts, never real data or the magnitude of a metric distance.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM.Tables
open Finset Cmd

def Safe (a i : ℕ) := (i < 96 ∨ 105 < i) ∧ (i < a ∨ 159 < i)

structure Frame (a : ℕ) (s t : State) : Prop where
  nat : ∀ i, Safe a i → t.nat i = s.nat i
  real : ∀ i, Safe a i → t.real i = s.real i
  draws : t.draws = s.draws
  remaining : t.remaining = s.remaining

variable {a d i M k T : ℕ} {s t u : State} {p : Ports k T}

lemma Frame.refl (s : State) : Frame a s s := ⟨fun _ _ ↦ rfl,fun _ _ ↦ rfl,rfl,rfl⟩

lemma Frame.tick (s : State) : Frame a s s.tick :=
  ⟨fun _ _ ↦ rfl,fun _ _ ↦ rfl,rfl,rfl⟩

lemma Frame.trans (h : Frame a s t) (g : Frame a t u) : Frame a s u :=
  ⟨fun j hj ↦ (g.nat j hj).trans (h.nat j hj), fun j hj ↦ (g.real j hj).trans (h.real j hj),
   g.draws.trans h.draws,g.remaining.trans h.remaining⟩

lemma Frame.lower (h : Frame d s t) (hl : a ≤ d) : Frame a s t := by
  have hh (i) (hi : Safe a i) : Safe d i := by unfold Safe at *; omega
  exact ⟨fun i hi ↦ h.nat i (hh i hi),fun i hi ↦ h.real i (hh i hi),h.draws,h.remaining⟩

lemma Frame.putN (h : Frame a s t) (hi : ¬Safe a i) (x : ℕ) : Frame a s (t.putN i x) := by
  refine ⟨fun j hj ↦ ?_,h.real,h.draws,h.remaining⟩
  exact (Function.update_of_ne (show j ≠ i from fun e ↦ hi (e ▸ hj)) _ _).trans (h.nat j hj)

lemma Frame.putR (h : Frame a s t) (hi : ¬Safe a i) (x : ℝ) : Frame a s (t.putR i x) := by
  refine ⟨h.nat,fun j hj ↦ ?_,h.draws,h.remaining⟩
  exact (Function.update_of_ne (show j ≠ i from fun e ↦ hi (e ▸ hj)) _ _).trans (h.real j hj)

lemma Frame.adv (h : Frame a s t) (n : ℕ) : Frame a s (advance t n) :=
  ⟨h.nat,h.real,h.draws,h.remaining⟩

structure E where
  code : ℕ → Cmd
  cost : ℕ → ℕ

variable {α β γ : Type} {f : State → ℕ → α} {g : State → ℕ → β} {l : State → ℕ → γ}
  {x : α} {y : β} {z : γ} {e b : E}

def Gives (p : Ports k T) (M a : ℕ) (s : State) (d : ℕ) (e : E)
    (f : State → ℕ → α) (x : α) :=
  ∀ t, Frame a s t → Exec p (e.code d) t (e.cost M)
    (fun u ↦ Frame d t u ∧ f u d = x)

def unitCost (M : ℕ) := 600 + 12*M + M*(2+2*M)

def one (op : ℕ → Cmd) : E := ⟨op,unitCost⟩
def unary (op : ℕ → Cmd) (e : E) : E :=
  ⟨fun d ↦ seq (e.code d) (op d),fun M ↦ 1+e.cost M+unitCost M⟩
def binary (op : ℕ → Cmd) (e b : E) : E :=
  ⟨fun d ↦ seq (e.code d) (seq (b.code (d+1)) (op d)),
    fun M ↦ 1+e.cost M+(1+b.cost M+unitCost M)⟩

lemma Gives.unaryOp (h : Gives p M a s d e f x) {op : ℕ → Cmd} (hd : a ≤ d)
    (run : ∀ t, Frame a s t → f t d = x →
      Exec p (op d) t (unitCost M) (fun u ↦ Frame d t u ∧ g u d = y)) :
    Gives p M a s d (unary op e) g y := by
  intro t ht
  apply Exec.seq (h t.tick (ht.trans (.tick t)))
  rintro r ⟨hr,hx⟩
  have htr := (Frame.tick t).trans hr
  exact (run r (ht.trans (htr.lower hd)) hx).post fun _ h' ↦ ⟨htr.trans h'.1,h'.2⟩

lemma Gives.binaryOp (h : Gives p M a s d e f x) (j : Gives p M a s (d+1) b g y)
    {op : ℕ → Cmd} (hd : a ≤ d)
    (hf : ∀ {v w : State}, Frame (d+1) v w → f w d = f v d)
    (run : ∀ t, Frame a s t → f t d = x → g t (d+1) = y →
      Exec p (op d) t (unitCost M) (fun u ↦ Frame d t u ∧ l u d = z)) :
    Gives p M a s d (binary op e b) l z := by
  intro t ht
  apply Exec.seq (h t.tick (ht.trans (.tick t)))
  rintro r ⟨hr,hx⟩
  have htr := (Frame.tick t).trans hr
  apply Exec.seq (j r.tick ((ht.trans (htr.lower hd)).trans (.tick r)))
  rintro w ⟨hw,hy⟩
  have hrw := (Frame.tick r).trans hw
  have htw := htr.trans (hrw.lower (by omega))
  exact (run w (ht.trans (htw.lower hd)) ((hf hrw).trans hx) hy).post
    fun _ h' ↦ ⟨htw.trans h'.1,h'.2⟩

def reg (i : ℕ) := one fun d ↦ op (.copyN d i)
def lit (i : ℕ) := one fun d ↦ literal d i
def load := unary fun d ↦ op (.loadN d d)
def fetch := unary fun d ↦ op (.loadR d d)
def cast := unary fun d ↦ op (.cast d d)
def plus := binary fun d ↦ incBy d (d+1)
def times := binary fun d ↦ seq (mul 96 d (d+1)) (op (.copyN d 96))
def sumR := binary fun d ↦ op (.add d d (d+1))
def prodR := binary fun d ↦ op (.mul d d (d+1))
def ratio := binary fun d ↦ op (.div d d (d+1))
def logarithm := unary fun d ↦ op (.log d d)

abbrev N := @State.nat
abbrev V := @State.real

lemma reg_ok (hd : d ≤ 159) (hi : Safe a i) : Gives p M a s d (reg i) N (s.nat i) := by
  intro t ht
  refine ⟨_,rfl,?_,(Frame.tick t).putN (by unfold Safe; omega) _,?_⟩
  · simp [State.tick,State.putN,reg,one,unitCost]; omega
  · simpa [N,State.tick,State.putN] using ht.nat i hi

lemma lit_ok (hd : d ≤ 159) (hi : i ≤ 250) : Gives p M a s d (lit i) N i := by
  intro t _
  refine ⟨_,run_literal p t d i,?_,?_,by simp [N,advance,State.putN]⟩
  · simp [advance,State.putN,lit,one,unitCost]; omega
  exact ((Frame.refl t).putN (i := d) (by unfold Safe; omega) i).adv _

variable {n m : ℕ} {v w : ℝ}

lemma load_ok (h : Gives p M a s d e N i) (ha : a ≤ d) (hd : d ≤ 159)
    (hi : Safe a i) : Gives p M a s d (load e) N (s.nat i) := by
  apply h.unaryOp ha
  intro t ht hx
  refine ⟨_,rfl,?_,(Frame.tick t).putN (by unfold Safe; omega) _,?_⟩
  · simp [State.tick,State.putN,unitCost]; omega
  · simp [N,State.tick,State.putN,show t.nat d = i from hx,ht.nat i hi]

lemma fetch_ok (h : Gives p M a s d e N i) (ha : a ≤ d) (hd : d ≤ 159)
    (hi : Safe a i) : Gives p M a s d (fetch e) V (s.real i) := by
  apply h.unaryOp ha
  intro t ht hx
  refine ⟨_,rfl,?_,(Frame.tick t).putR (by unfold Safe; omega) _,?_⟩
  · simp [State.tick,State.putR,unitCost]; omega
  · simp [V,State.tick,State.putR,show t.nat d = i from hx,ht.real i hi]

lemma cast_ok (h : Gives p M a s d e N n) (ha : a ≤ d) (hd : d ≤ 159) :
    Gives p M a s d (cast e) V (n : ℝ) := by
  apply h.unaryOp ha
  intro t _ hx
  refine ⟨_,rfl,?_,(Frame.tick t).putR (by unfold Safe; omega) _,?_⟩
  · simp [State.tick,State.putR,unitCost]; omega
  · simp [V,State.tick,State.putR,show t.nat d = n from hx]

lemma plus_ok (h : Gives p M a s d e N n) (j : Gives p M a s (d+1) b N m)
    (ha : a ≤ d) (hl : 106 ≤ d) (hd : d ≤ 159) (hm : m ≤ M) :
    Gives p M a s d (plus e b) N (n+m) := by
  apply h.binaryOp j ha (fun h ↦ h.nat d (by unfold Safe; omega))
  intro t _ hx hy
  refine ⟨_,run_incBy p t d (d+1),?_,
    ((Frame.refl (a := d) t).putN (i := d) (by unfold Safe; omega) _).adv _,?_⟩
  · simp [advance,State.putN,unitCost,show t.nat (d+1) = m from hy]; omega
  · simp [N,advance,State.putN,show t.nat d = n from hx,show t.nat (d+1) = m from hy]

lemma times_ok (h : Gives p M a s d e N n) (j : Gives p M a s (d+1) b N m)
    (ha : a ≤ d) (hl : 106 ≤ d) (hd : d ≤ 159) (hn : n ≤ M) (hm : m ≤ M) :
    Gives p M a s d (times e b) N (n*m) := by
  apply h.binaryOp j ha (fun h ↦ h.nat d (by unfold Safe; omega))
  intro t _ hx hy
  unfold Exec
  rw [Cmd.run,run_mul _ _ _ _ _ (by omega) (by omega),Option.bind_some,Cmd.run,Op.apply]
  refine ⟨_,rfl,?_,?_,?_⟩
  · have := Nat.mul_le_mul hn (show 2+2*m ≤ 2+2*M by omega)
    simp [State.tick,State.putN,advance,unitCost,show t.nat d = n from hx,
      show t.nat (d+1) = m from hy]
    omega
  · apply Frame.putN _ (by unfold Safe; omega)
    apply Frame.trans _ (Frame.tick _)
    apply Frame.adv
    exact (Frame.tick t).putN (by unfold Safe; omega) _
  · simp [N,advance,State.tick,State.putN,show t.nat d = n from hx,
      show t.nat (d+1) = m from hy]

def leBit := binary fun d ↦ branch (.natLE d (d+1)) (op (.cast d 3)) (op (.cast d 4))

lemma sumR_ok (h : Gives p M a s d e V v) (j : Gives p M a s (d+1) b V w)
    (ha : a ≤ d) (hl : 106 ≤ d) (hd : d ≤ 159) :
    Gives p M a s d (sumR e b) V (v+w) := by
  apply h.binaryOp j ha (fun h ↦ h.real d (by unfold Safe; omega))
  intro t _ hx hy
  refine ⟨t.tick.putR d (v+w),?_,?_,(Frame.tick t).putR (by unfold Safe; omega) _,?_⟩
  · simp [Cmd.run,Op.apply,State.tick,show t.real d = v from hx,show t.real (d+1) = w from hy]
  · simp [State.tick,State.putR,unitCost]; omega
  · simp [V,State.putR]

lemma prodR_ok (h : Gives p M a s d e V v) (j : Gives p M a s (d+1) b V w)
    (ha : a ≤ d) (hl : 106 ≤ d) (hd : d ≤ 159) :
    Gives p M a s d (prodR e b) V (v*w) := by
  apply h.binaryOp j ha (fun h ↦ h.real d (by unfold Safe; omega))
  intro t _ hx hy
  refine ⟨t.tick.putR d (v*w),?_,?_,(Frame.tick t).putR (by unfold Safe; omega) _,?_⟩
  · simp [Cmd.run,Op.apply,State.tick,show t.real d = v from hx,show t.real (d+1) = w from hy]
  · simp [State.tick,State.putR,unitCost]; omega
  · simp [V,State.putR]

lemma ratio_ok (h : Gives p M a s d e V v) (j : Gives p M a s (d+1) b V w)
    (ha : a ≤ d) (hl : 106 ≤ d) (hd : d ≤ 159) (hw : w ≠ 0) :
    Gives p M a s d (ratio e b) V (v/w) := by
  apply h.binaryOp j ha (fun h ↦ h.real d (by unfold Safe; omega))
  intro t _ hx hy
  refine ⟨t.tick.putR d (v/w),?_,?_,(Frame.tick t).putR (by unfold Safe; omega) _,?_⟩
  · simp [Cmd.run,Op.apply,State.tick,show t.real d = v from hx,show t.real (d+1) = w from hy,hw]
  · simp [State.tick,State.putR,unitCost]; omega
  · simp [V,State.putR]

lemma leBit_ok (h : Gives p M a s d e N n) (j : Gives p M a s (d+1) b N m)
    (ha : a ≤ d) (hl : 106 ≤ d) (hd : d ≤ 159) (ha₀ : 106 ≤ a)
    (h₁ : s.nat 3 = 1) (h₀ : s.nat 4 = 0) :
    Gives p M a s d (leBit e b) V (if n ≤ m then 1 else 0) := by
  apply h.binaryOp j ha (fun h ↦ h.nat d (by unfold Safe; omega))
  intro t ht hx hy
  have he₁ := (ht.nat 3 (by unfold Safe; omega)).trans h₁
  have he₀ := (ht.nat 4 (by unfold Safe; omega)).trans h₀
  unfold Exec
  simp only [Cmd.run,Test.holds,show t.nat d = n from hx,show t.nat (d+1) = m from hy]
  split <;> refine ⟨_,rfl,?_,((Frame.tick t).trans (.tick _)).putR (by unfold Safe; omega) _,?_⟩
  all_goals simp [V,State.tick,State.putR,he₁,he₀,unitCost]
  all_goals omega

lemma log_ok (h : Gives p M a s d e V v) (ha : a ≤ d) (hd : d ≤ 159) (hv : 0 < v) :
    Gives p M a s d (logarithm e) V (Real.log v) := by
  apply h.unaryOp ha
  intro t _ hx
  refine ⟨t.tick.putR d (Real.log v),?_,?_,(Frame.tick t).putR (by unfold Safe; omega) _,?_⟩
  · simp [Cmd.run,Op.apply,State.tick,show t.real d = v from hx,hv]
  · simp [State.tick,State.putR,unitCost]; omega
  · simp [V,State.putR]

end OnlineMetricMatching.RunningTime.RAM.Tables
