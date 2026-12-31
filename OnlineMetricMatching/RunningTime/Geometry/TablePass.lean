module

public import OnlineMetricMatching.RunningTime.Geometry.TableWrites

/-!
# One pass through a geometry table

At row i the formula may inspect the rows already written in this pass.
The postcondition records each finished cell and preserves the opposite
bank and every other slot. This permits a greedy net to use earlier colors.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM.Geometry

open Cmd Function Real
local infixr:60 " ;; " => Cmd.seq
variable {k T : ℕ}

def Outside (k q l : ℕ) := l < addr k q 0 ∨ addr k q (stride k) ≤ l

lemma outside_low {l : ℕ} (h : l < 256) (k q : ℕ) : Outside k q l :=
  Or.inl (h.trans_le (addr_large k q 0))

lemma outside_slot {q r i : ℕ} (h : r ≠ q) (hi : i < stride k) :
    Outside k q (addr k r i) := by
  rcases h.lt_or_gt with hr|hr
  · exact Or.inl (addr_lt hi hr 0)
  have he := Nat.mul_le_mul_right (stride k) hr
  rw [Nat.succ_mul] at he
  exact Or.inr (by unfold addr; omega)

structure Pass (k q : ℕ) (w : Kind) (s t : State) : Prop where
  nat : ∀ l, l < 166 ∨ 169 ≤ l → w = .distance ∨ Outside k q l → t.nat l = s.nat l
  real : ∀ l, l < 170 ∨ 200 ≤ l → w ≠ .distance ∨ Outside k q l → t.real l = s.real l
  draws : t.draws = s.draws
  quota : t.remaining = s.remaining

variable {q : ℕ} {w : Kind} {s t : State}

lemma Pass.low (h : Pass k q w s t) (l : ℕ) (hl : l < 166) : t.nat l = s.nat l :=
  h.nat l (.inl hl) (.inr (outside_low (by omega) k q))

lemma Pass.setup (h : Pass k q w s t) (hs : Setup k s) : Setup k t :=
  ⟨(h.low _ (by decide)).trans hs.zero,(h.low _ (by decide)).trans hs.one,
    (h.low _ (by decide)).trans hs.width,
    (h.nat 169 (.inr le_rfl) (.inr (outside_low (by decide) k q))).trans hs.limit,
    (h.low _ (by decide)).trans hs.base,(h.low _ (by decide)).trans hs.metric⟩

abbrev TestRow := ℕ → ℕ → ℝ → Prop

def Filled (k q : ℕ) (P : TestRow) (n : ℕ) (s : State) :=
  ∀ i < n, P i (s.nat (addr k q i)) (s.real (addr k q i))

def fill (q : ℕ) (w : Kind) (a : Expr) :=
  op (.cast 172 4) ;; loop 9 (writeRow q w a)

def fillCost (q : ℕ) (a : Expr) (k : ℕ) :=
  1+1+(1+stride k+stride k*rowCost q a k)

lemma fill_spec (p : Ports k T) (s : State) (hs : Setup k s) (q : ℕ) (w : Kind)
    (a : Expr) (ha : 182 + a.size < 200) (P : TestRow)
    (body : ∀ i < stride k, ∀ t, Pass k q w s t → Filled k q P i t → t.real 172 = i →
      ∀ u, w.atCell k (a.val t) (addr k q i) u → P i (u.nat (addr k q i)) (u.real (addr k q i))) :
    Exec p (fill q w a) s (fillCost q a k)
      (fun t ↦ Pass k q w s t ∧ Filled k q P (stride k) t) := by
  let I (i : ℕ) (r : State) := Pass k q w s r ∧ Filled k q P i r ∧ r.real 172 = i
  let b := s.tick.tick.putR 172 (s.nat 4)
  have init : I 0 b.tick := by
    refine ⟨⟨fun _ _ _ ↦ rfl,fun _ _ _ ↦ update_of_ne (by omega) _ _,rfl,rfl⟩,
      fun _ hi ↦ by omega,?_⟩
    simp [b,State.tick,State.putR,hs.zero]
  have step : ∀ i < stride k, ∀ r, I i r → Exec p (writeRow q w a) r.tick
      (rowCost q a k) (I (i+1)) := by
    rintro i hi r ⟨hr,hf,he⟩
    have ht : Pass k q w s r.tick := ⟨hr.nat,hr.real,hr.draws,hr.quota⟩
    refine (writeRow_spec p q w a r.tick (ht.setup hs) ha i hi he).post ?_
    rintro u ⟨hu,he',hv⟩
    have hn (l : ℕ) (hl : Outside k q l) : l ≠ addr k q i := by
      unfold Outside addr at *
      omega
    refine ⟨⟨fun l hl h ↦ (hu.nat l hl (h.imp_right (hn l))).trans (hr.nat l hl h),
      fun l hl h ↦ (hu.real l hl (h.imp_right (hn l))).trans (hr.real l hl h),
      hu.draws.trans hr.draws,hu.quota.trans hr.quota⟩,?_,he'⟩
    intro l hl
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hl) with rfl|hlt
    · exact body _ hi _ ht hf he _ hv
    have hd : addr k q l ≠ addr k q i := by unfold addr; omega
    have hh := addr_large k q l
    rw [hu.nat _ (by omega) (.inr hd),hu.real _ (by omega) (.inr hd)]
    exact hf l hlt
  obtain ⟨t,ht,ht',hp,hf,_⟩ := Exec.loop_const (s := b) (reg := 9) I (rowCost q a k)
    hs.width init step
  refine ⟨t,?_,?_,hp,hf⟩
  · rw [fill,Cmd.run,Cmd.run,Op.apply,Option.bind_some]
    exact ht
  simp only [b,State.tick,State.putR,fillCost] at ht' ⊢
  omega

end OnlineMetricMatching.RunningTime.RAM.Geometry
