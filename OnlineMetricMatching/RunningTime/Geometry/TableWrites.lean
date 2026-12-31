module

public import OnlineMetricMatching.RunningTime.Geometry.Scans

/-!
# Writing the geometry tables

The distance matrix occupies slot zero relative to register 87. Policy
slot q therefore has relative index q + 9. A table pass writes either
bounded naturals, real distances or absolute pointers to net headers.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM.Geometry

open Cmd Function Real
local infixr:60 " ;; " => Cmd.seq
variable {k T : ℕ}

open Expr

def addr (k q i : ℕ) := 256 + (k+1)^29 + 87 * stride k + q * stride k + i

lemma addr_large (k q i : ℕ) : 256 ≤ addr k q i := by unfold addr; omega

lemma addr_lt {i q r : ℕ} (hi : i < stride k) (hq : q < r) (j : ℕ) :
    addr k q i < addr k r j := by
  have h := Nat.mul_le_mul_right (stride k) hq
  rw [Nat.succ_mul] at h
  unfold addr
  omega

lemma cell_addr {s : State} (h : Setup k s) (q : ℕ) {i : ℕ} (hi : i ≤ stride k) :
    cell s q i = addr k q i := by
  simp only [cell,addr,clip,h.metric,h.width,Nat.ceil_natCast,min_eq_right hi,
    max_eq_right (by omega : 256 ≤ 256+(k+1)^29+87*stride k)]

structure Saved (s t : State) (a b : ℕ) : Prop where
  nat : ∀ i, (i < 166 ∨ 169 ≤ i) → i ≠ a → t.nat i = s.nat i
  real : ∀ i, (i < 170 ∨ 172 ≤ i ∧ i < 182 ∨ 200 ≤ i) → i ≠ b → t.real i = s.real i
  draws : t.draws = s.draws
  quota : t.remaining = s.remaining

def putIndex := op (.copyR 170 182) ;; roundUp 166 ;; op (.storeN 168 166)

lemma putIndex_spec (p : Ports k T) (s : State) (hs : Setup k s) (ha : 256 ≤ s.nat 168) :
    Exec p putIndex s (9+5*stride k) (fun t ↦ Saved s t (s.nat 168) 170 ∧
      t.nat (s.nat 168) = clip s (s.real 182)) := by
  unfold Exec putIndex
  rw [Cmd.run,Cmd.run,Op.apply,Option.bind_some,Cmd.run,run_roundUp _ _ _ (by decide),
    Option.bind_some,Cmd.run,Op.apply]
  refine ⟨_,rfl,?_,⟨?_,?_,rfl,rfl⟩,?_⟩
  · simp only [advance,State.tick,State.putR,State.putN,hs.limit]; omega
  · intro i hi he
    simp (disch := omega) only [advance,State.tick,State.putN,State.putR,update_of_ne]
  · intro i hi he
    simp (disch := omega) only [advance,State.tick,State.putN,State.putR,update_of_ne]
  simp (disch := decide) only [advance,State.tick,State.putN,State.putR,
    update_self,update_of_ne,hs.limit,hs.width,clip]

def putPointer :=
  op (.copyR 170 182) ;; roundUp 166 ;; literal 167 165 ;;
  loop 167 (incBy 166 9) ;; incBy 166 31 ;; op (.storeN 168 166)

lemma putPointer_spec (p : Ports k T) (s : State) (hs : Setup k s) :
    Exec p putPointer s (2000+600*stride k+2*(k+1)^29) (fun t ↦ Saved s t (s.nat 168) 170 ∧
      t.nat (s.nat 168) = addr k 174 (clip s (s.real 182))) := by
  unfold Exec putPointer
  rw [Cmd.run,Cmd.run,Op.apply,Option.bind_some,Cmd.run,run_roundUp _ _ _ (by decide),
    Option.bind_some,Cmd.run,run_literal,Option.bind_some,Cmd.run,Cmd.run,
    iters_mul _ _ _ _ _ (by decide),Option.bind_some,Cmd.run,run_incBy,Option.bind_some,
    Cmd.run,Op.apply]
  refine ⟨_,rfl,?_,⟨?_,?_,rfl,rfl⟩,?_⟩
  · simp (disch := decide) only [advance,State.tick,State.putR,State.putN,hs.limit,
      hs.base,hs.width,update_self,update_of_ne]
    omega
  · intro i hi he
    simp (disch := omega) only [advance,State.tick,State.putN,State.putR,update_of_ne]
  · intro i hi he
    simp (disch := omega) only [advance,State.tick,State.putN,State.putR,update_of_ne]
  simp (disch := decide) only [advance,State.tick,State.putN,State.putR,addr,
    update_self,update_of_ne,hs.limit,hs.width,hs.base,clip]
  omega

inductive Kind where
  | number
  | pointer
  | distance

def Kind.atCell (k : ℕ) (kind : Kind) (v : ℝ) (a : ℕ) (t : State) : Prop :=
  match kind with
  | .number => t.nat a = min (stride k) ⌈v⌉₊
  | .pointer => t.nat a = addr k 174 (min (stride k) ⌈v⌉₊)
  | .distance => t.real a = v

def Kind.store : Kind → Cmd
  | .number => putIndex
  | .pointer => putPointer
  | .distance => op (.storeR 168 182)

def writeCost (k : ℕ) := 2000+600*stride k+2*(k+1)^29

def Kind.saved (kind : Kind) (s t : State) (a : ℕ) :=
  match kind with
  | .distance => Saved s t 166 a
  | _ => Saved s t a 170

theorem Kind.store_spec (p : Ports k T) (s : State) (hs : Setup k s)
    (ha : 256 ≤ s.nat 168) (kind : Kind) :
    Exec p kind.store s (writeCost k) (fun t ↦ kind.saved s t (s.nat 168) ∧
      kind.atCell k (s.real 182) (s.nat 168) t) := by
  cases kind with
  | number =>
    refine (putIndex_spec p s hs ha).mono (by unfold writeCost; omega) ?_
    exact fun t h ↦ ⟨h.1,by have he := h.2; unfold clip at he; rw [hs.width] at he; exact he⟩
  | pointer =>
    refine (putPointer_spec p s hs).post ?_
    exact fun t h ↦ ⟨h.1,by have he := h.2; unfold clip at he; rw [hs.width] at he; exact he⟩
  | distance =>
    refine ⟨_,rfl,by simp only [State.putR,State.tick,writeCost]; omega,
      (show Saved s _ 166 _ from ⟨fun _ _ _ ↦ rfl,fun _ _ he ↦ update_of_ne he _ _,rfl,rfl⟩),?_⟩
    simp only [atCell,State.putR,State.tick,update_self]

lemma Kind.nat {s t : State} {a i : ℕ} {w : Kind} (h : w.saved s t a)
    (hi : i < 166 ∨ 169 ≤ i) (he : w = .distance ∨ i ≠ a) : t.nat i = s.nat i := by
  cases w <;> simp only [saved] at h <;> apply h.nat i hi <;> first | omega | simp_all

lemma Kind.real {s t : State} {a i : ℕ} {w : Kind} (h : w.saved s t a)
    (hi : i < 170 ∨ 172 ≤ i ∧ i < 182 ∨ 200 ≤ i)
    (he : w ≠ .distance ∨ i ≠ a) : t.real i = s.real i := by
  cases w <;> simp only [saved] at h <;> apply h.real i hi <;> first | omega | simp_all

def writeRow (q : ℕ) (w : Kind) (a : Expr) :=
  a.code 182 ;; locate 172 q ;; op (.cast 170 3) ;; op (.add 172 172 170) ;; w.store

def rowCost (q : ℕ) (a : Expr) (k : ℕ) :=
  1 + a.cost k + (1 + locateCost q k + (1+1+(1+1+writeCost k)))

structure Row (w : Kind) (s t : State) (a : ℕ) : Prop where
  nat : ∀ i, i < 166 ∨ 169 ≤ i → w = .distance ∨ i ≠ a → t.nat i = s.nat i
  real : ∀ i, i < 170 ∨ 200 ≤ i → w ≠ .distance ∨ i ≠ a → t.real i = s.real i
  draws : t.draws = s.draws
  quota : t.remaining = s.remaining

theorem writeRow_spec (p : Ports k T) (q : ℕ) (w : Kind) (a : Expr) (s : State)
    (hs : Setup k s) (ha : 182 + a.size < 200) (i : ℕ) (hi : i < stride k)
    (he : s.real 172 = i) :
    Exec p (writeRow q w a) s (rowCost q a k) (fun t ↦ Row w s t (addr k q i) ∧
      t.real 172 = ↑(i+1) ∧ w.atCell k (a.val s) (addr k q i) t) := by
  refine Exec.seq (a.spec p s.tick 182 ((Keeps.tick 182 s).setup hs) le_rfl ha) ?_
  rintro r ⟨hr,hv⟩
  have h := (Keeps.tick 182 s).trans hr
  refine Exec.seq (locate_spec p r.tick 172 q ((Keeps.tick 200 r).setup (h.setup hs))) ?_
  rintro t ⟨ht,hp⟩
  have h₁ := (Keeps.tick 200 r).trans ht
  have h₂ := h.trans (h₁.mono (by decide))
  have hptr : t.nat 168 = addr k q i := by
    rw [hp,show r.tick.real 172 = (i : ℝ) from (h.real 172 (by decide)).trans he]
    exact cell_addr ((Keeps.tick 182 r).setup (h.setup hs)) _ hi.le
  let u := (t.tick.tick.putR 170 (t.nat 3)).tick.tick.putR 172 (t.real 172 + t.nat 3)
  have h₃ := h₂.setup hs
  have hu : Setup k u := ⟨h₃.zero,h₃.one,h₃.width,h₃.limit,h₃.base,h₃.metric⟩
  have hu' : u.nat 168 = addr k q i := hptr
  obtain ⟨v,hrun,hcost,hsave,hval⟩ := w.store_spec p u hu (hu'.symm ▸ addr_large k q i)
  rw [hu'] at hsave hval
  have hval' : u.real 182 = a.val s := (h₁.real 182 (by decide)).trans
    (hv.trans (a.stable (Keeps.tick 182 s)))
  rw [hval'] at hval
  refine ⟨v,?_,?_,⟨?_,?_,?_,?_⟩,?_,hval⟩
  · simp only [Cmd.run,Op.apply,Option.bind_some]
    exact hrun
  · simp only [u,State.tick,State.putR] at hcost
    omega
  · intro l hl hl'
    exact (Kind.nat hsave hl hl').trans (h₂.nat l hl)
  · intro l hl hl'
    rw [Kind.real hsave (by omega) hl']
    simpa only [u,State.tick,State.putR,update_of_ne (show l ≠ 170 by omega),
      update_of_ne (show l ≠ 172 by omega)] using h₂.real l (by omega)
  · cases w <;> simp only [Kind.saved] at hsave <;> exact hsave.draws.trans h₂.draws
  · cases w <;> simp only [Kind.saved] at hsave <;> exact hsave.quota.trans h₂.quota
  rw [Kind.real hsave (by decide) (.inr (by have := addr_large k q i; omega))]
  simp only [u,State.putR,State.tick,update_self,h₃.one,h₂.real 172 (by decide),he,
    Nat.cast_add,Nat.cast_one]

end OnlineMetricMatching.RunningTime.RAM.Geometry
