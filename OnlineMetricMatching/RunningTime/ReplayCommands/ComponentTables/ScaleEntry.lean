module

public import OnlineMetricMatching.RunningTime.ReplayCommands.ComponentTables.LocalRequests

/-!
# The normalized distance of two local copies

Coincident copies remain at distance zero. For distinct sites, the
machine floors a distance at the global unit H/k and divides by that
unit. The scale registers are used only at positive budgets.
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
variable {c : Local.Part X H} {e : Numbering v c} {x : Fin n → X}

def scaled (k : ℕ) (H d : ℝ) := if d ≤ 0 then d else if d ≤ H/k then 1 else d*(k/H)

lemma scaled_eq (hH : 0 < H) (i j : Index v c) :
    scaled k H (dist (v i.val) (v j.val)) = dist (supply v c i) (supply v c j) / (H / k) := by
  have hk : 0 < k := Nat.zero_lt_of_lt i.val.isLt
  have hu : 0 < H / k := by positivity
  change _ = raised _ _ / _
  unfold raised scaled
  by_cases he : v i.val = v j.val
  · have h : supply v c i = supply v c j := Cell.ext_point he
    rw [ite_eq_left h,he,dist_self,ite_eq_left le_rfl,zero_div]
  have h : supply v c i ≠ supply v c j := fun hf ↦ he (congrArg Cell.point hf)
  rw [ite_eq_right h,ite_eq_right (dist_pos.mpr he).not_ge]
  change _ = max (dist (v i.val) (v j.val)) (H / Fintype.card (Fin k)) / _
  rw [Fintype.card_fin]
  split
  · next hl => rw [max_eq_right hl,div_self hu.ne']
  next hl =>
    rw [max_eq_left (le_of_not_ge hl)]
    field_simp

abbrev LocalId (v : Fin k → X) {H : ℝ} (c : Local.Part X H) :=
  Fin (Fintype.card (Index v c))

def localCost (e : Numbering v c) (i j : LocalId v c) :=
  scaled k H (dist (v (globalNum e i)) (v (globalNum e j)))

def offset {m : ℕ} (i j : Fin m) := i.val*m+j.val

lemma offset_lt {m : ℕ} (i j : Fin m) : offset i j < m*m := by
  have h := Nat.mul_le_mul_right m i.isLt
  rw [Nat.succ_mul] at h
  exact (Nat.add_lt_add_left j.isLt _).trans_le h

lemma offset_order {m : ℕ} {i l : Fin m} (hi : l < i) (j u : Fin m) :
    offset l u < offset i j := by
  have h := Nat.mul_le_mul_right m hi
  rw [Nat.succ_mul] at h
  exact ((Nat.add_lt_add_left u.isLt _).trans_le h).trans_le (Nat.le_add_right _ _)

structure Factors (h : Heap) (k : ℕ) (H : ℝ) : Prop where
  mult : h.r 92 = k / H
  unit : h.r 93 = H / k
  one : h.r 94 = 1
  zero : h.r 95 = 0

def normalizeCmd :=
  branch (.realLE 91 95) nop
    (branch (.realLE 91 93) (op (.copyR 91 94)) (op (.mul 91 91 92)))

lemma normalize_spec (a : Factors h k H) :
    Runs p L normalizeCmd h 3 (fun t ↦ Frame h t (· = 91) noArray ∧
      t.n 91 = h.n 91 ∧ t.r 91 = scaled k H (h.r 91)) := by
  unfold normalizeCmd
  change Runs p L _ _ (1+(1+1)) _
  apply Runs.ifR (by decide) (by decide)
  · intro he
    rw [a.zero] at he
    exact (Step.nop.done ⟨Frame.refl _,rfl,by simp [scaled,he]⟩).weaken (by decide)
  intro he
  rw [a.zero] at he
  apply Runs.ifR (by decide) (by decide)
  · intro hl
    rw [a.unit] at hl
    refine Step.done (Step.copyR (by decide) (by decide))
      ⟨Frame.real (Frame.refl _) (by rfl) _,rfl,by simp [scaled,he,hl,a.one]⟩
  intro hl
  rw [a.unit] at hl
  refine Step.done (Step.mul (by decide) (by decide) (by decide))
    ⟨Frame.real (Frame.refl _) (by rfl) _,rfl,by simp [scaled,he,hl,a.mult]⟩

def scaleReg (j : ℕ) := j = 91 ∨ j = 92

def scaleTime (L : Layout) := 1+L.charge+(1+L.charge+(1+3+L.charge))

lemma scaleEntry_spec (a : Vecs L k h) (hw : k*k ≤ L.width) (hm : Global h v)
    (hc : Copies h e) (hf : Factors h k H) (i j : LocalId v c)
    (hi : h.n 89 = i.val) (hj : h.n 90 = j.val) (hg : h.n 91 = (globalNum e i).val) :
    Runs p L scaleEntry h (scaleTime L)
      (fun t ↦ Frame h t scaleReg (Single 87) ∧ Factors t k H ∧ t.n 91 = h.n 91 ∧
        t.R 87 = update (h.R 87) (offset i j) (localCost e i j)) := by
  let u := h.set 92 (globalNum e j).val
  let y := h.R 70 (offset (globalNum e i) (globalNum e j))
  let r := u.real 91 y
  have f : Frame h u scaleReg (Single 87) := (Frame.refl _).set (Or.inr rfl) _
  have fr : Frame h r scaleReg (Single 87) := f.real (Or.inl rfl) _
  have d := a.narrow f (by unfold scaleReg loopReg; intros; omega)
  have hr : Factors r k H := by
    constructor <;> simp [r,u,hf.mult,hf.unit,hf.one,hf.zero]
  have hl := j.isLt.trans_le (size_le v c)
  unfold scaleEntry scaleTime
  refine Step.seq (Step.get (by decide) ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
      ⟨a.active _ (by unfold uses; omega),a.base _ (by unfold uses; omega),a.zero,
        hj,hl.trans_le a.space⟩ (hc.2 j).1) <|
    Step.seq (Step.readR (by decide) ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
      (d.matrix hw (i := globalNum e i) (j := globalNum e j) (by simp [u,hg]) (by simp [u]))) <|
    Runs.seq (normalize_spec hr) ?_
  rintro t ⟨ft,ht,he⟩
  have g := fr.trans (ft.widen (fun _ h ↦ Or.inl h) (fun _ h ↦ h.elim))
  have b := a.narrow g (by unfold scaleReg loopReg; intros; omega)
  have ha : Access L t 87 81 89 90 (offset i j) := by
    refine ⟨b.active _ (by unfold uses; omega),b.base _ (by unfold uses; omega),?_,?_,?_⟩
    · rw [g.n 89 (by unfold scaleReg; omega),g.n 90 (by unfold scaleReg; omega),
        g.n 81 (by unfold scaleReg; omega),hi,hj,hc.1]; rfl
    · rw [g.n 89 (by unfold scaleReg; omega),hi]
      exact (i.isLt.trans_le (size_le v c)).le.trans a.space
    exact (offset_lt i j).trans_le ((Nat.mul_le_mul (size_le v c) (size_le v c)).trans hw)
  refine Step.done (Step.writeR (by decide) ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ ha) ?_
  have hv : t.r 91 = localCost e i j := by simpa [r,y,offset,hm _ _,localCost] using he
  refine ⟨g.store (by rfl) _ _,?_,ht.trans (by simp),?_⟩
  · exact ⟨(ft.r 92 (by decide)).trans hr.mult,(ft.r 93 (by decide)).trans hr.unit,
      (ft.r 94 (by decide)).trans hr.one,(ft.r 95 (by decide)).trans hr.zero⟩
  simp [hv,ft.R 87 id]

end OnlineMetricMatching.RunningTime.Doubling
