module

public import OnlineMetricMatching.PathAllocation.Execution.Labels.ArrayFinalLabelsScan

/-!
# One chronological repair

Slots zero through two hold the time, virtual label and selected label. After
writing the selected partner to the output, transfer the old partner of the
virtual label, then close that virtual label. This order also handles a self-swap.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayFinalLabels

open LocalArrays ArraySites TapePolicy
open LocalArrays.Expr (lit scalar table)
open scoped Classical

variable {X S : Type} [Fintype S] [MetricSpace X] {v : S → X}
  {f : S ≃ Fin (Fintype.card S)} {n b : ℕ} {a : Fin n → S} {e : Equiv.Perm S}
  {u : Input} {m w : Mem}

/-- Odd cells are shared between the transcript and the partner table. -/
def cell (m : Mem) (l : ℕ) := m.nat (2*l+1)

theorem cell_put (m : Mem) (x l : ℕ) : cell (m.putN 0 x) l = cell m l :=
  Function.update_of_ne (show 2*l+1 ≠ 0 by omega) x m.nat

theorem cell_frame {h : ℕ} (g : Frame 3 h m w) (l : ℕ) : cell w l = cell m l :=
  (g _ (by intros; omega)).1

theorem Partners.congr (p : Partners u m f a e)
    (g : ∀ r : S, cell w (8+u.k+(f r).val) = cell m (8+u.k+(f r).val)) :
    Partners u w f a e := fun r ↦ (g r).trans (p r)

structure Write (m w : Mem) (l x : ℕ) : Prop where
  keep : ∀ r < 3, w.nat (2*r) = m.nat (2*r)
  data : ∀ r, cell w r = if r = l then x else cell m r

theorem write_spec {j y : Expr Scope.empty ℕ} {l x : ℕ}
    (hj : Reads u m () 3 b j l) (hy : Reads u m () 3 b y x)
    (addr : 2*l+1 ≤ b) (room : 2*(3+j.address.space y) ≤ b) :
    (y.store 3 j).Safe u b m ∧ Write m ((y.store 3 j).run u m) l x := by
  obtain ⟨safe, g⟩ := y.store_spec j hy.ok hj.ok (by rw [hj.eval]; exact addr) room
  rw [hj.eval, hy.eval] at g
  change Frame 3 _ (m.putN (2*l+1) x) _ at g
  refine ⟨safe, ?_, ?_⟩
  · intro r hr
    have hk := (g (2*r) (by intros; omega)).1
    exact hk.trans (Function.update_of_ne (by omega) _ _)
  intro r
  rw [cell_frame g]
  by_cases eq : r = l
  · subst r
    rw [ite_eq_left rfl]
    exact Function.update_self ..
  rw [ite_eq_right eq]
  exact Function.update_of_ne (by omega) _ _

private theorem save_spec {y : Expr Scope.empty ℕ} {r x : ℕ} (hr : r < 3)
    (hy : Reads u m () 3 b y x) (room : 2*(3+y.extra) ≤ b) :
    (y.assign 3 r).Safe u b m ∧
    ((y.assign 3 r).run u m).nat (2*r) = x ∧
    (∀ j < 6, j ≠ 2*r → ((y.assign 3 r).run u m).nat j = m.nat j) ∧
    ∀ l, cell ((y.assign 3 r).run u m) l = cell m l := by
  obtain ⟨safe, g⟩ := y.assign_spec hr hy.ok room
  rw [hy.eval] at g
  change Frame 3 _ (m.putN (2*r) x) _ at g
  exact ⟨safe, (g _ (by intros; omega)).1.trans (Function.update_self ..),
    fun j hj ne ↦ (g j (by intros; omega)).1.trans (Function.update_of_ne ne _ _),
    fun l ↦ (cell_frame g l).trans (Function.update_of_ne (by omega) _ _)⟩

def timePos : Expr Scope.empty ℕ := lit 8 + scalar ℕ 0
def virt : Expr Scope.empty ℕ := scalar ℕ 1
def chosen : Expr Scope.empty ℕ := scalar ℕ 2

def exchange : Stmt :=
  .seq ((table ℕ (pos chosen)).store 3 timePos)
    (.seq ((table ℕ (pos virt)).store 3 (pos chosen))
      (Expr.m.store 3 (pos virt)))

def serve : Stmt :=
  .seq ((table ℕ timePos).assign 3 1) (.seq (selectLabel.assign 3 2) exchange)

theorem timePos_spec {t : ℕ} (h : Room u b) (ht : t < u.n) (time : m.nat 0 = t) :
    Reads u m () 3 b timePos (8+t) := by
  have := h.addr
  have := h.copies
  have := h.rows
  exact ⟨⟨show 8 ≤ b by omega, show 0 < 3 by decide, show m.nat 0 ≤ b by omega⟩,
    congrArg (8 + ·) time⟩

variable {i j c : S} {t : ℕ}

private theorem exchanged {z : Mem} (hp : Partners u m f a e) (hj : j ∈ free a)
    (g : Write m w (8+u.k+(f j).val) (f (e i)).val)
    (q : Write w z (8+u.k+(f i).val) u.m) :
    Partners u z f (push i a) ((Equiv.swap i j).trans e) := by
  intro r
  change cell z _ = _
  rw [q.data, g.data, show cell m (8+u.k+(f r).val) = _ from hp r,
    free_push, Equiv.trans_apply]
  have same (s : S) : 8+u.k+(f r).val = 8+u.k+(f s).val ↔ r = s := by
    rw [Nat.add_left_cancel_iff, ← Fin.ext_iff, f.injective.eq_iff]
  simp only [same, Finset.mem_erase]
  by_cases ri : r = i
  · simp [ri]
  by_cases rj : r = j
  · subst r
    simp [ri, hj]
  simp [ri, rj, Equiv.swap_apply_of_ne_of_ne ri rj]

/-- Observable changes from one iteration, before the time increment. -/
structure Effect (u : Input) (m w : Mem) (f : S ≃ Fin (Fintype.card S))
    (t : ℕ) (a : Fin n → S) (i : S) (e' : Equiv.Perm S) : Prop where
  time : w.nat 0 = t
  answers : ∀ l < u.k, cell w (8+l) = if l = t then (f (e' i)).val else cell m (8+l)
  partners : Partners u w f (push i a) e'

variable (d : ArraySites.Describes u v f) (h : Room u b) (hb : 128 ≤ b)
  (hp : Partners u m f a e) (ht : t < u.n) (time : m.nat 0 = t)

include d h hb hp ht time in
private theorem exchange_spec (hi : i ∈ free a) (hj : j ∈ free a)
    (vi : m.nat 2 = (f i).val) (vj : m.nat 4 = (f j).val) :
    exchange.Safe u b m ∧
    Effect u m (exchange.run u m) f t a i ((Equiv.swap i j).trans e) := by
  have := h.rows
  have := h.copies
  have := h.addr
  have lt (r : S) := (f r).isLt.trans_eq d.copies.symm
  have rj : Reads u m () 3 b chosen (f j).val := ⟨show 2 < 3 by decide, vj⟩
  have y := partner_spec d h hp rj
  rw [ite_eq_left hj] at y
  obtain ⟨s₁, g₁⟩ := write_spec (timePos_spec h ht time) y (by omega)
    (le_trans (by decide) hb)
  let m₁ := ((table ℕ (pos chosen)).store 3 timePos).run u m
  have p₁ : Partners u m₁ f a e := hp.congr fun r ↦
    (g₁.data _).trans (ite_eq_right (by omega))
  have ri : Reads u m₁ () 3 b virt (f i).val :=
    ⟨show 1 < 3 by decide, (g₁.keep 1 (by decide)).trans vi⟩
  have rj' : Reads u m₁ () 3 b chosen (f j).val :=
    ⟨show 2 < 3 by decide, (g₁.keep 2 (by decide)).trans vj⟩
  have x := partner_spec d h p₁ ri
  rw [ite_eq_left hi] at x
  have il := lt i
  have jl := lt j
  obtain ⟨s₂, g₂⟩ := write_spec (pos_spec h rj' jl) x (by omega)
    (le_trans (by decide) hb)
  let m₂ := ((table ℕ (pos virt)).store 3 (pos chosen)).run u m₁
  have ri' : Reads u m₂ () 3 b virt (f i).val :=
    ⟨show 1 < 3 by decide, (g₂.keep 1 (by decide)).trans ri.eval⟩
  have stop : Reads u m₂ (Γ := Scope.empty) () 3 b Expr.m u.m := ⟨trivial, rfl⟩
  obtain ⟨s₃, g₃⟩ := write_spec (pos_spec h ri' il) stop (by omega)
    (le_trans (by decide) hb)
  rw [exchange, Stmt.Safe, Stmt.Safe, Stmt.run, Stmt.run]
  refine ⟨⟨s₁, s₂, s₃⟩, (g₃.keep 0 (by decide)).trans
    ((g₂.keep 0 (by decide)).trans ((g₁.keep 0 (by decide)).trans time)), ?_,
    exchanged p₁ hj g₂ g₃⟩
  intro l hl
  rw [g₃.data, ite_eq_right (by omega), g₂.data, ite_eq_right (by omega), g₁.data,
    Equiv.trans_apply, Equiv.swap_apply_left]
  simp

include d h hb hp ht time in
theorem serve_spec (hi : i ∈ free a) (hv : cell m (8+t) = (f i).val)
    (hc : u.request t = (f c).val) :
    serve.Safe u b m ∧ Effect u m (serve.run u m) f t a i (step v f (v c) a i e) := by
  have := h.rows
  have := h.copies
  have := h.addr
  have posT := timePos_spec h ht time
  have rv : Reads u m () 3 b (table ℕ timePos) (f i).val := by
    refine ⟨⟨posT.ok, ?_⟩, ?_⟩
    · rw [posT.eval]
      omega
    change cell m (timePos.eval u m ()) = _
    rw [posT.eval, hv]
  obtain ⟨s₁, vi, g₁, a₁⟩ := save_spec (r := 1) (by decide) rv (le_trans (by decide) hb)
  let m₁ := ((table ℕ timePos).assign 3 1).run u m
  have p₁ : Partners u m₁ f a e := hp.congr fun _ ↦ a₁ _
  have t₁ : m₁.nat 0 = t := (g₁ 0 (by decide) (by decide)).trans time
  have sel := selectLabel_spec d h p₁ (t₁.trans_lt ht) ((congrArg u.request t₁).trans hc) vi
  obtain ⟨s₂, vj, g₂, a₂⟩ := save_spec (r := 2) (by decide) sel (le_trans (by decide) hb)
  have p₂ := p₁.congr (w := (selectLabel.assign 3 2).run u m₁) fun _ ↦ a₂ _
  obtain ⟨s₃, q⟩ := exchange_spec d h hb p₂ ht ((g₂ 0 (by decide) (by decide)).trans t₁)
    hi (pick_free (v c) hi) ((g₂ 2 (by decide) (by decide)).trans vi) vj
  rw [serve, Stmt.Safe, Stmt.Safe, Stmt.run, Stmt.run, step_eq]
  refine ⟨⟨s₁, s₂, s₃⟩, q.time, ?_, q.partners⟩
  intro l hl
  rw [q.answers l hl, a₂, a₁]

end OnlineMetricMatching.PathAllocation.ArrayFinalLabels
