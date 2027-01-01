module

public import OnlineMetricMatching.PathAllocation.Execution.Memory.ArrayEffectsCore

/-!
# Reading through a service call

`Effect.through` transports slices by pointwise containment, even when they
cross a boundary between two protected tables. `of_fillN` and `of_fillR`
convert a fill of any prefix into permissions for exactly one bank.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayLayout.Effect

open LocalArrays
open ArraySites (Reads)

variable {k c s i j n lo q : ℕ} {N R : Finset ℕ} {a m : Mem}
  {α : Type} [Bank α] {F : ℕ → α}

/-- A logical address within a protected region of a particular bank. -/
inductive Kept (k : ℕ) (N R : Finset ℕ) : (α : Type) → [Bank α] → ℕ → Prop
  | pass {α : Type} [Bank α] {q : ℕ} (low : 8 ≤ q) (high : q < 8 + k) :
      Kept k N R α q
  | nat {i q : ℕ} (hi : i < 16) (e : i ∉ N)
      (low : base k i ≤ q) (high : q < base k i + W k) : Kept k N R ℕ q
  | real {i q : ℕ} (hi : i < 16) (e : i ∉ R)
      (low : base k i ≤ q) (high : q < base k i + W k) : Kept k N R ℝ q

/-- Read a protected entry at any logical address, without normalizing its syntax. -/
theorem keep (h : Effect k c N R a m) (p : Kept k N R α q) :
    entry α m q = entry α a q := by
  cases p with
  | pass low high =>
    have hj : q - 8 < k := by omega
    rw [← Nat.add_sub_of_le low]
    exact Bank.congr (h.passN _ hj) (h.passR _ hj)
  | nat hi e low high =>
    rw [← Nat.add_sub_of_le low]
    exact h.tableN _ hi e _ (by omega)
  | real hi e low high =>
    rw [← Nat.add_sub_of_le low]
    exact h.tableR _ hi e _ (by omega)

/-- A slice can begin anywhere and need not lie in just one table. -/
theorem through (h : Effect k c N R a m) (g : Slice a lo n F)
    (covered : ∀ q, lo ≤ q → q < lo + n → Kept k N R α q) : Slice m lo n F :=
  g.through fun j hj ↦ h.keep (covered (lo+j) (by omega) (by omega))

theorem throughN {f : ℕ → ℕ} (h : Effect k c N R a m) (g : Slice a lo n f)
    (hi : i < 16) (e : i ∉ N) (low : base k i ≤ lo) (high : lo + n ≤ base k i + W k) :
    Slice m lo n f :=
  h.through g fun _ l r ↦ .nat hi e (low.trans l) (r.trans_le high)

theorem throughR {f : ℕ → ℝ} (h : Effect k c N R a m) (g : Slice a lo n f)
    (hi : i < 16) (e : i ∉ R) (low : base k i ≤ lo) (high : lo + n ≤ base k i + W k) :
    Slice m lo n f :=
  h.through g fun _ l r ↦ .real hi e (low.trans l) (r.trans_le high)

theorem sliceN {f : ℕ → ℕ} (h : Effect k c N R a m) (g : Slice a (base k i) n f)
    (hi : i < 16) (e : i ∉ N) (hn : n ≤ W k) : Slice m (base k i) n f :=
  g.through fun j hj ↦ h.tableN i hi e j (hj.trans_le hn)

theorem sliceR {f : ℕ → ℝ} (h : Effect k c N R a m) (g : Slice a (base k i) n f)
    (hi : i < 16) (e : i ∉ R) (hn : n ≤ W k) : Slice m (base k i) n f :=
  g.through fun j hj ↦ h.tableR i hi e j (hj.trans_le hn)

theorem throughPass (h : Effect k c N R a m) (g : Slice a 8 n F) (hn : n ≤ k) :
    Slice m 8 n F :=
  h.through g fun _ l r ↦ .pass l (r.trans_le (Nat.add_le_add_left hn _))

variable {Γ : Scope} {v : Γ.Val} {u : Input} {b : ℕ}

/-- Named reads in the new memory, in any expression scope. -/
theorem scalar (h : Effect k c N R a m) (α : Type) [Bank α] (hj : j < c) (hs : c ≤ s) :
    Reads u m v s b (Expr.scalar α j) (slot α a j) :=
  ⟨hj.trans_le hs, Bank.congr (h.namedN j hj) (h.namedR j hj)⟩

/-- A computed index can be evaluated in the new memory. Only its value
has to land in a region preserved from the old memory. -/
theorem read (h : Effect k c N R a m) {x : Expr Γ ℕ} (hx : Reads u m v s b x q)
    (p : Kept k N R α q) (addr : 2*q+1 ≤ b) :
    Reads u m v s b (Expr.table α x) (entry α a q) :=
  ⟨⟨hx.ok, by rw [hx.eval]; exact addr⟩, (congrArg (entry α m) hx.eval).trans (h.keep p)⟩

theorem lookupN (h : Effect u.k c N R a m) {x : Expr Γ ℕ}
    (hk : 1 ≤ u.k) (hb : budget u.k ≤ b) (hi : i < 16) (e : i ∉ N)
    (hx : Reads u m v s b x j) (hj : j < W u.k) :
    Reads u m v s b (lookup ℕ i x) (entry ℕ a (base u.k i+j)) := by
  have r := lookup_spec hk hb ℕ hi hx hj
  exact ⟨r.ok, r.eval.trans (h.tableN i hi e j hj)⟩

theorem lookupR (h : Effect u.k c N R a m) {x : Expr Γ ℕ}
    (hk : 1 ≤ u.k) (hb : budget u.k ≤ b) (hi : i < 16) (e : i ∉ R)
    (hx : Reads u m v s b x j) (hj : j < W u.k) :
    Reads u m v s b (lookup ℝ i x) (entry ℝ a (base u.k i+j)) := by
  have r := lookup_spec hk hb ℝ hi hx hj
  exact ⟨r.ok, r.eval.trans (h.tableR i hi e j hj)⟩

/-- Even scratch operations preserve every table in both banks. -/
theorem of_frame {t : ℕ} (f : Frame s t a m) (hc : c ≤ s) : Effect k c N R a m :=
  ⟨fun _ hj ↦ f.keep ℕ (hj.trans_le hc), fun _ hj ↦ f.keep ℝ (hj.trans_le hc),
   fun _ _ ↦ f.entry_eq ℕ _, fun _ _ ↦ f.entry_eq ℝ _,
   fun _ _ _ _ _ ↦ f.entry_eq ℕ _, fun _ _ _ _ _ ↦ f.entry_eq ℝ _⟩

/-- A natural fill can change only one natural table, regardless of its length. -/
theorem of_fillN {f : ℕ → ℕ} (p : FillPost s fillSlot (base k i) n f a m)
    (hn : n ≤ W k) (hs : fillSlot < s) : Effect k 3 {i} ∅ a m := by
  refine ⟨fun _ hj ↦ keep_loop p hs hj, fun _ hj ↦ p.namedR _ (hj.trans hs),
    p.disjoint ℕ (.inl (pass_before i le_rfl)), fun _ _ ↦ p.other ℝ _,
    ?_, fun _ _ _ _ _ ↦ p.other ℝ _⟩
  intro l _ e
  exact p.disjoint ℕ (disjoint (fun eq ↦ e (Finset.mem_singleton.mpr eq)) le_rfl hn)

/-- A real fill leaves the natural table at the same logical address intact. -/
theorem of_fillR {f : ℕ → ℝ} (p : FillPost s fillSlot (base k i) n f a m)
    (hn : n ≤ W k) (hs : fillSlot < s) : Effect k 3 ∅ {i} a m := by
  refine ⟨fun _ hj ↦ keep_loop p hs hj, fun _ hj ↦ p.namedR _ (hj.trans hs),
    fun _ _ ↦ p.other ℕ _, p.disjoint ℝ (.inl (pass_before i le_rfl)),
    fun _ _ _ _ _ ↦ p.other ℕ _, ?_⟩
  intro l _ e
  exact p.disjoint ℝ (disjoint (fun eq ↦ e (Finset.mem_singleton.mpr eq)) le_rfl hn)

end OnlineMetricMatching.PathAllocation.ArrayLayout.Effect
