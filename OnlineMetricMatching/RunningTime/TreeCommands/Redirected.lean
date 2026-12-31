module

public import OnlineMetricMatching.RunningTime.TreeCommands.Batch

/-!
# Reading a request, redirecting it and serving it

Routing and service share no live scratch registers. The route uses
the ordinal at the original request. Its result is the local label
passed directly to the ranked tree.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM.TreeCommands
open Finset Function OnlineMetricMatching.Tree PrivateTree
open scoped Classical

variable {X S : Type} [Fintype X] [Fintype S] {b T n : ℕ} (D : Data X S b T)
variable {k M : ℕ} {s t u : State} (p : Ports k T)
variable {D} {A : Table D}
variable {x : Fin n → X} {y : X} {l : ℕ}

variable {ds : Fin n → Route.Data b} {m : ℕ}

/-- The routing contract used per row and discharged in `history_spec`. -/
def Routing {b : ℕ} (p : Ports k T) (M : ℕ) :=
  ∀ (d : Route.Data b) (s : State), Route.Stored d M s →
    Exec p Route.redirect s (Route.redirectTime M)
      (fun t ↦ Route.Frame s t ∧ t.nat 20 = d.result.val)

/-- Low register changes and at most one specified natural memory write. -/
structure Light (a : ℕ) (s t : State) : Prop where
  nat : ∀ i, safe i → i ≠ a → t.nat i = s.nat i
  real : t.real = s.real
  draws : t.draws = s.draws
  remaining : t.remaining = s.remaining

namespace Light
variable {a : ℕ}

lemma outer (f : Light a s t) (ha : a = 1 ∨ s.nat 88 ≤ a ∧ a < s.nat 88+n) :
    Preserves D n s t :=
  ⟨fun i e _ g _ ↦ f.nat i e (by have := e.1; omega),
    fun i _ _ ↦ congrFun f.real i,f.draws,f.remaining⟩

lemma get (f : Light a s t) (ha : a = 1 ∨ 230 ≤ a) (i : ℕ) (e : safe i := by decide)
    (h : i < 230 := by decide) : t.nat i = s.nat i := f.nat i e (by have := e.1; omega)

lemma ready (f : Light a s t) (h : Ready A M s)
    (ha : a = 1 ∨ 230 ≤ a) (hw : a < s.nat 24) :
    Ready A M t := by
  refine ⟨⟨(f.get ha 3).trans h.one,(f.get ha 4).trans h.zero,(f.get ha 81).trans h.size,
    (f.get ha 23).trans h.height,h.bound,h.high,by rw [f.get ha 24]; exact h.base,
    by rw [f.get ha 24]; exact h.top,?_,(f.get ha 26).trans h.width,h.dim,
    by rw [f.get ha 25]; exact h.tape,?_,by rw [f.get ha 25]; exact h.start⟩,
    by rw [f.get ha 200]; exact h.baseBit,by rw [f.get ha 200]; exact h.topBit,
    by rw [f.get ha 24,f.get ha 200]; exact h.apart⟩
  · intro j hj i
    have := h.base
    rw [f.get ha 24,f.nat _ (by unfold safe; omega) (by omega)]
    exact h.wins j hj i
  intro j hj z i
  rw [f.get ha 25,f.real]
  exact h.coins j hj z i

lemma stored (f : Light a s t) (h : Ready A M s) (w : Stored D x s)
    (ha : a = 1 ∨ 230 ≤ a) (hw : a < s.nat 200) :
    Stored D x t := by
  intro j hj i
  have := h.baseBit
  rw [f.get ha 200,f.nat _ (by unfold safe; omega) (by omega)]
  exact w j hj i

lemma simple (f : Light 1 s t) (g : Light 1 t u) : Light 1 s u :=
  ⟨fun i e h ↦ (g.nat i e h).trans (f.nat i e h),g.real.trans f.real,
    g.draws.trans f.draws,g.remaining.trans f.remaining⟩

lemma tick (s : State) : Light 1 s s.tick := ⟨fun _ _ _ ↦ rfl,rfl,rfl,rfl⟩

lemma load (s : State) (x : ℕ) (d : ℕ) (hd : ¬ safe d) : Light 1 s (s.putN d x) :=
  ⟨fun i e _ ↦ Function.update_of_ne (show i ≠ d from fun eq ↦ hd (eq ▸ e)) _ _,rfl,rfl,rfl⟩

lemma route (g : Route.Frame s t) : Light 1 s t :=
  ⟨fun i e h ↦ g.nat i h (by unfold safe at e; omega) e.2.2.2.1 e.2.2.2.2,
    g.real,g.draws,g.remaining⟩

end Light

/-- Read the request at the chronological row index. -/
def fetch : Cmd := readN 13 85 4 4 12

lemma fetch_spec (h : Batch A M ds s) (i : Fin n) (g : Preserves D n s t)
    (hi : t.nat 12 = i.val) :
    Exec p fetch t (access M) (fun u ↦ Light 1 t u ∧ u.nat 12 = i.val ∧
      u.nat 13 = (ds i).request.val) := by
  have lo := h.high
  have up := h.ready.baseBit
  have hb := g.get lo up 85
  have hz := (g.get lo up 4).trans h.ready.zero
  have ht := access_le (hb.le.trans h.req) (hz.le.trans (Nat.zero_le M))
    (hz.le.trans (Nat.zero_le M)) (hi.le.trans (i.isLt.le.trans h.len))
  have he : index t 85 4 4 12 = s.nat 85+i.val := by simp [index,hb,hz,hi]
  have := h.low
  have := h.below
  have := h.room
  have e := g.nat (s.nat 85+i.val) (by unfold safe; omega) (.inr (by omega))
    (.inl (by omega)) (.inl (by omega))
  refine ⟨_,run_readN p t (by decide) (by decide) (by decide) (by decide) 13
    (by rw [he]; omega),Nat.add_le_add_left ht _,⟨?_,rfl,rfl,rfl⟩,?_,?_⟩
  · intro j hj hj'
    have h₁ : j ≠ 13 := by unfold safe at hj; omega
    simp [advance,State.putN,h₁,hj']
  · simp [advance,State.putN,hi]
  simp [advance,State.putN,he,e,h.requests]

/-- Load and redirect a single request. -/
def guide : Cmd := .seq fetch Route.redirect
/-- Bound including the request lookup and the full routing scan. -/
def guideCost (M : ℕ) := 1+access M+Route.redirectTime M

lemma guide_spec (rr : Routing (b := b) p M) (h : Batch A M ds s) (i : Fin n)
    (g : Preserves D n s t) (hi : t.nat 12 = i.val) :
    Exec p guide t (guideCost M) (fun u ↦ Light 1 t u ∧ u.nat 12 = i.val ∧
      u.nat 20 = (ds i).result.val) := by
  have ft := Light.tick t
  have gt := g.trans (ft.outer (.inl rfl)) h.high h.ready.baseBit
  refine Exec.seq (fetch_spec p h i gt hi) ?_
  rintro v ⟨f,ev,req⟩
  have gv := gt.trans (f.outer (.inl rfl)) h.high h.ready.baseBit
  have hv := (h.advice i).read gv h.high h.ready.baseBit (ev.trans (h.rows i).symm) req
  refine (rr _ _ hv).post ?_
  rintro w ⟨fw,ew⟩
  exact ⟨ft.simple (f.simple (Light.route fw)),(fw.nat 12 (by decide) (by decide)
    (by decide) (by decide)).trans ev,ew⟩

/-- Apply the ranked tree to the label returned by the routing command. -/
def redirected : Cmd := .seq guide serve
/-- Dispatch, redirection and private service. -/
def redirectedCost (M : ℕ) := 1+guideCost M+serveCost M

/-- The policy in physical label order with the specified tie ranks. -/
def Data.rule (D : Data X S b T) := ranked D.e D.v D.rank D.ω

lemma redirected_spec (rr : Routing (b := b) p M) (h : Batch A M ds s) (i : Fin n)
    (g : Preserves D n s t) (hi : t.nat 12 = i.val) (r : Ready A M t)
    {x : Fin m → X} (w : Stored D x t) (hm : m+1 ≤ Fintype.card S) :
    Exec p redirected t (redirectedCost M) (fun u ↦ Preserves D 0 t u ∧
      u.nat 12 = i.val ∧ Ready A M u ∧ Stored D (push (D.site (ds i).result) x) u ∧
      u.nat 22 = (D.f (D.rule.run (push (D.site (ds i).result) x) hm 0)).val) := by
  have ft := Light.tick t
  have gt := g.trans (ft.outer (.inl rfl)) h.high h.ready.baseBit
  refine Exec.seq (guide_spec p rr h i gt hi) ?_
  rintro v ⟨f,ev,req⟩
  have fv := ft.simple f
  have hv := fv.ready r (.inl rfl) (by have := r.base; omega)
  have wv := fv.stored r w (.inl rfl) (by have := r.baseBit; omega)
  refine (serve_spec p hv wv (ds i).result req hm).post ?_
  rintro u ⟨fu,ru,wu,ans⟩
  have lo : 256 ≤ t.nat 88 := by rw [g.get h.high h.ready.baseBit 88]; exact h.high
  exact ⟨(fv.outer (.inl rfl)).trans (fu.outer _) lo r.baseBit,
    (fu.get hv.baseBit 12).trans ev,ru,wu,ans⟩

end OnlineMetricMatching.RunningTime.RAM.TreeCommands
