module

public import OnlineMetricMatching.RunningTime.PathCommands.FirstEdge

/-!
# Synchronous rounds of the augmenting path search

The induction invariant contains the whole current suffix table and
the best complete augmentation among the rounds seen so far. Each
sweep preserves the owner lookup and the input cost matrix. The
number of relaxation rounds is the old prefix length.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.Paths
open Finset Function

open RAM Cmd Code
variable {k T b n : ℕ} {p : Ports k T} {L : Layout} {h g t : Heap}
attribute [local simp] Heap.set Heap.put Heap.real Heap.store

variable {C : Fin n → Fin b → ℝ} {w : Fin b → ℝ} {a : Fin n → Fin b}
    {q : Answer n b} {z : ℕ} {u v : ℕ → Prop}

def scratch (j : ℕ) := 38 ≤ j ∧ j ≤ 45

structure Layer (h : Heap) (C : Fin n → Fin b → ℝ) (w : Fin b → ℝ) (a : Fin n → Fin b)
    (z : ℕ) : Prop where
  owners : Owners h a
  full : Full h 38 (table C a z)
  best : Best h (layers C w a z).2

lemma Costs.move (hc : Costs h C w) (f : Frame h g u v) (h34 : ¬ v 34) : Costs g C w :=
  ⟨fun i j ↦ by rw [f.R _ h34,hc.old],fun j ↦ by rw [f.R _ h34,hc.new]⟩

lemma Owners.move (ho : Owners h a) (f : Frame h g u v) (h45 : ¬ v 45) : Owners g a :=
  ⟨fun s he ↦ by rw [f.N _ h45,ho.free s he],fun i ↦ by rw [f.N _ h45,ho.busy]⟩

lemma Best.move (hb : Best h q) (f : Frame h t sweep v) (h44 : ¬ v 44) : Best t q := by
  have hn := f.n 55 (by unfold sweep inside; omega)
  cases q with
  | none => exact hn.trans hb
  | some l =>
    obtain ⟨hf,hk,hh,ha⟩ := hb
    exact ⟨hn.trans hf,(f.r _ (by unfold sweep inside; omega)).trans hk,
      (f.n _ (by unfold sweep inside; omega)).trans hh,fun j ↦ by rw [f.N _ h44,ha]⟩

def cycleTime (L : Layout) (n b : ℕ) :=
  1+eachTime b (relaxTime L n b)+(1+eachTime b (labelCost L n)+eachTime b (firstTime L n))

lemma cycle_spec (e : Env L b n h) (hc : Costs h C w) (hl : Layer h C w a z) :
    Runs p L Code.round h (cycleTime L n b)
      (fun t ↦ Frame h t queryReg scratch ∧ Layer t C w a (z+1)) := by
  unfold Code.round cycleTime
  apply (relax_all e hl.owners hc hl.full).seq
  rintro r ⟨fr,hr⟩
  have d := e.move fr (by unfold sweep inside temp; intros; omega)
  apply (restore_all d hr).seq
  rintro t ⟨ft,ht⟩
  have et := d.move ft (by unfold sweep inside temp; intros; omega)
  have hb := (hl.best.move fr (by unfold region; omega)).move ft (by unfold region; omega)
  have hct := (hc.move fr (by unfold region; omega)).move ft (by unfold region; omega)
  have hot := (hl.owners.move fr (by unfold region; omega)).move ft (by unfold region; omega)
  apply (firstEdge_spec et hct hb ht).post
  rintro g ⟨fg,hg⟩
  refine ⟨?_,hot.move fg (by unfold onlySlot; omega),?_,by rwa [layers_next]⟩
  · have hw : ∀ j, sweep j → queryReg j := by unfold sweep inside queryReg temp; intros; omega
    exact ((fr.widen hw (by unfold region scratch; intros; omega)).trans
      (ft.widen hw (by unfold region scratch; intros; omega))).trans
      (fg.widen (fun _ hu ↦ hu) (by unfold onlySlot scratch; intros; omega))
  intro i
  exact (ht i).move (same_frame fg (by unfold region onlySlot; intros; omega)) e.count

def initSearch := seq owners <| seq seed <| seq (op (.zero 55)) firstEdge
def initTime (L : Layout) (n b : ℕ) := 1+ownersTime L b+
  (1+eachTime b (1+L.charge+(1+seedCost L n))+(1+1+eachTime b (firstTime L n)))

lemma initSearch_spec (e : Env L b n h) (hc : Costs h C w) (hi : Injective a) (ha : Stored h 35 a) :
    Runs p L initSearch h (initTime L n b)
      (fun t ↦ Frame h t queryReg scratch ∧ Layer t C w a 0) := by
  unfold initSearch initTime
  apply (owners_spec e hi ha).seq
  rintro r ⟨fr,hr⟩
  have d := e.move fr (fun _ hh ↦ hh)
  have har : Stored r 35 a := fun i ↦ by rw [fr.N _ (by unfold onlySlot; decide),ha]
  apply (seed_spec d har hr C).seq
  rintro t ⟨ft,ht⟩
  have et := d.move ft (by unfold sweep inside temp; intros; omega)
  let u := t.set 55 0
  have fu : Frame t u queryReg (onlySlot 44) :=
    (Frame.refl _).set (by unfold queryReg temp; omega) _
  have hct := (hc.move fr (by unfold onlySlot; omega)).move ft (by unfold region; omega)
  have hot := hr.move ft (by unfold region; omega)
  have hu : Full u 38 (table C a 0) := fun i ↦
    (ht i).move (same_frame fu (by unfold region onlySlot; intros; omega)) e.count
  have hz : Step p L (.op (.zero 55)) t 1 u := fun _ hs ↦ ⟨_,rfl,le_rfl,hs.tick.set (by decide) _⟩
  apply hz.seq
  apply (firstEdge_spec (et.query fu) (hct.move fu (by unfold onlySlot; omega))
    (q := none) (by simp [Best,u]) hu).post
  rintro g ⟨fg,hg⟩
  have f := fu.trans fg
  refine ⟨?_,hot.move f (by unfold onlySlot; omega),?_,hg⟩
  · have hw : ∀ j, sweep j → queryReg j := by unfold sweep inside queryReg temp; intros; omega
    refine Frame.trans ?_ (f.widen (fun _ hh ↦ hh) (by unfold onlySlot scratch; intros; omega))
    exact (fr.widen (fun _ hh ↦ Or.inr hh) (by unfold onlySlot scratch; intros; omega)).trans
      (ft.widen hw (by unfold region scratch; intros; omega))
  intro i
  exact (ht i).move (same_frame f (by unfold region onlySlot; intros; omega)) e.count

def searchTime (L : Layout) (n b : ℕ) :=
  1+initTime L n b+(1+n+n*cycleTime L n b)

lemma rounds_spec (e : Env L b n h) (hc : Costs h C w) (hi : Injective a) (ha : Stored h 35 a) :
    Runs p L (seq initSearch (loop 33 Code.round)) h (searchTime L n b)
      (fun t ↦ Frame h t queryReg scratch ∧ Best t (solve C w a)) := by
  unfold searchTime
  apply (initSearch_spec e hc hi ha).seq
  rintro r ⟨fr,hr⟩
  let I := fun j t ↦ Frame h t queryReg scratch ∧ Layer t C w a j
  refine Runs.post (Runs.loop I _ (by decide) (by decide) (e.query fr).rows ⟨fr,hr⟩ ?_) ?_
  · rintro j _ t ⟨ft,ht⟩
    exact (cycle_spec (e.query ft) (hc.move ft (by unfold scratch; omega)) ht).post
      fun _ hu ↦ ⟨ft.trans hu.1,hu.2⟩
  exact fun _ ht ↦ ⟨ht.1,ht.2.best⟩

end OnlineMetricMatching.RunningTime.Paths
