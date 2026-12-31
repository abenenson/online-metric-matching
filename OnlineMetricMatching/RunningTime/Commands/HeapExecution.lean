module

public import OnlineMetricMatching.RunningTime.Commands.Heap

/-!
# Costed heap execution

These rules lift physical execution to the register and table view.
All composition charges dispatch, including counter initialization
and increments. The postcondition can hide arbitrary temporary data.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM
open Finset Function

open Cmd Paths.Code
variable {k T : ℕ} {p : Ports k T} {L : Layout} {h g : Heap}
    {Q P : Heap → Prop} {c a b : Cmd} {A B D : ℕ}

def Runs (p : Ports k T) (L : Layout) (c : Cmd) (h : Heap) (B : ℕ) (Q : Heap → Prop) :=
  ∀ s, Rep L h s → Exec p c s B (fun t ↦ ∃ g, Rep L g t ∧ Q g)

def Step (p : Ports k T) (L : Layout) (c : Cmd) (h : Heap) (B : ℕ) (g : Heap) :=
  ∀ s, Rep L h s → Exec p c s B (Rep L g)

lemma Runs.mono (ha : Runs p L c h A P) (hle : A ≤ B) (hq : ∀ t, P t → Q t) :
    Runs p L c h B Q := by
  intro s hs
  apply (ha s hs).mono hle
  rintro t ⟨r,hr,hp⟩
  exact ⟨r,hr,hq r hp⟩

lemma Runs.post (ha : Runs p L c h A P) (hq : ∀ t, P t → Q t) :
    Runs p L c h A Q := ha.mono le_rfl hq

lemma Runs.weaken (ha : Runs p L c h A Q) (hle : A ≤ B) : Runs p L c h B Q :=
  ha.mono hle fun _ hx ↦ hx

lemma Runs.seq (ha : Runs p L a h A P) (hb : ∀ t, P t → Runs p L b t B Q) :
    Runs p L (seq a b) h (1+A+B) Q := by
  intro s hs
  apply Exec.seq (ha s.tick hs.tick)
  rintro r ⟨u,hu,hp⟩
  exact hb u hp r hu

lemma Step.seq (ha : Step p L a h A g) (hb : Runs p L b g B Q) :
    Runs p L (Cmd.seq a b) h (1+A+B) Q :=
  fun s hs ↦ Exec.seq (ha s.tick hs.tick) hb

lemma Step.done (ha : Step p L a h A g) (hq : Q g) : Runs p L a h A Q :=
  fun s hs ↦ (ha s hs).post fun _ ht ↦ ⟨g,ht,hq⟩

lemma Step.more {h' : Heap} (ha : Step p L a h A g) (hb : Step p L b g B h') :
    Step p L (Cmd.seq a b) h (1+A+B) h' :=
  fun s hs ↦ Exec.seq (ha s.tick hs.tick) hb

lemma Runs.loop {i n : ℕ} (I : ℕ → Heap → Prop) (B : ℕ)
    (hi : i < 256) (hi' : i ≠ 1) (hn : h.n i = n) (h0 : I 0 h)
    (body : ∀ j < n, ∀ r, I j r → Runs p L c r B (I (j+1))) :
    Runs p L (.loop i c) h (1+n+n*B) (I n) := by
  intro s hs
  apply Exec.loop_const (fun j t ↦ ∃ g, Rep L g t ∧ I j g) B
    ((hs.n i hi hi').trans hn) ⟨h,hs.tick,h0⟩
  rintro j hj t ⟨r,hr,hp⟩
  exact body j hj r hp _ hr.tick

lemma Runs.each {i m n : ℕ} (I : ℕ → Heap → Prop) (B : ℕ)
    (hi : i < 256) (hi' : i ≠ 1) (hm : m < 256) (hm' : m ≠ 1) (hne : m ≠ i)
    (hn : h.n m = n) (h0 : I 0 (h.set i 0))
    (body : ∀ j < n, ∀ r, I j r → Runs p L c r B
      (fun t ↦ I (j+1) (t.set i (t.n i + 1)))) :
    Runs p L (Paths.Code.each i m c) h (1+1+(1+n+n*(1+B+1))) (I n) := by
  have hz : Step p L (.op (.zero i)) h 1 (h.set i 0) :=
    fun _ hs ↦ ⟨_,rfl,le_rfl,hs.tick.set hi _⟩
  apply hz.seq
  apply Runs.loop I _ hm hm' (by simp [Heap.set,hne,hn]) h0
  intro j hj r hr
  apply (body j hj r hr).seq
  intro t ht
  have he : Step p L (inc i) t 1 (t.set i (t.n i + 1)) := by
    intro s hs
    refine ⟨_,rfl,le_rfl,?_⟩
    rw [← hs.n i hi hi']
    exact hs.tick.set hi _
  exact he.done ht

lemma Runs.branch {test : Test} {P : Prop}
    (ht : ∀ s, Rep L h s → (test.holds s ↔ P))
    (ha : P → Runs p L a h B Q) (hb : ¬P → Runs p L b h B Q) :
    Runs p L (.branch test a b) h (1+B) Q := by
  intro s hs
  exact Exec.branch (fun hp ↦ ha ((ht s hs).mp hp) _ hs.tick)
    (fun hp ↦ hb (mt (ht s hs).mpr hp) _ hs.tick)

lemma Runs.ifN {i j : ℕ} (hi : i < 256) (hi' : i ≠ 1) (hj : j < 256) (hj' : j ≠ 1)
    (ha : h.n i ≤ h.n j → Runs p L a h B Q) (hb : ¬h.n i ≤ h.n j → Runs p L b h B Q) :
    Runs p L (.branch (.natLE i j) a b) h (1+B) Q :=
  Runs.branch (fun _ hs ↦ by rw [Test.holds,hs.n _ hi hi',hs.n _ hj hj']) ha hb

lemma Runs.ifR {i j : ℕ} (hi : i < 256) (hj : j < 256)
    (ha : h.r i ≤ h.r j → Runs p L a h B Q) (hb : ¬h.r i ≤ h.r j → Runs p L b h B Q) :
    Runs p L (.branch (.realLE i j) a b) h (1+B) Q :=
  Runs.branch (fun _ hs ↦ by rw [Test.holds,hs.r _ hi,hs.r _ hj]) ha hb

lemma Step.nop : Step p L Paths.Code.nop h 1 h := by
  intro s hs
  have he : s.tick.putN 63 (s.nat 63) = s.tick := by simp [State.putN,State.tick]
  exact ⟨_,rfl,le_rfl,he.symm ▸ hs.tick⟩

end OnlineMetricMatching.RunningTime.RAM
