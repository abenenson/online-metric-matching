module

public import OnlineMetricMatching.RunningTime.GuideLoop.Layout
public import OnlineMetricMatching.RunningTime.Commands.Polynomial

/-!
# Computing one guide in polynomial time

`optimizeGuide_spec` executes the stable optimizer on an arbitrary real matrix
stored in chronological order. It makes no assumption on the magnitudes or
distinctness of its entries. `optimizeGuide_poly` bounds the interpreter clock
solely in terms of the global number of copies.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.RAM

open GuideLoop

namespace GuideLoop

open Paths

private lemma time_mono (L : Layout) (A W : ℕ) {b n k : ℕ} (hn : n ≤ b) (hb : b ≤ k) :
    callTime L A W b n ≤ callTime L A W k k := by
  have h := hn.trans hb
  unfold callTime rowsTime augmentTime searchTime initTime cycleTime relaxTime labelCost
    transferCost occupiedTime scanTime edgeTime acceptTime firstTime saveTime seedCost
    publishTime ownersTime rowTime eachTime
  gcongr

private lemma time_poly (L : ℕ → Layout) {A W : ℕ → ℕ} (ha : Poly A) (hw : Poly W)
    (hc : Poly (fun k ↦ (L k).charge)) :
    Poly (fun k ↦ callTime (L k) (A k) (W k) k k) := by
  have u := Poly.const 1
  have two := u.add u
  have access := u.add hc
  have each {f : ℕ → ℕ} (hf : Poly f) : Poly (fun k ↦ eachTime k (f k)) :=
    two.add ((u.add Poly.input).add (Poly.input.mul ((u.add hf).add u)))
  have row : Poly (fun k ↦ rowTime (L k) k) := each (access.add hc)
  have save : Poly (fun k ↦ saveTime (L k) k) :=
    two.add (two.add (access.add ((u.add row).add hc)))
  have first : Poly (fun k ↦ firstTime (L k) k) :=
    access.add (u.add (access.add (access.add (two.add (u.add (u.add save))))))
  have edge : Poly (fun k ↦ edgeTime (L k) k) :=
    access.add (u.add (access.add (two.add (access.add (two.add (u.add (u.add save)))))))
  have seed : Poly (fun k ↦ seedCost (L k) k) :=
    access.add (access.add (two.add (access.add row)))
  have owners : Poly (fun k ↦ ownersTime (L k) k) := (u.add (each hc)).add row
  have init : Poly (fun k ↦ initTime (L k) k k) :=
    (u.add owners).add ((u.add (each (access.add (u.add seed)))).add (two.add (each first)))
  have transfer : Poly (fun k ↦ transferCost (L k) k) :=
    access.add (access.add (access.add (access.add row)))
  have label : Poly (fun k ↦ labelCost (L k) k) := access.add (access.add (u.add transfer))
  have choice : Poly (fun k ↦ saveChoiceTime (L k)) := access.add (u.add (access.add hc))
  have occupied : Poly (fun k ↦ occupiedTime (L k) k k) :=
    two.add (access.add ((u.add (each edge)).add choice))
  have relax : Poly (fun k ↦ relaxTime (L k) k k) :=
    (u.add label).add (access.add (u.add occupied))
  have cycle : Poly (fun k ↦ cycleTime (L k) k k) :=
    (u.add (each relax)).add ((u.add (each label)).add (each first))
  have search : Poly (fun k ↦ searchTime (L k) k k) :=
    (u.add init).add ((u.add Poly.input).add (Poly.input.mul cycle))
  have publish : Poly (fun k ↦ publishTime (L k) k) :=
    (u.add row).add (access.add (access.add (access.add u)))
  have aug : Poly (fun k ↦ augmentTime (L k) k) := (u.add search).add publish
  have loop : Poly (fun k ↦ rowsTime (L k) k k) := each ((u.add aug).add hc)
  have setup : Poly (fun k ↦ installTime (A k) (W k) 14) := by
    unfold installTime placeTime
    repeat' first | exact ha | exact hw | apply Poly.const | apply Poly.add | apply Poly.mul
  have block := Poly.const (1+4*32)
  exact (u.add block).add ((u.add setup).add (two.add (two.add ((u.add loop).add block))))

private lemma capacity {k b n r : ℕ} (hk : 1 ≤ k) (hb : b ≤ k) (hn : n ≤ b)
    (hu : r ≤ 256*(k+1)+1) :
    b*b ≤ (k+1)^40 ∧ r ≤ (k+1)^40 ∧ r*b+n ≤ (k+1)^40 := by
  have grow {i : ℕ} (hi : i ≤ 40) : (k+1)^i ≤ (k+1)^40 :=
    Nat.pow_le_pow_right (by omega) hi
  have scale : 512 ≤ (k+1)^9 := Nat.pow_le_pow_left (by omega : 2 ≤ k+1) 9
  have row : r+1 ≤ (k+1)^10 := by
    rw [pow_succ]
    exact le_trans (by omega : r+1 ≤ 512*(k+1)) (Nat.mul_le_mul_right _ scale)
  refine ⟨?_,(Nat.le_succ _).trans (row.trans (grow (by decide))),?_⟩
  · apply le_trans _ (grow (i := 2) (by decide))
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  apply le_trans _ (grow (i := 11) (by decide))
  rw [pow_succ]
  apply le_trans _ (Nat.mul_le_mul row (by omega : b ≤ k+1))
  rw [Nat.succ_mul]
  exact Nat.add_le_add_left hn _

def startAddr (k : ℕ) := 256+(k+1)^29+96*(k+1)^40

lemma start_high (k : ℕ) : 256 ≤ startAddr k := by unfold startAddr; omega

end GuideLoop

/-- Interpreter ticks for the longest local history, using the global copy bound. -/
def optimizeGuideTime (k : ℕ) :=
  callTime (layout (initial 0) (startAddr k) ((k+1)^40) (start_high k))
    (startAddr k) ((k+1)^40) k k

/-- The fixed guide command has a polynomial time bound independent of all costs. -/
theorem optimizeGuide_poly : Poly optimizeGuideTime := by
  have hw : Poly (fun k ↦ (k+1)^40) := Poly.pow _ (Poly.input.add (Poly.const _))
  have ha : Poly startAddr := ((Poly.const 256).add
    (Poly.pow 29 (Poly.input.add (Poly.const 1)))).add ((Poly.const 96).mul hw)
  exact time_poly (fun k ↦ layout (initial 0) (startAddr k) ((k+1)^40) (start_high k))
    ha hw (((Poly.const 9).add ((Poly.const 4).mul hw)).add
      ((Poly.const 2).mul (ha.add ((Poly.const 233).mul hw))))

variable {k T b n r : ℕ}

/-- Slot 233 contains chronological costs. The command fills exactly this guide's
advice interval in slot 21, even when several augmentations have equal cost. -/
theorem optimizeGuide_spec (p : Ports k T) (s : State) (C : Fin n → Fin b → ℝ)
    (hn : n ≤ b) (hk : 1 ≤ k) (hb : b ≤ k) (_hr : 1 ≤ r) (hu : r ≤ 256*(k+1)+1)
    (_h2 : s.nat 2 = k) (h3 : s.nat 3 = 1) (h4 : s.nat 4 = 0)
    (h9 : s.nat 9 = (k+1)^40) (h31 : s.nat 31 = 256+(k+1)^29+96*(k+1)^40)
    (h81 : s.nat 81 = b) (h82 : s.nat 82 = n) (h230 : s.nat 230 = r)
    (hc : ∀ (t : Fin n) (i : Fin b), s.real (guideBase s 233 + t.val*b + i.val) = C t.rev i) :
    Exec p optimizeGuide s (optimizeGuideTime k) (fun u ↦ OptimizeFrame s r b n u ∧
      ∀ t : Fin n, u.nat (guideBase s 21 + r*b + t.val) =
        ((Paths.optimize C hn).run t.rev).val) := by
  let L := layout s (startAddr k) ((k+1)^40) (start_high k)
  let h := Heap.ofState L s
  obtain ⟨fits,row,room⟩ := capacity hk hb hn hu
  have e : Input L h r C := by
    refine ⟨h3,h4,h81,h82,h230,fun _ d ↦ d,?_,fits,row,room,?_⟩
    · intro d
      change startAddr k + bank d * (k+1)^40 = s.nat 31 + bank d * s.nat 9
      rw [h9,h31]; rfl
    intro i j
    change s.real (startAddr k + 233*(k+1)^40 + (i.rev.val*b+j.val)) = _
    simpa only [guideBase,h31,h9,Fin.rev_rev,Nat.add_assoc,startAddr] using hc i.rev j
  have bound : callTime L (h.n 31) (h.n 9) b n ≤ optimizeGuideTime k := by
    change callTime L (s.nat 31) (s.nat 9) b n ≤ _
    rw [h31,h9]
    exact time_mono L (startAddr k) ((k+1)^40) hn hb
  apply (call_spec (p := p) e hn s (Rep.init L)).mono bound
  rintro t ⟨g,rep,ans⟩
  exact physical h31 h9 rep ans room

end OnlineMetricMatching.RunningTime.RAM
