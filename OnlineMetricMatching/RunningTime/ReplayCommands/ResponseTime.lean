module

public import OnlineMetricMatching.RunningTime.ReplayCommands.ResponseBound

/-!
# Polynomial bounds for the response

Each access is charged by the slot width and address cap. The
matching and component loops use fixed arithmetic combinations of
these charges and the copy count. The policy contributes its own
polynomial once per representative in the worst case.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.RunningTime.Doubling
open Finset Function

open RAM Paths

private lemma counted {f g : ℕ → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun k ↦ eachTime (f k) (g k)) := by
  unfold eachTime
  repeat' first | exact hf | exact hg | apply Poly.const | apply Poly.add | apply Poly.mul

lemma augmentTime_poly {L : ℕ → RAM.Layout} {m : ℕ → ℕ} (hc : Poly (fun k ↦ (L k).charge))
    (hm : Poly m) : Poly (fun k ↦ augmentTime (L k) (m k)) := by
  have u := Poly.const 1
  have two := u.add u
  have r := u.add hc
  have row := counted hm (r.add hc)
  have save := two.add (two.add (r.add ((u.add row).add hc)))
  have tail := two.add (u.add (u.add save))
  have first := counted hm (r.add (u.add (r.add (r.add tail))))
  have scan := counted hm (r.add (u.add (r.add (two.add (r.add tail)))))
  have seed := r.add (r.add (two.add (r.add row)))
  have transfer := r.add (r.add (r.add (r.add row)))
  have label := r.add (r.add (u.add transfer))
  have write := r.add (u.add (r.add hc))
  have occupied := two.add (r.add ((u.add scan).add write))
  have relax := (u.add label).add (r.add (u.add occupied))
  have cycle := (u.add (counted hm relax)).add ((u.add (counted hm label)).add first)
  have owners := (u.add (counted hm hc)).add row
  have init := (u.add owners).add ((u.add (counted hm (r.add (u.add seed)))).add (two.add first))
  have search := (u.add init).add ((u.add hm).add (hm.mul cycle))
  have publish := (u.add row).add (r.add (r.add (r.add u)))
  exact (u.add search).add publish

private lemma components_poly {L : ℕ → RAM.Layout} {B : ℕ → ℕ} (hc : Poly (fun k ↦ (L k).charge))
    (hb : Poly B) : Poly (fun k ↦ componentsTime (L k) k (B k)) := by
  unfold componentsTime labelsTime propagateTime neighborTime visitTime serveTime localCopyTime
    requestTime writeTime packTime dispatchTime serviceTime matrixTime rowCharge scaleTime scatterTime
  repeat' first | exact hc | exact hb | exact Poly.input | apply Poly.const | apply counted |
    apply Poly.add | apply Poly.mul

theorem responseTime_poly {B : ℕ → ℕ} (hb : RAM.Poly B) :
    RAM.Poly (fun k ↦ responseTime k (B k)) := by
  have hc : Poly (fun k ↦ (blocks k 29 40 (initial k)).charge) := by
    have h := Poly.input.add (Poly.const 1)
    have hW := Poly.pow 40 h
    have hS := ((Poly.const 256).add (Poly.pow 29 h)).add ((Poly.const 96).mul hW)
    exact ((Poly.const 9).add ((Poly.const 4).mul hW)).add ((Poly.const 2).mul hS)
  have ha := augmentTime_poly hc Poly.input
  have hr := components_poly hc hb
  have u := Poly.const 1
  have i := Poly.input
  have r := u.add hc
  have row := counted i (r.add hc)
  have fuse := (Poly.const 7).add ((Poly.const 8).mul hc)
  have reconcile := (u.add row).add (u.add (counted i fuse))
  have roll := (u.add row).add ((u.add row).add u)
  have compose := counted i (r.add (r.add hc))
  have sw := (u.add reconcile).add ((u.add compose).add ((u.add (r.add hc)).add roll))
  have upd := (u.add (r.add row)).add ((u.add ha).add (Poly.const (1+1+(1+1+4))))
  have step := (u.add upd).add ((u.add hr).add sw)
  exact (u.add (((Poly.const 3).add i).add (i.mul (Poly.const 10)))).add step

end OnlineMetricMatching.RunningTime.Doubling
