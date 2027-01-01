module

public import OnlineMetricMatching.PathAllocation.Execution.Ensemble.EnsembleScriptTransfer

/-!
# Rounding a full request by finite loops

The input state consists of all row counts and the tokens in the sampled
row. Insert a new token at the request, then process the first nonzero site
D times. The loop reads neither the costs nor the correctness certificates.

* `execute_route` interprets any certified movement list.
* `transfer_route` computes the exact result of one grid transfer.
* `request_route` computes the same labels' destinations as the full walk.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.EnsembleScript
open Finset Function
open scoped Classical

variable {D n : ℕ} {X : Type}

def insertToken (a : X) (s : State D X n) : State D X (n+1) :=
  ⟨addRequest s.rows a, push a s.tokens⟩

theorem insert_valid (r : Fin D) (a : X) {s : State D X n} (v : Valid r s) :
    Valid r (insertToken a s) := by
  funext z
  change inventory (push a s.tokens) z = s.rows r z + unitAt a z
  rw [inventory_push, show inventory s.tokens = s.rows r from v, add_comm]

variable [Fintype X] [MetricSpace X] [ScanOrder X] (H : Levels X) (r : Fin D)
  {R : Rows D X}

/-- The extra membership test makes the predicate literally the one in
the positive-sum witness. Membership in the universe is always true. -/
def ticks (a : X) : ℕ → (X → ℕ) → State D X n → State D X n
  | 0, _, s => s
  | k+1, demand, s =>
    let b := first a fun z ↦ z ∈ univ ∧ demand z ≠ 0
    let rest := fun z ↦ demand z - if z = b then 1 else 0
    ticks a k rest (transfer H r a b s)

theorem ticks_eq (hd : 0 < D) (a : X) (hr : H.Good R) (demand : X → ℕ) (m : ℕ)
    (total : ∑ z, demand z = m) (enough : (m : ℤ) ≤ mass R a) (y : Fin n → X) :
    ticks H r a m demand ⟨R, y⟩ =
      play r (H.ticks hd a hr demand m total enough).walk y := by
  induction m generalizing R demand y with
  | zero =>
    have zero : demand = 0 := by
      funext z
      exact Nat.eq_zero_of_le_zero ((single_le_sum (f := demand) (fun _ _ ↦ Nat.zero_le _)
        (mem_univ z)).trans total.le)
    subst demand
    rfl
  | succ m ih =>
    have ex := exists_ne_zero_of_sum_ne_zero (show ∑ z, demand z ≠ 0 by rw [total]; omega)
    let b := (pick ex).val
    let rest := fun z ↦ demand z - if z = b then 1 else 0
    have pos : 0 < mass R a := by omega
    let t := H.transferData hd hr pos b
    obtain ⟨total', enough', _⟩ := H.ticks_succ hd a hr demand total enough
    let u := H.ticks hd a t.valid.1 rest m total' enough'
    have code : play r (H.ticks hd a hr demand (m+1) total enough).walk y =
        play r (t.walk.join u.walk) y := by rfl
    rw [ticks, code, play_join]
    rw [first_pick a ex, transfer_eq H r hd hr pos b]
    exact ih t.valid.1 rest total' enough' (play r t.walk y).tokens

/-- Advance one complete request. The inputs of the loop are data alone. -/
def request (a : X) (demand : X → ℕ) (s : State D X n) : State D X (n+1) :=
  ticks H r a D demand (insertToken a s)

variable (hd : 0 < D) (hr : H.Good R) (a : X) (demand : X → ℕ)
  (total : ∑ z, demand z = D) (cap : X → ℤ)
  (bound : ∀ z, mass R z + demand z ≤ D * cap z)

theorem request_eq (y : Fin n → X) :
    request H r a demand ⟨R, y⟩ =
      play r (H.requestData hd hr a demand total cap bound).walk (push a y) := by
  have nn : 0 ≤ mass R a := sum_nonneg fun i _ ↦ hr.live i a
  have live : (D : ℤ) ≤ mass (addRequest R a) a := by
    simpa [mass_addRequest, unitAt] using nn
  exact ticks_eq H r hd a (H.add_good hr a) demand D total live (push a y)

/-- In particular the same matrix is computed for every choice of sampled
row, regardless of what is stored in the token buffer. -/
theorem request_rows (y : Fin n → X) :
    (request H r a demand ⟨R, y⟩).rows =
      (H.requestData hd hr a demand total cap bound).rows := by
  rw [request_eq H r hd hr a demand total cap bound]
  rfl

theorem request_execute (s : State D X n) (rows : s.rows = R) :
    request H r a demand s =
      execute r (insertToken a s) (H.requestData hd hr a demand total cap bound).walk.script.val := by
  subst R
  exact (request_eq H r hd hr a demand total cap bound s.tokens).trans
    (execute_script r _ (push a s.tokens)).symm

/-- The loop agrees on the full count matrix and on each individual
token, including its position among tokens sharing a site. -/
theorem request_route (y : Fin n → X) (e : inventory y = R r) :
    let t := H.requestData hd hr a demand total cap bound
    let live : inventory (push a y) = addRequest R a r :=
      insert_valid r a (s := ⟨R, y⟩) e
    request H r a demand ⟨R, y⟩ = ⟨t.rows, (t.walk.route r (push a y) live).val⟩ :=
  (request_eq H r hd hr a demand total cap bound y).trans (play_route r _ _ _)

include hd hr total bound in
theorem request_valid (y : Fin n → X) (e : inventory y = R r) :
    Valid r (request H r a demand ⟨R, y⟩) ∧
      ∀ i z, (request H r a demand ⟨R, y⟩).rows i z ≤ cap z := by
  rw [request_eq H r hd hr a demand total cap bound]
  exact ⟨play_valid r _ _ (insert_valid r a (s := ⟨R, y⟩) e),
    (H.requestData hd hr a demand total cap bound).valid.2.2.1⟩

end OnlineMetricMatching.PathAllocation.EnsembleScript
