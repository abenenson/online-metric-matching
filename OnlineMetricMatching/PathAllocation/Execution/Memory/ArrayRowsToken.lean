module

public import OnlineMetricMatching.PathAllocation.Execution.Memory.ArrayRowsLookup

/-!
# Conditional token replacement

The lookup leaves its answer in scratch slot s. A hit starts a store
with scratch frontier s+1, so the index survives address evaluation.
On a miss only scratch is touched.
-/

@[expose] public section
noncomputable section
namespace OnlineMetricMatching.PathAllocation.ArrayRows

open LocalArrays
open ArraySites (Reads)
open ScanOrder (size)
open scoped Classical

variable {X : Type} [ScanOrder X] {D n rb tb s b : ℕ}
  {u : Input} {a m z : Mem} {st : EnsembleScript.State D X n}

variable {r : Fin D} {t : EnsembleScript.Move D X} {q : Args}

theorem Rep.frame {h : ℕ} (p : Rep rb tb a st) (f : Frame s h a m) : Rep rb tb m st := by
  constructor
  · intro i x
    unfold value
    rw [f.entry_eq, f.entry_eq]
    exact p.rows i x
  · intro j
    exact (f.entry_eq ℕ _).trans (p.tokens j)

/-- A single replacement in the token slice leaves all signed counts intact. -/
theorem replace_rep (f : Fits X D n rb tb b) (p : Rep rb tb a st)
    (j : Fin n) (x : X) (w : Stored s (tb+j.val) (site x) a m) :
    Rep rb tb m {st with tokens := Function.update st.tokens j x} := by
  constructor
  · intro i y
    have h := f.apart i y j
    unfold value
    rw [w.keep.outside _ (by omega), w.keep.outside _ (by omega)]
    exact p.rows i y
  · intro k
    by_cases eq : k = j
    · subst k
      simpa using w.value
    · have ne : k.val ≠ j.val := fun h ↦ eq (Fin.ext h)
      simpa only [Function.update_of_ne eq] using
        (w.keep.outside (tb+k.val) (by omega)).trans (p.tokens k)

def hitAddr (s : ℕ) (q : Args) := (reg q.tb).add (reg s)

def hitStore (s : ℕ) (q : Args) := (reg q.dst).store (s+1) (hitAddr s q)

def replaceIfHit (s : ℕ) (q : Args) : Stmt :=
  .branch (.natLE (2*q.len) (2*s))
    (.setN (.direct (2*s)) (.lit 0)) (hitStore s q)

def updateToken (s : ℕ) (q : Args) : Stmt :=
  .seq ((locate q).code () s) (replaceIfHit s q)

structure TokenRoom (s b : ℕ) (q : Args) : Prop where
  search : 2*(s+(locate q).extra) ≤ b
  write : Room (s+1) b (hitAddr s q) (reg q.dst)

theorem hit_spec (f : Fits X D n rb tb b) (p : Rep rb tb a st)
    (i : Inputs s rb tb n a q r t) (room : TokenRoom s b q)
    (j : Fin n) (hit : slot ℕ a s = j.val) :
    let c := hitStore s q
    c.Safe u b a ∧
    Rep rb tb (c.run u a) {st with tokens := Function.update st.tokens j t.dst} ∧
    Keeps s (fun k ↦ k < tb ∨ tb+n ≤ k) a (c.run u a) := by
  have addr := f.tokenAddr j
  have rd : Reads u a () (s+1) b (hitAddr s q) (tb+j.val) := by
    refine ⟨⟨i.tokens.above.1, Nat.lt_succ_self _, ?_⟩, ?_⟩
    · change slot ℕ a s ≤ b
      omega
    · exact congrArg₂ (· + ·) i.tokens.2 hit
  obtain ⟨safe, w⟩ := store_spec rd i.dst.above.read addr room.write
  exact ⟨safe, replace_rep f p j t.dst w, fun _ h ↦ w.keep.namedN _ (Nat.lt_succ_of_lt h),
    fun _ h ↦ w.keep.namedR _ (Nat.lt_succ_of_lt h), w.keep.reals,
    fun k hk ↦ w.keep.outside k (by omega)⟩

def replace (y : Fin n → X) (x : X) : Option (Fin n) → Fin n → X
  | some j => Function.update y j x
  | none => y

theorem replace_spec (f : Fits X D n rb tb b) (p : Rep rb tb a st)
    (i : Inputs s rb tb n a q r t) (room : TokenRoom s b q)
    (o : Option (Fin n)) (mark : slot ℕ a s = marker o) :
    let c := replaceIfHit s q
    c.Safe u b a ∧
    Rep rb tb (c.run u a) {st with tokens := replace st.tokens t.dst o} ∧
    Keeps s (fun k ↦ k < tb ∨ tb+n ≤ k) a (c.run u a) := by
  have hs : 2*s ≤ b := le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) room.search
  have hi : 2*q.len ≤ b := by have := i.len.1; omega
  have test : (Guard.natLE (2*q.len) (2*s)).holds a ↔ n ≤ marker o := by
    change slot ℕ a q.len ≤ slot ℕ a s ↔ _
    rw [i.len.2, mark]
  dsimp only
  rw [replaceIfHit, Stmt.Safe, Stmt.run]
  cases o with
  | none =>
    have yes := test.mpr le_rfl
    rw [ite_eq_left yes, Stmt.run]
    exact ⟨⟨⟨hi, hs⟩, fun _ ↦ ⟨hs, Nat.zero_le _⟩, fun no ↦ (no yes).elim⟩,
      p.frame (Frame.putN a s 0), Keeps.frame (Frame.putN a s 0) le_rfl⟩
  | some j =>
    have no := mt test.mp j.isLt.not_ge
    rw [ite_eq_right no]
    obtain ⟨safe, post⟩ := hit_spec (u := u) f p i room j mark
    exact ⟨⟨⟨hi, hs⟩, fun yes ↦ (no yes).elim, fun _ ↦ safe⟩, post⟩

omit [ScanOrder X] in
theorem replace_found (r : Fin D) (y : Fin n → X) (t : EnsembleScript.Move D X) :
    replace y t.dst (found r y t) = EnsembleScript.token r y t := by
  unfold found EnsembleScript.token
  split
  · cases EnsembleScript.scan (fun j ↦ y j = t.src) <;> rfl
  · rfl

theorem updateToken_spec (f : Fits X D n rb tb b) (p : Rep rb tb a st)
    (i : Inputs s rb tb n a q r t) (room : TokenRoom s b q) :
    let c := updateToken s q
    c.Safe u b a ∧
    Rep rb tb (c.run u a) {st with tokens := EnsembleScript.token r st.tokens t} ∧
    Keeps s (fun k ↦ k < tb ∨ tb+n ≤ k) a (c.run u a) := by
  have read := locate_spec (u := u) f p i
  have run := (locate q).run_spec read.ok room.search
  have keep : Keeps s (fun k ↦ k < tb ∨ tb+n ≤ k) a _ := Keeps.frame run.frame le_rfl
  obtain ⟨safe, rep, after⟩ := replace_spec (u := u) f (p.frame run.frame) (i.through keep)
    room (found r st.tokens t) (run.value.trans read.eval)
  rw [replace_found] at rep
  exact ⟨⟨run.safe, safe⟩, rep, keep.trans after⟩

end OnlineMetricMatching.PathAllocation.ArrayRows
