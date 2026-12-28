import LonelyRunner.RootPilot

/-! A deliberately unpruned first-level computation. Raw representatives include
repeated vectors and parity-invalid tuples. This is independent of the C++
canonicalization and divisibility sieve. -/
namespace LonelyRunner
set_option maxHeartbeats 0
set_option maxRecDepth 20000

def gridWitnesslessB (v : List ℕ) (n m : ℕ) : Bool :=
  (List.range m).all (fun t => v.any (fun d => n*folded m (t*d) < m))

theorem gridWitnesslessB_iff (v : List ℕ) (n m : ℕ) :
    gridWitnesslessB v n m = true ↔ GridWitnessless v n m := by
  simp only [gridWitnesslessB, List.all_eq_true, List.mem_range, List.any_eq_true,
    decide_eq_true_eq, GridWitnessless, GridGood]
  push_neg
  rfl

def rawFirstLift (p : ℕ) (roots : List (List ℕ)) : List (List ℕ) :=
  roots.flatMap (binaryLifts p)

def liveFirstLift (n p : ℕ) (roots : List (List ℕ)) : List (List ℕ) :=
  (rawFirstLift p roots).filter (fun v => gridWitnesslessB v n (2*p))

/-- The finite filter keeps exactly the witnessless generated raw children. -/
theorem live_first_lift_iff {n p : ℕ} {roots : List (List ℕ)} {v : List ℕ} :
    v ∈ liveFirstLift n p roots ↔ (∃ x ∈ roots, v ∈ binaryLifts p x) ∧ GridWitnessless v n (2*p) := by
  simp [liveFirstLift,rawFirstLift,gridWitnesslessB_iff]

/-- An actual witnessless child of a supplied ordered parent cannot be lost. -/
theorem live_first_lift_complete {n p : ℕ} {roots : List (List ℕ)} {v : List ℕ}
    (hp : 0 < p) (hparent : v.map (folded p) ∈ roots)
    (hno : GridWitnessless v n (2*p)) : v.map (folded (2*p)) ∈ liveFirstLift n p roots := by
  refine live_first_lift_iff.mpr ⟨⟨v.map (folded p),hparent,binary_lifts_complete hp v⟩,?_⟩
  intro t ht hg
  exact hno t ht ((grid_good_fold_map (by omega : 0 < 2*p)).mp hg)

/-- The complete generator has exactly 2^length bit assignments (counted
with multiplicity). -/
theorem binary_lifts_length (m : ℕ) (v : List ℕ) : (binaryLifts m v).length = 2^v.length := by
  induction v with
  | nil => rfl
  | cons a as ih => simp [binaryLifts, ih, pow_succ]; omega

theorem raw_first_lift_length (p : ℕ) (roots : List (List ℕ)) :
    (rawFirstLift p roots).length = (roots.map (fun v => 2^v.length)).sum := by
  simp [rawFirstLift, List.length_flatMap, binary_lifts_length]

/-- Depth-first counting with a prefix. It avoids materializing a long list
inside the kernel, but counts exactly the same raw binary choices. -/
def countChild (n m : ℕ) (pref : List ℕ) : List ℕ → ℕ
  | [] => if gridWitnesslessB pref n (2*m) then 1 else 0
  | a::as => countChild n m (pref++[a]) as + countChild n m (pref++[m-a]) as

theorem count_child_spec (n m : ℕ) (pref v : List ℕ) :
    countChild n m pref v = ((binaryLifts m v).filter (fun w => gridWitnesslessB (pref++w) n (2*m))).length := by
  induction v generalizing pref with
  | nil => simp [countChild,binaryLifts]; split <;> simp_all
  | cons a as ih =>
    simp [countChild,binaryLifts,List.filter_append,List.filter_map,ih,List.append_assoc,Function.comp_def]

/-- Literal generated counts, prior to parity filters and orbit reduction. -/
theorem raw_lift13_count : (rawFirstLift 13 roots13).length=5120 := by rw [raw_first_lift_length]; decide

theorem raw_lift17_count : (rawFirstLift 17 roots17).length=5120 := by rw [raw_first_lift_length]; decide

theorem raw_lift19_count : (rawFirstLift 19 roots19).length=1024 := by rw [raw_first_lift_length]; decide

theorem live_lift13_per_root :
    (roots13.map (countChild 9 13 [])) = [85,109,145,145,157,109,173,141,173,197] := by decide

theorem live_lift17_per_root :
    (roots17.map (countChild 10 17 [])) = [451,495,503,523,487] := by decide

theorem live_lift19_per_root :
    (roots19.map (countChild 10 19 [])) = [347] := by decide

end LonelyRunner
