import LonelyRunner.Census9
import LonelyRunner.Census10
import LonelyRunner.NormCover

namespace LonelyRunner
open scoped BigOperators

/-- The feasible separations for any nonempty list have a real upper bound. -/
theorem feasible_bddAbove (v : List ℕ) (h : v ≠ []) : BddAbove {s : ℝ | Feasible v s} := by
  cases v with
  | nil => exact False.elim (h rfl)
  | cons d ds =>
    refine ⟨1, ?_⟩
    intro s hs
    obtain ⟨t, ht⟩ := hs
    let x := (d : ℝ) * t
    let k : ℤ := ⌊x⌋
    have hlo : (k : ℝ) ≤ x := Int.floor_le x
    have hhi : x < (k : ℝ) + 1 := Int.lt_floor_add_one x
    have h1 : s ≤ |x - (k : ℝ)| := ht d (by simp) k
    rw [abs_of_nonneg (sub_nonneg.mpr hlo)] at h1
    linarith

theorem feasible_le_loneliness {v : List ℕ} {r : ℝ} (h : v ≠ []) (hr : Feasible v r) :
    r ≤ loneliness v := le_csSup (feasible_bddAbove v h) hr

theorem not_feasible_of_loneliness_lt {v : List ℕ} {r : ℝ} (hne : v ≠ [])
    (h : loneliness v < r) : ¬ Feasible v r :=
  fun hr => (not_le_of_gt h) (feasible_le_loneliness hne hr)

theorem sporadic9_below (v : List ℕ) (hv : v ∈ sporadic9) : loneliness v < 1/9 := by
  simp only [sporadic9, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact v9_1_below
  · exact v9_2_below
  · exact v9_3_below
  · exact v9_4_below
  · exact v9_5_below
  · exact v9_6_below
  · exact v9_7_below

theorem sporadic10_below (v : List ℕ) (hv : v ∈ sporadic10) : loneliness v < 1/10 := by
  simp only [sporadic10, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl
  · exact v10_1_below
  · exact v10_2_below
  · exact v10_3_below

/-- The exact classification within the 183 supplied candidate directions. -/
theorem recovered9_value_classification (v : List ℕ) (hv : v ∈ recovered9) :
    loneliness v < 1/9 ↔ v ∈ sporadic9 := by
  constructor
  · intro h
    apply (recovered9_classification v hv).mp
    refine not_feasible_of_loneliness_lt ?_ h
    intro he
    subst v
    exact (by decide : [] ∉ recovered9) hv
  · exact sporadic9_below v

/-- The exact classification within the 93 supplied candidate directions. -/
theorem recovered10_value_classification (v : List ℕ) (hv : v ∈ recovered10) :
    loneliness v < 1/10 ↔ v ∈ sporadic10 := by
  constructor
  · intro h
    apply (recovered10_classification v hv).mp
    refine not_feasible_of_loneliness_lt ?_ h
    intro he
    subst v
    exact (by decide : [] ∉ recovered10) hv
  · exact sporadic10_below v

/-- Prime avoidance from the stated nine-speed norm cutoff and actual loneliness. -/
theorem nine_prime_avoids_from_loneliness (v : Fin 9 → ℕ)
    (hpos : ∀ d ∈ List.ofFn v, 0 < d)
    (hnear : loneliness (List.ofFn v) < 1/9)
    (h : (∑ i, v i^2) < (8258695200 : ℕ)^2) :
    ∃ p ∈ primesNine, Nat.Prime p ∧ ∀ d ∈ List.ofFn v, ¬ p ∣ d := by
  refine nine_prime_avoids_from_norm v hpos (not_feasible_of_loneliness_lt ?_ hnear) h
  intro he
  have hl := congrArg List.length he
  simp at hl

/-- Prime avoidance from the stated ten-speed norm cutoff and actual loneliness. -/
theorem ten_prime_avoids_from_loneliness (v : Fin 10 → ℕ)
    (hpos : ∀ d ∈ List.ofFn v, 0 < d)
    (hnear : loneliness (List.ofFn v) < 1/10)
    (h : (∑ i, v i^2) < (913785998 : ℕ)^2) :
    ∃ p ∈ primesTen, Nat.Prime p ∧ ∀ d ∈ List.ofFn v, ¬ p ∣ d := by
  refine ten_prime_avoids_from_norm v hpos (not_feasible_of_loneliness_lt ?_ hnear) h
  intro he
  have hl := congrArg List.length he
  simp at hl

end LonelyRunner
