import LonelyRunner.Basic
import LonelyRunner.PrimeCover

namespace LonelyRunner

/-- If no speed is divisible by `m`, time `1/m` gives separation at least `1/m`. -/
theorem grid_witness (v : List ℕ) {m : ℕ} (hm : 0 < m)
    (havoid : ∀ d ∈ v, ¬ m ∣ d) : Feasible v (1 / (m : ℝ)) := by
  refine ⟨1 / (m : ℝ), ?_⟩
  intro d hd k
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  let z : ℤ := (d : ℤ) - (m : ℤ) * k
  have hn : z ≠ 0 := by
    intro hz
    apply havoid d hd
    apply Int.natCast_dvd_natCast.mp
    exact ⟨k, sub_eq_zero.mp hz⟩
  have hz : (1 : ℤ) ≤ |z| := by
    by_cases h : 0 ≤ z
    · rw [abs_of_nonneg h]; omega
    · rw [abs_of_nonpos (by omega : z ≤ 0)]; omega
  have hzR : (1 : ℝ) ≤ |(d : ℝ) - (m : ℝ) * (k : ℝ)| := by
    exact_mod_cast hz
  have heq : (d : ℝ) * (1 / (m : ℝ)) - (k : ℝ) =
      ((d : ℝ) - (m : ℝ) * (k : ℝ)) / (m : ℝ) := by
    field_simp
  rw [heq, abs_div, abs_of_pos hmR]
  exact (div_le_div_iff_of_pos_right hmR).mpr hzR

theorem exists_divisible_of_not_feasible (v : List ℕ) {m n : ℕ}
    (hm : 0 < m) (hmn : m ≤ n) (h : ¬ Feasible v (1 / (n : ℝ))) :
    ∃ d ∈ v, m ∣ d := by
  by_contra! havoid
  obtain ⟨t, ht⟩ := grid_witness v hm havoid
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hmnR : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
  have hle : (1 : ℝ) / (n : ℝ) ≤ 1 / (m : ℝ) := one_div_le_one_div_of_le hmR hmnR
  exact h ⟨t, fun d hd k => hle.trans (ht d hd k)⟩

/-- The factor 2520 in the prime cover follows from non-feasibility at 1/n. -/
theorem near_tight_base_divisibility (v : List ℕ) {n : ℕ} (hn : 9 ≤ n)
    (h : ¬ Feasible v (1 / (n : ℝ))) : 2520 ∣ v.prod := by
  have dvd (m : ℕ) (hm : 0 < m) (hm' : m ≤ n) : m ∣ v.prod := by
    obtain ⟨d, hd, hdvd⟩ := exists_divisible_of_not_feasible v hm hm' h
    exact hdvd.trans (entry_dvd_prod hd)
  exact base_divisibility v.prod (dvd 8 (by decide) (by omega))
    (dvd 9 (by decide) hn) (dvd 5 (by decide) (by omega)) (dvd 7 (by decide) (by omega))

/-- Only the analytic product bound remains as a hypothesis. -/
theorem nine_prime_avoids_near_tight (v : List ℕ) (hpos : ∀ d ∈ v, 0 < d)
    (hnear : ¬ Feasible v (1/9)) (hbound : 3^9 * v.prod < (8258695200 : ℕ)^9) :
    ∃ p ∈ primesNine, Nat.Prime p ∧ ∀ d ∈ v, ¬ p ∣ d := by
  apply nine_prime_avoids v (List.prod_pos hpos) ?_ hbound
  exact near_tight_base_divisibility v (n := 9) (by decide) hnear

theorem ten_prime_avoids_near_tight (v : List ℕ) (hpos : ∀ d ∈ v, 0 < d)
    (hnear : ¬ Feasible v (1/10)) (hbound : 10^5 * v.prod < (913785998 : ℕ)^10) :
    ∃ p ∈ primesTen, Nat.Prime p ∧ ∀ d ∈ v, ¬ p ∣ d := by
  apply ten_prime_avoids v (List.prod_pos hpos) ?_ hbound
  exact near_tight_base_divisibility v (n := 10) (by decide) hnear

end LonelyRunner
