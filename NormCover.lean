import LonelyRunner.Sieve

/-! AM–GM bridge from a squared Euclidean norm cutoff to prime avoidance.
The *proof of the norm cutoff itself* is not part of this module. -/
namespace LonelyRunner
open scoped BigOperators

theorem prod_le_avg_pow {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) : (∏ i, x i) ≤ ((∑ i, x i) / (n : ℝ)) ^ n := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h := Real.geom_mean_le_arith_mean (Finset.univ : Finset (Fin n))
    (fun _ => (1 : ℝ)) x (by simp) (by simpa using hnR) (fun i _ => hx i)
  have hroot : (∏ i, x i) ^ ((n : ℝ)⁻¹) ≤ (∑ i, x i) / (n : ℝ) := by simpa using h
  have hp0 : 0 ≤ ∏ i, x i := Finset.prod_nonneg (fun i _ => hx i)
  calc
    (∏ i, x i) = ((∏ i, x i) ^ ((n : ℝ)⁻¹)) ^ n :=
      (Real.rpow_inv_natCast_pow hp0 (Nat.ne_of_gt hn)).symm
    _ ≤ ((∑ i, x i) / (n : ℝ)) ^ n := pow_le_pow_left₀ (Real.rpow_nonneg hp0 _) hroot n

/-- Integer inequality obtained by applying AM–GM to squared coordinates. -/
theorem squared_prod_lt {n B : ℕ} (hn : 0 < n) (v : Fin n → ℕ)
    (h : (∑ i, v i ^ 2) < B ^ 2) :
    n ^ n * (∏ i, v i) ^ 2 < B ^ (2*n) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hR : (∑ i, (v i : ℝ) ^ 2) < (B : ℝ) ^ 2 := by exact_mod_cast h
  have hmean := prod_le_avg_pow hn (fun i => (v i : ℝ) ^ 2) (fun i => sq_nonneg _)
  rw [Finset.prod_pow] at hmean
  have hpos : 0 ≤ (∑ i, (v i : ℝ) ^ 2) / (n : ℝ) :=
    div_nonneg (Finset.sum_nonneg (fun i _ => sq_nonneg _)) hnR.le
  have hlt : ((∑ i, (v i : ℝ) ^ 2) / (n : ℝ)) ^ n < ((B : ℝ)^2 / (n : ℝ)) ^ n :=
    pow_lt_pow_left₀ (div_lt_div_of_pos_right hR hnR) hpos (Nat.ne_of_gt hn)
  have h' : (n : ℝ)^n * (∏ i, (v i : ℝ))^2 < (B : ℝ)^(2*n) := by
    calc
      _ < (n : ℝ)^n * ((B : ℝ)^2 / (n : ℝ))^n :=
        mul_lt_mul_of_pos_left (hmean.trans_lt hlt) (pow_pos hnR _)
      _ = _ := by
        rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hnR.ne'), pow_mul]
  exact_mod_cast h'

theorem nine_product_from_norm (v : Fin 9 → ℕ)
    (h : (∑ i, v i^2) < (8258695200 : ℕ)^2) :
    3^9 * (List.ofFn v).prod < (8258695200 : ℕ)^9 := by
  have hh := squared_prod_lt (n := 9) (by decide) v h
  rw [List.prod_ofFn]
  apply (pow_lt_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : (2 : ℕ) ≠ 0)).mp
  calc
    _ = 9^9 * (∏ i, v i)^2 := by ring
    _ < (8258695200 : ℕ)^(2*9) := hh
    _ = _ := by norm_num

theorem ten_product_from_norm (v : Fin 10 → ℕ)
    (h : (∑ i, v i^2) < (913785998 : ℕ)^2) :
    10^5 * (List.ofFn v).prod < (913785998 : ℕ)^10 := by
  have hh := squared_prod_lt (n := 10) (by decide) v h
  rw [List.prod_ofFn]
  apply (pow_lt_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : (2 : ℕ) ≠ 0)).mp
  calc
    _ = 10^10 * (∏ i, v i)^2 := by ring
    _ < (913785998 : ℕ)^(2*10) := hh
    _ = _ := by norm_num

/-- Full prime avoidance conditional only on the norm bound, positivity and
non-feasibility at the stated threshold. -/
theorem nine_prime_avoids_from_norm (v : Fin 9 → ℕ)
    (hpos : ∀ d ∈ List.ofFn v, 0 < d)
    (hnear : ¬ Feasible (List.ofFn v) (1/9))
    (h : (∑ i, v i^2) < (8258695200 : ℕ)^2) :
    ∃ p ∈ primesNine, Nat.Prime p ∧ ∀ d ∈ List.ofFn v, ¬ p ∣ d :=
  nine_prime_avoids_near_tight _ hpos hnear (nine_product_from_norm v h)

theorem ten_prime_avoids_from_norm (v : Fin 10 → ℕ)
    (hpos : ∀ d ∈ List.ofFn v, 0 < d)
    (hnear : ¬ Feasible (List.ofFn v) (1/10))
    (h : (∑ i, v i^2) < (913785998 : ℕ)^2) :
    ∃ p ∈ primesTen, Nat.Prime p ∧ ∀ d ∈ List.ofFn v, ¬ p ∣ d :=
  ten_prime_avoids_near_tight _ hpos hnear (ten_product_from_norm v h)

end LonelyRunner
