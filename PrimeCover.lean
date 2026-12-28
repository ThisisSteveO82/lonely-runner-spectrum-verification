import Mathlib

/-! Prime-product cover. The analytic product bounds and divisibility by 2520
are explicit premises of the avoidance theorem; the number arithmetic and the
entire coprime-product argument are proved here. -/
namespace LonelyRunner
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def primesNine : List ℕ := [13,17,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223]

def primesTen : List ℕ := [17,19,29,47,53,59,67,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251]

theorem primesNine_count : primesNine.length = 42 := by decide
theorem primesTen_count : primesTen.length = 41 := by decide

theorem primesNine_pairwise : (2520 :: primesNine).Pairwise Nat.Coprime := by decide
theorem primesTen_pairwise : (2520 :: primesTen).Pairwise Nat.Coprime := by decide

theorem primesNine_prime : ∀ p ∈ primesNine, Nat.Prime p := by
  intro p hp
  simp only [primesNine, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem primesTen_prime : ∀ p ∈ primesTen, Nat.Prime p := by
  intro p hp
  simp only [primesTen, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- The actual literal integer comparisons used in Stage 3/4. -/
theorem nine_prime_inequality : (8258695200 : ℕ)^9 < 3^9 * (2520 * primesNine.prod) := by decide

theorem ten_prime_inequality : (913785998 : ℕ)^10 < 10^5 * (2520 * primesTen.prod) := by decide

theorem coprime_prod_list (p : ℕ) (ps : List ℕ)
    (h : ∀ q ∈ ps, Nat.Coprime p q) : Nat.Coprime p ps.prod := by
  induction ps with
  | nil => simp
  | cons a ps ih =>
    rw [List.prod_cons]
    exact Nat.Coprime.mul_right (h a (List.mem_cons_self ..))
      (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)))

/-- The product of pairwise coprime divisors is a divisor. -/
theorem coprime_divisors_product (D : ℕ) (ps : List ℕ)
    (hc : ps.Pairwise Nat.Coprime) (hd : ∀ p ∈ ps, p ∣ D) : ps.prod ∣ D := by
  induction ps with
  | nil => simp
  | cons a ps ih =>
    rw [List.prod_cons]
    have hp := List.pairwise_cons.mp hc
    exact (coprime_prod_list a ps hp.1).mul_dvd_of_dvd_of_dvd
      (hd a (List.mem_cons_self ..))
      (ih hp.2 (fun p hp' => hd p (List.mem_cons_of_mem _ hp')))

/-- In particular, divisibility by 8, 9, 5 and 7 implies divisibility by 2520. -/
theorem base_divisibility (D : ℕ) (h8 : 8 ∣ D) (h9 : 9 ∣ D) (h5 : 5 ∣ D) (h7 : 7 ∣ D) : 2520 ∣ D := by
  have h := coprime_divisors_product D [8, 9, 5, 7] (by decide) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> assumption)
  exact h

/-- Abstract prime-cover contradiction, with no numerical approximation. -/
theorem prime_avoidance (ps : List ℕ) (D C B : ℕ) (hD : 0 < D)
    (hbase : 2520 ∣ D) (hc : (2520 :: ps).Pairwise Nat.Coprime)
    (hbound : C * D < B) (hcover : B < C * (2520 * ps.prod)) :
    ∃ p ∈ ps, ¬ p ∣ D := by
  by_contra! h
  have hdiv : (2520 :: ps).prod ∣ D := coprime_divisors_product D (2520 :: ps) hc (by
    intro p hp
    rcases List.mem_cons.mp hp with he | hp
    · subst p; exact hbase
    · exact h p hp)
  have hle : 2520 * ps.prod ≤ D := Nat.le_of_dvd hD hdiv
  have hle' := Nat.mul_le_mul_left C hle
  exact (not_lt_of_ge (le_trans (le_of_lt hcover) hle')) hbound

/-- If an entry divides the product, its divisors also divide the product. -/
theorem entry_dvd_prod {v : List ℕ} {d : ℕ} (hd : d ∈ v) : d ∣ v.prod := by
  induction v with
  | nil => simp at hd
  | cons a v ih =>
    rw [List.prod_cons]
    rcases List.mem_cons.mp hd with he | hmem
    · subst a; exact dvd_mul_right d v.prod
    · exact (ih hmem).trans (dvd_mul_left v.prod a)

/-- Given the archived product bound, a listed prime avoids *every* speed. -/
theorem nine_prime_avoids (v : List ℕ) (hD : 0 < v.prod) (hbase : 2520 ∣ v.prod)
    (hbound : 3^9 * v.prod < (8258695200 : ℕ)^9) :
    ∃ p ∈ primesNine, Nat.Prime p ∧ ∀ d ∈ v, ¬ p ∣ d := by
  obtain ⟨p, hp, hn⟩ := prime_avoidance primesNine v.prod (3^9) (8258695200^9) hD hbase primesNine_pairwise hbound nine_prime_inequality
  exact ⟨p, hp, primesNine_prime p hp, fun d hd h => hn (h.trans (entry_dvd_prod hd))⟩

/-- Given the archived product bound, a listed prime avoids *every* speed. -/
theorem ten_prime_avoids (v : List ℕ) (hD : 0 < v.prod) (hbase : 2520 ∣ v.prod)
    (hbound : 10^5 * v.prod < (913785998 : ℕ)^10) :
    ∃ p ∈ primesTen, Nat.Prime p ∧ ∀ d ∈ v, ¬ p ∣ d := by
  obtain ⟨p, hp, hn⟩ := prime_avoidance primesTen v.prod (10^5) (913785998^10) hD hbase primesTen_pairwise hbound ten_prime_inequality
  exact ⟨p, hp, primesTen_prime p hp, fun d hd h => hn (h.trans (entry_dvd_prod hd))⟩

end LonelyRunner
