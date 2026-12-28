import Mathlib

/-! Elementary real-time certificate lemmas for the stationary-runner formulation.
No imported result about the Lonely Runner conjecture is used. -/
namespace LonelyRunner

/-- A separation `r` is feasible if some real time is at distance at least `r`
from every integer for each of the listed speeds. -/
def Feasible (v : List ℕ) (r : ℝ) : Prop :=
  ∃ t : ℝ, ∀ d ∈ v, ∀ k : ℤ, r ≤ |(d : ℝ) * t - (k : ℝ)|

/-- Exact maximum separation, written without evaluating a nearest-integer function. -/
def ExactLoneliness (v : List ℕ) (r : ℝ) : Prop :=
  IsGreatest {s : ℝ | Feasible v s} r

noncomputable def loneliness (v : List ℕ) : ℝ := sSup {s : ℝ | Feasible v s}

theorem exact_value {v : List ℕ} {r : ℝ} (h : ExactLoneliness v r) :
    loneliness v = r := h.csSup_eq

/-- On a closed interval, some coordinate is within `r` of an integer. -/
def UpperOn (v : List ℕ) (r a b : ℝ) : Prop :=
  ∀ t : ℝ, a ≤ t → t ≤ b → ∃ d ∈ v, ∃ k : ℤ, |(d : ℝ) * t - (k : ℝ)| ≤ r

/-- Two consecutive closed intervals cover their union. -/
theorem upper_join {v : List ℕ} {r a b c : ℝ}
    (h₁ : UpperOn v r a b) (h₂ : UpperOn v r b c) : UpperOn v r a c := by
  intro t ha hc
  by_cases ht : t ≤ b
  · exact h₁ t ha ht
  · exact h₂ t (le_of_lt (lt_of_not_ge ht)) hc

/-- A coordinate remains close to a given integer throughout an interval if the
endpoints satisfy the two bounding inequalities (the speed is nonnegative). -/
theorem upper_piece {v : List ℕ} {r a b : ℝ} {d : ℕ} {k : ℤ}
    (hd : d ∈ v) (ha : (k : ℝ) - r ≤ (d : ℝ) * a)
    (hb : (d : ℝ) * b ≤ (k : ℝ) + r) : UpperOn v r a b := by
  intro t h₁ h₂
  refine ⟨d, hd, k, ?_⟩
  rw [abs_le]
  have hnon : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
  have hl := mul_le_mul_of_nonneg_left h₁ hnon
  have hu := mul_le_mul_of_nonneg_left h₂ hnon
  constructor <;> linarith

/-- Integer speeds make the distance condition periodic with period one. -/
theorem upper_all {v : List ℕ} {r : ℝ} (h : UpperOn v r 0 1) :
    ∀ t : ℝ, ∃ d ∈ v, ∃ k : ℤ, |(d : ℝ) * t - (k : ℝ)| ≤ r := by
  intro t
  let m : ℤ := ⌊t⌋
  have h0 : 0 ≤ t - (m : ℝ) := sub_nonneg.mpr (Int.floor_le t)
  have h1 : t - (m : ℝ) ≤ 1 := by
    have hlt : t < (m : ℝ) + 1 := Int.lt_floor_add_one t
    linarith
  obtain ⟨d, hd, k, hk⟩ := h (t - (m : ℝ)) h0 h1
  refine ⟨d, hd, k + (d : ℤ) * m, ?_⟩
  push_cast
  convert hk using 1 <;> ring

/-- The gap between two adjacent integers provides a lower bound against *all*
integers, not just the two chosen endpoints. -/
theorem lower_cell {x r : ℝ} {m : ℤ} (hr : 0 ≤ r)
    (hlo : (m : ℝ) + r ≤ x) (hhi : x ≤ (m : ℝ) + 1 - r) :
    ∀ k : ℤ, r ≤ |x - (k : ℝ)| := by
  intro k
  by_cases hk : k ≤ m
  · have hc : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk
    rw [abs_of_nonneg (by linarith : 0 ≤ x - (k : ℝ))]
    linarith
  · have hk' : m + 1 ≤ k := by omega
    have hc : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk'
    rw [abs_of_nonpos (by linarith : x - (k : ℝ) ≤ 0)]
    linarith

/-- A feasible witness and a closed interval cover certify the exact real maximum. -/
theorem exact_of_cover {v : List ℕ} {r : ℝ} (low : Feasible v r)
    (high : UpperOn v r 0 1) : ExactLoneliness v r := by
  refine ⟨low, ?_⟩
  intro s hs
  obtain ⟨t, ht⟩ := hs
  obtain ⟨d, hd, k, hk⟩ := upper_all high t
  exact le_trans (ht d hd k) hk

end LonelyRunner
