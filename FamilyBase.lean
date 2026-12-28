import LonelyRunner.Integration

/-! Parameter-uniform lemmas for the consecutive-core infinite families. -/
namespace LonelyRunner

def core (n : ℕ) : List ℕ := List.range' 1 (n-1)
def family (n s : ℕ) : List ℕ := core n ++ [n*s]
noncomputable def familyRadius (n s : ℕ) : ℝ := (s : ℝ) / ((n : ℝ)*(s : ℝ)+1)

theorem core_mem {n d : ℕ} (hn : 1 ≤ n) : d ∈ core n ↔ 1 ≤ d ∧ d < n := by
  unfold core
  rw [List.mem_range'_1]
  omega

theorem core_in_family {n s d : ℕ} (hd : d ∈ core n) : d ∈ family n s :=
  List.mem_append.mpr (Or.inl hd)

theorem last_in_family (n s : ℕ) : n*s ∈ family n s := by simp [family]

theorem family_radius_pos (n : ℕ) {s : ℕ} (hs : 0 < s) : 0 < familyRadius n s := by
  unfold familyRadius
  positivity

theorem family_radius_lt {n : ℕ} (hn : 0 < n) (s : ℕ) : familyRadius n s < 1 / (n : ℝ) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hden : 0 < (n : ℝ)*(s : ℝ)+1 := by positivity
  unfold familyRadius
  apply (div_lt_div_iff₀ hden hnR).mpr
  ring_nf
  linarith

theorem family_radius_ge (n : ℕ) {s : ℕ} (hs : 0 < s) :
    1 / ((n : ℝ)+1) ≤ familyRadius n s := by
  have hsR : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hden : 0 < (n : ℝ)*(s : ℝ)+1 := by positivity
  unfold familyRadius
  apply (div_le_div_iff₀ (by positivity : 0 < (n : ℝ)+1) hden).mpr
  nlinarith

theorem family_gap_identity {n : ℕ} (hn : 0 < n) (s : ℕ) :
    (n : ℝ)*(s : ℝ)*(1/(n : ℝ)-familyRadius n s) = familyRadius n s := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hden : 0 < (n : ℝ)*(s : ℝ)+1 := by positivity
  unfold familyRadius
  field_simp [hnR.ne', hden.ne']
  <;> ring

theorem family_last_identity (n s : ℕ) :
    ((n*s : ℕ) : ℝ)*familyRadius n s = (s : ℝ)-familyRadius n s := by
  have hden : 0 < (n : ℝ)*(s : ℝ)+1 := by positivity
  unfold familyRadius
  push_cast
  field_simp [hden.ne']
  <;> ring

/-- The witness time is the proposed value itself, uniformly in the parameter. -/
theorem family_lower {n s : ℕ} (hn : 2 ≤ n) (hs : 0 < s) :
    Feasible (family n s) (familyRadius n s) := by
  refine ⟨familyRadius n s, ?_⟩
  intro d hd
  have hr := family_radius_pos n hs
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
  have hnr : familyRadius n s * (n : ℝ) < 1 :=
    (lt_div_iff₀ hnR).mp (family_radius_lt hn0 s)
  rcases List.mem_append.mp hd with hc | hl
  · have ⟨hd1, hdn⟩ := (core_mem (n:=n) (d:=d) (by omega)).mp hc
    have hd1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    have hdnR : (d : ℝ)+1 ≤ (n : ℝ) := by exact_mod_cast (show d+1 ≤ n by omega)
    have hmul := mul_le_mul_of_nonneg_right hd1R hr.le
    have hmul2 := mul_le_mul_of_nonneg_right hdnR hr.le
    apply lower_cell (m:=0) hr.le <;> push_cast <;> nlinarith
  · have he : d = n*s := by simpa using hl
    subst d
    have hhalf : familyRadius n s ≤ 1/2 := by
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hi := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) hn2
      exact (family_radius_lt hn0 s).le.trans hi
    rw [family_last_identity]
    apply lower_cell (m:=(s : ℤ)-1) hr.le <;> push_cast <;> linarith

/-- The extra coordinate witnesses every time sufficiently close to a k/n peak. -/
theorem family_peak_extra {n s k : ℕ} {t : ℝ} (hn : 0 < n)
    (h : |t-(k : ℝ)/(n : ℝ)| ≤ 1/(n : ℝ)-familyRadius n s) :
    ∃ d ∈ family n s, ∃ z : ℤ, |(d : ℝ)*t-(z : ℝ)| ≤ familyRadius n s := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  refine ⟨n*s, last_in_family n s, (s : ℤ)*(k : ℤ), ?_⟩
  push_cast
  have he : (n : ℝ)*(s : ℝ)*t-(s : ℝ)*(k : ℝ) =
      (n : ℝ)*(s : ℝ)*(t-(k : ℝ)/(n : ℝ)) := by field_simp [hnR.ne']; ring
  rw [he, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)*(s : ℝ))]
  calc
    _ ≤ (n : ℝ)*(s : ℝ)*(1/(n : ℝ)-familyRadius n s) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := family_gap_identity hn s

/-- Left half of a peak: a positive core wave falls at least as fast as the
unit slope when moving away from its value 1/n. -/
theorem family_peak_left {n s k d : ℕ} {z : ℤ} {a b : ℝ}
    (hn : 1 ≤ n) (hd : d ∈ core n)
    (hphase : (d : ℝ)*((k : ℝ)/(n : ℝ))-(z : ℝ) = 1/(n : ℝ))
    (ha : (z : ℝ) ≤ (d : ℝ)*a) (hb : b ≤ (k : ℝ)/(n : ℝ)) :
    UpperOn (family n s) (familyRadius n s) a b := by
  intro t htA htB
  have ht := htB.trans hb
  by_cases hclose : (k : ℝ)/(n : ℝ)-t ≤ 1/(n : ℝ)-familyRadius n s
  · apply family_peak_extra (by omega : 0<n)
    rw [abs_of_nonpos (sub_nonpos.mpr ht)]
    linarith
  · refine ⟨d, core_in_family hd, z, ?_⟩
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast ((core_mem hn).mp hd).1
    have hx : (z : ℝ) ≤ (d : ℝ)*t := ha.trans (mul_le_mul_of_nonneg_left htA (by positivity))
    rw [abs_of_nonneg (sub_nonneg.mpr hx)]
    have hdgap := mul_le_mul_of_nonneg_right hd1 (sub_nonneg.mpr ht)
    nlinarith

/-- Right half of a peak, by the negative core wave. -/
theorem family_peak_right {n s k d : ℕ} {z : ℤ} {a b : ℝ}
    (hn : 1 ≤ n) (hd : d ∈ core n)
    (hphase : (z : ℝ)-(d : ℝ)*((k : ℝ)/(n : ℝ)) = 1/(n : ℝ))
    (ha : (k : ℝ)/(n : ℝ) ≤ a) (hb : (d : ℝ)*b ≤ (z : ℝ)) :
    UpperOn (family n s) (familyRadius n s) a b := by
  intro t htA htB
  have ht := ha.trans htA
  by_cases hclose : t-(k : ℝ)/(n : ℝ) ≤ 1/(n : ℝ)-familyRadius n s
  · apply family_peak_extra (by omega : 0<n)
    rwa [abs_of_nonneg (sub_nonneg.mpr ht)]
  · refine ⟨d, core_in_family hd, z, ?_⟩
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast ((core_mem hn).mp hd).1
    have hx : (d : ℝ)*t ≤ (z : ℝ) := (mul_le_mul_of_nonneg_left htB (by positivity)).trans hb
    rw [abs_of_nonpos (sub_nonpos.mpr hx)]
    have hdgap := mul_le_mul_of_nonneg_right hd1 (sub_nonneg.mpr ht)
    nlinarith

/-- A fixed core interval certified at 1/(n+1) is safe for every positive s. -/
theorem family_baseline_piece {n s d : ℕ} {z : ℤ} {a b : ℝ}
    (hs : 0 < s) (hd : d ∈ core n)
    (ha : (z : ℝ)-1/((n : ℝ)+1) ≤ (d : ℝ)*a)
    (hb : (d : ℝ)*b ≤ (z : ℝ)+1/((n : ℝ)+1)) :
    UpperOn (family n s) (familyRadius n s) a b := by
  have hr := family_radius_ge n hs
  exact upper_piece (core_in_family hd) (by linarith) (by linarith)

end LonelyRunner
