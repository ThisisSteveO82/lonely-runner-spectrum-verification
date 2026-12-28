import LonelyRunner.Families

/-! Core modular statements are independent of any C++ search log. -/
namespace LonelyRunner

def folded (m x : ℕ) : ℕ := min (x % m) (m - x % m)

def GridGood (v : List ℕ) (n m t : ℕ) : Prop := ∀ d ∈ v, m ≤ n * folded m (t*d)
def GridWitnessless (v : List ℕ) (n m : ℕ) : Prop := ∀ t < m, ¬ GridGood v n m t

theorem folded_mod (m x : ℕ) : folded m (x % m) = folded m x := by simp [folded]

theorem folded_mul_residue (m t x : ℕ) : folded m (t*(x%m)) = folded m (t*x) := by
  have he : (t*(x%m))%m = (t*x)%m := by
    rw [Nat.mul_mod t (x%m) m, Nat.mul_mod t x m, Nat.mod_mod]
  simp only [folded, he]

theorem folded_le_half (m x : ℕ) (hm : 0 < m) : 2*folded m x ≤ m := by
  have h := Nat.mod_lt x hm
  unfold folded
  omega

/-- Exact rational grid test, with both directions and all integer targets. -/
theorem grid_good_iff {v : List ℕ} {n m t : ℕ} (hn : 0 < n) (hm : 0 < m) :
    GridGood v n m t ↔ (∀ d ∈ v, ∀ k : ℤ,
      (1 : ℝ)/(n : ℝ) ≤ |(d : ℝ)*((t : ℝ)/(m : ℝ))-(k : ℝ)|) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have eqpoint (d : ℕ) : (d : ℝ)*((t : ℝ)/(m : ℝ)) =
      (((t*d)/m : ℕ) : ℝ) + (((t*d)%m : ℕ) : ℝ)/(m : ℝ) := by
    have he := Nat.mod_add_div (t*d) m
    have heR : (((t*d)%m : ℕ) : ℝ)+(m : ℝ)*(((t*d)/m : ℕ) : ℝ) = (t : ℝ)*(d : ℝ) := by exact_mod_cast he
    field_simp [hmR.ne']
    nlinarith
  constructor
  · intro h d hd
    have hh := h d hd
    let r := (t*d)%m
    have hr : r < m := Nat.mod_lt _ hm
    have h₁ : m ≤ n*r := hh.trans (Nat.mul_le_mul_left _ (min_le_left _ _))
    have h₂ : m ≤ n*(m-r) := hh.trans (Nat.mul_le_mul_left _ (min_le_right _ _))
    have h₁R : (m : ℝ) ≤ (n : ℝ)*(r : ℝ) := by exact_mod_cast h₁
    have h₂R : (m : ℝ) ≤ (n : ℝ)*((m : ℝ)-(r : ℝ)) := by
      rw [← Nat.cast_sub hr.le]
      exact_mod_cast h₂
    have low : (1 : ℝ)/(n : ℝ) ≤ (r : ℝ)/(m : ℝ) :=
      (div_le_div_iff₀ hnR hmR).mpr (by nlinarith)
    have high : (1 : ℝ)/(n : ℝ) ≤ ((m : ℝ)-(r : ℝ))/(m : ℝ) :=
      (div_le_div_iff₀ hnR hmR).mpr (by nlinarith)
    apply lower_cell (m:=((t*d)/m : ℕ)) (by positivity)
    · rw [eqpoint]; push_cast; exact add_le_add_left low _
    · rw [eqpoint]; push_cast
      have he : ((m : ℝ)-(r : ℝ))/(m : ℝ)=1-(r : ℝ)/(m : ℝ) := by field_simp [hmR.ne']
      rw [he] at high
      change (((t*d)/m : ℕ) : ℝ) + (r : ℝ)/(m : ℝ) ≤ (((t*d)/m : ℕ) : ℝ) + 1 - 1/(n : ℝ)
      linarith
  · intro h d hd
    let q := (t*d)/m
    let r := (t*d)%m
    have hr : r < m := Nat.mod_lt _ hm
    have hrR : (r : ℝ) < (m : ℝ) := by exact_mod_cast hr
    have h₁ := h d hd (q : ℤ)
    have h₂ := h d hd ((q : ℤ)+1)
    rw [eqpoint] at h₁ h₂
    push_cast at h₁ h₂
    change (1:ℝ)/(n:ℝ) ≤ |(q:ℝ)+(r:ℝ)/(m:ℝ)-(q:ℝ)| at h₁
    change (1:ℝ)/(n:ℝ) ≤ |(q:ℝ)+(r:ℝ)/(m:ℝ)-((q:ℝ)+1)| at h₂
    have h₁' : (1 : ℝ)/(n : ℝ) ≤ (r : ℝ)/(m : ℝ) := by
      simpa [abs_of_nonneg (by positivity : 0 ≤ (r:ℝ)/(m:ℝ))] using h₁
    have hrdiv : (r : ℝ)/(m : ℝ) < 1 := (div_lt_one hmR).mpr hrR
    have he2 : (q:ℝ)+(r:ℝ)/(m:ℝ)-((q:ℝ)+1) = (r:ℝ)/(m:ℝ)-1 := by ring
    rw [he2, abs_of_nonpos (by linarith : (r:ℝ)/(m:ℝ)-1 ≤ 0)] at h₂
    have h₂' : (1 : ℝ)/(n : ℝ) ≤ ((m : ℝ)-(r : ℝ))/(m : ℝ) := by
      have he : ((m : ℝ)-(r : ℝ))/(m : ℝ)=1-(r : ℝ)/(m : ℝ) := by field_simp [hmR.ne']
      rw [he]; linarith
    have haR : (m : ℝ) ≤ (n : ℝ)*(r : ℝ) := by
      have hh := (div_le_div_iff₀ hnR hmR).mp h₁'; nlinarith
    have hbR : (m : ℝ) ≤ (n : ℝ)*((m : ℝ)-(r : ℝ)) := by
      have hh := (div_le_div_iff₀ hnR hmR).mp h₂'; nlinarith
    have ha : m ≤ n*r := by exact_mod_cast haR
    have hb : m ≤ n*(m-r) := by
      rw [← Nat.cast_sub hr.le] at hbR
      exact_mod_cast hbR
    unfold folded
    rw [← Nat.mul_min_mul_left]
    exact le_min ha hb

theorem grid_witness_sound {v : List ℕ} {n m t : ℕ} (hn : 0 < n) (hm : 0 < m)
    (h : GridGood v n m t) : Feasible v (1/(n:ℝ)) :=
  ⟨(t:ℝ)/(m:ℝ), (grid_good_iff hn hm).mp h⟩

theorem grid_witnessless_of_near {v : List ℕ} {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (h : ¬ Feasible v (1/(n:ℝ))) : GridWitnessless v n m := by
  intro t _ ht
  exact h (grid_witness_sound hn hm ht)

/-- If two natural residues add to a multiple of m, their folded distances agree. -/
theorem folded_add_dvd {m a b : ℕ} (hm : 0 < m) (h : m ∣ a+b) :
    folded m a = folded m b := by
  let r := a%m
  let s := b%m
  have hr : r < m := Nat.mod_lt _ hm
  have hs : s < m := Nat.mod_lt _ hm
  have hmod : (r+s)%m = 0 := by
    change (a%m+b%m)%m=0
    rw [← Nat.add_mod, ← Nat.dvd_iff_mod_eq_zero]
    exact h
  have hsum : r+s=0 ∨ r+s=m := by
    by_cases hlt : r+s < m
    · left; rwa [Nat.mod_eq_of_lt hlt] at hmod
    · right
      rw [Nat.mod_eq_sub_mod (by omega : m ≤ r+s), Nat.mod_eq_of_lt (by omega : r+s-m < m)] at hmod
      omega
  change min r (m-r) = min s (m-s)
  omega

/-- The residue-fold operation is sound even before multiplication by t. -/
theorem folded_mul_folded {m t x : ℕ} (hm : 0 < m) : folded m (t*folded m x) = folded m (t*x) := by
  let r := x%m
  have hr : r < m := Nat.mod_lt _ hm
  by_cases h : r ≤ m-r
  · have he : folded m x = r := min_eq_left h
    rw [he]
    exact folded_mul_residue _ _ _
  · have he : folded m x = m-r := min_eq_right (by omega)
    rw [he, ← folded_mul_residue m t x]
    apply folded_add_dvd hm
    refine ⟨t, ?_⟩
    change t*(m-r)+t*r=m*t
    rw [← Nat.mul_add, Nat.sub_add_cancel hr.le, Nat.mul_comm]

/-- Folding all coordinates and reordering them preserves the grid witness predicate. -/
theorem grid_good_fold_map {v : List ℕ} {n m t : ℕ} (hm : 0 < m) :
    GridGood (v.map (folded m)) n m t ↔ GridGood v n m t := by
  constructor
  · intro h d hd
    have hh := h (folded m d) (List.mem_map.mpr ⟨d,hd,rfl⟩)
    rwa [folded_mul_folded hm] at hh
  · intro h d hd
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hd
    rw [folded_mul_folded hm]
    exact h x hx

theorem grid_good_perm {v w : List ℕ} {n m t : ℕ} (hp : v.Perm w) :
    GridGood v n m t ↔ GridGood w n m t := by
  constructor <;> intro h d hd
  · exact h d (hp.mem_iff.mpr hd)
  · exact h d (hp.mem_iff.mp hd)

/-- A folded child at twice the modulus has exactly the two possible parent lifts. -/
theorem folded_double_lift {m x : ℕ} (hm : 0 < m) :
    folded (2*m) x = folded m x ∨ folded (2*m) x = m-folded m x := by
  let r := x%(2*m)
  have hr : r < 2*m := Nat.mod_lt _ (by omega)
  have he : r%m=x%m := Nat.mod_mod_of_dvd x (dvd_mul_left m 2)
  by_cases hlt : r < m
  · rw [Nat.mod_eq_of_lt hlt] at he
    change min r (2*m-r) = min (x%m) (m-x%m) ∨ min r (2*m-r) = m-min (x%m) (m-x%m)
    rw [← he]
    omega
  · have he' : r%m=r-m := by
      rw [Nat.mod_eq_sub_mod (by omega : m ≤ r), Nat.mod_eq_of_lt (by omega : r-m < m)]
    rw [he'] at he
    change min r (2*m-r)=min (x%m) (m-x%m) ∨ min r (2*m-r) = m-min (x%m) (m-x%m)
    rw [← he]
    omega

/-- Multiplication by two scales folded distances; hence all even multipliers
at a child modulus correspond to the old grid. -/
theorem folded_scale_two (m x : ℕ) : folded (2*m) (2*x) = 2*folded m x := by
  unfold folded
  rw [Nat.mul_mod_mul_left, ← Nat.mul_sub_left_distrib, Nat.mul_min_mul_left]

theorem grid_good_even_iff {v : List ℕ} {n m t : ℕ} :
    GridGood v n (2*m) (2*t) ↔ GridGood v n m t := by
  constructor <;> intro h d hd <;> have hh := h d hd
  · rw [Nat.mul_assoc, folded_scale_two, Nat.mul_left_comm n 2] at hh
    omega
  · rw [Nat.mul_assoc, folded_scale_two, Nat.mul_left_comm n 2]
    omega

end LonelyRunner
