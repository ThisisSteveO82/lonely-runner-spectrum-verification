import LonelyRunner.ModularBase

namespace LonelyRunner

/-- The exhaustive independent-bit lift generator, before any symmetry pruning. -/
def binaryLifts (m : ℕ) : List ℕ → List (List ℕ)
  | [] => [[]]
  | a::as => ((binaryLifts m as).map (a::·)) ++ ((binaryLifts m as).map ((m-a)::·))

/-- Every actual child residue vector is represented by the unpruned bit generator. -/
theorem binary_lifts_complete {m : ℕ} (hm : 0 < m) (v : List ℕ) :
    v.map (folded (2*m)) ∈ binaryLifts m (v.map (folded m)) := by
  induction v with
  | nil => simp [binaryLifts]
  | cons a as ih =>
    simp only [List.map_cons, binaryLifts, List.mem_append]
    rcases folded_double_lift (x:=a) hm with h | h
    · left; exact List.mem_map.mpr ⟨_, ih, by rw [h]⟩
    · right; exact List.mem_map.mpr ⟨_, ih, by rw [h]⟩

/-- The two vectors in the bit generator coincide with actual folded lifts
of a folded parent a and a+m. -/
theorem folded_lift_values {m a : ℕ} (hm : 0 < m) (ha : 2*a ≤ m) :
    folded (2*m) a = a ∧ folded (2*m) (a+m) = m-a := by
  constructor
  · unfold folded
    rw [Nat.mod_eq_of_lt (by omega : a < 2*m)]
    omega
  · unfold folded
    rw [Nat.mod_eq_of_lt (by omega : a+m < 2*m)]
    omega

/-- Shifting a residue by half the child modulus complements its folded distance. -/
theorem folded_half_shift {m x : ℕ} (hm : 0 < m) :
    folded (2*m) (x+m) = m - folded (2*m) x := by
  let r := x%(2*m)
  have hr : r < 2*m := Nat.mod_lt _ (by omega)
  have hmod : (x+m)%(2*m) = (r+m)%(2*m) := by
    change (x+m)%(2*m)=(x%(2*m)+m)%(2*m)
    rw [Nat.add_mod x m (2*m), Nat.mod_eq_of_lt (by omega : m < 2*m)]
  unfold folded
  rw [hmod]
  change min ((r+m)%(2*m)) (2*m-(r+m)%(2*m)) = m-min r (2*m-r)
  by_cases h : r < m
  · rw [Nat.mod_eq_of_lt (by omega : r+m < 2*m)]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : 2*m ≤ r+m), Nat.mod_eq_of_lt (by omega : r+m-2*m < 2*m)]
    omega

/-- The exact complementary lookup for odd multipliers used by the bit-mask search. -/
theorem folded_odd_complement {m t x : ℕ} (hm : 0 < m) (ht : Odd t) :
    folded (2*m) (t*(x+m)) = m - folded (2*m) (t*x) := by
  obtain ⟨j,hj⟩ := ht
  have he : t*(x+m)=t*x+m+(2*m)*j := by rw [hj]; ring
  have hmod : (t*(x+m))%(2*m)=(t*x+m)%(2*m) := by rw [he, Nat.add_mul_mod_self_left]
  have hf : folded (2*m) (t*(x+m)) = folded (2*m) (t*x+m) := by simp only [folded,hmod]
  rw [hf, folded_half_shift hm]

/-- Witness invariance under replacing a multiplier by its folded representative. -/
theorem grid_good_fold_time {v : List ℕ} {n m t : ℕ} (hm : 0 < m) :
    GridGood v n m (folded m t) ↔ GridGood v n m t := by
  have he (d : ℕ) : folded m (folded m t*d)=folded m (t*d) := by
    rw [Nat.mul_comm (folded m t) d, folded_mul_folded hm, Nat.mul_comm d t]
  constructor <;> intro h d hd <;> have hh := h d hd <;> simpa only [he] using hh

/-- Witness invariance under reducing a multiplier modulo m. -/
theorem grid_good_mod_time {v : List ℕ} {n m t : ℕ} :
    GridGood v n m (t%m) ↔ GridGood v n m t := by
  have he (d : ℕ) : folded m (t%m*d)=folded m (t*d) := by
    rw [Nat.mul_comm (t%m) d, folded_mul_residue, Nat.mul_comm d t]
  constructor <;> intro h d hd <;> have hh := h d hd <;> simpa only [he] using hh

/-- Applying a common multiplier reindexes the time grid. -/
theorem grid_good_scale {v : List ℕ} {n m t u : ℕ} :
    GridGood (v.map (fun d => u*d)) n m t ↔ GridGood v n m (t*u) := by
  constructor
  · intro h d hd
    have hh := h (u*d) (List.mem_map.mpr ⟨d,hd,rfl⟩)
    simpa only [Nat.mul_assoc] using hh
  · intro h d hd
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hd
    simpa only [Nat.mul_assoc] using h x hx

/-- A common *unit* and folding preserve witnesslessness in both directions.
The modular inverse is an explicit hypothesis, so no search oracle is assumed. -/
theorem grid_unit_fold_iff {v : List ℕ} {n m u w : ℕ} (hm : 0 < m)
    (hu : (u*w)%m=1%m) :
    GridWitnessless (v.map (fun d => folded m (u*d))) n m ↔ GridWitnessless v n m := by
  have hstage (t : ℕ) : GridGood (v.map (fun d => folded m (u*d))) n m t ↔ GridGood v n m (t*u) := by
    change GridGood (v.map ((folded m) ∘ (fun d => u*d))) n m t ↔ GridGood v n m (t*u)
    rw [← List.map_map]
    exact (grid_good_fold_map hm).trans grid_good_scale
  constructor
  · intro h t ht hg
    apply h ((t*w)%m) (Nat.mod_lt _ hm)
    apply (grid_good_mod_time).mpr
    apply (hstage (t*w)).mpr
    intro d hd
    have he : folded m ((t*w*u)*d)=folded m (t*d) := by
      rw [show (t*w*u)*d=(t*d)*(u*w) by ring, ← folded_mul_residue m (t*d) (u*w), hu,
        folded_mul_residue, Nat.mul_one]
    rw [he]
    exact hg d hd
  · intro h t ht hg
    apply h ((t*u)%m) (Nat.mod_lt _ hm)
    exact (grid_good_mod_time).mpr ((hstage t).mp hg)

/-- Reduction to the half-grid, with no omission of the boundary. -/
theorem half_grid_complete {v : List ℕ} {n m : ℕ} (hm : 0 < m) :
    GridWitnessless v n m ↔ ∀ t, 2*t ≤ m → ¬ GridGood v n m t := by
  constructor
  · intro h t ht
    exact h t (by omega)
  · intro h t ht hg
    exact h (folded m t) (folded_le_half m t hm) ((grid_good_fold_time hm).mpr hg)

/-- If the parent is witnessless, every even child multiplier < 2m is excluded
as a possible witness by inheritance. -/
theorem even_child_witness_inherited {v : List ℕ} {n m t : ℕ}
    (h : GridWitnessless v n m) (ht : 2*t < 2*m) : ¬ GridGood v n (2*m) (2*t) := by
  intro hg
  exact h t (by omega) ((grid_good_even_iff).mp hg)

end LonelyRunner
