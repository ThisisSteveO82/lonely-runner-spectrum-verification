import LonelyRunner.RootPilot
import LonelyRunner.ShortDirection

namespace LonelyRunner

/-- The extra speed lies beyond the entire consecutive core; hence the family
has n distinct positive speeds and contains an additive triple when n≥4. -/
theorem family_shape {n s : ℕ} (hn : 4 ≤ n) (hs : 0 < s) :
    (family n s).length=n ∧ (family n s).Nodup ∧
    (∀ d ∈ family n s, 0 < d) ∧ HasAdditiveTriple (family n s) := by
  have hn1 : 1 ≤ n := by omega
  have hns : n ≤ n*s := Nat.le_mul_of_pos_right _ hs
  refine ⟨?_,?_,?_,?_⟩
  · simp [family,core]; omega
  · apply List.nodup_append.mpr
    refine ⟨List.nodup_range',by simp, List.disjoint_left.mpr ?_⟩
    intro d hd hlast
    have he : d=n*s := by simpa using hlast
    have hlt := ((core_mem hn1).mp hd).2
    omega
  · intro d hd
    rcases List.mem_append.mp hd with hc | hl
    · exact lt_of_lt_of_le (by decide : 0 < (1:ℕ)) ((core_mem hn1).mp hc).1
    · have he : d=n*s := by simpa using hl
      omega
  · refine ⟨1,2,3,core_in_family ((core_mem hn1).mpr (by omega)),
        core_in_family ((core_mem hn1).mpr (by omega)),core_in_family ((core_mem hn1).mpr (by omega)),
        by decide,by decide,by decide,by decide⟩

theorem foldl_gcd_one (v : List ℕ) : v.foldl Nat.gcd 1 = 1 := by
  induction v with
  | nil => rfl
  | cons a as ih => simpa [List.foldl_cons] using ih

/-- The core contains 1, so every member of either infinite family is primitive. -/
theorem family_primitive {n s : ℕ} (hn : 2 ≤ n) : primitive (family n s) := by
  have he : n-1 = (n-2)+1 := by omega
  unfold primitive family core
  rw [he]
  change ((1 :: List.range' 2 (n-2)) ++ [n*s]).foldl Nat.gcd 0 = 1
  simp only [List.cons_append, List.foldl_cons, Nat.gcd_zero_left]
  exact foldl_gcd_one _

/-- A nonzero residue modulo p has positive folded distance, and lies in the
half-range. This is used to bridge positive integer speeds to root coverage. -/
theorem folded_root_bounds {p d : ℕ} (hp : 0 < p) (hd : ¬ p ∣ d) :
    1 ≤ folded p d ∧ folded p d ≤ p/2 := by
  have hr := Nat.mod_lt d hp
  have hne : d%p ≠ 0 := fun h => hd (Nat.dvd_iff_mod_eq_zero.mpr h)
  have hh := folded_le_half p d hp
  constructor
  · unfold folded; omega
  · omega

/-- The normalized root input is bounded, has its original number of entries,
and is witnessless at the root modulus. -/
theorem actual_root_input {p n : ℕ} {v : List ℕ} (hp : 0 < p) (hn : 0 < n)
    (havoid : ∀ d ∈ v, ¬ p ∣ d) (hnear : ¬ Feasible v (1/(n:ℝ))) :
    (∀ d ∈ v.map (folded p), 1 ≤ d ∧ d ≤ p/2) ∧
      GridWitnessless (v.map (folded p)) n p := by
  refine ⟨?_,?_⟩
  · intro d hd
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hd
    exact folded_root_bounds hp (havoid x hx)
  · intro t ht hg
    exact (grid_witnessless_of_near hn hp hnear) t ht ((grid_good_fold_map hp).mp hg)

/-- Bridge the pilot root certificates all the way from unrestricted integer
speed tuples satisfying the respective p-avoidance and near-tight premises. -/
theorem actual_root13 (v : List ℕ) (hlen : v.length=9)
    (havoid : ∀ d ∈ v, ¬ 13 ∣ d) (hnear : ¬ Feasible v (1/9)) :
    ∃ u : ℕ, 0 < u ∧ u < 13 ∧ ∃ r ∈ roots13,
      (v.map (fun d => folded 13 (u*d))).Perm r := by
  obtain ⟨hb,hw⟩ := actual_root_input (by decide : 0 < 13) (by decide : 0 < 9) havoid hnear
  obtain ⟨u,hu,hu',r,hr,hperm⟩ := root13_cover (v.map (folded 13)) (by simpa using hlen) hb hw
  refine ⟨u,hu,hu',r,hr,?_⟩
  simpa only [List.map_map, Function.comp_def, folded_mul_folded (by decide : 0 < 13)] using hperm

theorem actual_root17 (v : List ℕ) (hlen : v.length=10)
    (havoid : ∀ d ∈ v, ¬ 17 ∣ d) (hnear : ¬ Feasible v (1/10)) :
    ∃ u : ℕ, 0 < u ∧ u < 17 ∧ ∃ r ∈ roots17,
      (v.map (fun d => folded 17 (u*d))).Perm r := by
  obtain ⟨hb,hw⟩ := actual_root_input (by decide : 0 < 17) (by decide : 0 < 10) havoid hnear
  obtain ⟨u,hu,hu',r,hr,hperm⟩ := root17_cover (v.map (folded 17)) (by simpa using hlen) hb hw
  refine ⟨u,hu,hu',r,hr,?_⟩
  simpa only [List.map_map, Function.comp_def, folded_mul_folded (by decide : 0 < 17)] using hperm

theorem actual_root19 (v : List ℕ) (hlen : v.length=10)
    (havoid : ∀ d ∈ v, ¬ 19 ∣ d) (hnear : ¬ Feasible v (1/10)) :
    ∃ u : ℕ, 0 < u ∧ u < 19 ∧ ∃ r ∈ roots19,
      (v.map (fun d => folded 19 (u*d))).Perm r := by
  obtain ⟨hb,hw⟩ := actual_root_input (by decide : 0 < 19) (by decide : 0 < 10) havoid hnear
  obtain ⟨u,hu,hu',r,hr,hperm⟩ := root19_cover (v.map (folded 19)) (by simpa using hlen) hb hw
  refine ⟨u,hu,hu',r,hr,?_⟩
  simpa only [List.map_map, Function.comp_def, folded_mul_folded (by decide : 0 < 19)] using hperm

end LonelyRunner
