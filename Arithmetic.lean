import LonelyRunner.Sporadic

namespace LonelyRunner
set_option maxHeartbeats 0

def sqNorm (v : List ℕ) : ℕ := (v.map (fun d => d * d)).sum
def primitive (v : List ℕ) : Prop := v.foldl Nat.gcd 0 = 1

def HasAdditiveTriple (v : List ℕ) : Prop := ∃ a b c : ℕ, a ∈ v ∧ b ∈ v ∧ c ∈ v ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a + b = c

theorem v9_1_length : v9_1.length = 9 := by decide
theorem v9_1_nodup : v9_1.Nodup := by decide
theorem v9_1_positive : ∀ d ∈ v9_1, 0 < d := by
  intro d hd; change d ∈ [1, 2, 3, 4, 5, 6, 7, 9, 16] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
theorem v9_1_primitive : primitive v9_1 := by unfold primitive; decide
theorem v9_1_norm : sqNorm v9_1 = 477 := by decide
theorem v9_1_triple : HasAdditiveTriple v9_1 := by
  exact ⟨1, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
theorem v9_1_below : loneliness v9_1 < (1 : ℝ) / 9 := by rw [v9_1_value]; norm_num

theorem v9_2_length : v9_2.length = 9 := by decide
theorem v9_2_nodup : v9_2.Nodup := by decide
theorem v9_2_positive : ∀ d ∈ v9_2, 0 < d := by
  intro d hd; change d ∈ [1, 2, 3, 4, 5, 7, 8, 12, 45] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
theorem v9_2_primitive : primitive v9_2 := by unfold primitive; decide
theorem v9_2_norm : sqNorm v9_2 = 2337 := by decide
theorem v9_2_triple : HasAdditiveTriple v9_2 := by
  exact ⟨1, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
theorem v9_2_below : loneliness v9_2 < (1 : ℝ) / 9 := by rw [v9_2_value]; norm_num

theorem v9_3_length : v9_3.length = 9 := by decide
theorem v9_3_nodup : v9_3.Nodup := by decide
theorem v9_3_positive : ∀ d ∈ v9_3, 0 < d := by
  intro d hd; change d ∈ [1, 2, 3, 5, 6, 7, 8, 9, 30] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
theorem v9_3_primitive : primitive v9_3 := by unfold primitive; decide
theorem v9_3_norm : sqNorm v9_3 = 1169 := by decide
theorem v9_3_triple : HasAdditiveTriple v9_3 := by
  exact ⟨1, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
theorem v9_3_below : loneliness v9_3 < (1 : ℝ) / 9 := by rw [v9_3_value]; norm_num

theorem v9_4_length : v9_4.length = 9 := by decide
theorem v9_4_nodup : v9_4.Nodup := by decide
theorem v9_4_positive : ∀ d ∈ v9_4, 0 < d := by
  intro d hd; change d ∈ [1, 2, 3, 5, 7, 8, 11, 13, 18] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
theorem v9_4_primitive : primitive v9_4 := by unfold primitive; decide
theorem v9_4_norm : sqNorm v9_4 = 766 := by decide
theorem v9_4_triple : HasAdditiveTriple v9_4 := by
  exact ⟨1, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
theorem v9_4_below : loneliness v9_4 < (1 : ℝ) / 9 := by rw [v9_4_value]; norm_num

theorem v9_5_length : v9_5.length = 9 := by decide
theorem v9_5_nodup : v9_5.Nodup := by decide
theorem v9_5_positive : ∀ d ∈ v9_5, 0 < d := by
  intro d hd; change d ∈ [1, 2, 5, 6, 7, 8, 11, 13, 54] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
theorem v9_5_primitive : primitive v9_5 := by unfold primitive; decide
theorem v9_5_norm : sqNorm v9_5 = 3385 := by decide
theorem v9_5_triple : HasAdditiveTriple v9_5 := by
  exact ⟨1, 5, 6, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
theorem v9_5_below : loneliness v9_5 < (1 : ℝ) / 9 := by rw [v9_5_value]; norm_num

theorem v9_6_length : v9_6.length = 9 := by decide
theorem v9_6_nodup : v9_6.Nodup := by decide
theorem v9_6_positive : ∀ d ∈ v9_6, 0 < d := by
  intro d hd; change d ∈ [1, 5, 6, 7, 8, 11, 13, 19, 54] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
theorem v9_6_primitive : primitive v9_6 := by unfold primitive; decide
theorem v9_6_norm : sqNorm v9_6 = 3742 := by decide
theorem v9_6_triple : HasAdditiveTriple v9_6 := by
  exact ⟨1, 5, 6, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
theorem v9_6_below : loneliness v9_6 < (1 : ℝ) / 9 := by rw [v9_6_value]; norm_num

theorem v9_7_length : v9_7.length = 9 := by decide
theorem v9_7_nodup : v9_7.Nodup := by decide
theorem v9_7_positive : ∀ d ∈ v9_7, 0 < d := by
  intro d hd; change d ∈ [2, 5, 6, 8, 9, 11, 13, 14, 17] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
theorem v9_7_primitive : primitive v9_7 := by unfold primitive; decide
theorem v9_7_norm : sqNorm v9_7 = 985 := by decide
theorem v9_7_triple : HasAdditiveTriple v9_7 := by
  exact ⟨2, 6, 8, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
theorem v9_7_below : loneliness v9_7 < (1 : ℝ) / 9 := by rw [v9_7_value]; norm_num

theorem v10_1_length : v10_1.length = 10 := by decide
theorem v10_1_nodup : v10_1.Nodup := by decide
theorem v10_1_positive : ∀ d ∈ v10_1, 0 < d := by
  intro d hd; change d ∈ [1, 2, 3, 4, 5, 6, 7, 9, 16, 30] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
theorem v10_1_primitive : primitive v10_1 := by unfold primitive; decide
theorem v10_1_norm : sqNorm v10_1 = 1377 := by decide
theorem v10_1_triple : HasAdditiveTriple v10_1 := by
  exact ⟨1, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
theorem v10_1_below : loneliness v10_1 < (1 : ℝ) / 10 := by rw [v10_1_value]; norm_num

theorem v10_2_length : v10_2.length = 10 := by decide
theorem v10_2_nodup : v10_2.Nodup := by decide
theorem v10_2_positive : ∀ d ∈ v10_2, 0 < d := by
  intro d hd; change d ∈ [1, 5, 6, 7, 8, 11, 13, 19, 20, 27] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
theorem v10_2_primitive : primitive v10_2 := by unfold primitive; decide
theorem v10_2_norm : sqNorm v10_2 = 1955 := by decide
theorem v10_2_triple : HasAdditiveTriple v10_2 := by
  exact ⟨1, 5, 6, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
theorem v10_2_below : loneliness v10_2 < (1 : ℝ) / 10 := by rw [v10_2_value]; norm_num

theorem v10_3_length : v10_3.length = 10 := by decide
theorem v10_3_nodup : v10_3.Nodup := by decide
theorem v10_3_positive : ∀ d ∈ v10_3, 0 < d := by
  intro d hd; change d ∈ [2, 6, 8, 9, 10, 11, 13, 14, 17, 19] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
theorem v10_3_primitive : primitive v10_3 := by unfold primitive; decide
theorem v10_3_norm : sqNorm v10_3 = 1421 := by decide
theorem v10_3_triple : HasAdditiveTriple v10_3 := by
  exact ⟨2, 6, 8, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
theorem v10_3_below : loneliness v10_3 < (1 : ℝ) / 10 := by rw [v10_3_value]; norm_num

def sporadic9 : List (List ℕ) := [v9_1, v9_2, v9_3, v9_4, v9_5, v9_6, v9_7]
theorem sporadic9_max_norm : ((sporadic9.map sqNorm).foldl max 0) = 3742 := by decide

def sporadic10 : List (List ℕ) := [v10_1, v10_2, v10_3]
theorem sporadic10_max_norm : ((sporadic10.map sqNorm).foldl max 0) = 1955 := by decide

end LonelyRunner
