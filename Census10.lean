import LonelyRunner.Arithmetic

/-! Finite recovered-direction census only. Witnesses are checked over all integers. -/
namespace LonelyRunner
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def c10_1 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 10, 18]
theorem c10_1_feasible : Feasible c10_1 (1/10) := by
  refine ⟨(9 / 20), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 4, 5, 6, 7, 8, 10, 18] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 4) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 8) (by norm_num) (by norm_num) (by norm_num)

def c10_2 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 18, 19]
theorem c10_2_feasible : Feasible c10_2 (1/10) := by
  refine ⟨(1 / 10), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 4, 5, 6, 7, 8, 18, 19] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)

def c10_3 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 18, 20]
theorem c10_3_feasible : Feasible c10_3 (1/10) := by
  refine ⟨(2 / 19), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 4, 5, 6, 7, 8, 18, 20] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)

def c10_4 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 18, 29]
theorem c10_4_feasible : Feasible c10_4 (1/10) := by
  refine ⟨(1 / 10), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 4, 5, 6, 7, 8, 18, 29] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)

def c10_5 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 18, 39]
theorem c10_5_feasible : Feasible c10_5 (1/10) := by
  refine ⟨(2 / 19), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 4, 5, 6, 7, 8, 18, 39] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 4) (by norm_num) (by norm_num) (by norm_num)

def c10_6 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 27, 29]
theorem c10_6_feasible : Feasible c10_6 (1/10) := by
  refine ⟨(3 / 28), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 4, 5, 6, 7, 8, 27, 29] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)

def c10_7 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 9, 11, 16]
theorem c10_7_feasible : Feasible c10_7 (1/10) := by
  refine ⟨(1 / 10), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 4, 5, 6, 7, 9, 11, 16] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)

def c10_8 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 9, 16, 19]
theorem c10_8_feasible : Feasible c10_8 (1/10) := by
  refine ⟨(1 / 10), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 4, 5, 6, 7, 9, 16, 19] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)

def c10_9 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 9, 16, 22]
theorem c10_9_feasible : Feasible c10_9 (1/10) := by
  refine ⟨(7 / 19), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 4, 5, 6, 7, 9, 16, 22] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 8) (by norm_num) (by norm_num) (by norm_num)

def c10_10 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 9, 16, 27]
theorem c10_10_feasible : Feasible c10_10 (1/10) := by
  refine ⟨(1 / 10), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 4, 5, 6, 7, 9, 16, 27] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)

def c10_12 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 9, 16, 38]
theorem c10_12_feasible : Feasible c10_12 (1/10) := by
  refine ⟨(1 / 10), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 4, 5, 6, 7, 9, 16, 38] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)

def c10_13 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 9, 16, 49]
theorem c10_13_feasible : Feasible c10_13 (1/10) := by
  refine ⟨(1 / 10), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 4, 5, 6, 7, 9, 16, 49] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 4) (by norm_num) (by norm_num) (by norm_num)

def c10_14 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 9, 16, 57]
theorem c10_14_feasible : Feasible c10_14 (1/10) := by
  refine ⟨(1 / 10), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 4, 5, 6, 7, 9, 16, 57] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 5) (by norm_num) (by norm_num) (by norm_num)

def c10_15 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 9, 16, 68]
theorem c10_15_feasible : Feasible c10_15 (1/10) := by
  refine ⟨(1 / 10), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 4, 5, 6, 7, 9, 16, 68] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 6) (by norm_num) (by norm_num) (by norm_num)

def c10_16 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 9, 16, 87]
theorem c10_16_feasible : Feasible c10_16 (1/10) := by
  refine ⟨(1 / 10), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 4, 5, 6, 7, 9, 16, 87] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 8) (by norm_num) (by norm_num) (by norm_num)

def c10_17 : List ℕ := [1, 2, 3, 4, 5, 7, 8, 9, 11, 12]
theorem c10_17_feasible : Feasible c10_17 (1/10) := by
  refine ⟨(3 / 19), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 4, 5, 7, 8, 9, 11, 12] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)

def c10_18 : List ℕ := [1, 2, 3, 4, 5, 7, 8, 11, 18, 19]
theorem c10_18_feasible : Feasible c10_18 (1/10) := by
  refine ⟨(5 / 29), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 4, 5, 7, 8, 11, 18, 19] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)

def c10_19 : List ℕ := [1, 2, 3, 4, 5, 7, 8, 17, 18, 19]
theorem c10_19_feasible : Feasible c10_19 (1/10) := by
  refine ⟨(1 / 10), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 4, 5, 7, 8, 17, 18, 19] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)

def c10_20 : List ℕ := [1, 2, 3, 4, 5, 7, 9, 11, 12, 16]
theorem c10_20_feasible : Feasible c10_20 (1/10) := by
  refine ⟨(3 / 19), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 4, 5, 7, 9, 11, 12, 16] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)

def c10_21 : List ℕ := [1, 2, 3, 4, 5, 7, 16, 17, 18, 19]
theorem c10_21_feasible : Feasible c10_21 (1/10) := by
  refine ⟨(1 / 10), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 4, 5, 7, 16, 17, 18, 19] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)

def c10_22 : List ℕ := [1, 2, 3, 5, 6, 7, 8, 9, 11, 13]
theorem c10_22_feasible : Feasible c10_22 (1/10) := by
  refine ⟨(5 / 19), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 5, 6, 7, 8, 9, 11, 13] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)

def c10_23 : List ℕ := [1, 2, 3, 5, 6, 7, 8, 9, 11, 34]
theorem c10_23_feasible : Feasible c10_23 (1/10) := by
  refine ⟨(1 / 10), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 5, 6, 7, 8, 9, 11, 34] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)

def c10_24 : List ℕ := [1, 2, 3, 5, 6, 7, 8, 9, 13, 15]
theorem c10_24_feasible : Feasible c10_24 (1/10) := by
  refine ⟨(1 / 10), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 5, 6, 7, 8, 9, 13, 15] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)

def c10_25 : List ℕ := [1, 2, 3, 5, 6, 7, 8, 9, 15, 17]
theorem c10_25_feasible : Feasible c10_25 (1/10) := by
  refine ⟨(1 / 10), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 5, 6, 7, 8, 9, 15, 17] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)

def c10_26 : List ℕ := [1, 2, 3, 5, 6, 7, 8, 9, 15, 21]
theorem c10_26_feasible : Feasible c10_26 (1/10) := by
  refine ⟨(1 / 10), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 5, 6, 7, 8, 9, 15, 21] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)

def c10_27 : List ℕ := [1, 2, 3, 5, 6, 7, 8, 9, 15, 34]
theorem c10_27_feasible : Feasible c10_27 (1/10) := by
  refine ⟨(1 / 10), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 5, 6, 7, 8, 9, 15, 34] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)

def c10_28 : List ℕ := [1, 2, 3, 5, 6, 7, 8, 9, 15, 51]
theorem c10_28_feasible : Feasible c10_28 (1/10) := by
  refine ⟨(14 / 59), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 5, 6, 7, 8, 9, 15, 51] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 12) (by norm_num) (by norm_num) (by norm_num)

def c10_29 : List ℕ := [1, 2, 3, 5, 6, 7, 8, 9, 22, 34]
theorem c10_29_feasible : Feasible c10_29 (1/10) := by
  refine ⟨(15 / 56), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 5, 6, 7, 8, 9, 22, 34] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 9) (by norm_num) (by norm_num) (by norm_num)

def c10_30 : List ℕ := [1, 2, 3, 5, 6, 7, 8, 9, 26, 34]
theorem c10_30_feasible : Feasible c10_30 (1/10) := by
  refine ⟨(1 / 10), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 5, 6, 7, 8, 9, 26, 34] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)

def c10_31 : List ℕ := [1, 2, 3, 5, 6, 7, 8, 9, 26, 38]
theorem c10_31_feasible : Feasible c10_31 (1/10) := by
  refine ⟨(1 / 10), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 5, 6, 7, 8, 9, 26, 38] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)

def c10_32 : List ℕ := [1, 2, 3, 5, 6, 7, 8, 9, 26, 72]
theorem c10_32_feasible : Feasible c10_32 (1/10) := by
  refine ⟨(23 / 98), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 5, 6, 7, 8, 9, 26, 72] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 6) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 16) (by norm_num) (by norm_num) (by norm_num)

def c10_33 : List ℕ := [1, 2, 3, 5, 6, 7, 8, 9, 34, 37]
theorem c10_33_feasible : Feasible c10_33 (1/10) := by
  refine ⟨(1 / 10), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 5, 6, 7, 8, 9, 34, 37] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)

def c10_34 : List ℕ := [1, 2, 3, 5, 6, 7, 8, 9, 34, 52]
theorem c10_34_feasible : Feasible c10_34 (1/10) := by
  refine ⟨(16 / 59), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 5, 6, 7, 8, 9, 34, 52] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 9) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 14) (by norm_num) (by norm_num) (by norm_num)

def c10_35 : List ℕ := [1, 2, 3, 5, 7, 8, 9, 11, 12, 13]
theorem c10_35_feasible : Feasible c10_35 (1/10) := by
  refine ⟨(5 / 19), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 5, 7, 8, 9, 11, 12, 13] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)

def c10_36 : List ℕ := [1, 2, 3, 5, 7, 8, 11, 13, 18, 19]
theorem c10_36_feasible : Feasible c10_36 (1/10) := by
  refine ⟨(5 / 29), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 5, 7, 8, 11, 13, 18, 19] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)

def c10_37 : List ℕ := [1, 2, 3, 5, 7, 8, 17, 18, 19, 22]
theorem c10_37_feasible : Feasible c10_37 (1/10) := by
  refine ⟨(1 / 10), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 5, 7, 8, 17, 18, 19, 22] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)

def c10_38 : List ℕ := [1, 2, 3, 5, 7, 8, 17, 18, 19, 26]
theorem c10_38_feasible : Feasible c10_38 (1/10) := by
  refine ⟨(1 / 10), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 5, 7, 8, 17, 18, 19, 26] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)

def c10_39 : List ℕ := [1, 2, 3, 5, 7, 8, 17, 18, 19, 48]
theorem c10_39_feasible : Feasible c10_39 (1/10) := by
  refine ⟨(18 / 67), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 5, 7, 8, 17, 18, 19, 48] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 4) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 4) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 12) (by norm_num) (by norm_num) (by norm_num)

def c10_40 : List ℕ := [1, 2, 3, 7, 8, 9, 10, 11, 12, 13]
theorem c10_40_feasible : Feasible c10_40 (1/10) := by
  refine ⟨(4 / 19), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 7, 8, 9, 10, 11, 12, 13] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)

def c10_41 : List ℕ := [1, 2, 3, 8, 9, 10, 11, 12, 13, 14]
theorem c10_41_feasible : Feasible c10_41 (1/10) := by
  refine ⟨(5 / 19), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 8, 9, 10, 11, 12, 13, 14] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)

def c10_42 : List ℕ := [1, 3, 4, 5, 6, 7, 8, 9, 11, 17]
theorem c10_42_feasible : Feasible c10_42 (1/10) := by
  refine ⟨(13 / 28), ?_⟩
  intro d hd
  change d ∈ [1, 3, 4, 5, 6, 7, 8, 9, 11, 17] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 4) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 7) (by norm_num) (by norm_num) (by norm_num)

def c10_43 : List ℕ := [1, 3, 4, 5, 6, 7, 8, 9, 13, 17]
theorem c10_43_feasible : Feasible c10_43 (1/10) := by
  refine ⟨(1 / 10), ?_⟩
  intro d hd
  change d ∈ [1, 3, 4, 5, 6, 7, 8, 9, 13, 17] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)

def c10_44 : List ℕ := [1, 3, 4, 5, 6, 7, 8, 9, 13, 19]
theorem c10_44_feasible : Feasible c10_44 (1/10) := by
  refine ⟨(1 / 10), ?_⟩
  intro d hd
  change d ∈ [1, 3, 4, 5, 6, 7, 8, 9, 13, 19] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)

def c10_45 : List ℕ := [1, 3, 4, 5, 6, 7, 8, 9, 13, 36]
theorem c10_45_feasible : Feasible c10_45 (1/10) := by
  refine ⟨(23 / 49), ?_⟩
  intro d hd
  change d ∈ [1, 3, 4, 5, 6, 7, 8, 9, 13, 36] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 4) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 6) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 16) (by norm_num) (by norm_num) (by norm_num)

def c10_46 : List ℕ := [1, 3, 4, 5, 6, 7, 9, 11, 16, 17]
theorem c10_46_feasible : Feasible c10_46 (1/10) := by
  refine ⟨(13 / 28), ?_⟩
  intro d hd
  change d ∈ [1, 3, 4, 5, 6, 7, 9, 11, 16, 17] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 4) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 7) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 7) (by norm_num) (by norm_num) (by norm_num)

def c10_47 : List ℕ := [1, 3, 4, 5, 6, 7, 9, 13, 16, 19]
theorem c10_47_feasible : Feasible c10_47 (1/10) := by
  refine ⟨(1 / 10), ?_⟩
  intro d hd
  change d ∈ [1, 3, 4, 5, 6, 7, 9, 13, 16, 19] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)

def c10_48 : List ℕ := [1, 3, 4, 5, 6, 7, 9, 13, 19, 24]
theorem c10_48_feasible : Feasible c10_48 (1/10) := by
  refine ⟨(1 / 10), ?_⟩
  intro d hd
  change d ∈ [1, 3, 4, 5, 6, 7, 9, 13, 19, 24] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)

def c10_49 : List ℕ := [1, 3, 4, 5, 6, 7, 9, 13, 19, 32]
theorem c10_49_feasible : Feasible c10_49 (1/10) := by
  refine ⟨(5 / 39), ?_⟩
  intro d hd
  change d ∈ [1, 3, 4, 5, 6, 7, 9, 13, 19, 32] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 4) (by norm_num) (by norm_num) (by norm_num)

def c10_50 : List ℕ := [1, 3, 4, 5, 7, 8, 9, 12, 13, 17]
theorem c10_50_feasible : Feasible c10_50 (1/10) := by
  refine ⟨(1 / 10), ?_⟩
  intro d hd
  change d ∈ [1, 3, 4, 5, 7, 8, 9, 12, 13, 17] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)

def c10_51 : List ℕ := [1, 3, 4, 5, 7, 8, 9, 13, 17, 18]
theorem c10_51_feasible : Feasible c10_51 (1/10) := by
  refine ⟨(1 / 10), ?_⟩
  intro d hd
  change d ∈ [1, 3, 4, 5, 7, 8, 9, 13, 17, 18] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)

def c10_52 : List ℕ := [1, 3, 4, 5, 7, 8, 11, 13, 18, 19]
theorem c10_52_feasible : Feasible c10_52 (1/10) := by
  refine ⟨(5 / 29), ?_⟩
  intro d hd
  change d ∈ [1, 3, 4, 5, 7, 8, 11, 13, 18, 19] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)

def c10_53 : List ℕ := [1, 3, 4, 5, 7, 8, 11, 15, 18, 19]
theorem c10_53_feasible : Feasible c10_53 (1/10) := by
  refine ⟨(5 / 29), ?_⟩
  intro d hd
  change d ∈ [1, 3, 4, 5, 7, 8, 11, 15, 18, 19] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)

def c10_54 : List ℕ := [1, 3, 4, 5, 7, 8, 11, 18, 19, 28]
theorem c10_54_feasible : Feasible c10_54 (1/10) := by
  refine ⟨(22 / 47), ?_⟩
  intro d hd
  change d ∈ [1, 3, 4, 5, 7, 8, 11, 18, 19, 28] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 8) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 8) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 13) (by norm_num) (by norm_num) (by norm_num)

def c10_55 : List ℕ := [1, 3, 4, 5, 7, 8, 11, 18, 19, 30]
theorem c10_55_feasible : Feasible c10_55 (1/10) := by
  refine ⟨(5 / 29), ?_⟩
  intro d hd
  change d ∈ [1, 3, 4, 5, 7, 8, 11, 18, 19, 30] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 5) (by norm_num) (by norm_num) (by norm_num)

def c10_56 : List ℕ := [1, 3, 4, 5, 7, 8, 13, 17, 18, 20]
theorem c10_56_feasible : Feasible c10_56 (1/10) := by
  refine ⟨(2 / 19), ?_⟩
  intro d hd
  change d ∈ [1, 3, 4, 5, 7, 8, 13, 17, 18, 20] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)

def c10_57 : List ℕ := [1, 3, 4, 5, 7, 9, 13, 17, 19, 24]
theorem c10_57_feasible : Feasible c10_57 (1/10) := by
  refine ⟨(1 / 10), ?_⟩
  intro d hd
  change d ∈ [1, 3, 4, 5, 7, 9, 13, 17, 19, 24] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)

def c10_58 : List ℕ := [1, 3, 4, 5, 7, 9, 19, 24, 28, 29]
theorem c10_58_feasible : Feasible c10_58 (1/10) := by
  refine ⟨(22 / 47), ?_⟩
  intro d hd
  change d ∈ [1, 3, 4, 5, 7, 9, 19, 24, 28, 29] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 4) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 8) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 11) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 13) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 13) (by norm_num) (by norm_num) (by norm_num)

def c10_59 : List ℕ := [1, 3, 5, 6, 7, 8, 11, 13, 19, 27]
theorem c10_59_feasible : Feasible c10_59 (1/10) := by
  refine ⟨(1 / 10), ?_⟩
  intro d hd
  change d ∈ [1, 3, 5, 6, 7, 8, 11, 13, 19, 27] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)

def c10_60 : List ℕ := [1, 4, 5, 6, 7, 8, 9, 13, 14, 19]
theorem c10_60_feasible : Feasible c10_60 (1/10) := by
  refine ⟨(1 / 10), ?_⟩
  intro d hd
  change d ∈ [1, 4, 5, 6, 7, 8, 9, 13, 14, 19] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)

def c10_61 : List ℕ := [1, 4, 5, 6, 7, 8, 9, 13, 17, 22]
theorem c10_61_feasible : Feasible c10_61 (1/10) := by
  refine ⟨(14 / 39), ?_⟩
  intro d hd
  change d ∈ [1, 4, 5, 6, 7, 8, 9, 13, 17, 22] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 4) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 6) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 7) (by norm_num) (by norm_num) (by norm_num)

def c10_62 : List ℕ := [1, 4, 5, 6, 7, 8, 9, 13, 17, 25]
theorem c10_62_feasible : Feasible c10_62 (1/10) := by
  refine ⟨(6 / 19), ?_⟩
  intro d hd
  change d ∈ [1, 4, 5, 6, 7, 8, 9, 13, 17, 25] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 4) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 7) (by norm_num) (by norm_num) (by norm_num)

def c10_63 : List ℕ := [1, 4, 5, 6, 7, 9, 10, 11, 16, 17]
theorem c10_63_feasible : Feasible c10_63 (1/10) := by
  refine ⟨(13 / 28), ?_⟩
  intro d hd
  change d ∈ [1, 4, 5, 6, 7, 9, 10, 11, 16, 17] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 4) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 4) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 7) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 7) (by norm_num) (by norm_num) (by norm_num)

def c10_64 : List ℕ := [1, 4, 5, 6, 7, 9, 11, 13, 16, 17]
theorem c10_64_feasible : Feasible c10_64 (1/10) := by
  refine ⟨(1 / 10), ?_⟩
  intro d hd
  change d ∈ [1, 4, 5, 6, 7, 9, 11, 13, 16, 17] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)

def c10_65 : List ℕ := [1, 4, 5, 6, 7, 9, 13, 14, 16, 19]
theorem c10_65_feasible : Feasible c10_65 (1/10) := by
  refine ⟨(1 / 10), ?_⟩
  intro d hd
  change d ∈ [1, 4, 5, 6, 7, 9, 13, 14, 16, 19] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)

def c10_66 : List ℕ := [1, 4, 5, 6, 7, 9, 13, 14, 19, 24]
theorem c10_66_feasible : Feasible c10_66 (1/10) := by
  refine ⟨(1 / 10), ?_⟩
  intro d hd
  change d ∈ [1, 4, 5, 6, 7, 9, 13, 14, 19, 24] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)

def c10_67 : List ℕ := [1, 4, 5, 6, 7, 9, 13, 14, 19, 32]
theorem c10_67_feasible : Feasible c10_67 (1/10) := by
  refine ⟨(5 / 39), ?_⟩
  intro d hd
  change d ∈ [1, 4, 5, 6, 7, 9, 13, 14, 19, 32] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 4) (by norm_num) (by norm_num) (by norm_num)

def c10_68 : List ℕ := [1, 4, 5, 6, 7, 9, 13, 16, 17, 22]
theorem c10_68_feasible : Feasible c10_68 (1/10) := by
  refine ⟨(7 / 19), ?_⟩
  intro d hd
  change d ∈ [1, 4, 5, 6, 7, 9, 13, 16, 17, 22] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 4) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 6) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 8) (by norm_num) (by norm_num) (by norm_num)

def c10_69 : List ℕ := [1, 4, 6, 7, 9, 10, 11, 13, 16, 17]
theorem c10_69_feasible : Feasible c10_69 (1/10) := by
  refine ⟨(4 / 19), ?_⟩
  intro d hd
  change d ∈ [1, 4, 6, 7, 9, 10, 11, 13, 16, 17] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)

def c10_70 : List ℕ := [1, 5, 6, 7, 8, 9, 13, 15, 17, 25]
theorem c10_70_feasible : Feasible c10_70 (1/10) := by
  refine ⟨(6 / 19), ?_⟩
  intro d hd
  change d ∈ [1, 5, 6, 7, 8, 9, 13, 15, 17, 25] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 4) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 4) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 7) (by norm_num) (by norm_num) (by norm_num)

def c10_71 : List ℕ := [1, 5, 6, 7, 8, 11, 13, 14, 19, 27]
theorem c10_71_feasible : Feasible c10_71 (1/10) := by
  refine ⟨(1 / 10), ?_⟩
  intro d hd
  change d ∈ [1, 5, 6, 7, 8, 11, 13, 14, 19, 27] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)

def c10_72 : List ℕ := [1, 5, 6, 7, 8, 11, 13, 17, 19, 27]
theorem c10_72_feasible : Feasible c10_72 (1/10) := by
  refine ⟨(1 / 10), ?_⟩
  intro d hd
  change d ∈ [1, 5, 6, 7, 8, 11, 13, 17, 19, 27] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)

def c10_74 : List ℕ := [1, 5, 6, 7, 8, 11, 13, 19, 27, 34]
theorem c10_74_feasible : Feasible c10_74 (1/10) := by
  refine ⟨(1 / 10), ?_⟩
  intro d hd
  change d ∈ [1, 5, 6, 7, 8, 11, 13, 19, 27, 34] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)

def c10_75 : List ℕ := [1, 5, 6, 8, 9, 11, 13, 14, 19, 27]
theorem c10_75_feasible : Feasible c10_75 (1/10) := by
  refine ⟨(1 / 10), ?_⟩
  intro d hd
  change d ∈ [1, 5, 6, 8, 9, 11, 13, 14, 19, 27] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)

def c10_76 : List ℕ := [1, 5, 6, 8, 11, 13, 14, 16, 19, 27]
theorem c10_76_feasible : Feasible c10_76 (1/10) := by
  refine ⟨(1 / 10), ?_⟩
  intro d hd
  change d ∈ [1, 5, 6, 8, 11, 13, 14, 16, 19, 27] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)

def c10_77 : List ℕ := [1, 5, 6, 8, 11, 13, 14, 19, 25, 27]
theorem c10_77_feasible : Feasible c10_77 (1/10) := by
  refine ⟨(17 / 39), ?_⟩
  intro d hd
  change d ∈ [1, 5, 6, 8, 11, 13, 14, 19, 25, 27] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 4) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 6) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 8) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 10) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 11) (by norm_num) (by norm_num) (by norm_num)

def c10_78 : List ℕ := [1, 5, 6, 8, 11, 13, 14, 19, 27, 32]
theorem c10_78_feasible : Feasible c10_78 (1/10) := by
  refine ⟨(26 / 59), ?_⟩
  intro d hd
  change d ∈ [1, 5, 6, 8, 11, 13, 14, 19, 27, 32] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 4) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 6) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 8) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 11) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 14) (by norm_num) (by norm_num) (by norm_num)

def c10_79 : List ℕ := [1, 6, 8, 9, 10, 11, 13, 14, 19, 29]
theorem c10_79_feasible : Feasible c10_79 (1/10) := by
  refine ⟨(23 / 48), ?_⟩
  intro d hd
  change d ∈ [1, 6, 8, 9, 10, 11, 13, 14, 19, 29] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 4) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 4) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 6) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 6) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 9) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 13) (by norm_num) (by norm_num) (by norm_num)

def c10_80 : List ℕ := [2, 3, 4, 5, 7, 9, 11, 13, 16, 18]
theorem c10_80_feasible : Feasible c10_80 (1/10) := by
  refine ⟨(2 / 29), ?_⟩
  intro d hd
  change d ∈ [2, 3, 4, 5, 7, 9, 11, 13, 16, 18] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)

def c10_81 : List ℕ := [2, 3, 5, 6, 8, 9, 11, 14, 17, 38]
theorem c10_81_feasible : Feasible c10_81 (1/10) := by
  refine ⟨(4 / 49), ?_⟩
  intro d hd
  change d ∈ [2, 3, 5, 6, 8, 9, 11, 14, 17, 38] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)

def c10_82 : List ℕ := [2, 3, 5, 7, 8, 9, 11, 13, 15, 18]
theorem c10_82_feasible : Feasible c10_82 (1/10) := by
  refine ⟨(5 / 29), ?_⟩
  intro d hd
  change d ∈ [2, 3, 5, 7, 8, 9, 11, 13, 15, 18] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)

def c10_83 : List ℕ := [2, 3, 5, 7, 8, 10, 11, 13, 15, 18]
theorem c10_83_feasible : Feasible c10_83 (1/10) := by
  refine ⟨(5 / 29), ?_⟩
  intro d hd
  change d ∈ [2, 3, 5, 7, 8, 10, 11, 13, 15, 18] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)

def c10_84 : List ℕ := [2, 3, 5, 7, 8, 11, 13, 15, 18, 19]
theorem c10_84_feasible : Feasible c10_84 (1/10) := by
  refine ⟨(5 / 29), ?_⟩
  intro d hd
  change d ∈ [2, 3, 5, 7, 8, 11, 13, 15, 18, 19] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)

def c10_85 : List ℕ := [2, 3, 5, 7, 8, 11, 13, 15, 18, 20]
theorem c10_85_feasible : Feasible c10_85 (1/10) := by
  refine ⟨(2 / 19), ?_⟩
  intro d hd
  change d ∈ [2, 3, 5, 7, 8, 11, 13, 15, 18, 20] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)

def c10_86 : List ℕ := [2, 3, 5, 7, 8, 11, 13, 15, 18, 29]
theorem c10_86_feasible : Feasible c10_86 (1/10) := by
  refine ⟨(1 / 10), ?_⟩
  intro d hd
  change d ∈ [2, 3, 5, 7, 8, 11, 13, 15, 18, 29] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)

def c10_87 : List ℕ := [2, 3, 5, 7, 8, 11, 13, 16, 18, 19]
theorem c10_87_feasible : Feasible c10_87 (1/10) := by
  refine ⟨(2 / 29), ?_⟩
  intro d hd
  change d ∈ [2, 3, 5, 7, 8, 11, 13, 16, 18, 19] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)

def c10_88 : List ℕ := [2, 5, 6, 7, 8, 11, 13, 17, 19, 45]
theorem c10_88_feasible : Feasible c10_88 (1/10) := by
  refine ⟨(2 / 29), ?_⟩
  intro d hd
  change d ∈ [2, 5, 6, 7, 8, 11, 13, 17, 19, 45] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)

def c10_89 : List ℕ := [2, 5, 6, 8, 9, 11, 13, 14, 17, 19]
theorem c10_89_feasible : Feasible c10_89 (1/10) := by
  refine ⟨(1 / 10), ?_⟩
  intro d hd
  change d ∈ [2, 5, 6, 8, 9, 11, 13, 14, 17, 19] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)

def c10_90 : List ℕ := [2, 5, 6, 8, 9, 11, 13, 14, 17, 38]
theorem c10_90_feasible : Feasible c10_90 (1/10) := by
  refine ⟨(1 / 10), ?_⟩
  intro d hd
  change d ∈ [2, 5, 6, 8, 9, 11, 13, 14, 17, 38] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)

def c10_91 : List ℕ := [2, 5, 6, 8, 11, 13, 14, 16, 19, 27]
theorem c10_91_feasible : Feasible c10_91 (1/10) := by
  refine ⟨(1 / 10), ?_⟩
  intro d hd
  change d ∈ [2, 5, 6, 8, 11, 13, 14, 16, 19, 27] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)

def c10_93 : List ℕ := [2, 6, 8, 10, 12, 13, 14, 15, 16, 18]
theorem c10_93_feasible : Feasible c10_93 (1/10) := by
  refine ⟨(1 / 20), ?_⟩
  intro d hd
  change d ∈ [2, 6, 8, 10, 12, 13, 14, 15, 16, 18] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)

def excluded10 : List (List ℕ) := [c10_1, c10_2, c10_3, c10_4, c10_5, c10_6, c10_7, c10_8, c10_9, c10_10, c10_12, c10_13, c10_14, c10_15, c10_16, c10_17, c10_18, c10_19, c10_20, c10_21, c10_22, c10_23, c10_24, c10_25, c10_26, c10_27, c10_28, c10_29, c10_30, c10_31, c10_32, c10_33, c10_34, c10_35, c10_36, c10_37, c10_38, c10_39, c10_40, c10_41, c10_42, c10_43, c10_44, c10_45, c10_46, c10_47, c10_48, c10_49, c10_50, c10_51, c10_52, c10_53, c10_54, c10_55, c10_56, c10_57, c10_58, c10_59, c10_60, c10_61, c10_62, c10_63, c10_64, c10_65, c10_66, c10_67, c10_68, c10_69, c10_70, c10_71, c10_72, c10_74, c10_75, c10_76, c10_77, c10_78, c10_79, c10_80, c10_81, c10_82, c10_83, c10_84, c10_85, c10_86, c10_87, c10_88, c10_89, c10_90, c10_91, c10_93]

theorem excluded10_all : ∀ v ∈ excluded10, Feasible v (1/10) := by
  intro v hv
  simp only [excluded10, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c10_1_feasible
  · exact c10_2_feasible
  · exact c10_3_feasible
  · exact c10_4_feasible
  · exact c10_5_feasible
  · exact c10_6_feasible
  · exact c10_7_feasible
  · exact c10_8_feasible
  · exact c10_9_feasible
  · exact c10_10_feasible
  · exact c10_12_feasible
  · exact c10_13_feasible
  · exact c10_14_feasible
  · exact c10_15_feasible
  · exact c10_16_feasible
  · exact c10_17_feasible
  · exact c10_18_feasible
  · exact c10_19_feasible
  · exact c10_20_feasible
  · exact c10_21_feasible
  · exact c10_22_feasible
  · exact c10_23_feasible
  · exact c10_24_feasible
  · exact c10_25_feasible
  · exact c10_26_feasible
  · exact c10_27_feasible
  · exact c10_28_feasible
  · exact c10_29_feasible
  · exact c10_30_feasible
  · exact c10_31_feasible
  · exact c10_32_feasible
  · exact c10_33_feasible
  · exact c10_34_feasible
  · exact c10_35_feasible
  · exact c10_36_feasible
  · exact c10_37_feasible
  · exact c10_38_feasible
  · exact c10_39_feasible
  · exact c10_40_feasible
  · exact c10_41_feasible
  · exact c10_42_feasible
  · exact c10_43_feasible
  · exact c10_44_feasible
  · exact c10_45_feasible
  · exact c10_46_feasible
  · exact c10_47_feasible
  · exact c10_48_feasible
  · exact c10_49_feasible
  · exact c10_50_feasible
  · exact c10_51_feasible
  · exact c10_52_feasible
  · exact c10_53_feasible
  · exact c10_54_feasible
  · exact c10_55_feasible
  · exact c10_56_feasible
  · exact c10_57_feasible
  · exact c10_58_feasible
  · exact c10_59_feasible
  · exact c10_60_feasible
  · exact c10_61_feasible
  · exact c10_62_feasible
  · exact c10_63_feasible
  · exact c10_64_feasible
  · exact c10_65_feasible
  · exact c10_66_feasible
  · exact c10_67_feasible
  · exact c10_68_feasible
  · exact c10_69_feasible
  · exact c10_70_feasible
  · exact c10_71_feasible
  · exact c10_72_feasible
  · exact c10_74_feasible
  · exact c10_75_feasible
  · exact c10_76_feasible
  · exact c10_77_feasible
  · exact c10_78_feasible
  · exact c10_79_feasible
  · exact c10_80_feasible
  · exact c10_81_feasible
  · exact c10_82_feasible
  · exact c10_83_feasible
  · exact c10_84_feasible
  · exact c10_85_feasible
  · exact c10_86_feasible
  · exact c10_87_feasible
  · exact c10_88_feasible
  · exact c10_89_feasible
  · exact c10_90_feasible
  · exact c10_91_feasible
  · exact c10_93_feasible

theorem sporadic10_not_feasible : ∀ v ∈ sporadic10, ¬ Feasible v (1/10) := by
  intro v hv
  simp only [sporadic10, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl
  · intro h
    have hle := v10_1_exact.2 h
    norm_num at hle
  · intro h
    have hle := v10_2_exact.2 h
    norm_num at hle
  · intro h
    have hle := v10_3_exact.2 h
    norm_num at hle

def recovered10 := sporadic10 ++ excluded10
theorem recovered10_count : recovered10.length = 93 := by decide
theorem recovered10_nodup : recovered10.Nodup := by decide
theorem excluded10_count : excluded10.length = 90 := by decide

theorem recovered10_classification (v : List ℕ) (hv : v ∈ recovered10) :
    (¬ Feasible v (1/10)) ↔ v ∈ sporadic10 := by
  constructor
  · intro h
    change v ∈ sporadic10 ++ excluded10 at hv
    rcases List.mem_append.mp hv with hs | he
    · exact hs
    · exact False.elim (h (excluded10_all v he))
  · exact sporadic10_not_feasible v

end LonelyRunner
