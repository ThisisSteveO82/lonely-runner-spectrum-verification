import LonelyRunner.Arithmetic

/-! Finite recovered-direction census only. Witnesses are checked over all integers. -/
namespace LonelyRunner
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def c9_2 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 9, 24]
theorem c9_2_feasible : Feasible c9_2 (1/9) := by
  refine ⟨(10 / 27), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 4, 5, 6, 7, 9, 24] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 8) (by norm_num) (by norm_num) (by norm_num)

def c9_3 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 16, 17]
theorem c9_3_feasible : Feasible c9_3 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 4, 5, 6, 7, 16, 17] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)

def c9_4 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 16, 18]
theorem c9_4_feasible : Feasible c9_4 (1/9) := by
  refine ⟨(2 / 17), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 4, 5, 6, 7, 16, 18] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)

def c9_5 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 16, 26]
theorem c9_5_feasible : Feasible c9_5 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 4, 5, 6, 7, 16, 26] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)

def c9_6 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 16, 35]
theorem c9_6_feasible : Feasible c9_6 (1/9) := by
  refine ⟨(2 / 17), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 4, 5, 6, 7, 16, 35] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 4) (by norm_num) (by norm_num) (by norm_num)

def c9_7 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 17, 24]
theorem c9_7_feasible : Feasible c9_7 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 4, 5, 6, 7, 17, 24] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)

def c9_8 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 24, 26]
theorem c9_8_feasible : Feasible c9_8 (1/9) := by
  refine ⟨(3 / 25), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 4, 5, 6, 7, 24, 26] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)

def c9_9 : List ℕ := [1, 2, 3, 4, 5, 7, 8, 9, 12]
theorem c9_9_feasible : Feasible c9_9 (1/9) := by
  refine ⟨(3 / 17), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 4, 5, 7, 8, 9, 12] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)

def c9_10 : List ℕ := [1, 2, 3, 4, 5, 7, 8, 10, 12]
theorem c9_10_feasible : Feasible c9_10 (1/9) := by
  refine ⟨(3 / 17), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 4, 5, 7, 8, 10, 12] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)

def c9_11 : List ℕ := [1, 2, 3, 4, 5, 7, 8, 11, 12]
theorem c9_11_feasible : Feasible c9_11 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 4, 5, 7, 8, 11, 12] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)

def c9_12 : List ℕ := [1, 2, 3, 4, 5, 7, 8, 12, 17]
theorem c9_12_feasible : Feasible c9_12 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 4, 5, 7, 8, 12, 17] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)

def c9_13 : List ℕ := [1, 2, 3, 4, 5, 7, 8, 12, 22]
theorem c9_13_feasible : Feasible c9_13 (1/9) := by
  refine ⟨(3 / 17), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 4, 5, 7, 8, 12, 22] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)

def c9_14 : List ℕ := [1, 2, 3, 4, 5, 7, 8, 12, 23]
theorem c9_14_feasible : Feasible c9_14 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 4, 5, 7, 8, 12, 23] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)

def c9_15 : List ℕ := [1, 2, 3, 4, 5, 7, 8, 12, 28]
theorem c9_15_feasible : Feasible c9_15 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 4, 5, 7, 8, 12, 28] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)

def c9_16 : List ℕ := [1, 2, 3, 4, 5, 7, 8, 12, 34]
theorem c9_16_feasible : Feasible c9_16 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 4, 5, 7, 8, 12, 34] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)

def c9_17 : List ℕ := [1, 2, 3, 4, 5, 7, 8, 12, 40]
theorem c9_17_feasible : Feasible c9_17 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 4, 5, 7, 8, 12, 40] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 4) (by norm_num) (by norm_num) (by norm_num)

def c9_19 : List ℕ := [1, 2, 3, 4, 5, 7, 8, 12, 51]
theorem c9_19_feasible : Feasible c9_19 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 4, 5, 7, 8, 12, 51] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 5) (by norm_num) (by norm_num) (by norm_num)

def c9_20 : List ℕ := [1, 2, 3, 4, 5, 7, 8, 12, 57]
theorem c9_20_feasible : Feasible c9_20 (1/9) := by
  refine ⟨(11 / 62), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 4, 5, 7, 8, 12, 57] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 10) (by norm_num) (by norm_num) (by norm_num)

def c9_21 : List ℕ := [1, 2, 3, 4, 5, 7, 8, 12, 62]
theorem c9_21_feasible : Feasible c9_21 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 4, 5, 7, 8, 12, 62] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 6) (by norm_num) (by norm_num) (by norm_num)

def c9_22 : List ℕ := [1, 2, 3, 4, 5, 7, 8, 12, 68]
theorem c9_22_feasible : Feasible c9_22 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 4, 5, 7, 8, 12, 68] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 7) (by norm_num) (by norm_num) (by norm_num)

def c9_23 : List ℕ := [1, 2, 3, 4, 5, 7, 8, 12, 79]
theorem c9_23_feasible : Feasible c9_23 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 4, 5, 7, 8, 12, 79] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 8) (by norm_num) (by norm_num) (by norm_num)

def c9_24 : List ℕ := [1, 2, 3, 4, 5, 7, 8, 12, 85]
theorem c9_24_feasible : Feasible c9_24 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 4, 5, 7, 8, 12, 85] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 9) (by norm_num) (by norm_num) (by norm_num)

def c9_25 : List ℕ := [1, 2, 3, 4, 5, 7, 8, 12, 96]
theorem c9_25_feasible : Feasible c9_25 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 4, 5, 7, 8, 12, 96] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 10) (by norm_num) (by norm_num) (by norm_num)

def c9_26 : List ℕ := [1, 2, 3, 4, 5, 7, 8, 12, 113]
theorem c9_26_feasible : Feasible c9_26 (1/9) := by
  refine ⟨(22 / 125), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 4, 5, 7, 8, 12, 113] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 19) (by norm_num) (by norm_num) (by norm_num)

def c9_27 : List ℕ := [1, 2, 3, 4, 5, 7, 8, 12, 130]
theorem c9_27_feasible : Feasible c9_27 (1/9) := by
  refine ⟨(25 / 142), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 4, 5, 7, 8, 12, 130] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 22) (by norm_num) (by norm_num) (by norm_num)

def c9_28 : List ℕ := [1, 2, 3, 4, 5, 7, 12, 16, 17]
theorem c9_28_feasible : Feasible c9_28 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 4, 5, 7, 12, 16, 17] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)

def c9_29 : List ℕ := [1, 2, 3, 4, 5, 7, 12, 17, 24]
theorem c9_29_feasible : Feasible c9_29 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 4, 5, 7, 12, 17, 24] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)

def c9_30 : List ℕ := [1, 2, 3, 4, 5, 7, 13, 17, 24]
theorem c9_30_feasible : Feasible c9_30 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 4, 5, 7, 13, 17, 24] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)

def c9_31 : List ℕ := [1, 2, 3, 4, 5, 7, 17, 19, 24]
theorem c9_31_feasible : Feasible c9_31 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 4, 5, 7, 17, 19, 24] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)

def c9_32 : List ℕ := [1, 2, 3, 4, 5, 7, 17, 24, 25]
theorem c9_32_feasible : Feasible c9_32 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 4, 5, 7, 17, 24, 25] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)

def c9_33 : List ℕ := [1, 2, 3, 4, 5, 7, 17, 24, 31]
theorem c9_33_feasible : Feasible c9_33 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 4, 5, 7, 17, 24, 31] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)

def c9_34 : List ℕ := [1, 2, 3, 4, 5, 7, 17, 24, 37]
theorem c9_34_feasible : Feasible c9_34 (1/9) := by
  refine ⟨(7 / 44), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 4, 5, 7, 17, 24, 37] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 5) (by norm_num) (by norm_num) (by norm_num)

def c9_35 : List ℕ := [1, 2, 3, 4, 5, 7, 17, 24, 44]
theorem c9_35_feasible : Feasible c9_35 (1/9) := by
  refine ⟨(11 / 68), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 4, 5, 7, 17, 24, 44] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 7) (by norm_num) (by norm_num) (by norm_num)

def c9_36 : List ℕ := [1, 2, 3, 4, 5, 7, 17, 24, 50]
theorem c9_36_feasible : Feasible c9_36 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 4, 5, 7, 17, 24, 50] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 5) (by norm_num) (by norm_num) (by norm_num)

def c9_37 : List ℕ := [1, 2, 3, 4, 5, 7, 17, 24, 56]
theorem c9_37_feasible : Feasible c9_37 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 4, 5, 7, 17, 24, 56] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 6) (by norm_num) (by norm_num) (by norm_num)

def c9_38 : List ℕ := [1, 2, 3, 5, 6, 7, 8, 9, 11]
theorem c9_38_feasible : Feasible c9_38 (1/9) := by
  refine ⟨(4 / 17), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 5, 6, 7, 8, 9, 11] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)

def c9_40 : List ℕ := [1, 2, 3, 5, 6, 7, 8, 11, 13]
theorem c9_40_feasible : Feasible c9_40 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 5, 6, 7, 8, 11, 13] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)

def c9_41 : List ℕ := [1, 2, 3, 5, 6, 7, 8, 13, 15]
theorem c9_41_feasible : Feasible c9_41 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 5, 6, 7, 8, 13, 15] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)

def c9_42 : List ℕ := [1, 2, 3, 5, 6, 7, 8, 13, 19]
theorem c9_42_feasible : Feasible c9_42 (1/9) := by
  refine ⟨(7 / 26), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 5, 6, 7, 8, 13, 19] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 5) (by norm_num) (by norm_num) (by norm_num)

def c9_43 : List ℕ := [1, 2, 3, 5, 6, 7, 8, 13, 30]
theorem c9_43_feasible : Feasible c9_43 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 5, 6, 7, 8, 13, 30] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)

def c9_44 : List ℕ := [1, 2, 3, 5, 6, 7, 8, 22, 30]
theorem c9_44_feasible : Feasible c9_44 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 5, 6, 7, 8, 22, 30] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)

def c9_45 : List ℕ := [1, 2, 3, 5, 6, 7, 8, 22, 34]
theorem c9_45_feasible : Feasible c9_45 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 5, 6, 7, 8, 22, 34] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)

def c9_46 : List ℕ := [1, 2, 3, 5, 6, 7, 8, 22, 64]
theorem c9_46_feasible : Feasible c9_46 (1/9) := by
  refine ⟨(10 / 43), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 5, 6, 7, 8, 22, 64] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 14) (by norm_num) (by norm_num) (by norm_num)

def c9_47 : List ℕ := [1, 2, 3, 5, 6, 7, 8, 30, 31]
theorem c9_47_feasible : Feasible c9_47 (1/9) := by
  refine ⟨(14 / 61), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 5, 6, 7, 8, 30, 31] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 6) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 7) (by norm_num) (by norm_num) (by norm_num)

def c9_48 : List ℕ := [1, 2, 3, 5, 7, 8, 9, 11, 12]
theorem c9_48_feasible : Feasible c9_48 (1/9) := by
  refine ⟨(4 / 17), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 5, 7, 8, 9, 11, 12] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)

def c9_49 : List ℕ := [1, 2, 3, 5, 7, 8, 11, 12, 13]
theorem c9_49_feasible : Feasible c9_49 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 5, 7, 8, 11, 12, 13] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)

def c9_51 : List ℕ := [1, 2, 3, 5, 7, 8, 11, 13, 24]
theorem c9_51_feasible : Feasible c9_51 (1/9) := by
  refine ⟨(6 / 35), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 5, 7, 8, 11, 13, 24] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 4) (by norm_num) (by norm_num) (by norm_num)

def c9_52 : List ℕ := [1, 2, 3, 5, 7, 8, 12, 22, 34]
theorem c9_52_feasible : Feasible c9_52 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 5, 7, 8, 12, 22, 34] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)

def c9_53 : List ℕ := [1, 2, 3, 5, 7, 8, 13, 17, 30]
theorem c9_53_feasible : Feasible c9_53 (1/9) := by
  refine ⟨(7 / 43), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 5, 7, 8, 13, 17, 30] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 4) (by norm_num) (by norm_num) (by norm_num)

def c9_54 : List ℕ := [1, 2, 3, 5, 7, 8, 13, 23, 30]
theorem c9_54_feasible : Feasible c9_54 (1/9) := by
  refine ⟨(7 / 43), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 5, 7, 8, 13, 23, 30] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 4) (by norm_num) (by norm_num) (by norm_num)

def c9_55 : List ℕ := [1, 2, 3, 5, 7, 8, 17, 18, 19]
theorem c9_55_feasible : Feasible c9_55 (1/9) := by
  refine ⟨(7 / 26), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 5, 7, 8, 17, 18, 19] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 4) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 4) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 5) (by norm_num) (by norm_num) (by norm_num)

def c9_56 : List ℕ := [1, 2, 3, 5, 7, 8, 17, 30, 31]
theorem c9_56_feasible : Feasible c9_56 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 5, 7, 8, 17, 30, 31] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)

def c9_57 : List ℕ := [1, 2, 3, 5, 7, 8, 23, 30, 31]
theorem c9_57_feasible : Feasible c9_57 (1/9) := by
  refine ⟨(14 / 61), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 5, 7, 8, 23, 30, 31] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 6) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 7) (by norm_num) (by norm_num) (by norm_num)

def c9_58 : List ℕ := [1, 2, 3, 6, 7, 8, 9, 10, 11]
theorem c9_58_feasible : Feasible c9_58 (1/9) := by
  refine ⟨(4 / 17), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 6, 7, 8, 9, 10, 11] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)

def c9_59 : List ℕ := [1, 2, 3, 7, 8, 9, 10, 11, 12]
theorem c9_59_feasible : Feasible c9_59 (1/9) := by
  refine ⟨(4 / 17), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 7, 8, 9, 10, 11, 12] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)

def c9_60 : List ℕ := [1, 2, 4, 5, 6, 7, 8, 13, 14]
theorem c9_60_feasible : Feasible c9_60 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 2, 4, 5, 6, 7, 8, 13, 14] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)

def c9_61 : List ℕ := [1, 2, 4, 5, 6, 8, 10, 14, 16]
theorem c9_61_feasible : Feasible c9_61 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 2, 4, 5, 6, 8, 10, 14, 16] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)

def c9_62 : List ℕ := [1, 2, 4, 5, 6, 8, 14, 16, 20]
theorem c9_62_feasible : Feasible c9_62 (1/9) := by
  refine ⟨(5 / 17), ?_⟩
  intro d hd
  change d ∈ [1, 2, 4, 5, 6, 8, 14, 16, 20] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 4) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 4) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 5) (by norm_num) (by norm_num) (by norm_num)

def c9_63 : List ℕ := [1, 2, 5, 6, 7, 8, 11, 13, 14]
theorem c9_63_feasible : Feasible c9_63 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 2, 5, 6, 7, 8, 11, 13, 14] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)

def c9_64 : List ℕ := [1, 2, 5, 6, 7, 8, 11, 13, 17]
theorem c9_64_feasible : Feasible c9_64 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 2, 5, 6, 7, 8, 11, 13, 17] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)

def c9_65 : List ℕ := [1, 2, 5, 6, 7, 8, 11, 13, 20]
theorem c9_65_feasible : Feasible c9_65 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 2, 5, 6, 7, 8, 11, 13, 20] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)

def c9_66 : List ℕ := [1, 2, 5, 6, 7, 8, 11, 13, 23]
theorem c9_66_feasible : Feasible c9_66 (1/9) := by
  refine ⟨(6 / 17), ?_⟩
  intro d hd
  change d ∈ [1, 2, 5, 6, 7, 8, 11, 13, 23] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 4) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 8) (by norm_num) (by norm_num) (by norm_num)

def c9_67 : List ℕ := [1, 2, 5, 6, 7, 8, 11, 13, 31]
theorem c9_67_feasible : Feasible c9_67 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 2, 5, 6, 7, 8, 11, 13, 31] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)

def c9_68 : List ℕ := [1, 2, 5, 6, 7, 8, 11, 13, 34]
theorem c9_68_feasible : Feasible c9_68 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 2, 5, 6, 7, 8, 11, 13, 34] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)

def c9_69 : List ℕ := [1, 2, 5, 6, 7, 8, 11, 13, 37]
theorem c9_69_feasible : Feasible c9_69 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 2, 5, 6, 7, 8, 11, 13, 37] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 4) (by norm_num) (by norm_num) (by norm_num)

def c9_70 : List ℕ := [1, 2, 5, 6, 7, 8, 11, 13, 48]
theorem c9_70_feasible : Feasible c9_70 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 2, 5, 6, 7, 8, 11, 13, 48] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 5) (by norm_num) (by norm_num) (by norm_num)

def c9_71 : List ℕ := [1, 2, 5, 6, 7, 8, 11, 13, 51]
theorem c9_71_feasible : Feasible c9_71 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 2, 5, 6, 7, 8, 11, 13, 51] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 5) (by norm_num) (by norm_num) (by norm_num)

def c9_73 : List ℕ := [1, 2, 5, 6, 7, 8, 11, 13, 65]
theorem c9_73_feasible : Feasible c9_73 (1/9) := by
  refine ⟨(25 / 71), ?_⟩
  intro d hd
  change d ∈ [1, 2, 5, 6, 7, 8, 11, 13, 65] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 4) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 22) (by norm_num) (by norm_num) (by norm_num)

def c9_74 : List ℕ := [1, 2, 5, 6, 7, 8, 11, 13, 68]
theorem c9_74_feasible : Feasible c9_74 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 2, 5, 6, 7, 8, 11, 13, 68] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 7) (by norm_num) (by norm_num) (by norm_num)

def c9_75 : List ℕ := [1, 2, 5, 6, 7, 8, 11, 13, 71]
theorem c9_75_feasible : Feasible c9_75 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 2, 5, 6, 7, 8, 11, 13, 71] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 7) (by norm_num) (by norm_num) (by norm_num)

def c9_76 : List ℕ := [1, 2, 5, 6, 7, 8, 11, 13, 85]
theorem c9_76_feasible : Feasible c9_76 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 2, 5, 6, 7, 8, 11, 13, 85] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 9) (by norm_num) (by norm_num) (by norm_num)

def c9_77 : List ℕ := [1, 2, 5, 6, 7, 8, 11, 13, 88]
theorem c9_77_feasible : Feasible c9_77 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 2, 5, 6, 7, 8, 11, 13, 88] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 9) (by norm_num) (by norm_num) (by norm_num)

def c9_78 : List ℕ := [1, 2, 5, 6, 7, 8, 11, 13, 102]
theorem c9_78_feasible : Feasible c9_78 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 2, 5, 6, 7, 8, 11, 13, 102] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 11) (by norm_num) (by norm_num) (by norm_num)

def c9_79 : List ℕ := [1, 2, 5, 6, 7, 8, 11, 13, 105]
theorem c9_79_feasible : Feasible c9_79 (1/9) := by
  refine ⟨(41 / 116), ?_⟩
  intro d hd
  change d ∈ [1, 2, 5, 6, 7, 8, 11, 13, 105] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 4) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 37) (by norm_num) (by norm_num) (by norm_num)

def c9_80 : List ℕ := [1, 2, 5, 6, 7, 8, 11, 13, 119]
theorem c9_80_feasible : Feasible c9_80 (1/9) := by
  refine ⟨(44 / 125), ?_⟩
  intro d hd
  change d ∈ [1, 2, 5, 6, 7, 8, 11, 13, 119] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 4) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 41) (by norm_num) (by norm_num) (by norm_num)

def c9_81 : List ℕ := [1, 2, 5, 6, 7, 8, 11, 13, 122]
theorem c9_81_feasible : Feasible c9_81 (1/9) := by
  refine ⟨(47 / 133), ?_⟩
  intro d hd
  change d ∈ [1, 2, 5, 6, 7, 8, 11, 13, 122] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 4) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 43) (by norm_num) (by norm_num) (by norm_num)

def c9_82 : List ℕ := [1, 2, 5, 6, 7, 8, 13, 14, 15]
theorem c9_82_feasible : Feasible c9_82 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 2, 5, 6, 7, 8, 13, 14, 15] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)

def c9_83 : List ℕ := [1, 2, 5, 6, 7, 8, 13, 14, 19]
theorem c9_83_feasible : Feasible c9_83 (1/9) := by
  refine ⟨(7 / 26), ?_⟩
  intro d hd
  change d ∈ [1, 2, 5, 6, 7, 8, 13, 14, 19] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 5) (by norm_num) (by norm_num) (by norm_num)

def c9_84 : List ℕ := [1, 2, 5, 6, 7, 8, 13, 14, 30]
theorem c9_84_feasible : Feasible c9_84 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 2, 5, 6, 7, 8, 13, 14, 30] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)

def c9_85 : List ℕ := [1, 2, 6, 7, 8, 9, 10, 11, 51]
theorem c9_85_feasible : Feasible c9_85 (1/9) := by
  refine ⟨(19 / 61), ?_⟩
  intro d hd
  change d ∈ [1, 2, 6, 7, 8, 9, 10, 11, 51] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 15) (by norm_num) (by norm_num) (by norm_num)

def c9_86 : List ℕ := [1, 2, 6, 7, 8, 10, 11, 13, 14]
theorem c9_86_feasible : Feasible c9_86 (1/9) := by
  refine ⟨(7 / 17), ?_⟩
  intro d hd
  change d ∈ [1, 2, 6, 7, 8, 10, 11, 13, 14] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 4) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 4) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 5) (by norm_num) (by norm_num) (by norm_num)

def c9_87 : List ℕ := [1, 2, 6, 7, 8, 10, 14, 22, 64]
theorem c9_87_feasible : Feasible c9_87 (1/9) := by
  refine ⟨(10 / 43), ?_⟩
  intro d hd
  change d ∈ [1, 2, 6, 7, 8, 10, 14, 22, 64] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 14) (by norm_num) (by norm_num) (by norm_num)

def c9_88 : List ℕ := [1, 3, 4, 5, 6, 7, 8, 11, 15]
theorem c9_88_feasible : Feasible c9_88 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 3, 4, 5, 6, 7, 8, 11, 15] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)

def c9_89 : List ℕ := [1, 3, 4, 5, 6, 7, 8, 11, 17]
theorem c9_89_feasible : Feasible c9_89 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 3, 4, 5, 6, 7, 8, 11, 17] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)

def c9_90 : List ℕ := [1, 3, 4, 5, 6, 7, 8, 11, 32]
theorem c9_90_feasible : Feasible c9_90 (1/9) := by
  refine ⟨(20 / 43), ?_⟩
  intro d hd
  change d ∈ [1, 3, 4, 5, 6, 7, 8, 11, 32] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 14) (by norm_num) (by norm_num) (by norm_num)

def c9_91 : List ℕ := [1, 3, 4, 5, 6, 7, 9, 11, 32]
theorem c9_91_feasible : Feasible c9_91 (1/9) := by
  refine ⟨(20 / 43), ?_⟩
  intro d hd
  change d ∈ [1, 3, 4, 5, 6, 7, 9, 11, 32] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 4) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 14) (by norm_num) (by norm_num) (by norm_num)

def c9_92 : List ℕ := [1, 3, 4, 5, 6, 7, 9, 15, 24]
theorem c9_92_feasible : Feasible c9_92 (1/9) := by
  refine ⟨(10 / 27), ?_⟩
  intro d hd
  change d ∈ [1, 3, 4, 5, 6, 7, 9, 15, 24] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 8) (by norm_num) (by norm_num) (by norm_num)

def c9_93 : List ℕ := [1, 3, 4, 5, 6, 7, 11, 16, 17]
theorem c9_93_feasible : Feasible c9_93 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 3, 4, 5, 6, 7, 11, 16, 17] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)

def c9_94 : List ℕ := [1, 3, 4, 5, 6, 7, 11, 17, 24]
theorem c9_94_feasible : Feasible c9_94 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 3, 4, 5, 6, 7, 11, 17, 24] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)

def c9_95 : List ℕ := [1, 3, 4, 5, 6, 7, 11, 17, 32]
theorem c9_95_feasible : Feasible c9_95 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 3, 4, 5, 6, 7, 11, 17, 32] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)

def c9_96 : List ℕ := [1, 3, 4, 5, 6, 7, 11, 17, 40]
theorem c9_96_feasible : Feasible c9_96 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 3, 4, 5, 6, 7, 11, 17, 40] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 4) (by norm_num) (by norm_num) (by norm_num)

def c9_97 : List ℕ := [1, 3, 4, 5, 6, 9, 14, 15, 24]
theorem c9_97_feasible : Feasible c9_97 (1/9) := by
  refine ⟨(5 / 18), ?_⟩
  intro d hd
  change d ∈ [1, 3, 4, 5, 6, 9, 14, 15, 24] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 4) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 6) (by norm_num) (by norm_num) (by norm_num)

def c9_98 : List ℕ := [1, 3, 4, 5, 7, 8, 11, 12, 15]
theorem c9_98_feasible : Feasible c9_98 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 3, 4, 5, 7, 8, 11, 12, 15] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)

def c9_99 : List ℕ := [1, 3, 4, 5, 7, 8, 11, 12, 17]
theorem c9_99_feasible : Feasible c9_99 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 3, 4, 5, 7, 8, 11, 12, 17] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)

def c9_100 : List ℕ := [1, 3, 4, 5, 7, 8, 11, 12, 32]
theorem c9_100_feasible : Feasible c9_100 (1/9) := by
  refine ⟨(20 / 43), ?_⟩
  intro d hd
  change d ∈ [1, 3, 4, 5, 7, 8, 11, 12, 32] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 14) (by norm_num) (by norm_num) (by norm_num)

def c9_101 : List ℕ := [1, 3, 4, 5, 7, 9, 11, 12, 32]
theorem c9_101_feasible : Feasible c9_101 (1/9) := by
  refine ⟨(20 / 43), ?_⟩
  intro d hd
  change d ∈ [1, 3, 4, 5, 7, 9, 11, 12, 32] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 4) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 14) (by norm_num) (by norm_num) (by norm_num)

def c9_102 : List ℕ := [1, 3, 4, 5, 7, 9, 13, 17, 24]
theorem c9_102_feasible : Feasible c9_102 (1/9) := by
  refine ⟨(10 / 27), ?_⟩
  intro d hd
  change d ∈ [1, 3, 4, 5, 7, 9, 13, 17, 24] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 4) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 6) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 8) (by norm_num) (by norm_num) (by norm_num)

def c9_103 : List ℕ := [1, 3, 4, 5, 7, 9, 17, 24, 56]
theorem c9_103_feasible : Feasible c9_103 (1/9) := by
  refine ⟨(10 / 27), ?_⟩
  intro d hd
  change d ∈ [1, 3, 4, 5, 7, 9, 17, 24, 56] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 6) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 8) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 20) (by norm_num) (by norm_num) (by norm_num)

def c9_104 : List ℕ := [1, 3, 4, 5, 7, 11, 12, 16, 17]
theorem c9_104_feasible : Feasible c9_104 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 3, 4, 5, 7, 11, 12, 16, 17] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)

def c9_105 : List ℕ := [1, 3, 4, 5, 7, 11, 12, 17, 24]
theorem c9_105_feasible : Feasible c9_105 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 3, 4, 5, 7, 11, 12, 17, 24] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)

def c9_106 : List ℕ := [1, 3, 4, 5, 7, 11, 12, 17, 32]
theorem c9_106_feasible : Feasible c9_106 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 3, 4, 5, 7, 11, 12, 17, 32] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)

def c9_107 : List ℕ := [1, 3, 4, 5, 7, 11, 12, 17, 40]
theorem c9_107_feasible : Feasible c9_107 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 3, 4, 5, 7, 11, 12, 17, 40] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 4) (by norm_num) (by norm_num) (by norm_num)

def c9_108 : List ℕ := [1, 3, 4, 5, 7, 11, 13, 17, 24]
theorem c9_108_feasible : Feasible c9_108 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 3, 4, 5, 7, 11, 13, 17, 24] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)

def c9_109 : List ℕ := [1, 3, 4, 5, 7, 11, 17, 19, 24]
theorem c9_109_feasible : Feasible c9_109 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 3, 4, 5, 7, 11, 17, 19, 24] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)

def c9_110 : List ℕ := [1, 3, 4, 5, 7, 11, 17, 24, 25]
theorem c9_110_feasible : Feasible c9_110 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 3, 4, 5, 7, 11, 17, 24, 25] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)

def c9_111 : List ℕ := [1, 3, 4, 5, 7, 11, 17, 24, 31]
theorem c9_111_feasible : Feasible c9_111 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 3, 4, 5, 7, 11, 17, 24, 31] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)

def c9_112 : List ℕ := [1, 3, 4, 5, 7, 11, 17, 24, 37]
theorem c9_112_feasible : Feasible c9_112 (1/9) := by
  refine ⟨(7 / 44), ?_⟩
  intro d hd
  change d ∈ [1, 3, 4, 5, 7, 11, 17, 24, 37] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 5) (by norm_num) (by norm_num) (by norm_num)

def c9_113 : List ℕ := [1, 3, 4, 5, 7, 11, 17, 24, 44]
theorem c9_113_feasible : Feasible c9_113 (1/9) := by
  refine ⟨(11 / 68), ?_⟩
  intro d hd
  change d ∈ [1, 3, 4, 5, 7, 11, 17, 24, 44] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 7) (by norm_num) (by norm_num) (by norm_num)

def c9_114 : List ℕ := [1, 3, 4, 5, 7, 11, 17, 24, 50]
theorem c9_114_feasible : Feasible c9_114 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 3, 4, 5, 7, 11, 17, 24, 50] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 5) (by norm_num) (by norm_num) (by norm_num)

def c9_115 : List ℕ := [1, 3, 4, 5, 7, 11, 17, 24, 56]
theorem c9_115_feasible : Feasible c9_115 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 3, 4, 5, 7, 11, 17, 24, 56] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 6) (by norm_num) (by norm_num) (by norm_num)

def c9_116 : List ℕ := [1, 3, 4, 5, 7, 11, 18, 25, 32]
theorem c9_116_feasible : Feasible c9_116 (1/9) := by
  refine ⟨(20 / 43), ?_⟩
  intro d hd
  change d ∈ [1, 3, 4, 5, 7, 11, 18, 25, 32] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 8) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 11) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 14) (by norm_num) (by norm_num) (by norm_num)

def c9_117 : List ℕ := [1, 3, 4, 5, 7, 13, 17, 20, 24]
theorem c9_117_feasible : Feasible c9_117 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 3, 4, 5, 7, 13, 17, 20, 24] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)

def c9_118 : List ℕ := [1, 3, 4, 5, 7, 17, 20, 24, 56]
theorem c9_118_feasible : Feasible c9_118 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 3, 4, 5, 7, 17, 20, 24, 56] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 6) (by norm_num) (by norm_num) (by norm_num)

def c9_119 : List ℕ := [1, 3, 4, 5, 7, 17, 24, 31, 56]
theorem c9_119_feasible : Feasible c9_119 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 3, 4, 5, 7, 17, 24, 31, 56] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 6) (by norm_num) (by norm_num) (by norm_num)

def c9_120 : List ℕ := [1, 3, 5, 6, 7, 8, 11, 13, 21]
theorem c9_120_feasible : Feasible c9_120 (1/9) := by
  refine ⟨(8 / 17), ?_⟩
  intro d hd
  change d ∈ [1, 3, 5, 6, 7, 8, 11, 13, 21] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 6) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 9) (by norm_num) (by norm_num) (by norm_num)

def c9_121 : List ℕ := [1, 3, 5, 6, 8, 9, 11, 17, 21]
theorem c9_121_feasible : Feasible c9_121 (1/9) := by
  refine ⟨(11 / 26), ?_⟩
  intro d hd
  change d ∈ [1, 3, 5, 6, 8, 9, 11, 17, 21] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 4) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 7) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 8) (by norm_num) (by norm_num) (by norm_num)

def c9_122 : List ℕ := [1, 4, 5, 6, 7, 8, 11, 13, 17]
theorem c9_122_feasible : Feasible c9_122 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 4, 5, 6, 7, 8, 11, 13, 17] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)

def c9_123 : List ℕ := [1, 4, 5, 6, 7, 8, 11, 13, 34]
theorem c9_123_feasible : Feasible c9_123 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 4, 5, 6, 7, 8, 11, 13, 34] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)

def c9_124 : List ℕ := [1, 4, 5, 6, 7, 8, 11, 13, 51]
theorem c9_124_feasible : Feasible c9_124 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 4, 5, 6, 7, 8, 11, 13, 51] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 5) (by norm_num) (by norm_num) (by norm_num)

def c9_125 : List ℕ := [1, 4, 5, 6, 7, 8, 11, 13, 68]
theorem c9_125_feasible : Feasible c9_125 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 4, 5, 6, 7, 8, 11, 13, 68] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 7) (by norm_num) (by norm_num) (by norm_num)

def c9_126 : List ℕ := [1, 4, 5, 6, 7, 8, 13, 31, 36]
theorem c9_126_feasible : Feasible c9_126 (1/9) := by
  refine ⟨(30 / 67), ?_⟩
  intro d hd
  change d ∈ [1, 4, 5, 6, 7, 8, 13, 31, 36] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 13) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 16) (by norm_num) (by norm_num) (by norm_num)

def c9_127 : List ℕ := [1, 4, 5, 6, 7, 10, 11, 16, 17]
theorem c9_127_feasible : Feasible c9_127 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 4, 5, 6, 7, 10, 11, 16, 17] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)

def c9_128 : List ℕ := [1, 4, 5, 6, 7, 10, 11, 17, 32]
theorem c9_128_feasible : Feasible c9_128 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 4, 5, 6, 7, 10, 11, 17, 32] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)

def c9_129 : List ℕ := [1, 4, 5, 6, 7, 11, 13, 16, 17]
theorem c9_129_feasible : Feasible c9_129 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 4, 5, 6, 7, 11, 13, 16, 17] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)

def c9_130 : List ℕ := [1, 4, 5, 6, 7, 11, 13, 17, 24]
theorem c9_130_feasible : Feasible c9_130 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 4, 5, 6, 7, 11, 13, 17, 24] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)

def c9_131 : List ℕ := [1, 4, 5, 6, 7, 11, 13, 17, 32]
theorem c9_131_feasible : Feasible c9_131 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 4, 5, 6, 7, 11, 13, 17, 32] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)

def c9_132 : List ℕ := [1, 4, 5, 6, 7, 11, 13, 17, 40]
theorem c9_132_feasible : Feasible c9_132 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 4, 5, 6, 7, 11, 13, 17, 40] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 4) (by norm_num) (by norm_num) (by norm_num)

def c9_133 : List ℕ := [1, 4, 5, 6, 7, 11, 13, 17, 48]
theorem c9_133_feasible : Feasible c9_133 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 4, 5, 6, 7, 11, 13, 17, 48] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 5) (by norm_num) (by norm_num) (by norm_num)

def c9_134 : List ℕ := [1, 4, 5, 6, 7, 11, 13, 17, 56]
theorem c9_134_feasible : Feasible c9_134 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 4, 5, 6, 7, 11, 13, 17, 56] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 6) (by norm_num) (by norm_num) (by norm_num)

def c9_135 : List ℕ := [1, 4, 5, 6, 7, 11, 13, 17, 64]
theorem c9_135_feasible : Feasible c9_135 (1/9) := by
  refine ⟨(9 / 71), ?_⟩
  intro d hd
  change d ∈ [1, 4, 5, 6, 7, 11, 13, 17, 64] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 8) (by norm_num) (by norm_num) (by norm_num)

def c9_136 : List ℕ := [1, 4, 5, 6, 7, 11, 16, 17, 20]
theorem c9_136_feasible : Feasible c9_136 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 4, 5, 6, 7, 11, 16, 17, 20] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)

def c9_137 : List ℕ := [1, 4, 5, 6, 7, 11, 16, 17, 23]
theorem c9_137_feasible : Feasible c9_137 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 4, 5, 6, 7, 11, 16, 17, 23] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)

def c9_138 : List ℕ := [1, 4, 5, 6, 7, 11, 16, 17, 33]
theorem c9_138_feasible : Feasible c9_138 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 4, 5, 6, 7, 11, 16, 17, 33] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)

def c9_139 : List ℕ := [1, 4, 5, 6, 7, 11, 16, 17, 46]
theorem c9_139_feasible : Feasible c9_139 (1/9) := by
  refine ⟨(16 / 53), ?_⟩
  intro d hd
  change d ∈ [1, 4, 5, 6, 7, 11, 16, 17, 46] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 4) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 13) (by norm_num) (by norm_num) (by norm_num)

def c9_140 : List ℕ := [1, 4, 5, 6, 7, 11, 16, 17, 56]
theorem c9_140_feasible : Feasible c9_140 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 4, 5, 6, 7, 11, 16, 17, 56] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 6) (by norm_num) (by norm_num) (by norm_num)

def c9_141 : List ℕ := [1, 4, 5, 6, 7, 11, 17, 23, 32]
theorem c9_141_feasible : Feasible c9_141 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 4, 5, 6, 7, 11, 17, 23, 32] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)

def c9_142 : List ℕ := [1, 4, 5, 6, 8, 9, 13, 14, 17]
theorem c9_142_feasible : Feasible c9_142 (1/9) := by
  refine ⟨(5 / 18), ?_⟩
  intro d hd
  change d ∈ [1, 4, 5, 6, 8, 9, 13, 14, 17] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 4) (by norm_num) (by norm_num) (by norm_num)

def c9_143 : List ℕ := [1, 4, 5, 6, 11, 14, 16, 17, 23]
theorem c9_143_feasible : Feasible c9_143 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 4, 5, 6, 11, 14, 16, 17, 23] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)

def c9_144 : List ℕ := [1, 5, 6, 7, 8, 11, 13, 14, 21]
theorem c9_144_feasible : Feasible c9_144 (1/9) := by
  refine ⟨(8 / 17), ?_⟩
  intro d hd
  change d ∈ [1, 5, 6, 7, 8, 11, 13, 14, 21] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 6) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 6) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 9) (by norm_num) (by norm_num) (by norm_num)

def c9_145 : List ℕ := [1, 5, 6, 7, 8, 11, 13, 15, 23]
theorem c9_145_feasible : Feasible c9_145 (1/9) := by
  refine ⟨(6 / 17), ?_⟩
  intro d hd
  change d ∈ [1, 5, 6, 7, 8, 11, 13, 15, 23] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 4) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 8) (by norm_num) (by norm_num) (by norm_num)

def c9_146 : List ℕ := [1, 5, 6, 7, 8, 11, 13, 17, 21]
theorem c9_146_feasible : Feasible c9_146 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 5, 6, 7, 8, 11, 13, 17, 21] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)

def c9_147 : List ℕ := [1, 5, 6, 7, 8, 11, 13, 17, 23]
theorem c9_147_feasible : Feasible c9_147 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 5, 6, 7, 8, 11, 13, 17, 23] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)

def c9_148 : List ℕ := [1, 5, 6, 7, 8, 11, 13, 17, 25]
theorem c9_148_feasible : Feasible c9_148 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 5, 6, 7, 8, 11, 13, 17, 25] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)

def c9_149 : List ℕ := [1, 5, 6, 7, 8, 11, 13, 17, 27]
theorem c9_149_feasible : Feasible c9_149 (1/9) := by
  refine ⟨(21 / 44), ?_⟩
  intro d hd
  change d ∈ [1, 5, 6, 7, 8, 11, 13, 17, 27] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 6) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 8) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 12) (by norm_num) (by norm_num) (by norm_num)

def c9_150 : List ℕ := [1, 5, 6, 7, 8, 11, 13, 17, 48]
theorem c9_150_feasible : Feasible c9_150 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 5, 6, 7, 8, 11, 13, 17, 48] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 5) (by norm_num) (by norm_num) (by norm_num)

def c9_151 : List ℕ := [1, 5, 6, 7, 8, 11, 13, 19, 23]
theorem c9_151_feasible : Feasible c9_151 (1/9) := by
  refine ⟨(6 / 17), ?_⟩
  intro d hd
  change d ∈ [1, 5, 6, 7, 8, 11, 13, 19, 23] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 4) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 6) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 8) (by norm_num) (by norm_num) (by norm_num)

def c9_152 : List ℕ := [1, 5, 6, 7, 8, 11, 13, 19, 48]
theorem c9_152_feasible : Feasible c9_152 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 5, 6, 7, 8, 11, 13, 19, 48] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 5) (by norm_num) (by norm_num) (by norm_num)

def c9_154 : List ℕ := [1, 5, 6, 7, 8, 11, 13, 19, 102]
theorem c9_154_feasible : Feasible c9_154 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 5, 6, 7, 8, 11, 13, 19, 102] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 11) (by norm_num) (by norm_num) (by norm_num)

def c9_155 : List ℕ := [1, 5, 6, 7, 8, 11, 13, 20, 21]
theorem c9_155_feasible : Feasible c9_155 (1/9) := by
  refine ⟨(8 / 17), ?_⟩
  intro d hd
  change d ∈ [1, 5, 6, 7, 8, 11, 13, 20, 21] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 6) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 9) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 9) (by norm_num) (by norm_num) (by norm_num)

def c9_156 : List ℕ := [1, 5, 6, 7, 8, 11, 13, 21, 34]
theorem c9_156_feasible : Feasible c9_156 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 5, 6, 7, 8, 11, 13, 21, 34] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)

def c9_157 : List ℕ := [1, 5, 6, 7, 8, 11, 13, 21, 51]
theorem c9_157_feasible : Feasible c9_157 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 5, 6, 7, 8, 11, 13, 21, 51] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 5) (by norm_num) (by norm_num) (by norm_num)

def c9_158 : List ℕ := [1, 5, 6, 7, 8, 11, 13, 21, 68]
theorem c9_158_feasible : Feasible c9_158 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 5, 6, 7, 8, 11, 13, 21, 68] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 7) (by norm_num) (by norm_num) (by norm_num)

def c9_159 : List ℕ := [1, 5, 6, 7, 8, 11, 13, 21, 85]
theorem c9_159_feasible : Feasible c9_159 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 5, 6, 7, 8, 11, 13, 21, 85] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 9) (by norm_num) (by norm_num) (by norm_num)

def c9_160 : List ℕ := [1, 5, 6, 7, 8, 11, 13, 21, 102]
theorem c9_160_feasible : Feasible c9_160 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 5, 6, 7, 8, 11, 13, 21, 102] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 11) (by norm_num) (by norm_num) (by norm_num)

def c9_161 : List ℕ := [1, 5, 6, 7, 8, 11, 13, 21, 119]
theorem c9_161_feasible : Feasible c9_161 (1/9) := by
  refine ⟨(44 / 125), ?_⟩
  intro d hd
  change d ∈ [1, 5, 6, 7, 8, 11, 13, 21, 119] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 4) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 7) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 41) (by norm_num) (by norm_num) (by norm_num)

def c9_162 : List ℕ := [1, 5, 6, 7, 8, 11, 13, 23, 34]
theorem c9_162_feasible : Feasible c9_162 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 5, 6, 7, 8, 11, 13, 23, 34] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)

def c9_163 : List ℕ := [1, 5, 6, 8, 9, 11, 13, 17, 21]
theorem c9_163_feasible : Feasible c9_163 (1/9) := by
  refine ⟨(11 / 26), ?_⟩
  intro d hd
  change d ∈ [1, 5, 6, 8, 9, 11, 13, 17, 21] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 4) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 7) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 8) (by norm_num) (by norm_num) (by norm_num)

def c9_164 : List ℕ := [1, 5, 6, 8, 11, 13, 14, 17, 25]
theorem c9_164_feasible : Feasible c9_164 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [1, 5, 6, 8, 11, 13, 14, 17, 25] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)

def c9_165 : List ℕ := [1, 5, 6, 8, 11, 13, 16, 17, 21]
theorem c9_165_feasible : Feasible c9_165 (1/9) := by
  refine ⟨(11 / 26), ?_⟩
  intro d hd
  change d ∈ [1, 5, 6, 8, 11, 13, 16, 17, 21] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 4) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 6) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 7) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 8) (by norm_num) (by norm_num) (by norm_num)

def c9_166 : List ℕ := [1, 6, 7, 8, 9, 10, 11, 17, 48]
theorem c9_166_feasible : Feasible c9_166 (1/9) := by
  refine ⟨(7 / 18), ?_⟩
  intro d hd
  change d ∈ [1, 6, 7, 8, 9, 10, 11, 17, 48] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 4) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 6) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 18) (by norm_num) (by norm_num) (by norm_num)

def c9_167 : List ℕ := [1, 6, 8, 9, 10, 11, 17, 19, 21]
theorem c9_167_feasible : Feasible c9_167 (1/9) := by
  refine ⟨(7 / 18), ?_⟩
  intro d hd
  change d ∈ [1, 6, 8, 9, 10, 11, 17, 19, 21] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 4) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 6) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 7) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 8) (by norm_num) (by norm_num) (by norm_num)

def c9_168 : List ℕ := [2, 3, 4, 10, 12, 14, 16, 26, 45]
theorem c9_168_feasible : Feasible c9_168 (1/9) := by
  refine ⟨(11 / 61), ?_⟩
  intro d hd
  change d ∈ [2, 3, 4, 10, 12, 14, 16, 26, 45] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 4) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 8) (by norm_num) (by norm_num) (by norm_num)

def c9_169 : List ℕ := [2, 3, 5, 6, 8, 9, 11, 14, 17]
theorem c9_169_feasible : Feasible c9_169 (1/9) := by
  refine ⟨(2 / 25), ?_⟩
  intro d hd
  change d ∈ [2, 3, 5, 6, 8, 9, 11, 14, 17] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)

def c9_170 : List ℕ := [2, 3, 8, 10, 11, 12, 13, 14, 16]
theorem c9_170_feasible : Feasible c9_170 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [2, 3, 8, 10, 11, 12, 13, 14, 16] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)

def c9_171 : List ℕ := [2, 4, 5, 6, 8, 10, 11, 14, 16]
theorem c9_171_feasible : Feasible c9_171 (1/9) := by
  refine ⟨(2 / 25), ?_⟩
  intro d hd
  change d ∈ [2, 4, 5, 6, 8, 10, 11, 14, 16] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)

def c9_172 : List ℕ := [2, 4, 7, 8, 10, 12, 16, 23, 28]
theorem c9_172_feasible : Feasible c9_172 (1/9) := by
  refine ⟨(6 / 17), ?_⟩
  intro d hd
  change d ∈ [2, 4, 7, 8, 10, 12, 16, 23, 28] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 4) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 8) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 9) (by norm_num) (by norm_num) (by norm_num)

def c9_174 : List ℕ := [2, 5, 6, 8, 10, 11, 13, 14, 16]
theorem c9_174_feasible : Feasible c9_174 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [2, 5, 6, 8, 10, 11, 13, 14, 16] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)

def c9_175 : List ℕ := [2, 6, 7, 8, 10, 11, 13, 14, 17]
theorem c9_175_feasible : Feasible c9_175 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [2, 6, 7, 8, 10, 11, 13, 14, 17] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)

def c9_176 : List ℕ := [2, 6, 8, 10, 11, 12, 13, 14, 16]
theorem c9_176_feasible : Feasible c9_176 (1/9) := by
  refine ⟨(1 / 9), ?_⟩
  intro d hd
  change d ∈ [2, 6, 8, 10, 11, 12, 13, 14, 16] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)

def c9_177 : List ℕ := [2, 6, 8, 10, 11, 13, 14, 16, 24]
theorem c9_177_feasible : Feasible c9_177 (1/9) := by
  refine ⟨(7 / 17), ?_⟩
  intro d hd
  change d ∈ [2, 6, 8, 10, 11, 13, 14, 16, 24] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 4) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 4) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 6) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 9) (by norm_num) (by norm_num) (by norm_num)

def c9_178 : List ℕ := [2, 8, 9, 10, 11, 12, 14, 17, 19]
theorem c9_178_feasible : Feasible c9_178 (1/9) := by
  refine ⟨(5 / 33), ?_⟩
  intro d hd
  change d ∈ [2, 8, 9, 10, 11, 12, 14, 17, 19] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)

def c9_179 : List ℕ := [2, 8, 10, 11, 12, 13, 16, 23, 28]
theorem c9_179_feasible : Feasible c9_179 (1/9) := by
  refine ⟨(6 / 17), ?_⟩
  intro d hd
  change d ∈ [2, 8, 10, 11, 12, 13, 16, 23, 28] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 4) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 4) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 8) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 9) (by norm_num) (by norm_num) (by norm_num)

def c9_180 : List ℕ := [2, 10, 12, 14, 16, 22, 23, 25, 26]
theorem c9_180_feasible : Feasible c9_180 (1/9) := by
  refine ⟨(4 / 17), ?_⟩
  intro d hd
  change d ∈ [2, 10, 12, 14, 16, 22, 23, 25, 26] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 6) (by norm_num) (by norm_num) (by norm_num)

def c9_181 : List ℕ := [3, 4, 5, 7, 11, 14, 17, 19, 24]
theorem c9_181_feasible : Feasible c9_181 (1/9) := by
  refine ⟨(2 / 43), ?_⟩
  intro d hd
  change d ∈ [3, 4, 5, 7, 11, 14, 17, 19, 24] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)

def c9_182 : List ℕ := [3, 8, 11, 14, 17, 18, 20, 25, 31]
theorem c9_182_feasible : Feasible c9_182 (1/9) := by
  refine ⟨(7 / 34), ?_⟩
  intro d hd
  change d ∈ [3, 8, 11, 14, 17, 18, 20, 25, 31] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 4) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 6) (by norm_num) (by norm_num) (by norm_num)

def c9_183 : List ℕ := [4, 5, 12, 16, 17, 20, 22, 28, 32]
theorem c9_183_feasible : Feasible c9_183 (1/9) := by
  refine ⟨(1 / 25), ?_⟩
  intro d hd
  change d ∈ [4, 5, 12, 16, 17, 20, 22, 28, 32] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)

def excluded9 : List (List ℕ) := [c9_2, c9_3, c9_4, c9_5, c9_6, c9_7, c9_8, c9_9, c9_10, c9_11, c9_12, c9_13, c9_14, c9_15, c9_16, c9_17, c9_19, c9_20, c9_21, c9_22, c9_23, c9_24, c9_25, c9_26, c9_27, c9_28, c9_29, c9_30, c9_31, c9_32, c9_33, c9_34, c9_35, c9_36, c9_37, c9_38, c9_40, c9_41, c9_42, c9_43, c9_44, c9_45, c9_46, c9_47, c9_48, c9_49, c9_51, c9_52, c9_53, c9_54, c9_55, c9_56, c9_57, c9_58, c9_59, c9_60, c9_61, c9_62, c9_63, c9_64, c9_65, c9_66, c9_67, c9_68, c9_69, c9_70, c9_71, c9_73, c9_74, c9_75, c9_76, c9_77, c9_78, c9_79, c9_80, c9_81, c9_82, c9_83, c9_84, c9_85, c9_86, c9_87, c9_88, c9_89, c9_90, c9_91, c9_92, c9_93, c9_94, c9_95, c9_96, c9_97, c9_98, c9_99, c9_100, c9_101, c9_102, c9_103, c9_104, c9_105, c9_106, c9_107, c9_108, c9_109, c9_110, c9_111, c9_112, c9_113, c9_114, c9_115, c9_116, c9_117, c9_118, c9_119, c9_120, c9_121, c9_122, c9_123, c9_124, c9_125, c9_126, c9_127, c9_128, c9_129, c9_130, c9_131, c9_132, c9_133, c9_134, c9_135, c9_136, c9_137, c9_138, c9_139, c9_140, c9_141, c9_142, c9_143, c9_144, c9_145, c9_146, c9_147, c9_148, c9_149, c9_150, c9_151, c9_152, c9_154, c9_155, c9_156, c9_157, c9_158, c9_159, c9_160, c9_161, c9_162, c9_163, c9_164, c9_165, c9_166, c9_167, c9_168, c9_169, c9_170, c9_171, c9_172, c9_174, c9_175, c9_176, c9_177, c9_178, c9_179, c9_180, c9_181, c9_182, c9_183]

theorem excluded9_all : ∀ v ∈ excluded9, Feasible v (1/9) := by
  intro v hv
  simp only [excluded9, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c9_2_feasible
  · exact c9_3_feasible
  · exact c9_4_feasible
  · exact c9_5_feasible
  · exact c9_6_feasible
  · exact c9_7_feasible
  · exact c9_8_feasible
  · exact c9_9_feasible
  · exact c9_10_feasible
  · exact c9_11_feasible
  · exact c9_12_feasible
  · exact c9_13_feasible
  · exact c9_14_feasible
  · exact c9_15_feasible
  · exact c9_16_feasible
  · exact c9_17_feasible
  · exact c9_19_feasible
  · exact c9_20_feasible
  · exact c9_21_feasible
  · exact c9_22_feasible
  · exact c9_23_feasible
  · exact c9_24_feasible
  · exact c9_25_feasible
  · exact c9_26_feasible
  · exact c9_27_feasible
  · exact c9_28_feasible
  · exact c9_29_feasible
  · exact c9_30_feasible
  · exact c9_31_feasible
  · exact c9_32_feasible
  · exact c9_33_feasible
  · exact c9_34_feasible
  · exact c9_35_feasible
  · exact c9_36_feasible
  · exact c9_37_feasible
  · exact c9_38_feasible
  · exact c9_40_feasible
  · exact c9_41_feasible
  · exact c9_42_feasible
  · exact c9_43_feasible
  · exact c9_44_feasible
  · exact c9_45_feasible
  · exact c9_46_feasible
  · exact c9_47_feasible
  · exact c9_48_feasible
  · exact c9_49_feasible
  · exact c9_51_feasible
  · exact c9_52_feasible
  · exact c9_53_feasible
  · exact c9_54_feasible
  · exact c9_55_feasible
  · exact c9_56_feasible
  · exact c9_57_feasible
  · exact c9_58_feasible
  · exact c9_59_feasible
  · exact c9_60_feasible
  · exact c9_61_feasible
  · exact c9_62_feasible
  · exact c9_63_feasible
  · exact c9_64_feasible
  · exact c9_65_feasible
  · exact c9_66_feasible
  · exact c9_67_feasible
  · exact c9_68_feasible
  · exact c9_69_feasible
  · exact c9_70_feasible
  · exact c9_71_feasible
  · exact c9_73_feasible
  · exact c9_74_feasible
  · exact c9_75_feasible
  · exact c9_76_feasible
  · exact c9_77_feasible
  · exact c9_78_feasible
  · exact c9_79_feasible
  · exact c9_80_feasible
  · exact c9_81_feasible
  · exact c9_82_feasible
  · exact c9_83_feasible
  · exact c9_84_feasible
  · exact c9_85_feasible
  · exact c9_86_feasible
  · exact c9_87_feasible
  · exact c9_88_feasible
  · exact c9_89_feasible
  · exact c9_90_feasible
  · exact c9_91_feasible
  · exact c9_92_feasible
  · exact c9_93_feasible
  · exact c9_94_feasible
  · exact c9_95_feasible
  · exact c9_96_feasible
  · exact c9_97_feasible
  · exact c9_98_feasible
  · exact c9_99_feasible
  · exact c9_100_feasible
  · exact c9_101_feasible
  · exact c9_102_feasible
  · exact c9_103_feasible
  · exact c9_104_feasible
  · exact c9_105_feasible
  · exact c9_106_feasible
  · exact c9_107_feasible
  · exact c9_108_feasible
  · exact c9_109_feasible
  · exact c9_110_feasible
  · exact c9_111_feasible
  · exact c9_112_feasible
  · exact c9_113_feasible
  · exact c9_114_feasible
  · exact c9_115_feasible
  · exact c9_116_feasible
  · exact c9_117_feasible
  · exact c9_118_feasible
  · exact c9_119_feasible
  · exact c9_120_feasible
  · exact c9_121_feasible
  · exact c9_122_feasible
  · exact c9_123_feasible
  · exact c9_124_feasible
  · exact c9_125_feasible
  · exact c9_126_feasible
  · exact c9_127_feasible
  · exact c9_128_feasible
  · exact c9_129_feasible
  · exact c9_130_feasible
  · exact c9_131_feasible
  · exact c9_132_feasible
  · exact c9_133_feasible
  · exact c9_134_feasible
  · exact c9_135_feasible
  · exact c9_136_feasible
  · exact c9_137_feasible
  · exact c9_138_feasible
  · exact c9_139_feasible
  · exact c9_140_feasible
  · exact c9_141_feasible
  · exact c9_142_feasible
  · exact c9_143_feasible
  · exact c9_144_feasible
  · exact c9_145_feasible
  · exact c9_146_feasible
  · exact c9_147_feasible
  · exact c9_148_feasible
  · exact c9_149_feasible
  · exact c9_150_feasible
  · exact c9_151_feasible
  · exact c9_152_feasible
  · exact c9_154_feasible
  · exact c9_155_feasible
  · exact c9_156_feasible
  · exact c9_157_feasible
  · exact c9_158_feasible
  · exact c9_159_feasible
  · exact c9_160_feasible
  · exact c9_161_feasible
  · exact c9_162_feasible
  · exact c9_163_feasible
  · exact c9_164_feasible
  · exact c9_165_feasible
  · exact c9_166_feasible
  · exact c9_167_feasible
  · exact c9_168_feasible
  · exact c9_169_feasible
  · exact c9_170_feasible
  · exact c9_171_feasible
  · exact c9_172_feasible
  · exact c9_174_feasible
  · exact c9_175_feasible
  · exact c9_176_feasible
  · exact c9_177_feasible
  · exact c9_178_feasible
  · exact c9_179_feasible
  · exact c9_180_feasible
  · exact c9_181_feasible
  · exact c9_182_feasible
  · exact c9_183_feasible

theorem sporadic9_not_feasible : ∀ v ∈ sporadic9, ¬ Feasible v (1/9) := by
  intro v hv
  simp only [sporadic9, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro h
    have hle := v9_1_exact.2 h
    norm_num at hle
  · intro h
    have hle := v9_2_exact.2 h
    norm_num at hle
  · intro h
    have hle := v9_3_exact.2 h
    norm_num at hle
  · intro h
    have hle := v9_4_exact.2 h
    norm_num at hle
  · intro h
    have hle := v9_5_exact.2 h
    norm_num at hle
  · intro h
    have hle := v9_6_exact.2 h
    norm_num at hle
  · intro h
    have hle := v9_7_exact.2 h
    norm_num at hle

def recovered9 := sporadic9 ++ excluded9
theorem recovered9_count : recovered9.length = 183 := by decide
theorem recovered9_nodup : recovered9.Nodup := by decide
theorem excluded9_count : excluded9.length = 176 := by decide

theorem recovered9_classification (v : List ℕ) (hv : v ∈ recovered9) :
    (¬ Feasible v (1/9)) ↔ v ∈ sporadic9 := by
  constructor
  · intro h
    change v ∈ sporadic9 ++ excluded9 at hv
    rcases List.mem_append.mp hv with hs | he
    · exact hs
    · exact False.elim (h (excluded9_all v he))
  · exact sporadic9_not_feasible v

end LonelyRunner
