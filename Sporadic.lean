import LonelyRunner.Basic

/-! Generated explicit interval and point certificates. See generate.py. -/
namespace LonelyRunner
set_option maxHeartbeats 0

def v9_1 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 9, 16]

theorem v9_1_upper : UpperOn v9_1 (2 / 19) 0 1 := by
  refine upper_join (b := (26 / 57)) ?_ ?_
  · refine upper_join (b := (40 / 171)) ?_ ?_
    · refine upper_join (b := (5 / 38)) ?_ ?_
      · refine upper_join (b := (2 / 19)) ?_ ?_
        · exact upper_piece (d := 1) (k := 0) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (7 / 57)) ?_ ?_
          · exact upper_piece (d := 9) (k := 1) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 16) (k := 2) (by decide) (by norm_num) (by norm_num)
      · refine upper_join (b := (7 / 38)) ?_ ?_
        · refine upper_join (b := (3 / 19)) ?_ ?_
          · exact upper_piece (d := 7) (k := 1) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 6) (k := 1) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (21 / 95)) ?_ ?_
          · exact upper_piece (d := 5) (k := 1) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 9) (k := 2) (by decide) (by norm_num) (by norm_num)
    · refine upper_join (b := (7 / 19)) ?_ ?_
      · refine upper_join (b := (21 / 76)) ?_ ?_
        · exact upper_piece (d := 4) (k := 1) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (40 / 133)) ?_ ?_
          · exact upper_piece (d := 7) (k := 2) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 3) (k := 1) (by decide) (by norm_num) (by norm_num)
      · refine upper_join (b := (8 / 19)) ?_ ?_
        · refine upper_join (b := (29 / 76)) ?_ ?_
          · exact upper_piece (d := 16) (k := 6) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 5) (k := 2) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (59 / 133)) ?_ ?_
          · exact upper_piece (d := 7) (k := 3) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 9) (k := 4) (by decide) (by norm_num) (by norm_num)
  · refine upper_join (b := (97 / 133)) ?_ ?_
    · refine upper_join (b := (78 / 133)) ?_ ?_
      · refine upper_join (b := (21 / 38)) ?_ ?_
        · exact upper_piece (d := 2) (k := 1) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (97 / 171)) ?_ ?_
          · exact upper_piece (d := 9) (k := 5) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 7) (k := 4) (by decide) (by norm_num) (by norm_num)
      · refine upper_join (b := (12 / 19)) ?_ ?_
        · refine upper_join (b := (59 / 95)) ?_ ?_
          · exact upper_piece (d := 5) (k := 3) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 16) (k := 10) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (40 / 57)) ?_ ?_
          · exact upper_piece (d := 3) (k := 2) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 7) (k := 5) (by decide) (by norm_num) (by norm_num)
    · refine upper_join (b := (97 / 114)) ?_ ?_
      · refine upper_join (b := (15 / 19)) ?_ ?_
        · refine upper_join (b := (59 / 76)) ?_ ?_
          · exact upper_piece (d := 4) (k := 3) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 9) (k := 7) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (78 / 95)) ?_ ?_
          · exact upper_piece (d := 5) (k := 4) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 6) (k := 5) (by decide) (by norm_num) (by norm_num)
      · refine upper_join (b := (67 / 76)) ?_ ?_
        · refine upper_join (b := (116 / 133)) ?_ ?_
          · exact upper_piece (d := 7) (k := 6) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 16) (k := 14) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (154 / 171)) ?_ ?_
          · exact upper_piece (d := 9) (k := 8) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 1) (k := 1) (by decide) (by norm_num) (by norm_num)

theorem v9_1_lower : Feasible v9_1 (2 / 19) := by
  refine ⟨(7 / 19), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 4, 5, 6, 7, 9, 16] at hd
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
  · exact lower_cell (m := 5) (by norm_num) (by norm_num) (by norm_num)

theorem v9_1_exact : ExactLoneliness v9_1 (2 / 19) := exact_of_cover v9_1_lower v9_1_upper
theorem v9_1_value : loneliness v9_1 = (2 / 19) := exact_value v9_1_exact

def v9_2 : List ℕ := [1, 2, 3, 4, 5, 7, 8, 12, 45]

theorem v9_2_upper : UpperOn v9_2 (5 / 46) 0 1 := by
  refine upper_join (b := (185 / 414)) ?_ ?_
  · refine upper_join (b := (51 / 230)) ?_ ?_
    · refine upper_join (b := (51 / 368)) ?_ ?_
      · refine upper_join (b := (5 / 46)) ?_ ?_
        · exact upper_piece (d := 1) (k := 0) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (47 / 414)) ?_ ?_
          · exact upper_piece (d := 45) (k := 5) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 8) (k := 1) (by decide) (by norm_num) (by norm_num)
      · refine upper_join (b := (97 / 552)) ?_ ?_
        · refine upper_join (b := (51 / 322)) ?_ ?_
          · exact upper_piece (d := 7) (k := 1) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 12) (k := 2) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (373 / 2070)) ?_ ?_
          · exact upper_piece (d := 45) (k := 8) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 5) (k := 1) (by decide) (by norm_num) (by norm_num)
    · refine upper_join (b := (17 / 46)) ?_ ?_
      · refine upper_join (b := (51 / 184)) ?_ ?_
        · refine upper_join (b := (31 / 138)) ?_ ?_
          · exact upper_piece (d := 45) (k := 10) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 4) (k := 1) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (97 / 322)) ?_ ?_
          · exact upper_piece (d := 7) (k := 2) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 3) (k := 1) (by decide) (by norm_num) (by norm_num)
      · refine upper_join (b := (97 / 230)) ?_ ?_
        · refine upper_join (b := (143 / 368)) ?_ ?_
          · exact upper_piece (d := 8) (k := 3) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 5) (k := 2) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (143 / 322)) ?_ ?_
          · exact upper_piece (d := 7) (k := 3) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 45) (k := 20) (by decide) (by norm_num) (by norm_num)
  · refine upper_join (b := (143 / 184)) ?_ ?_
    · refine upper_join (b := (143 / 230)) ?_ ?_
      · refine upper_join (b := (77 / 138)) ?_ ?_
        · refine upper_join (b := (51 / 92)) ?_ ?_
          · exact upper_piece (d := 2) (k := 1) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 45) (k := 25) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (27 / 46)) ?_ ?_
          · exact upper_piece (d := 7) (k := 4) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 5) (k := 3) (by decide) (by norm_num) (by norm_num)
      · refine upper_join (b := (97 / 138)) ?_ ?_
        · refine upper_join (b := (235 / 368)) ?_ ?_
          · exact upper_piece (d := 8) (k := 5) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 3) (k := 2) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (235 / 322)) ?_ ?_
          · exact upper_piece (d := 7) (k := 5) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 4) (k := 3) (by decide) (by norm_num) (by norm_num)
    · refine upper_join (b := (155 / 184)) ?_ ?_
      · refine upper_join (b := (189 / 230)) ?_ ?_
        · refine upper_join (b := (323 / 414)) ?_ ?_
          · exact upper_piece (d := 45) (k := 35) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 5) (k := 4) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (569 / 690)) ?_ ?_
          · exact upper_piece (d := 45) (k := 37) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 12) (k := 10) (by decide) (by norm_num) (by norm_num)
      · refine upper_join (b := (327 / 368)) ?_ ?_
        · refine upper_join (b := (281 / 322)) ?_ ?_
          · exact upper_piece (d := 7) (k := 6) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 8) (k := 7) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (41 / 46)) ?_ ?_
          · exact upper_piece (d := 45) (k := 40) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 1) (k := 1) (by decide) (by norm_num) (by norm_num)

theorem v9_2_lower : Feasible v9_2 (5 / 46) := by
  refine ⟨(5 / 46), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 4, 5, 7, 8, 12, 45] at hd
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

theorem v9_2_exact : ExactLoneliness v9_2 (5 / 46) := exact_of_cover v9_2_lower v9_2_upper
theorem v9_2_value : loneliness v9_2 = (5 / 46) := exact_value v9_2_exact

def v9_3 : List ℕ := [1, 2, 3, 5, 6, 7, 8, 9, 30]

theorem v9_3_upper : UpperOn v9_3 (4 / 37) 0 1 := by
  refine upper_join (b := (152 / 333)) ?_ ?_
  · refine upper_join (b := (263 / 1110)) ?_ ?_
    · refine upper_join (b := (41 / 259)) ?_ ?_
      · refine upper_join (b := (41 / 333)) ?_ ?_
        · refine upper_join (b := (4 / 37)) ?_ ?_
          · exact upper_piece (d := 1) (k := 0) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 9) (k := 1) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (41 / 296)) ?_ ?_
          · exact upper_piece (d := 8) (k := 1) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 7) (k := 1) (by decide) (by norm_num) (by norm_num)
      · refine upper_join (b := (41 / 185)) ?_ ?_
        · refine upper_join (b := (41 / 222)) ?_ ?_
          · exact upper_piece (d := 6) (k := 1) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 5) (k := 1) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (26 / 111)) ?_ ?_
          · exact upper_piece (d := 9) (k := 2) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 30) (k := 7) (by decide) (by norm_num) (by norm_num)
    · refine upper_join (b := (41 / 111)) ?_ ?_
      · refine upper_join (b := (10 / 37)) ?_ ?_
        · refine upper_join (b := (39 / 148)) ?_ ?_
          · exact upper_piece (d := 8) (k := 2) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 30) (k := 8) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (78 / 259)) ?_ ?_
          · exact upper_piece (d := 7) (k := 2) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 3) (k := 1) (by decide) (by norm_num) (by norm_num)
      · refine upper_join (b := (78 / 185)) ?_ ?_
        · refine upper_join (b := (115 / 296)) ?_ ?_
          · exact upper_piece (d := 8) (k := 3) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 5) (k := 2) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (115 / 259)) ?_ ?_
          · exact upper_piece (d := 7) (k := 3) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 9) (k := 4) (by decide) (by norm_num) (by norm_num)
  · refine upper_join (b := (409 / 555)) ?_ ?_
    · refine upper_join (b := (23 / 37)) ?_ ?_
      · refine upper_join (b := (21 / 37)) ?_ ?_
        · refine upper_join (b := (41 / 74)) ?_ ?_
          · exact upper_piece (d := 2) (k := 1) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 9) (k := 5) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (152 / 259)) ?_ ?_
          · exact upper_piece (d := 7) (k := 4) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 5) (k := 3) (by decide) (by norm_num) (by norm_num)
      · refine upper_join (b := (26 / 37)) ?_ ?_
        · refine upper_join (b := (189 / 296)) ?_ ?_
          · exact upper_piece (d := 8) (k := 5) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 3) (k := 2) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (27 / 37)) ?_ ?_
          · exact upper_piece (d := 7) (k := 5) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 30) (k := 22) (by decide) (by norm_num) (by norm_num)
    · refine upper_join (b := (152 / 185)) ?_ ?_
      · refine upper_join (b := (57 / 74)) ?_ ?_
        · refine upper_join (b := (113 / 148)) ?_ ?_
          · exact upper_piece (d := 8) (k := 6) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 30) (k := 23) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (263 / 333)) ?_ ?_
          · exact upper_piece (d := 9) (k := 7) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 5) (k := 4) (by decide) (by norm_num) (by norm_num)
      · refine upper_join (b := (226 / 259)) ?_ ?_
        · refine upper_join (b := (63 / 74)) ?_ ?_
          · exact upper_piece (d := 6) (k := 5) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 7) (k := 6) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (263 / 296)) ?_ ?_
          · exact upper_piece (d := 8) (k := 7) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (100 / 111)) ?_ ?_
            · exact upper_piece (d := 9) (k := 8) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 1) (k := 1) (by decide) (by norm_num) (by norm_num)

theorem v9_3_lower : Feasible v9_3 (4 / 37) := by
  refine ⟨(10 / 37), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 5, 6, 7, 8, 9, 30] at hd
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
  · exact lower_cell (m := 8) (by norm_num) (by norm_num) (by norm_num)

theorem v9_3_exact : ExactLoneliness v9_3 (4 / 37) := exact_of_cover v9_3_lower v9_3_upper
theorem v9_3_value : loneliness v9_3 = (4 / 37) := exact_value v9_3_exact

def v9_4 : List ℕ := [1, 2, 3, 5, 7, 8, 11, 13, 18]

theorem v9_4_upper : UpperOn v9_4 (2 / 19) 0 1 := by
  refine upper_join (b := (77 / 171)) ?_ ?_
  · refine upper_join (b := (13 / 57)) ?_ ?_
    · refine upper_join (b := (3 / 19)) ?_ ?_
      · refine upper_join (b := (20 / 171)) ?_ ?_
        · refine upper_join (b := (2 / 19)) ?_ ?_
          · exact upper_piece (d := 1) (k := 0) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 18) (k := 2) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (21 / 152)) ?_ ?_
          · exact upper_piece (d := 8) (k := 1) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 7) (k := 1) (by decide) (by norm_num) (by norm_num)
      · refine upper_join (b := (59 / 342)) ?_ ?_
        · refine upper_join (b := (40 / 247)) ?_ ?_
          · exact upper_piece (d := 13) (k := 2) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 18) (k := 3) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (40 / 209)) ?_ ?_
          · exact upper_piece (d := 11) (k := 2) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (21 / 95)) ?_ ?_
            · exact upper_piece (d := 5) (k := 1) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 18) (k := 4) (by decide) (by norm_num) (by norm_num)
    · refine upper_join (b := (40 / 133)) ?_ ?_
      · refine upper_join (b := (5 / 19)) ?_ ?_
        · refine upper_join (b := (59 / 247)) ?_ ?_
          · exact upper_piece (d := 13) (k := 3) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 8) (k := 2) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (59 / 209)) ?_ ?_
          · exact upper_piece (d := 11) (k := 3) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 7) (k := 2) (by decide) (by norm_num) (by norm_num)
      · refine upper_join (b := (59 / 152)) ?_ ?_
        · refine upper_join (b := (7 / 19)) ?_ ?_
          · exact upper_piece (d := 3) (k := 1) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 8) (k := 3) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (8 / 19)) ?_ ?_
          · exact upper_piece (d := 5) (k := 2) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (59 / 133)) ?_ ?_
            · exact upper_piece (d := 7) (k := 3) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 18) (k := 8) (by decide) (by norm_num) (by norm_num)
  · refine upper_join (b := (29 / 38)) ?_ ?_
    · refine upper_join (b := (59 / 95)) ?_ ?_
      · refine upper_join (b := (32 / 57)) ?_ ?_
        · refine upper_join (b := (21 / 38)) ?_ ?_
          · exact upper_piece (d := 2) (k := 1) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 18) (k := 10) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (78 / 133)) ?_ ?_
          · exact upper_piece (d := 7) (k := 4) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 5) (k := 3) (by decide) (by norm_num) (by norm_num)
      · refine upper_join (b := (40 / 57)) ?_ ?_
        · refine upper_join (b := (97 / 152)) ?_ ?_
          · exact upper_piece (d := 8) (k := 5) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 3) (k := 2) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (97 / 133)) ?_ ?_
          · exact upper_piece (d := 7) (k := 5) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (14 / 19)) ?_ ?_
            · exact upper_piece (d := 11) (k := 8) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 8) (k := 6) (by decide) (by norm_num) (by norm_num)
    · refine upper_join (b := (287 / 342)) ?_ ?_
      · refine upper_join (b := (134 / 171)) ?_ ?_
        · refine upper_join (b := (192 / 247)) ?_ ?_
          · exact upper_piece (d := 13) (k := 10) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 18) (k := 14) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (78 / 95)) ?_ ?_
          · exact upper_piece (d := 5) (k := 4) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (173 / 209)) ?_ ?_
            · exact upper_piece (d := 11) (k := 9) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 18) (k := 15) (by decide) (by norm_num) (by norm_num)
      · refine upper_join (b := (116 / 133)) ?_ ?_
        · refine upper_join (b := (211 / 247)) ?_ ?_
          · exact upper_piece (d := 13) (k := 11) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 7) (k := 6) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (135 / 152)) ?_ ?_
          · exact upper_piece (d := 8) (k := 7) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (17 / 19)) ?_ ?_
            · exact upper_piece (d := 18) (k := 16) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 1) (k := 1) (by decide) (by norm_num) (by norm_num)

theorem v9_4_lower : Feasible v9_4 (2 / 19) := by
  refine ⟨(2 / 19), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 5, 7, 8, 11, 13, 18] at hd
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

theorem v9_4_exact : ExactLoneliness v9_4 (2 / 19) := exact_of_cover v9_4_lower v9_4_upper
theorem v9_4_value : loneliness v9_4 = (2 / 19) := exact_value v9_4_exact

def v9_5 : List ℕ := [1, 2, 5, 6, 7, 8, 11, 13, 54]

theorem v9_5_upper : UpperOn v9_5 (6 / 55) 0 1 := by
  refine upper_join (b := (221 / 495)) ?_ ?_
  · refine upper_join (b := (29 / 110)) ?_ ?_
    · refine upper_join (b := (61 / 385)) ?_ ?_
      · refine upper_join (b := (56 / 495)) ?_ ?_
        · refine upper_join (b := (6 / 55)) ?_ ?_
          · exact upper_piece (d := 1) (k := 0) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 54) (k := 6) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (61 / 440)) ?_ ?_
          · exact upper_piece (d := 8) (k := 1) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 7) (k := 1) (by decide) (by norm_num) (by norm_num)
      · refine upper_join (b := (61 / 275)) ?_ ?_
        · refine upper_join (b := (61 / 330)) ?_ ?_
          · exact upper_piece (d := 6) (k := 1) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 5) (k := 1) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (37 / 165)) ?_ ?_
          · exact upper_piece (d := 54) (k := 12) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (171 / 715)) ?_ ?_
            · exact upper_piece (d := 13) (k := 3) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 8) (k := 2) (by decide) (by norm_num) (by norm_num)
    · refine upper_join (b := (1051 / 2970)) ?_ ?_
      · refine upper_join (b := (116 / 385)) ?_ ?_
        · refine upper_join (b := (171 / 605)) ?_ ?_
          · exact upper_piece (d := 11) (k := 3) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 7) (k := 2) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (226 / 715)) ?_ ?_
          · exact upper_piece (d := 13) (k := 4) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (58 / 165)) ?_ ?_
            · exact upper_piece (d := 6) (k := 2) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 54) (k := 19) (by decide) (by norm_num) (by norm_num)
      · refine upper_join (b := (171 / 440)) ?_ ?_
        · refine upper_join (b := (226 / 605)) ?_ ?_
          · exact upper_piece (d := 11) (k := 4) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 8) (k := 3) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (116 / 275)) ?_ ?_
          · exact upper_piece (d := 5) (k := 2) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (171 / 385)) ?_ ?_
            · exact upper_piece (d := 7) (k := 3) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 54) (k := 24) (by decide) (by norm_num) (by norm_num)
  · refine upper_join (b := (281 / 385)) ?_ ?_
    · refine upper_join (b := (281 / 440)) ?_ ?_
      · refine upper_join (b := (92 / 165)) ?_ ?_
        · refine upper_join (b := (61 / 110)) ?_ ?_
          · exact upper_piece (d := 2) (k := 1) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 54) (k := 30) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (226 / 385)) ?_ ?_
          · exact upper_piece (d := 7) (k := 4) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (171 / 275)) ?_ ?_
            · exact upper_piece (d := 5) (k := 3) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 8) (k := 5) (by decide) (by norm_num) (by norm_num)
      · refine upper_join (b := (1931 / 2970)) ?_ ?_
        · refine upper_join (b := (391 / 605)) ?_ ?_
          · exact upper_piece (d := 11) (k := 7) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 54) (k := 35) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (113 / 165)) ?_ ?_
          · exact upper_piece (d := 6) (k := 4) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (501 / 715)) ?_ ?_
            · exact upper_piece (d := 13) (k := 9) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 7) (k := 5) (by decide) (by norm_num) (by norm_num)
    · refine upper_join (b := (226 / 275)) ?_ ?_
      · refine upper_join (b := (42 / 55)) ?_ ?_
        · refine upper_join (b := (446 / 605)) ?_ ?_
          · exact upper_piece (d := 11) (k := 8) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 8) (k := 6) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (556 / 715)) ?_ ?_
          · exact upper_piece (d := 13) (k := 10) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (386 / 495)) ?_ ?_
            · exact upper_piece (d := 54) (k := 42) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 5) (k := 4) (by decide) (by norm_num) (by norm_num)
      · refine upper_join (b := (48 / 55)) ?_ ?_
        · refine upper_join (b := (281 / 330)) ?_ ?_
          · exact upper_piece (d := 6) (k := 5) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 7) (k := 6) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (391 / 440)) ?_ ?_
          · exact upper_piece (d := 8) (k := 7) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (49 / 55)) ?_ ?_
            · exact upper_piece (d := 54) (k := 48) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 1) (k := 1) (by decide) (by norm_num) (by norm_num)

theorem v9_5_lower : Feasible v9_5 (6 / 55) := by
  refine ⟨(6 / 55), ?_⟩
  intro d hd
  change d ∈ [1, 2, 5, 6, 7, 8, 11, 13, 54] at hd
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

theorem v9_5_exact : ExactLoneliness v9_5 (6 / 55) := exact_of_cover v9_5_lower v9_5_upper
theorem v9_5_value : loneliness v9_5 = (6 / 55) := exact_value v9_5_exact

def v9_6 : List ℕ := [1, 5, 6, 7, 8, 11, 13, 19, 54]

theorem v9_6_upper : UpperOn v9_6 (8 / 73) 0 1 := by
  refine upper_join (b := (953 / 1971)) ?_ ?_
  · refine upper_join (b := (22 / 73)) ?_ ?_
    · refine upper_join (b := (27 / 146)) ?_ ?_
      · refine upper_join (b := (223 / 1971)) ?_ ?_
        · refine upper_join (b := (8 / 73)) ?_ ?_
          · exact upper_piece (d := 1) (k := 0) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 54) (k := 6) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (81 / 584)) ?_ ?_
          · exact upper_piece (d := 8) (k := 1) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (81 / 511)) ?_ ?_
            · exact upper_piece (d := 7) (k := 1) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 6) (k := 1) (by decide) (by norm_num) (by norm_num)
      · refine upper_join (b := (227 / 949)) ?_ ?_
        · refine upper_join (b := (81 / 365)) ?_ ?_
          · exact upper_piece (d := 5) (k := 1) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (442 / 1971)) ?_ ?_
            · exact upper_piece (d := 54) (k := 12) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 13) (k := 3) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (77 / 292)) ?_ ?_
          · exact upper_piece (d := 8) (k := 2) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (227 / 803)) ?_ ?_
            · exact upper_piece (d := 11) (k := 3) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 7) (k := 2) (by decide) (by norm_num) (by norm_num)
    · refine upper_join (b := (154 / 365)) ?_ ?_
      · refine upper_join (b := (155 / 438)) ?_ ?_
        · refine upper_join (b := (300 / 949)) ?_ ?_
          · exact upper_piece (d := 13) (k := 4) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (77 / 219)) ?_ ?_
            · exact upper_piece (d := 6) (k := 2) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 54) (k := 19) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (300 / 803)) ?_ ?_
          · exact upper_piece (d := 11) (k := 4) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (227 / 584)) ?_ ?_
            · exact upper_piece (d := 8) (k := 3) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 5) (k := 2) (by decide) (by norm_num) (by norm_num)
      · refine upper_join (b := (373 / 803)) ?_ ?_
        · refine upper_join (b := (227 / 511)) ?_ ?_
          · exact upper_piece (d := 7) (k := 3) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (880 / 1971)) ?_ ?_
            · exact upper_piece (d := 54) (k := 24) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 11) (k := 5) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (446 / 949)) ?_ ?_
          · exact upper_piece (d := 13) (k := 6) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (35 / 73)) ?_ ?_
            · exact upper_piece (d := 19) (k := 9) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 54) (k := 26) (by decide) (by norm_num) (by norm_num)
  · refine upper_join (b := (50 / 73)) ?_ ?_
    · refine upper_join (b := (1099 / 1971)) ?_ ?_
      · refine upper_join (b := (738 / 1387)) ?_ ?_
        · refine upper_join (b := (227 / 438)) ?_ ?_
          · exact upper_piece (d := 6) (k := 3) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (38 / 73)) ?_ ?_
            · exact upper_piece (d := 54) (k := 28) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 19) (k := 10) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (519 / 949)) ?_ ?_
          · exact upper_piece (d := 13) (k := 7) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (446 / 803)) ?_ ?_
            · exact upper_piece (d := 11) (k := 6) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 54) (k := 30) (by decide) (by norm_num) (by norm_num)
      · refine upper_join (b := (373 / 584)) ?_ ?_
        · refine upper_join (b := (300 / 511)) ?_ ?_
          · exact upper_piece (d := 7) (k := 4) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (227 / 365)) ?_ ?_
            · exact upper_piece (d := 5) (k := 3) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 8) (k := 5) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (519 / 803)) ?_ ?_
          · exact upper_piece (d := 11) (k := 7) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (2563 / 3942)) ?_ ?_
            · exact upper_piece (d := 54) (k := 35) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 6) (k := 4) (by decide) (by norm_num) (by norm_num)
    · refine upper_join (b := (1537 / 1971)) ?_ ?_
      · refine upper_join (b := (592 / 803)) ?_ ?_
        · refine upper_join (b := (665 / 949)) ?_ ?_
          · exact upper_piece (d := 13) (k := 9) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (373 / 511)) ?_ ?_
            · exact upper_piece (d := 7) (k := 5) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 11) (k := 8) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (223 / 292)) ?_ ?_
          · exact upper_piece (d := 8) (k := 6) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (738 / 949)) ?_ ?_
            · exact upper_piece (d := 13) (k := 10) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 54) (k := 42) (by decide) (by norm_num) (by norm_num)
      · refine upper_join (b := (446 / 511)) ?_ ?_
        · refine upper_join (b := (60 / 73)) ?_ ?_
          · exact upper_piece (d := 5) (k := 4) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (373 / 438)) ?_ ?_
            · exact upper_piece (d := 6) (k := 5) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 7) (k := 6) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (519 / 584)) ?_ ?_
          · exact upper_piece (d := 8) (k := 7) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (1756 / 1971)) ?_ ?_
            · exact upper_piece (d := 54) (k := 48) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 1) (k := 1) (by decide) (by norm_num) (by norm_num)

theorem v9_6_lower : Feasible v9_6 (8 / 73) := by
  refine ⟨(35 / 73), ?_⟩
  intro d hd
  change d ∈ [1, 5, 6, 7, 8, 11, 13, 19, 54] at hd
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
  · exact lower_cell (m := 25) (by norm_num) (by norm_num) (by norm_num)

theorem v9_6_exact : ExactLoneliness v9_6 (8 / 73) := exact_of_cover v9_6_lower v9_6_upper
theorem v9_6_value : loneliness v9_6 = (8 / 73) := exact_value v9_6_exact

def v9_7 : List ℕ := [2, 5, 6, 8, 9, 11, 13, 14, 17]

theorem v9_7_upper : UpperOn v9_7 (2 / 19) 0 1 := by
  refine upper_join (b := (26 / 57)) ?_ ?_
  · refine upper_join (b := (40 / 171)) ?_ ?_
    · refine upper_join (b := (21 / 209)) ?_ ?_
      · refine upper_join (b := (21 / 323)) ?_ ?_
        · refine upper_join (b := (1 / 19)) ?_ ?_
          · exact upper_piece (d := 2) (k := 0) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 17) (k := 1) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (3 / 38)) ?_ ?_
          · exact upper_piece (d := 14) (k := 1) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (21 / 247)) ?_ ?_
            · exact upper_piece (d := 13) (k := 1) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 11) (k := 1) (by decide) (by norm_num) (by norm_num)
      · refine upper_join (b := (20 / 133)) ?_ ?_
        · refine upper_join (b := (7 / 57)) ?_ ?_
          · exact upper_piece (d := 9) (k := 1) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (21 / 152)) ?_ ?_
            · exact upper_piece (d := 8) (k := 1) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 14) (k := 2) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (7 / 38)) ?_ ?_
          · exact upper_piece (d := 6) (k := 1) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (21 / 95)) ?_ ?_
            · exact upper_piece (d := 5) (k := 1) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 9) (k := 2) (by decide) (by norm_num) (by norm_num)
    · refine upper_join (b := (6 / 19)) ?_ ?_
      · refine upper_join (b := (59 / 209)) ?_ ?_
        · refine upper_join (b := (78 / 323)) ?_ ?_
          · exact upper_piece (d := 17) (k := 4) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (5 / 19)) ?_ ?_
            · exact upper_piece (d := 8) (k := 2) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 11) (k := 3) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (39 / 133)) ?_ ?_
          · exact upper_piece (d := 14) (k := 4) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (97 / 323)) ?_ ?_
            · exact upper_piece (d := 17) (k := 5) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 13) (k := 4) (by decide) (by norm_num) (by norm_num)
      · refine upper_join (b := (59 / 152)) ?_ ?_
        · refine upper_join (b := (20 / 57)) ?_ ?_
          · exact upper_piece (d := 6) (k := 2) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (97 / 266)) ?_ ?_
            · exact upper_piece (d := 14) (k := 5) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 8) (k := 3) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (8 / 19)) ?_ ?_
          · exact upper_piece (d := 5) (k := 2) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (58 / 133)) ?_ ?_
            · exact upper_piece (d := 14) (k := 6) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 9) (k := 4) (by decide) (by norm_num) (by norm_num)
  · refine upper_join (b := (29 / 38)) ?_ ?_
    · refine upper_join (b := (173 / 266)) ?_ ?_
      · refine upper_join (b := (11 / 19)) ?_ ?_
        · refine upper_join (b := (21 / 38)) ?_ ?_
          · exact upper_piece (d := 2) (k := 1) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (97 / 171)) ?_ ?_
            · exact upper_piece (d := 9) (k := 5) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 14) (k := 8) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (59 / 95)) ?_ ?_
          · exact upper_piece (d := 5) (k := 3) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (97 / 152)) ?_ ?_
            · exact upper_piece (d := 8) (k := 5) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 14) (k := 9) (by decide) (by norm_num) (by norm_num)
      · refine upper_join (b := (230 / 323)) ?_ ?_
        · refine upper_join (b := (13 / 19)) ?_ ?_
          · exact upper_piece (d := 6) (k := 4) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (173 / 247)) ?_ ?_
            · exact upper_piece (d := 13) (k := 9) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 17) (k := 12) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (96 / 133)) ?_ ?_
          · exact upper_piece (d := 14) (k := 10) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (14 / 19)) ?_ ?_
            · exact upper_piece (d := 11) (k := 8) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 8) (k := 6) (by decide) (by norm_num) (by norm_num)
    · refine upper_join (b := (135 / 152)) ?_ ?_
      · refine upper_join (b := (78 / 95)) ?_ ?_
        · refine upper_join (b := (192 / 247)) ?_ ?_
          · exact upper_piece (d := 13) (k := 10) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (15 / 19)) ?_ ?_
            · exact upper_piece (d := 9) (k := 7) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 5) (k := 4) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (97 / 114)) ?_ ?_
          · exact upper_piece (d := 6) (k := 5) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (115 / 133)) ?_ ?_
            · exact upper_piece (d := 14) (k := 12) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 8) (k := 7) (by decide) (by norm_num) (by norm_num)
      · refine upper_join (b := (230 / 247)) ?_ ?_
        · refine upper_join (b := (154 / 171)) ?_ ?_
          · exact upper_piece (d := 9) (k := 8) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (192 / 209)) ?_ ?_
            · exact upper_piece (d := 11) (k := 10) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 13) (k := 12) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (249 / 266)) ?_ ?_
          · exact upper_piece (d := 14) (k := 13) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (18 / 19)) ?_ ?_
            · exact upper_piece (d := 17) (k := 16) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 2) (k := 2) (by decide) (by norm_num) (by norm_num)

theorem v9_7_lower : Feasible v9_7 (2 / 19) := by
  refine ⟨(1 / 19), ?_⟩
  intro d hd
  change d ∈ [2, 5, 6, 8, 9, 11, 13, 14, 17] at hd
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
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)

theorem v9_7_exact : ExactLoneliness v9_7 (2 / 19) := exact_of_cover v9_7_lower v9_7_upper
theorem v9_7_value : loneliness v9_7 = (2 / 19) := exact_value v9_7_exact

def v10_1 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 9, 16, 30]

theorem v10_1_upper : UpperOn v10_1 (3 / 31) 0 1 := by
  refine upper_join (b := (127 / 279)) ?_ ?_
  · refine upper_join (b := (65 / 279)) ?_ ?_
    · refine upper_join (b := (65 / 496)) ?_ ?_
      · refine upper_join (b := (16 / 155)) ?_ ?_
        · refine upper_join (b := (3 / 31)) ?_ ?_
          · exact upper_piece (d := 1) (k := 0) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 30) (k := 3) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (34 / 279)) ?_ ?_
          · exact upper_piece (d := 9) (k := 1) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 16) (k := 2) (by decide) (by norm_num) (by norm_num)
      · refine upper_join (b := (17 / 93)) ?_ ?_
        · refine upper_join (b := (34 / 217)) ?_ ?_
          · exact upper_piece (d := 7) (k := 1) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 6) (k := 1) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (34 / 155)) ?_ ?_
          · exact upper_piece (d := 5) (k := 1) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 9) (k := 2) (by decide) (by norm_num) (by norm_num)
    · refine upper_join (b := (34 / 93)) ?_ ?_
      · refine upper_join (b := (65 / 217)) ?_ ?_
        · refine upper_join (b := (17 / 62)) ?_ ?_
          · exact upper_piece (d := 4) (k := 1) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 7) (k := 2) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (47 / 155)) ?_ ?_
          · exact upper_piece (d := 30) (k := 9) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 3) (k := 1) (by decide) (by norm_num) (by norm_num)
      · refine upper_join (b := (189 / 496)) ?_ ?_
        · refine upper_join (b := (172 / 465)) ?_ ?_
          · exact upper_piece (d := 30) (k := 11) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 16) (k := 6) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (13 / 31)) ?_ ?_
          · exact upper_piece (d := 5) (k := 2) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (96 / 217)) ?_ ?_
            · exact upper_piece (d := 7) (k := 3) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 9) (k := 4) (by decide) (by norm_num) (by norm_num)
  · refine upper_join (b := (158 / 217)) ?_ ?_
    · refine upper_join (b := (96 / 155)) ?_ ?_
      · refine upper_join (b := (158 / 279)) ?_ ?_
        · refine upper_join (b := (17 / 31)) ?_ ?_
          · exact upper_piece (d := 2) (k := 1) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 9) (k := 5) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (127 / 217)) ?_ ?_
          · exact upper_piece (d := 7) (k := 4) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 5) (k := 3) (by decide) (by norm_num) (by norm_num)
      · refine upper_join (b := (296 / 465)) ?_ ?_
        · refine upper_join (b := (313 / 496)) ?_ ?_
          · exact upper_piece (d := 16) (k := 10) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 30) (k := 19) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (65 / 93)) ?_ ?_
          · exact upper_piece (d := 3) (k := 2) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (109 / 155)) ?_ ?_
            · exact upper_piece (d := 30) (k := 21) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 7) (k := 5) (by decide) (by norm_num) (by norm_num)
    · refine upper_join (b := (79 / 93)) ?_ ?_
      · refine upper_join (b := (220 / 279)) ?_ ?_
        · refine upper_join (b := (24 / 31)) ?_ ?_
          · exact upper_piece (d := 4) (k := 3) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 9) (k := 7) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (127 / 155)) ?_ ?_
          · exact upper_piece (d := 5) (k := 4) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 6) (k := 5) (by decide) (by norm_num) (by norm_num)
      · refine upper_join (b := (437 / 496)) ?_ ?_
        · refine upper_join (b := (27 / 31)) ?_ ?_
          · exact upper_piece (d := 7) (k := 6) (by decide) (by norm_num) (by norm_num)
          · exact upper_piece (d := 16) (k := 14) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (251 / 279)) ?_ ?_
          · exact upper_piece (d := 9) (k := 8) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (28 / 31)) ?_ ?_
            · exact upper_piece (d := 30) (k := 27) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 1) (k := 1) (by decide) (by norm_num) (by norm_num)

theorem v10_1_lower : Feasible v10_1 (3 / 31) := by
  refine ⟨(3 / 31), ?_⟩
  intro d hd
  change d ∈ [1, 2, 3, 4, 5, 6, 7, 9, 16, 30] at hd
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

theorem v10_1_exact : ExactLoneliness v10_1 (3 / 31) := exact_of_cover v10_1_lower v10_1_upper
theorem v10_1_value : loneliness v10_1 = (3 / 31) := exact_value v10_1_exact

def v10_2 : List ℕ := [1, 5, 6, 7, 8, 11, 13, 19, 20, 27]

theorem v10_2_upper : UpperOn v10_2 (3 / 31) 0 1 := by
  refine upper_join (b := (406 / 837)) ?_ ?_
  · refine upper_join (b := (65 / 217)) ?_ ?_
    · refine upper_join (b := (17 / 93)) ?_ ?_
      · refine upper_join (b := (65 / 589)) ?_ ?_
        · refine upper_join (b := (3 / 31)) ?_ ?_
          · exact upper_piece (d := 1) (k := 0) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (13 / 124)) ?_ ?_
            · exact upper_piece (d := 20) (k := 2) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 19) (k := 2) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (17 / 124)) ?_ ?_
          · refine upper_join (b := (32 / 279)) ?_ ?_
            · exact upper_piece (d := 27) (k := 3) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 8) (k := 1) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (34 / 217)) ?_ ?_
            · exact upper_piece (d := 7) (k := 1) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 6) (k := 1) (by decide) (by norm_num) (by norm_num)
      · refine upper_join (b := (96 / 403)) ?_ ?_
        · refine upper_join (b := (34 / 155)) ?_ ?_
          · exact upper_piece (d := 5) (k := 1) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (7 / 31)) ?_ ?_
            · exact upper_piece (d := 27) (k := 6) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 13) (k := 3) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (158 / 589)) ?_ ?_
          · refine upper_join (b := (65 / 248)) ?_ ?_
            · exact upper_piece (d := 8) (k := 2) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 19) (k := 5) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (96 / 341)) ?_ ?_
            · exact upper_piece (d := 11) (k := 3) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 7) (k := 2) (by decide) (by norm_num) (by norm_num)
    · refine upper_join (b := (12 / 31)) ?_ ?_
      · refine upper_join (b := (189 / 589)) ?_ ?_
        · refine upper_join (b := (189 / 620)) ?_ ?_
          · exact upper_piece (d := 20) (k := 6) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (127 / 403)) ?_ ?_
            · exact upper_piece (d := 13) (k := 4) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 19) (k := 6) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (11 / 31)) ?_ ?_
          · refine upper_join (b := (65 / 186)) ?_ ?_
            · exact upper_piece (d := 6) (k := 2) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 20) (k := 7) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (127 / 341)) ?_ ?_
            · exact upper_piece (d := 11) (k := 4) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 8) (k := 3) (by decide) (by norm_num) (by norm_num)
      · refine upper_join (b := (125 / 279)) ?_ ?_
        · refine upper_join (b := (13 / 31)) ?_ ?_
          · exact upper_piece (d := 5) (k := 2) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (96 / 217)) ?_ ?_
            · exact upper_piece (d := 7) (k := 3) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 27) (k := 12) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (189 / 403)) ?_ ?_
          · refine upper_join (b := (158 / 341)) ?_ ?_
            · exact upper_piece (d := 11) (k := 5) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 13) (k := 6) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (282 / 589)) ?_ ?_
            · exact upper_piece (d := 19) (k := 9) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 27) (k := 13) (by decide) (by norm_num) (by norm_num)
  · refine upper_join (b := (282 / 403)) ?_ ?_
    · refine upper_join (b := (127 / 217)) ?_ ?_
      · refine upper_join (b := (313 / 589)) ?_ ?_
        · refine upper_join (b := (16 / 31)) ?_ ?_
          · exact upper_piece (d := 6) (k := 3) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (437 / 837)) ?_ ?_
            · exact upper_piece (d := 27) (k := 14) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 19) (k := 10) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (86 / 155)) ?_ ?_
          · refine upper_join (b := (220 / 403)) ?_ ?_
            · exact upper_piece (d := 13) (k := 7) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 20) (k := 11) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (52 / 93)) ?_ ?_
            · exact upper_piece (d := 27) (k := 15) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 7) (k := 4) (by decide) (by norm_num) (by norm_num)
      · refine upper_join (b := (20 / 31)) ?_ ?_
        · refine upper_join (b := (96 / 155)) ?_ ?_
          · exact upper_piece (d := 5) (k := 3) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (79 / 124)) ?_ ?_
            · exact upper_piece (d := 8) (k := 5) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 11) (k := 7) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (127 / 186)) ?_ ?_
          · refine upper_join (b := (203 / 310)) ?_ ?_
            · exact upper_piece (d := 20) (k := 13) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 6) (k := 4) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (406 / 589)) ?_ ?_
            · exact upper_piece (d := 19) (k := 13) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 13) (k := 9) (by decide) (by norm_num) (by norm_num)
    · refine upper_join (b := (218 / 279)) ?_ ?_
      · refine upper_join (b := (251 / 341)) ?_ ?_
        · refine upper_join (b := (437 / 620)) ?_ ?_
          · exact upper_piece (d := 20) (k := 14) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (158 / 217)) ?_ ?_
            · exact upper_piece (d := 7) (k := 5) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 11) (k := 8) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (189 / 248)) ?_ ?_
          · refine upper_join (b := (23 / 31)) ?_ ?_
            · exact upper_piece (d := 19) (k := 14) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 8) (k := 6) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (313 / 403)) ?_ ?_
            · exact upper_piece (d := 13) (k := 10) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 27) (k := 21) (by decide) (by norm_num) (by norm_num)
      · refine upper_join (b := (55 / 62)) ?_ ?_
        · refine upper_join (b := (79 / 93)) ?_ ?_
          · refine upper_join (b := (127 / 155)) ?_ ?_
            · exact upper_piece (d := 5) (k := 4) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 6) (k := 5) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (27 / 31)) ?_ ?_
            · exact upper_piece (d := 7) (k := 6) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 8) (k := 7) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (530 / 589)) ?_ ?_
          · refine upper_join (b := (83 / 93)) ?_ ?_
            · exact upper_piece (d := 27) (k := 24) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 19) (k := 17) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (561 / 620)) ?_ ?_
            · exact upper_piece (d := 20) (k := 18) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 1) (k := 1) (by decide) (by norm_num) (by norm_num)

theorem v10_2_lower : Feasible v10_2 (3 / 31) := by
  refine ⟨(11 / 31), ?_⟩
  intro d hd
  change d ∈ [1, 5, 6, 7, 8, 11, 13, 19, 20, 27] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_cell (m := 0) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 1) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 4) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 6) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 7) (by norm_num) (by norm_num) (by norm_num)
  · exact lower_cell (m := 9) (by norm_num) (by norm_num) (by norm_num)

theorem v10_2_exact : ExactLoneliness v10_2 (3 / 31) := exact_of_cover v10_2_lower v10_2_upper
theorem v10_2_value : loneliness v10_2 = (3 / 31) := exact_value v10_2_exact

def v10_3 : List ℕ := [2, 6, 8, 9, 10, 11, 13, 14, 17, 19]

theorem v10_3_upper : UpperOn v10_3 (3 / 31) 0 1 := by
  refine upper_join (b := (127 / 279)) ?_ ?_
  · refine upper_join (b := (127 / 527)) ?_ ?_
    · refine upper_join (b := (34 / 279)) ?_ ?_
      · refine upper_join (b := (17 / 217)) ?_ ?_
        · refine upper_join (b := (34 / 589)) ?_ ?_
          · refine upper_join (b := (3 / 62)) ?_ ?_
            · exact upper_piece (d := 2) (k := 0) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 19) (k := 1) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (2 / 31)) ?_ ?_
            · exact upper_piece (d := 17) (k := 1) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 14) (k := 1) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (34 / 341)) ?_ ?_
          · refine upper_join (b := (34 / 403)) ?_ ?_
            · exact upper_piece (d := 13) (k := 1) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 11) (k := 1) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (17 / 155)) ?_ ?_
            · exact upper_piece (d := 10) (k := 1) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 9) (k := 1) (by decide) (by norm_num) (by norm_num)
      · refine upper_join (b := (17 / 93)) ?_ ?_
        · refine upper_join (b := (65 / 434)) ?_ ?_
          · refine upper_join (b := (17 / 124)) ?_ ?_
            · exact upper_piece (d := 8) (k := 1) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 14) (k := 2) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (5 / 31)) ?_ ?_
            · exact upper_piece (d := 13) (k := 2) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 6) (k := 1) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (13 / 62)) ?_ ?_
          · refine upper_join (b := (65 / 341)) ?_ ?_
            · exact upper_piece (d := 11) (k := 2) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 10) (k := 2) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (48 / 217)) ?_ ?_
            · exact upper_piece (d := 14) (k := 3) (by decide) (by norm_num) (by norm_num)
            · refine upper_join (b := (65 / 279)) ?_ ?_
              · exact upper_piece (d := 9) (k := 2) (by decide) (by norm_num) (by norm_num)
              · exact upper_piece (d := 17) (k := 4) (by decide) (by norm_num) (by norm_num)
    · refine upper_join (b := (65 / 186)) ?_ ?_
      · refine upper_join (b := (127 / 434)) ?_ ?_
        · refine upper_join (b := (158 / 589)) ?_ ?_
          · refine upper_join (b := (65 / 248)) ?_ ?_
            · exact upper_piece (d := 8) (k := 2) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 19) (k := 5) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (96 / 341)) ?_ ?_
            · exact upper_piece (d := 11) (k := 3) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 14) (k := 4) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (127 / 403)) ?_ ?_
          · refine upper_join (b := (48 / 155)) ?_ ?_
            · exact upper_piece (d := 10) (k := 3) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 13) (k := 4) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (189 / 589)) ?_ ?_
            · exact upper_piece (d := 19) (k := 6) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 6) (k := 2) (by decide) (by norm_num) (by norm_num)
      · refine upper_join (b := (158 / 403)) ?_ ?_
        · refine upper_join (b := (127 / 341)) ?_ ?_
          · refine upper_join (b := (189 / 527)) ?_ ?_
            · exact upper_piece (d := 17) (k := 6) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 11) (k := 4) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (12 / 31)) ?_ ?_
            · exact upper_piece (d := 8) (k := 3) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 13) (k := 5) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (220 / 527)) ?_ ?_
          · refine upper_join (b := (127 / 310)) ?_ ?_
            · exact upper_piece (d := 10) (k := 4) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 17) (k := 7) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (251 / 589)) ?_ ?_
            · exact upper_piece (d := 19) (k := 8) (by decide) (by norm_num) (by norm_num)
            · refine upper_join (b := (27 / 62)) ?_ ?_
              · exact upper_piece (d := 14) (k := 6) (by decide) (by norm_num) (by norm_num)
              · exact upper_piece (d := 9) (k := 4) (by decide) (by norm_num) (by norm_num)
  · refine upper_join (b := (23 / 31)) ?_ ?_
    · refine upper_join (b := (79 / 124)) ?_ ?_
      · refine upper_join (b := (344 / 589)) ?_ ?_
        · refine upper_join (b := (158 / 279)) ?_ ?_
          · refine upper_join (b := (17 / 31)) ?_ ?_
            · exact upper_piece (d := 2) (k := 1) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 9) (k := 5) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (251 / 434)) ?_ ?_
            · exact upper_piece (d := 14) (k := 8) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 19) (k := 11) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (189 / 310)) ?_ ?_
          · refine upper_join (b := (313 / 527)) ?_ ?_
            · exact upper_piece (d := 17) (k := 10) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 10) (k := 6) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (251 / 403)) ?_ ?_
            · exact upper_piece (d := 13) (k := 8) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 8) (k := 5) (by decide) (by norm_num) (by norm_num)
      · refine upper_join (b := (406 / 589)) ?_ ?_
        · refine upper_join (b := (344 / 527)) ?_ ?_
          · refine upper_join (b := (141 / 217)) ?_ ?_
            · exact upper_piece (d := 14) (k := 9) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 17) (k := 11) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (127 / 186)) ?_ ?_
            · exact upper_piece (d := 6) (k := 4) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 19) (k := 13) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (22 / 31)) ?_ ?_
          · refine upper_join (b := (282 / 403)) ?_ ?_
            · exact upper_piece (d := 13) (k := 9) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 10) (k := 7) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (313 / 434)) ?_ ?_
            · exact upper_piece (d := 14) (k := 10) (by decide) (by norm_num) (by norm_num)
            · refine upper_join (b := (251 / 341)) ?_ ?_
              · exact upper_piece (d := 11) (k := 8) (by decide) (by norm_num) (by norm_num)
              · exact upper_piece (d := 19) (k := 14) (by decide) (by norm_num) (by norm_num)
    · refine upper_join (b := (375 / 434)) ?_ ?_
      · refine upper_join (b := (468 / 589)) ?_ ?_
        · refine upper_join (b := (313 / 403)) ?_ ?_
          · refine upper_join (b := (189 / 248)) ?_ ?_
            · exact upper_piece (d := 8) (k := 6) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 13) (k := 10) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (220 / 279)) ?_ ?_
            · exact upper_piece (d := 9) (k := 7) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 19) (k := 15) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (282 / 341)) ?_ ?_
          · refine upper_join (b := (251 / 310)) ?_ ?_
            · exact upper_piece (d := 10) (k := 8) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 11) (k := 9) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (79 / 93)) ?_ ?_
            · exact upper_piece (d := 6) (k := 5) (by decide) (by norm_num) (by norm_num)
            · refine upper_join (b := (344 / 403)) ?_ ?_
              · exact upper_piece (d := 13) (k := 11) (by decide) (by norm_num) (by norm_num)
              · exact upper_piece (d := 14) (k := 12) (by decide) (by norm_num) (by norm_num)
      · refine upper_join (b := (313 / 341)) ?_ ?_
        · refine upper_join (b := (251 / 279)) ?_ ?_
          · refine upper_join (b := (55 / 62)) ?_ ?_
            · exact upper_piece (d := 8) (k := 7) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 9) (k := 8) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (141 / 155)) ?_ ?_
            · exact upper_piece (d := 10) (k := 9) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 11) (k := 10) (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (29 / 31)) ?_ ?_
          · refine upper_join (b := (375 / 403)) ?_ ?_
            · exact upper_piece (d := 13) (k := 12) (by decide) (by norm_num) (by norm_num)
            · exact upper_piece (d := 14) (k := 13) (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (499 / 527)) ?_ ?_
            · exact upper_piece (d := 17) (k := 16) (by decide) (by norm_num) (by norm_num)
            · refine upper_join (b := (561 / 589)) ?_ ?_
              · exact upper_piece (d := 19) (k := 18) (by decide) (by norm_num) (by norm_num)
              · exact upper_piece (d := 2) (k := 2) (by decide) (by norm_num) (by norm_num)

theorem v10_3_lower : Feasible v10_3 (3 / 31) := by
  refine ⟨(2 / 31), ?_⟩
  intro d hd
  change d ∈ [2, 6, 8, 9, 10, 11, 13, 14, 17, 19] at hd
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

theorem v10_3_exact : ExactLoneliness v10_3 (3 / 31) := exact_of_cover v10_3_lower v10_3_upper
theorem v10_3_value : loneliness v10_3 = (3 / 31) := exact_value v10_3_exact

end LonelyRunner
