import LonelyRunner.FamilyBase

/-! Parametric exact values, generated interval covers for the two fixed cores. -/
namespace LonelyRunner
set_option maxHeartbeats 0

theorem family9_upper (s : ℕ) (hs : 0 < s) :
    UpperOn (family 9 s) (familyRadius 9 s) 0 1 := by
  refine upper_join (b := (1 / 2)) ?_ ?_
  · refine upper_join (b := (1 / 4)) ?_ ?_
    · refine upper_join (b := (11 / 70)) ?_ ?_
      · refine upper_join (b := (1 / 8)) ?_ ?_
        · refine upper_join (b := (1 / 9)) ?_ ?_
          · exact family_peak_left (k := 1) (d := 1) (z := 0) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
          · exact family_peak_right (k := 1) (d := 8) (z := 1) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
        · refine upper_join (b := (11 / 80)) ?_ ?_
          · exact family_baseline_piece (d := 8) (z := 1) hs (by decide) (by norm_num) (by norm_num)
          · exact family_baseline_piece (d := 7) (z := 1) hs (by decide) (by norm_num) (by norm_num)
      · refine upper_join (b := (11 / 50)) ?_ ?_
        · refine upper_join (b := (11 / 60)) ?_ ?_
          · exact family_baseline_piece (d := 6) (z := 1) hs (by decide) (by norm_num) (by norm_num)
          · exact family_baseline_piece (d := 5) (z := 1) hs (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (2 / 9)) ?_ ?_
          · exact family_peak_left (k := 2) (d := 5) (z := 1) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
          · exact family_peak_right (k := 2) (d := 4) (z := 1) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    · refine upper_join (b := (31 / 80)) ?_ ?_
      · refine upper_join (b := (3 / 10)) ?_ ?_
        · refine upper_join (b := (11 / 40)) ?_ ?_
          · exact family_baseline_piece (d := 4) (z := 1) hs (by decide) (by norm_num) (by norm_num)
          · exact family_baseline_piece (d := 7) (z := 2) hs (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (11 / 30)) ?_ ?_
          · exact family_baseline_piece (d := 3) (z := 1) hs (by decide) (by norm_num) (by norm_num)
          · exact family_baseline_piece (d := 8) (z := 3) hs (by decide) (by norm_num) (by norm_num)
      · refine upper_join (b := (31 / 70)) ?_ ?_
        · refine upper_join (b := (21 / 50)) ?_ ?_
          · exact family_baseline_piece (d := 5) (z := 2) hs (by decide) (by norm_num) (by norm_num)
          · exact family_baseline_piece (d := 7) (z := 3) hs (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (4 / 9)) ?_ ?_
          · exact family_peak_left (k := 4) (d := 7) (z := 3) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
          · exact family_peak_right (k := 4) (d := 2) (z := 1) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
  · refine upper_join (b := (31 / 40)) ?_ ?_
    · refine upper_join (b := (31 / 50)) ?_ ?_
      · refine upper_join (b := (4 / 7)) ?_ ?_
        · refine upper_join (b := (5 / 9)) ?_ ?_
          · exact family_peak_left (k := 5) (d := 2) (z := 1) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
          · exact family_peak_right (k := 5) (d := 7) (z := 4) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
        · refine upper_join (b := (41 / 70)) ?_ ?_
          · exact family_baseline_piece (d := 7) (z := 4) hs (by decide) (by norm_num) (by norm_num)
          · exact family_baseline_piece (d := 5) (z := 3) hs (by decide) (by norm_num) (by norm_num)
      · refine upper_join (b := (7 / 10)) ?_ ?_
        · refine upper_join (b := (51 / 80)) ?_ ?_
          · exact family_baseline_piece (d := 8) (z := 5) hs (by decide) (by norm_num) (by norm_num)
          · exact family_baseline_piece (d := 3) (z := 2) hs (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (51 / 70)) ?_ ?_
          · exact family_baseline_piece (d := 7) (z := 5) hs (by decide) (by norm_num) (by norm_num)
          · exact family_baseline_piece (d := 4) (z := 3) hs (by decide) (by norm_num) (by norm_num)
    · refine upper_join (b := (17 / 20)) ?_ ?_
      · refine upper_join (b := (4 / 5)) ?_ ?_
        · refine upper_join (b := (7 / 9)) ?_ ?_
          · exact family_peak_left (k := 7) (d := 4) (z := 3) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
          · exact family_peak_right (k := 7) (d := 5) (z := 4) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
        · refine upper_join (b := (41 / 50)) ?_ ?_
          · exact family_baseline_piece (d := 5) (z := 4) hs (by decide) (by norm_num) (by norm_num)
          · exact family_baseline_piece (d := 6) (z := 5) hs (by decide) (by norm_num) (by norm_num)
      · refine upper_join (b := (71 / 80)) ?_ ?_
        · refine upper_join (b := (61 / 70)) ?_ ?_
          · exact family_baseline_piece (d := 7) (z := 6) hs (by decide) (by norm_num) (by norm_num)
          · exact family_baseline_piece (d := 8) (z := 7) hs (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (8 / 9)) ?_ ?_
          · exact family_peak_left (k := 8) (d := 8) (z := 7) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
          · exact family_peak_right (k := 8) (d := 1) (z := 1) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)

theorem family9_exact (s : ℕ) (hs : 0 < s) :
    ExactLoneliness (family 9 s) (familyRadius 9 s) :=
  exact_of_cover (family_lower (by decide) hs) (family9_upper s hs)

theorem family9_value (s : ℕ) (hs : 0 < s) :
    loneliness ([1, 2, 3, 4, 5, 6, 7, 8] ++ [9*s]) = (s : ℝ) / (9*(s : ℝ)+1) :=
  exact_value (family9_exact s hs)

theorem family9_below (s : ℕ) (hs : 0 < s) : loneliness (family 9 s) < 1/9 := by
  rw [exact_value (family9_exact s hs)]
  exact family_radius_lt (by decide) s

theorem family10_upper (s : ℕ) (hs : 0 < s) :
    UpperOn (family 10 s) (familyRadius 10 s) 0 1 := by
  refine upper_join (b := (5 / 11)) ?_ ?_
  · refine upper_join (b := (23 / 99)) ?_ ?_
    · refine upper_join (b := (3 / 22)) ?_ ?_
      · refine upper_join (b := (1 / 9)) ?_ ?_
        · refine upper_join (b := (1 / 10)) ?_ ?_
          · exact family_peak_left (k := 1) (d := 1) (z := 0) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
          · exact family_peak_right (k := 1) (d := 9) (z := 1) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
        · refine upper_join (b := (4 / 33)) ?_ ?_
          · exact family_baseline_piece (d := 9) (z := 1) hs (by decide) (by norm_num) (by norm_num)
          · exact family_baseline_piece (d := 8) (z := 1) hs (by decide) (by norm_num) (by norm_num)
      · refine upper_join (b := (2 / 11)) ?_ ?_
        · refine upper_join (b := (12 / 77)) ?_ ?_
          · exact family_baseline_piece (d := 7) (z := 1) hs (by decide) (by norm_num) (by norm_num)
          · exact family_baseline_piece (d := 6) (z := 1) hs (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (12 / 55)) ?_ ?_
          · exact family_baseline_piece (d := 5) (z := 1) hs (by decide) (by norm_num) (by norm_num)
          · exact family_baseline_piece (d := 9) (z := 2) hs (by decide) (by norm_num) (by norm_num)
    · refine upper_join (b := (1 / 3)) ?_ ?_
      · refine upper_join (b := (23 / 77)) ?_ ?_
        · refine upper_join (b := (3 / 11)) ?_ ?_
          · exact family_baseline_piece (d := 4) (z := 1) hs (by decide) (by norm_num) (by norm_num)
          · exact family_baseline_piece (d := 7) (z := 2) hs (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (3 / 10)) ?_ ?_
          · exact family_peak_left (k := 3) (d := 7) (z := 2) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
          · exact family_peak_right (k := 3) (d := 3) (z := 1) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
      · refine upper_join (b := (17 / 44)) ?_ ?_
        · refine upper_join (b := (4 / 11)) ?_ ?_
          · exact family_baseline_piece (d := 3) (z := 1) hs (by decide) (by norm_num) (by norm_num)
          · exact family_baseline_piece (d := 8) (z := 3) hs (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (23 / 55)) ?_ ?_
          · exact family_baseline_piece (d := 5) (z := 2) hs (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (34 / 77)) ?_ ?_
            · exact family_baseline_piece (d := 7) (z := 3) hs (by decide) (by norm_num) (by norm_num)
            · exact family_baseline_piece (d := 9) (z := 4) hs (by decide) (by norm_num) (by norm_num)
  · refine upper_join (b := (8 / 11)) ?_ ?_
    · refine upper_join (b := (34 / 55)) ?_ ?_
      · refine upper_join (b := (56 / 99)) ?_ ?_
        · refine upper_join (b := (6 / 11)) ?_ ?_
          · exact family_baseline_piece (d := 2) (z := 1) hs (by decide) (by norm_num) (by norm_num)
          · exact family_baseline_piece (d := 9) (z := 5) hs (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (45 / 77)) ?_ ?_
          · exact family_baseline_piece (d := 7) (z := 4) hs (by decide) (by norm_num) (by norm_num)
          · exact family_baseline_piece (d := 5) (z := 3) hs (by decide) (by norm_num) (by norm_num)
      · refine upper_join (b := (23 / 33)) ?_ ?_
        · refine upper_join (b := (7 / 11)) ?_ ?_
          · exact family_baseline_piece (d := 8) (z := 5) hs (by decide) (by norm_num) (by norm_num)
          · exact family_baseline_piece (d := 3) (z := 2) hs (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (7 / 10)) ?_ ?_
          · exact family_peak_left (k := 7) (d := 3) (z := 2) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
          · refine upper_join (b := (5 / 7)) ?_ ?_
            · exact family_peak_right (k := 7) (d := 7) (z := 5) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
            · exact family_baseline_piece (d := 7) (z := 5) hs (by decide) (by norm_num) (by norm_num)
    · refine upper_join (b := (28 / 33)) ?_ ?_
      · refine upper_join (b := (26 / 33)) ?_ ?_
        · refine upper_join (b := (17 / 22)) ?_ ?_
          · exact family_baseline_piece (d := 4) (z := 3) hs (by decide) (by norm_num) (by norm_num)
          · exact family_baseline_piece (d := 9) (z := 7) hs (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (9 / 11)) ?_ ?_
          · exact family_baseline_piece (d := 5) (z := 4) hs (by decide) (by norm_num) (by norm_num)
          · exact family_baseline_piece (d := 6) (z := 5) hs (by decide) (by norm_num) (by norm_num)
      · refine upper_join (b := (39 / 44)) ?_ ?_
        · refine upper_join (b := (67 / 77)) ?_ ?_
          · exact family_baseline_piece (d := 7) (z := 6) hs (by decide) (by norm_num) (by norm_num)
          · exact family_baseline_piece (d := 8) (z := 7) hs (by decide) (by norm_num) (by norm_num)
        · refine upper_join (b := (89 / 99)) ?_ ?_
          · exact family_baseline_piece (d := 9) (z := 8) hs (by decide) (by norm_num) (by norm_num)
          · refine upper_join (b := (9 / 10)) ?_ ?_
            · exact family_peak_left (k := 9) (d := 9) (z := 8) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
            · exact family_peak_right (k := 9) (d := 1) (z := 1) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)

theorem family10_exact (s : ℕ) (hs : 0 < s) :
    ExactLoneliness (family 10 s) (familyRadius 10 s) :=
  exact_of_cover (family_lower (by decide) hs) (family10_upper s hs)

theorem family10_value (s : ℕ) (hs : 0 < s) :
    loneliness ([1, 2, 3, 4, 5, 6, 7, 8, 9] ++ [10*s]) = (s : ℝ) / (10*(s : ℝ)+1) :=
  exact_value (family10_exact s hs)

theorem family10_below (s : ℕ) (hs : 0 < s) : loneliness (family 10 s) < 1/10 := by
  rw [exact_value (family10_exact s hs)]
  exact family_radius_lt (by decide) s

end LonelyRunner
