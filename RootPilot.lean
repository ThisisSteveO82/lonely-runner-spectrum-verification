import LonelyRunner.RootBase

/-! Exact root-stage pilot for p=13 (nine speeds), p=17,19 (ten speeds). -/
namespace LonelyRunner
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def roots13 : List (List ℕ) := [[1, 1, 1, 1, 2, 3, 4, 5, 6], [1, 1, 1, 2, 2, 3, 4, 5, 6], [1, 1, 1, 2, 3, 3, 4, 5, 6], [1, 1, 1, 2, 3, 4, 4, 5, 6], [1, 1, 1, 2, 3, 4, 5, 5, 6], [1, 1, 1, 2, 3, 4, 5, 6, 6], [1, 1, 2, 2, 3, 3, 4, 5, 6], [1, 1, 2, 2, 3, 4, 4, 5, 6], [1, 1, 2, 2, 3, 4, 5, 5, 6], [1, 1, 2, 3, 3, 4, 4, 5, 6]]

theorem roots13_count : roots13.length=10 := by decide
theorem root13_single_bad : ∀ a : Fin 6, ∃ t : Fin 13, ∀ b : Fin 6,
    9*folded 13 (t.val*(b.val+1)) < 13 ↔ b=a := by decide

theorem root13_table ( a b c : Fin 6) :
    ∃ u : Fin 13, ∃ i : Fin roots13.length, 0 < u.val ∧
      ((rootSupport 6 ++ [a.val+1, b.val+1, c.val+1]).map (fun d => folded 13 (u.val*d))).Perm (roots13.get i) := by
  revert a b c
  decide

theorem roots13_distinct_orbits : ∀ i j : Fin roots13.length, ∀ u : Fin 13,
    0 < u.val → ((roots13.get i).map (fun d => folded 13 (u.val*d))).Perm (roots13.get j) → i=j := by decide

theorem roots13_witnessless_check : ∀ i : Fin roots13.length, ∀ t : Fin 13,
    ((roots13.get i).any (fun d => 9*folded 13 (t.val*d) < 13)) = true := by decide

theorem root13_cover (v : List ℕ) (hlen : v.length=9)
    (hbound : ∀ d ∈ v, 1 ≤ d ∧ d ≤ 6) (hno : GridWitnessless v 9 13) :
    ∃ u : ℕ, 0 < u ∧ u < 13 ∧ ∃ r ∈ roots13, (v.map (fun d => folded 13 (u*d))).Perm r := by
  have hs := forced_full_support hbound root13_single_bad hno
  obtain ⟨extra, hlen', he, hp⟩ := root_extra_decomposition hlen hs
  change extra.length=3 at hlen'
  obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.mp hlen'
  obtain ⟨ha1,ha2⟩ := hbound a (he a (by simp))
  let ai : Fin 6 := ⟨a-1, by omega⟩
  have ha : ai.val+1=a := by dsimp [ai]; omega
  obtain ⟨hb1,hb2⟩ := hbound b (he b (by simp))
  let bi : Fin 6 := ⟨b-1, by omega⟩
  have hb : bi.val+1=b := by dsimp [bi]; omega
  obtain ⟨hc1,hc2⟩ := hbound c (he c (by simp))
  let ci : Fin 6 := ⟨c-1, by omega⟩
  have hc : ci.val+1=c := by dsimp [ci]; omega
  obtain ⟨u,i,hu,hr⟩ := root13_table ai bi ci
  rw [ha, hb, hc] at hr
  exact ⟨u.val,hu,u.isLt,roots13.get i,List.get_mem _ _,(hp.map _).trans hr⟩

def roots17 : List (List ℕ) := [[1, 1, 1, 2, 3, 4, 5, 6, 7, 8], [1, 1, 2, 2, 3, 4, 5, 6, 7, 8], [1, 1, 2, 3, 3, 4, 5, 6, 7, 8], [1, 1, 2, 3, 4, 4, 5, 6, 7, 8], [1, 1, 2, 3, 4, 5, 5, 6, 7, 8]]

theorem roots17_count : roots17.length=5 := by decide
theorem root17_single_bad : ∀ a : Fin 8, ∃ t : Fin 17, ∀ b : Fin 8,
    10*folded 17 (t.val*(b.val+1)) < 17 ↔ b=a := by decide

theorem root17_table ( a b : Fin 8) :
    ∃ u : Fin 17, ∃ i : Fin roots17.length, 0 < u.val ∧
      ((rootSupport 8 ++ [a.val+1, b.val+1]).map (fun d => folded 17 (u.val*d))).Perm (roots17.get i) := by
  revert a b
  decide

theorem roots17_distinct_orbits : ∀ i j : Fin roots17.length, ∀ u : Fin 17,
    0 < u.val → ((roots17.get i).map (fun d => folded 17 (u.val*d))).Perm (roots17.get j) → i=j := by decide

theorem roots17_witnessless_check : ∀ i : Fin roots17.length, ∀ t : Fin 17,
    ((roots17.get i).any (fun d => 10*folded 17 (t.val*d) < 17)) = true := by decide

theorem root17_cover (v : List ℕ) (hlen : v.length=10)
    (hbound : ∀ d ∈ v, 1 ≤ d ∧ d ≤ 8) (hno : GridWitnessless v 10 17) :
    ∃ u : ℕ, 0 < u ∧ u < 17 ∧ ∃ r ∈ roots17, (v.map (fun d => folded 17 (u*d))).Perm r := by
  have hs := forced_full_support hbound root17_single_bad hno
  obtain ⟨extra, hlen', he, hp⟩ := root_extra_decomposition hlen hs
  change extra.length=2 at hlen'
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hlen'
  obtain ⟨ha1,ha2⟩ := hbound a (he a (by simp))
  let ai : Fin 8 := ⟨a-1, by omega⟩
  have ha : ai.val+1=a := by dsimp [ai]; omega
  obtain ⟨hb1,hb2⟩ := hbound b (he b (by simp))
  let bi : Fin 8 := ⟨b-1, by omega⟩
  have hb : bi.val+1=b := by dsimp [bi]; omega
  obtain ⟨u,i,hu,hr⟩ := root17_table ai bi
  rw [ha, hb] at hr
  exact ⟨u.val,hu,u.isLt,roots17.get i,List.get_mem _ _,(hp.map _).trans hr⟩

def roots19 : List (List ℕ) := [[1, 1, 2, 3, 4, 5, 6, 7, 8, 9]]

theorem roots19_count : roots19.length=1 := by decide
theorem root19_single_bad : ∀ a : Fin 9, ∃ t : Fin 19, ∀ b : Fin 9,
    10*folded 19 (t.val*(b.val+1)) < 19 ↔ b=a := by decide

theorem root19_table ( a : Fin 9) :
    ∃ u : Fin 19, ∃ i : Fin roots19.length, 0 < u.val ∧
      ((rootSupport 9 ++ [a.val+1]).map (fun d => folded 19 (u.val*d))).Perm (roots19.get i) := by
  revert a
  decide

theorem roots19_distinct_orbits : ∀ i j : Fin roots19.length, ∀ u : Fin 19,
    0 < u.val → ((roots19.get i).map (fun d => folded 19 (u.val*d))).Perm (roots19.get j) → i=j := by decide

theorem roots19_witnessless_check : ∀ i : Fin roots19.length, ∀ t : Fin 19,
    ((roots19.get i).any (fun d => 10*folded 19 (t.val*d) < 19)) = true := by decide

theorem root19_cover (v : List ℕ) (hlen : v.length=10)
    (hbound : ∀ d ∈ v, 1 ≤ d ∧ d ≤ 9) (hno : GridWitnessless v 10 19) :
    ∃ u : ℕ, 0 < u ∧ u < 19 ∧ ∃ r ∈ roots19, (v.map (fun d => folded 19 (u*d))).Perm r := by
  have hs := forced_full_support hbound root19_single_bad hno
  obtain ⟨extra, hlen', he, hp⟩ := root_extra_decomposition hlen hs
  change extra.length=1 at hlen'
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hlen'
  obtain ⟨ha1,ha2⟩ := hbound a (he a (by simp))
  let ai : Fin 9 := ⟨a-1, by omega⟩
  have ha : ai.val+1=a := by dsimp [ai]; omega
  obtain ⟨u,i,hu,hr⟩ := root19_table ai
  rw [ha] at hr
  exact ⟨u.val,hu,u.isLt,roots19.get i,List.get_mem _ _,(hp.map _).trans hr⟩

end LonelyRunner
