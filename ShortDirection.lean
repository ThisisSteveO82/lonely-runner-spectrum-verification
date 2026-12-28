import LonelyRunner.ModularBase

/-! Analytic short-direction certificate. The geometric plane gap remains
an explicit premise, not an assertion that the plane classification is proved. -/
namespace LonelyRunner

def PlaneFeasible {n : ℕ} (v : Fin n → ℕ) (z : Fin n → ℤ) (g : ℝ) : Prop :=
  ∃ a b : ℝ, ∀ (i : Fin n) (k : ℤ), g ≤ |(v i : ℝ)*a+(z i : ℝ)*b-(k : ℝ)|

/-- Rounding the second coefficient to the nearest integer loses at most
max |w_i|/(2M) in separation, when w_i=t*v_i+M*z_i. -/
theorem short_direction_feasible {n : ℕ} {v : Fin n → ℕ} {z w : Fin n → ℤ}
    {M : ℕ} {t : ℤ} {r g : ℝ} (hM : 0 < M) (hgr : r ≤ g)
    (hcong : ∀ i, w i = t*(v i : ℤ)+(M : ℤ)*z i)
    (hshort : ∀ i, |(w i : ℝ)| ≤ 2*(M : ℝ)*(g-r))
    (hplane : PlaneFeasible v z g) : Feasible (List.ofFn v) r := by
  obtain ⟨a,b,hplane⟩ := hplane
  let j : ℤ := ⌊b+(1/2:ℝ)⌋
  let β := b-(j : ℝ)
  have hβ : |β| ≤ 1/2 := by
    have hl : (j : ℝ) ≤ b+1/2 := Int.floor_le _
    have hu : b+1/2 < (j : ℝ)+1 := Int.lt_floor_add_one _
    rw [abs_le]
    constructor <;> dsimp [β] <;> linarith
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  let α := a-(t : ℝ)*β/(M : ℝ)
  refine ⟨α, ?_⟩
  intro d hd k
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd
  have hc : (w i : ℝ)=(t : ℝ)*(v i : ℝ)+(M : ℝ)*(z i : ℝ) := by exact_mod_cast hcong i
  have he : (v i : ℝ)*a+(z i : ℝ)*b-((k+(z i)*j : ℤ) : ℝ) =
      (v i : ℝ)*α-(k : ℝ)+(w i : ℝ)*β/(M : ℝ) := by
    push_cast
    dsimp [α,β]
    rw [hc]
    field_simp [hMR.ne']
    ring
  have hsep := hplane i (k+z i*j)
  rw [he] at hsep
  have herr : |(w i : ℝ)*β/(M : ℝ)| ≤ g-r := by
    rw [abs_div, abs_of_pos hMR, abs_mul]
    apply (div_le_iff₀ hMR).mpr
    have hh := mul_le_mul (hshort i) hβ (abs_nonneg β) (by nlinarith : 0 ≤ 2*(M : ℝ)*(g-r))
    nlinarith
  have htri := abs_add_le ((v i : ℝ)*α-(k : ℝ)) ((w i : ℝ)*β/(M : ℝ))
  linarith

/-- If an independent short direction would yield a plane witness, then it
must be parallel to v. This is the exact conditional certificate used in the tree. -/
theorem short_direction_parallel {n : ℕ} {v : Fin n → ℕ} {z w : Fin n → ℤ}
    {M : ℕ} {t : ℤ} {r g : ℝ} (hM : 0 < M) (hgr : r ≤ g)
    (hnear : ¬ Feasible (List.ofFn v) r)
    (hcong : ∀ i, w i = t*(v i : ℤ)+(M : ℤ)*z i)
    (hshort : ∀ i, |(w i : ℝ)| ≤ 2*(M : ℝ)*(g-r))
    (hgap : (¬ ∃ c : ℝ, ∀ i, (w i : ℝ)=c*(v i : ℝ)) → PlaneFeasible v z g) :
    ∃ c : ℝ, ∀ i, (w i : ℝ)=c*(v i : ℝ) := by
  by_contra hp
  exact hnear (short_direction_feasible hM hgr hcong hshort (hgap hp))

/-- Nine-speed constant 153, at plane gap 2/17. -/
theorem short_direction_nine {v : Fin 9 → ℕ} {z w : Fin 9 → ℤ} {M : ℕ} {t : ℤ}
    (hM : 0 < M) (hnear : ¬ Feasible (List.ofFn v) (1/9))
    (hcong : ∀ i, w i=t*(v i : ℤ)+(M : ℤ)*z i)
    (hshort : ∀ i, 153*|(w i : ℤ)| ≤ 2*(M : ℤ))
    (hgap : (¬ ∃ c : ℝ, ∀ i, (w i : ℝ)=c*(v i : ℝ)) → PlaneFeasible v z (2/17)) :
    ∃ c : ℝ, ∀ i, (w i : ℝ)=c*(v i : ℝ) := by
  apply short_direction_parallel hM (by norm_num : (1:ℝ)/9 ≤ 2/17) hnear hcong ?_ hgap
  intro i
  have hi : (153:ℝ)*|(w i : ℝ)| ≤ 2*(M : ℝ) := by exact_mod_cast hshort i
  linarith

/-- Ten-speed constant 95, at plane gap 2/19. -/
theorem short_direction_ten {v : Fin 10 → ℕ} {z w : Fin 10 → ℤ} {M : ℕ} {t : ℤ}
    (hM : 0 < M) (hnear : ¬ Feasible (List.ofFn v) (1/10))
    (hcong : ∀ i, w i=t*(v i : ℤ)+(M : ℤ)*z i)
    (hshort : ∀ i, 95*|(w i : ℤ)| ≤ (M : ℤ))
    (hgap : (¬ ∃ c : ℝ, ∀ i, (w i : ℝ)=c*(v i : ℝ)) → PlaneFeasible v z (2/19)) :
    ∃ c : ℝ, ∀ i, (w i : ℝ)=c*(v i : ℝ) := by
  apply short_direction_parallel hM (by norm_num : (1:ℝ)/10 ≤ 2/19) hnear hcong ?_ hgap
  intro i
  have hi : (95:ℝ)*|(w i : ℝ)| ≤ (M : ℝ) := by exact_mod_cast hshort i
  linarith

end LonelyRunner
