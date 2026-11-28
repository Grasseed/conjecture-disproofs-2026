import ConjectureDisproofs.GeneralizedPetersen
import ConjectureDisproofs.GeneralizedPetersenPoly

/-!
### Laguerre obstruction for GP(9,2) and GP(10,2)

This module closes the disproof of the Parity Conjecture of arXiv:2601.03293v1.
-/

namespace ConjectureDisproofs

open BigOperators Finset Polynomial

/- closed values of `Nat.choose` used by the shifted-coefficient computations -/
private theorem ch92_0_2 : Nat.choose 2 0 = 1 := by decide
private theorem ch92_0_3 : Nat.choose 3 0 = 1 := by decide
private theorem ch92_0_4 : Nat.choose 4 0 = 1 := by decide
private theorem ch92_0_5 : Nat.choose 5 0 = 1 := by decide
private theorem ch92_0_6 : Nat.choose 6 0 = 1 := by decide
private theorem ch92_0_7 : Nat.choose 7 0 = 1 := by decide
private theorem ch92_1_2 : Nat.choose 2 1 = 2 := by decide
private theorem ch92_1_3 : Nat.choose 3 1 = 3 := by decide
private theorem ch92_1_4 : Nat.choose 4 1 = 4 := by decide
private theorem ch92_1_5 : Nat.choose 5 1 = 5 := by decide
private theorem ch92_1_6 : Nat.choose 6 1 = 6 := by decide
private theorem ch92_1_7 : Nat.choose 7 1 = 7 := by decide
private theorem ch92_2_2 : Nat.choose 2 2 = 1 := by decide
private theorem ch92_2_3 : Nat.choose 3 2 = 3 := by decide
private theorem ch92_2_4 : Nat.choose 4 2 = 6 := by decide
private theorem ch92_2_5 : Nat.choose 5 2 = 10 := by decide
private theorem ch92_2_6 : Nat.choose 6 2 = 15 := by decide
private theorem ch92_2_7 : Nat.choose 7 2 = 21 := by decide

private theorem hc92ne : (indepPoly (GP 9 2)).eval ((-8/9 : ℝ)) ≠ 0 := by
  rw [indepPoly_gp92]
  norm_num [eval_add, eval_mul, eval_C, eval_X, eval_pow]

private theorem hg92_0 :
    ((C (1 : ℝ) + C (18 : ℝ) * X ^ (1 + 0) + C (126 : ℝ) * X ^ (1 + 1) + C (438 : ℝ) * X ^ (1 + 2) + C (801 : ℝ) * X ^ (1 + 3) + C (747 : ℝ) * X ^ (1 + 4) + C (303 : ℝ) * X ^ (1 + 5) + C (27 : ℝ) * X ^ (1 + 6)).comp (X + C (-8/9 : ℝ))).coeff 0 = (5017/59049 : ℝ) := by
  simp only [add_comp, mul_comp, C_comp, X_pow_comp, coeff_add, coeff_C_mul, coeff_C, coeff_X_add_C_pow]
  rw [ch92_0_2,ch92_0_3,ch92_0_4,ch92_0_5,ch92_0_6,ch92_0_7]
  try norm_num

private theorem hg92_1 :
    ((C (1 : ℝ) + C (18 : ℝ) * X ^ (1 + 0) + C (126 : ℝ) * X ^ (1 + 1) + C (438 : ℝ) * X ^ (1 + 2) + C (801 : ℝ) * X ^ (1 + 3) + C (747 : ℝ) * X ^ (1 + 4) + C (303 : ℝ) * X ^ (1 + 5) + C (27 : ℝ) * X ^ (1 + 6)).comp (X + C (-8/9 : ℝ))).coeff 1 = (-(38186/19683) : ℝ) := by
  simp only [add_comp, mul_comp, C_comp, X_pow_comp, coeff_add, coeff_C_mul, coeff_C, coeff_X_add_C_pow]
  rw [ch92_1_2,ch92_1_3,ch92_1_4,ch92_1_5,ch92_1_6,ch92_1_7]
  try norm_num

private theorem hg92_2 :
    ((C (1 : ℝ) + C (18 : ℝ) * X ^ (1 + 0) + C (126 : ℝ) * X ^ (1 + 1) + C (438 : ℝ) * X ^ (1 + 2) + C (801 : ℝ) * X ^ (1 + 3) + C (747 : ℝ) * X ^ (1 + 4) + C (303 : ℝ) * X ^ (1 + 5) + C (27 : ℝ) * X ^ (1 + 6)).comp (X + C (-8/9 : ℝ))).coeff 2 = (23102/729 : ℝ) := by
  simp only [add_comp, mul_comp, C_comp, X_pow_comp, coeff_add, coeff_C_mul, coeff_C, coeff_X_add_C_pow]
  rw [ch92_2_2,ch92_2_3,ch92_2_4,ch92_2_5,ch92_2_6,ch92_2_7]
  try norm_num

theorem gp_9_2_not_real_rooted : ¬ Splits (indepPoly (GP 9 2)) := by
  intro hS
  have hL := laguerre_of_splits hS ((-8/9 : ℝ)) hc92ne
  rw [hnd92, indepPoly_gp92] at hL
  have key : ((↑(7 : ℕ) : ℝ) - 1) * ((((C (1 : ℝ) + C (18 : ℝ) * X ^ (1 + 0) + C (126 : ℝ) * X ^ (1 + 1) + C (438 : ℝ) * X ^ (1 + 2) + C (801 : ℝ) * X ^ (1 + 3) + C (747 : ℝ) * X ^ (1 + 4) + C (303 : ℝ) * X ^ (1 + 5) + C (27 : ℝ) * X ^ (1 + 6))).comp (X + C ((-8/9 : ℝ) : ℝ)))).coeff 1 ^ 2 ≥
      2 * (↑(7 : ℕ) : ℝ) * ((((C (1 : ℝ) + C (18 : ℝ) * X ^ (1 + 0) + C (126 : ℝ) * X ^ (1 + 1) + C (438 : ℝ) * X ^ (1 + 2) + C (801 : ℝ) * X ^ (1 + 3) + C (747 : ℝ) * X ^ (1 + 4) + C (303 : ℝ) * X ^ (1 + 5) + C (27 : ℝ) * X ^ (1 + 6))).comp (X + C ((-8/9 : ℝ) : ℝ)))).coeff 0 * ((((C (1 : ℝ) + C (18 : ℝ) * X ^ (1 + 0) + C (126 : ℝ) * X ^ (1 + 1) + C (438 : ℝ) * X ^ (1 + 2) + C (801 : ℝ) * X ^ (1 + 3) + C (747 : ℝ) * X ^ (1 + 4) + C (303 : ℝ) * X ^ (1 + 5) + C (27 : ℝ) * X ^ (1 + 6))).comp (X + C ((-8/9 : ℝ) : ℝ)))).coeff 2 := hL
  rw [hg92_0, hg92_1, hg92_2] at key
  norm_num at key

private theorem ch102_0_2 : Nat.choose 2 0 = 1 := by decide
private theorem ch102_0_3 : Nat.choose 3 0 = 1 := by decide
private theorem ch102_0_4 : Nat.choose 4 0 = 1 := by decide
private theorem ch102_0_5 : Nat.choose 5 0 = 1 := by decide
private theorem ch102_0_6 : Nat.choose 6 0 = 1 := by decide
private theorem ch102_0_7 : Nat.choose 7 0 = 1 := by decide
private theorem ch102_0_8 : Nat.choose 8 0 = 1 := by decide
private theorem ch102_1_2 : Nat.choose 2 1 = 2 := by decide
private theorem ch102_1_3 : Nat.choose 3 1 = 3 := by decide
private theorem ch102_1_4 : Nat.choose 4 1 = 4 := by decide
private theorem ch102_1_5 : Nat.choose 5 1 = 5 := by decide
private theorem ch102_1_6 : Nat.choose 6 1 = 6 := by decide
private theorem ch102_1_7 : Nat.choose 7 1 = 7 := by decide
private theorem ch102_1_8 : Nat.choose 8 1 = 8 := by decide
private theorem ch102_2_2 : Nat.choose 2 2 = 1 := by decide
private theorem ch102_2_3 : Nat.choose 3 2 = 3 := by decide
private theorem ch102_2_4 : Nat.choose 4 2 = 6 := by decide
private theorem ch102_2_5 : Nat.choose 5 2 = 10 := by decide
private theorem ch102_2_6 : Nat.choose 6 2 = 15 := by decide
private theorem ch102_2_7 : Nat.choose 7 2 = 21 := by decide
private theorem ch102_2_8 : Nat.choose 8 2 = 28 := by decide

private theorem hc102ne : (indepPoly (GP 10 2)).eval ((-3/4 : ℝ)) ≠ 0 := by
  rw [indepPoly_gp102]
  norm_num [eval_add, eval_mul, eval_C, eval_X, eval_pow]

private theorem hg102_0 :
    ((C (1 : ℝ) + C (20 : ℝ) * X ^ (1 + 0) + C (160 : ℝ) * X ^ (1 + 1) + C (660 : ℝ) * X ^ (1 + 2) + C (1510 : ℝ) * X ^ (1 + 3) + C (1912 : ℝ) * X ^ (1 + 4) + C (1240 : ℝ) * X ^ (1 + 5) + C (320 : ℝ) * X ^ (1 + 6) + C (5 : ℝ) * X ^ (1 + 7)).comp (X + C (-3/4 : ℝ))).coeff 0 = (5797/65536 : ℝ) := by
  simp only [add_comp, mul_comp, C_comp, X_pow_comp, coeff_add, coeff_C_mul, coeff_C, coeff_X_add_C_pow]
  rw [ch102_0_2,ch102_0_3,ch102_0_4,ch102_0_5,ch102_0_6,ch102_0_7,ch102_0_8]
  try norm_num

private theorem hg102_1 :
    ((C (1 : ℝ) + C (20 : ℝ) * X ^ (1 + 0) + C (160 : ℝ) * X ^ (1 + 1) + C (660 : ℝ) * X ^ (1 + 2) + C (1510 : ℝ) * X ^ (1 + 3) + C (1912 : ℝ) * X ^ (1 + 4) + C (1240 : ℝ) * X ^ (1 + 5) + C (320 : ℝ) * X ^ (1 + 6) + C (5 : ℝ) * X ^ (1 + 7)).comp (X + C (-3/4 : ℝ))).coeff 1 = (-(3575/2048) : ℝ) := by
  simp only [add_comp, mul_comp, C_comp, X_pow_comp, coeff_add, coeff_C_mul, coeff_C, coeff_X_add_C_pow]
  rw [ch102_1_2,ch102_1_3,ch102_1_4,ch102_1_5,ch102_1_6,ch102_1_7,ch102_1_8]
  try norm_num

private theorem hg102_2 :
    ((C (1 : ℝ) + C (20 : ℝ) * X ^ (1 + 0) + C (160 : ℝ) * X ^ (1 + 1) + C (660 : ℝ) * X ^ (1 + 2) + C (1510 : ℝ) * X ^ (1 + 3) + C (1912 : ℝ) * X ^ (1 + 4) + C (1240 : ℝ) * X ^ (1 + 5) + C (320 : ℝ) * X ^ (1 + 6) + C (5 : ℝ) * X ^ (1 + 7)).comp (X + C (-3/4 : ℝ))).coeff 2 = (20875/1024 : ℝ) := by
  simp only [add_comp, mul_comp, C_comp, X_pow_comp, coeff_add, coeff_C_mul, coeff_C, coeff_X_add_C_pow]
  rw [ch102_2_2,ch102_2_3,ch102_2_4,ch102_2_5,ch102_2_6,ch102_2_7,ch102_2_8]
  try norm_num

theorem gp_10_2_not_real_rooted : ¬ Splits (indepPoly (GP 10 2)) := by
  intro hS
  have hL := laguerre_of_splits hS ((-3/4 : ℝ)) hc102ne
  rw [hnd102, indepPoly_gp102] at hL
  have key : ((↑(8 : ℕ) : ℝ) - 1) * ((((C (1 : ℝ) + C (20 : ℝ) * X ^ (1 + 0) + C (160 : ℝ) * X ^ (1 + 1) + C (660 : ℝ) * X ^ (1 + 2) + C (1510 : ℝ) * X ^ (1 + 3) + C (1912 : ℝ) * X ^ (1 + 4) + C (1240 : ℝ) * X ^ (1 + 5) + C (320 : ℝ) * X ^ (1 + 6) + C (5 : ℝ) * X ^ (1 + 7))).comp (X + C ((-3/4 : ℝ) : ℝ)))).coeff 1 ^ 2 ≥
      2 * (↑(8 : ℕ) : ℝ) * ((((C (1 : ℝ) + C (20 : ℝ) * X ^ (1 + 0) + C (160 : ℝ) * X ^ (1 + 1) + C (660 : ℝ) * X ^ (1 + 2) + C (1510 : ℝ) * X ^ (1 + 3) + C (1912 : ℝ) * X ^ (1 + 4) + C (1240 : ℝ) * X ^ (1 + 5) + C (320 : ℝ) * X ^ (1 + 6) + C (5 : ℝ) * X ^ (1 + 7))).comp (X + C ((-3/4 : ℝ) : ℝ)))).coeff 0 * ((((C (1 : ℝ) + C (20 : ℝ) * X ^ (1 + 0) + C (160 : ℝ) * X ^ (1 + 1) + C (660 : ℝ) * X ^ (1 + 2) + C (1510 : ℝ) * X ^ (1 + 3) + C (1912 : ℝ) * X ^ (1 + 4) + C (1240 : ℝ) * X ^ (1 + 5) + C (320 : ℝ) * X ^ (1 + 6) + C (5 : ℝ) * X ^ (1 + 7))).comp (X + C ((-3/4 : ℝ) : ℝ)))).coeff 2 := hL
  rw [hg102_0, hg102_1, hg102_2] at key
  norm_num at key

/-! #### Consistency check: GP(3,1) has k = 1 odd and its polynomial splits over ℝ -/

theorem gp_3_1_real_rooted : Splits (indepPoly (GP 3 1)) := by
  rw [indepPoly_gp31]
  have hquad : ∀ (r s : ℝ), (X + C r) * (X + C s) = X ^ 2 + C (r + s) * X + C (r * s) := by
    intro r s
    rw [add_mul X (C r), mul_add X, mul_add (C r), ← pow_two, mul_comm X (C s), ← C_mul, C_add]
    ring
  have hs1 : ((3 : ℝ) - Real.sqrt 3) * ((3 : ℝ) + Real.sqrt 3) = (6 : ℝ) := by
    rw [sub_mul, mul_add, mul_add,
      show (Real.sqrt 3) * (Real.sqrt 3) = (3 : ℝ) from Real.mul_self_sqrt (by norm_num)]
    ring
  have hsum : ((3 - Real.sqrt 3)/6 : ℝ) + ((3 + Real.sqrt 3)/6) = (1 : ℝ) := by
    field_simp
    ring
  have hprod : ((3 - Real.sqrt 3)/6 : ℝ) * ((3 + Real.sqrt 3)/6) = (1/6 : ℝ) := by
    field_simp
    rw [hs1]
  have hf : C (1 : ℝ) + C (6 : ℝ) * X ^ 1 + C (6 : ℝ) * X ^ 2
      = C (6 : ℝ) * (X + C ((3 - Real.sqrt 3)/6)) * (X + C ((3 + Real.sqrt 3)/6)) := by
    rw [mul_assoc, hquad]
    rw [hsum, hprod, show (C (1 : ℝ)) = (1 : Polynomial ℝ) from rfl, one_mul, pow_one, mul_add,
      mul_add, ← C_mul, show (6 : ℝ) * ((1/6 : ℝ)) = (1 : ℝ) from by norm_num,
      show (C (1 : ℝ)) = (1 : Polynomial ℝ) from rfl]
    ring
  rw [hf]
  exact Splits.mul (Splits.mul (Splits.C (6 : ℝ)) (Splits.X_add_C _)) (Splits.X_add_C _)

/-! #### Main disproof (arXiv:2601.03293v1, Parity Conjecture) -/

/-- The parity conjecture of arXiv:2601.03293v1 claimed that for `2k+1 ≤ n`,
the independence polynomial of the generalized Petersen graph `G(n,k)` splits
over ℝ iff `k` is even. `G(9,2)` (and likewise `G(10,2)`) refutes it. -/
theorem disproof_pandey_2601_03293 :
    ¬ ∀ (n k : ℕ), 2 * k + 1 ≤ n → (Splits (indepPoly (GP n k)) ↔ Even k) := by
  intro h
  obtain h1 := h 9 2 (by norm_num : (2 : ℕ) * 2 + 1 ≤ 9)
  exact absurd (h1.2 ⟨1, by norm_num⟩) gp_9_2_not_real_rooted

end ConjectureDisproofs

#print axioms ConjectureDisproofs.gp_9_2_not_real_rooted
#print axioms ConjectureDisproofs.gp_10_2_not_real_rooted
#print axioms ConjectureDisproofs.gp_3_1_real_rooted
#print axioms ConjectureDisproofs.disproof_pandey_2601_03293
