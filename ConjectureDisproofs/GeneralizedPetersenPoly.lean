import ConjectureDisproofs.GeneralizedPetersen

namespace ConjectureDisproofs

open BigOperators Finset Polynomial

private theorem ndchainL {p : Polynomial ℝ} {k : ℕ} (hp : p.natDegree ≤ k)
    {a : ℝ} (ha : a ≠ 0) : (p + C a * X ^ (k + 1)).natDegree = k + 1 := by
  refine Nat.le_antisymm (Nat.le_trans (Polynomial.natDegree_add_le _ _)
      (Nat.max_le.mpr ⟨hp.trans (Nat.le_add_right _ 1),
      (Polynomial.natDegree_C_mul_X_pow (k + 1) a ha).le⟩)) ?_
  refine Nat.le_of_not_lt fun hlt => absurd (Polynomial.coeff_eq_zero_of_natDegree_lt hlt) ?_
  intro hCon
  rw [coeff_add, Polynomial.coeff_eq_zero_of_natDegree_lt
      (Nat.lt_of_le_of_lt hp (Nat.lt_add_of_pos_right Nat.zero_lt_one)),
    coeff_C_mul_X_pow, if_pos rfl, zero_add] at hCon
  exact ha hCon


private theorem hcoeff_indep31_0 : coeff (indepPoly (GP 3 1)) 0 = (1 : ℝ) :=
  (coeff_indepPoly_card (G := GP 3 1) (m := 0)).trans (card31_0r)
private theorem hcoeff_indep31_1 : coeff (indepPoly (GP 3 1)) 1 = (6 : ℝ) :=
  (coeff_indepPoly_card (G := GP 3 1) (m := 1)).trans (card31_1r)
private theorem hcoeff_indep31_2 : coeff (indepPoly (GP 3 1)) 2 = (6 : ℝ) :=
  (coeff_indepPoly_card (G := GP 3 1) (m := 2)).trans (card31_2r)
private theorem hcoeff_zero31_3 : coeff (indepPoly (GP 3 1)) 3 = (0 : ℝ) :=
  (coeff_indepPoly_card (G := GP 3 1) (m := 3)).trans (card31_3r)
private theorem hcoeff_zero31_4 : coeff (indepPoly (GP 3 1)) 4 = (0 : ℝ) :=
  (coeff_indepPoly_card (G := GP 3 1) (m := 4)).trans (card31_4r)
private theorem hcoeff_zero31_5 : coeff (indepPoly (GP 3 1)) 5 = (0 : ℝ) :=
  (coeff_indepPoly_card (G := GP 3 1) (m := 5)).trans (card31_5r)
private theorem hcoeff_zero31_6 : coeff (indepPoly (GP 3 1)) 6 = (0 : ℝ) :=
  (coeff_indepPoly_card (G := GP 3 1) (m := 6)).trans (card31_6r)
private theorem hcoeff_lit31_0 (m : ℕ) (h : m = 0) :
    coeff (C (1 : ℝ) + C (6 : ℝ) * X ^ (1 + 0) + C (6 : ℝ) * X ^ (1 + 1)) m = (1 : ℝ) := by
  subst h
  simp only [coeff_add, coeff_C, coeff_C_mul_X_pow]
  norm_num
private theorem hcoeff_lit31_1 (m : ℕ) (h : m = 1) :
    coeff (C (1 : ℝ) + C (6 : ℝ) * X ^ (1 + 0) + C (6 : ℝ) * X ^ (1 + 1)) m = (6 : ℝ) := by
  subst h
  simp only [coeff_add, coeff_C, coeff_C_mul_X_pow]
  norm_num
private theorem hcoeff_lit31_2 (m : ℕ) (h : m = 2) :
    coeff (C (1 : ℝ) + C (6 : ℝ) * X ^ (1 + 0) + C (6 : ℝ) * X ^ (1 + 1)) m = (6 : ℝ) := by
  subst h
  simp only [coeff_add, coeff_C, coeff_C_mul_X_pow]
  norm_num
private theorem hcoeff_lit31_3 (m : ℕ) (h : m = 3) :
    coeff (C (1 : ℝ) + C (6 : ℝ) * X ^ (1 + 0) + C (6 : ℝ) * X ^ (1 + 1)) m = (0 : ℝ) := by
  subst h
  simp only [coeff_add, coeff_C, coeff_C_mul_X_pow]
  norm_num
private theorem hcoeff_lit31_4 (m : ℕ) (h : m = 4) :
    coeff (C (1 : ℝ) + C (6 : ℝ) * X ^ (1 + 0) + C (6 : ℝ) * X ^ (1 + 1)) m = (0 : ℝ) := by
  subst h
  simp only [coeff_add, coeff_C, coeff_C_mul_X_pow]
  norm_num
private theorem hcoeff_lit31_5 (m : ℕ) (h : m = 5) :
    coeff (C (1 : ℝ) + C (6 : ℝ) * X ^ (1 + 0) + C (6 : ℝ) * X ^ (1 + 1)) m = (0 : ℝ) := by
  subst h
  simp only [coeff_add, coeff_C, coeff_C_mul_X_pow]
  norm_num
private theorem hcoeff_lit31_6 (m : ℕ) (h : m = 6) :
    coeff (C (1 : ℝ) + C (6 : ℝ) * X ^ (1 + 0) + C (6 : ℝ) * X ^ (1 + 1)) m = (0 : ℝ) := by
  subst h
  simp only [coeff_add, coeff_C, coeff_C_mul_X_pow]
  norm_num
private theorem hcoeff_littail31 (m : ℕ) (hm : 3 ≤ m) : coeff (C (1 : ℝ) + C (6 : ℝ) * X ^ (1 + 0) + C (6 : ℝ) * X ^ (1 + 1)) m = (0 : ℝ) := by
  have hne0 : (m : ℕ) ≠ 0 := by omega
  have hne1 : (m : ℕ) ≠ 1 := by omega
  have hne2 : (m : ℕ) ≠ 2 := by omega
  simp only [coeff_add, coeff_C_mul_X_pow, coeff_C, if_neg hne0, if_neg hne1, if_neg hne2]
  ring
set_option maxRecDepth 100000 in set_option maxHeartbeats 300000000 in
theorem indepPoly_gp31 :
    indepPoly (GP 3 1) =
      (C (1 : ℝ) + C (6 : ℝ) * X ^ (1 + 0) + C (6 : ℝ) * X ^ (1 + 1)) := by
  refine Polynomial.ext fun m => ?_
  rcases Nat.lt_or_ge m (7) with hlt | hge
  · interval_cases m
    · exact (hcoeff_indep31_0).trans (hcoeff_lit31_0 0 rfl).symm
    · exact (hcoeff_indep31_1).trans (hcoeff_lit31_1 1 rfl).symm
    · exact (hcoeff_indep31_2).trans (hcoeff_lit31_2 2 rfl).symm
    · exact (hcoeff_zero31_3).trans (hcoeff_lit31_3 3 rfl).symm
    · exact (hcoeff_zero31_4).trans (hcoeff_lit31_4 4 rfl).symm
    · exact (hcoeff_zero31_5).trans (hcoeff_lit31_5 5 rfl).symm
    · exact (hcoeff_zero31_6).trans (hcoeff_lit31_6 6 rfl).symm
  · exact (coeff_indepPoly_card (G := GP 3 1) (m := m)).trans
        (by rw [sideFam_filter_eq_empty (by rw [Fintype.card_fin]; omega),
            Finset.card_empty, Nat.cast_zero, hcoeff_littail31 m (by omega)])
theorem hnd310 : (C (1 : ℝ)).natDegree = 0 := by
  rw [Polynomial.natDegree_C]
theorem hnd311 : (C (1 : ℝ) + C (6 : ℝ) * X ^ 1).natDegree = 1 :=
  ndchainL (k := 0) hnd310.le (by norm_num : (6 : ℝ) ≠ 0)
theorem hnd312 : ((C (1 : ℝ) + C (6 : ℝ) * X ^ (1 + 0)) + C (6 : ℝ) * X ^ 2).natDegree = 2 :=
  ndchainL (k := 1) hnd311.le (by norm_num : (6 : ℝ) ≠ 0)
theorem hnd31 : (indepPoly (GP 3 1)).natDegree = 2 := by rw [indepPoly_gp31, hnd312]


private theorem hcoeff_indep92_0 : coeff (indepPoly (GP 9 2)) 0 = (1 : ℝ) :=
  (coeff_indepPoly_card (G := GP 9 2) (m := 0)).trans (card92_0r)
private theorem hcoeff_indep92_1 : coeff (indepPoly (GP 9 2)) 1 = (18 : ℝ) :=
  (coeff_indepPoly_card (G := GP 9 2) (m := 1)).trans (card92_1r)
private theorem hcoeff_indep92_2 : coeff (indepPoly (GP 9 2)) 2 = (126 : ℝ) :=
  (coeff_indepPoly_card (G := GP 9 2) (m := 2)).trans (card92_2r)
private theorem hcoeff_indep92_3 : coeff (indepPoly (GP 9 2)) 3 = (438 : ℝ) :=
  (coeff_indepPoly_card (G := GP 9 2) (m := 3)).trans (card92_3r)
private theorem hcoeff_indep92_4 : coeff (indepPoly (GP 9 2)) 4 = (801 : ℝ) :=
  (coeff_indepPoly_card (G := GP 9 2) (m := 4)).trans (card92_4r)
private theorem hcoeff_indep92_5 : coeff (indepPoly (GP 9 2)) 5 = (747 : ℝ) :=
  (coeff_indepPoly_card (G := GP 9 2) (m := 5)).trans (card92_5r)
private theorem hcoeff_indep92_6 : coeff (indepPoly (GP 9 2)) 6 = (303 : ℝ) :=
  (coeff_indepPoly_card (G := GP 9 2) (m := 6)).trans (card92_6r)
private theorem hcoeff_indep92_7 : coeff (indepPoly (GP 9 2)) 7 = (27 : ℝ) :=
  (coeff_indepPoly_card (G := GP 9 2) (m := 7)).trans (card92_7r)
private theorem hcoeff_zero92_8 : coeff (indepPoly (GP 9 2)) 8 = (0 : ℝ) :=
  (coeff_indepPoly_card (G := GP 9 2) (m := 8)).trans (card92_8r)
private theorem hcoeff_zero92_9 : coeff (indepPoly (GP 9 2)) 9 = (0 : ℝ) :=
  (coeff_indepPoly_card (G := GP 9 2) (m := 9)).trans (card92_9r)
private theorem hcoeff_zero92_10 : coeff (indepPoly (GP 9 2)) 10 = (0 : ℝ) :=
  (coeff_indepPoly_card (G := GP 9 2) (m := 10)).trans (card92_10r)
private theorem hcoeff_zero92_11 : coeff (indepPoly (GP 9 2)) 11 = (0 : ℝ) :=
  (coeff_indepPoly_card (G := GP 9 2) (m := 11)).trans (card92_11r)
private theorem hcoeff_zero92_12 : coeff (indepPoly (GP 9 2)) 12 = (0 : ℝ) :=
  (coeff_indepPoly_card (G := GP 9 2) (m := 12)).trans (card92_12r)
private theorem hcoeff_zero92_13 : coeff (indepPoly (GP 9 2)) 13 = (0 : ℝ) :=
  (coeff_indepPoly_card (G := GP 9 2) (m := 13)).trans (card92_13r)
private theorem hcoeff_zero92_14 : coeff (indepPoly (GP 9 2)) 14 = (0 : ℝ) :=
  (coeff_indepPoly_card (G := GP 9 2) (m := 14)).trans (card92_14r)
private theorem hcoeff_zero92_15 : coeff (indepPoly (GP 9 2)) 15 = (0 : ℝ) :=
  (coeff_indepPoly_card (G := GP 9 2) (m := 15)).trans (card92_15r)
private theorem hcoeff_zero92_16 : coeff (indepPoly (GP 9 2)) 16 = (0 : ℝ) :=
  (coeff_indepPoly_card (G := GP 9 2) (m := 16)).trans (card92_16r)
private theorem hcoeff_zero92_17 : coeff (indepPoly (GP 9 2)) 17 = (0 : ℝ) :=
  (coeff_indepPoly_card (G := GP 9 2) (m := 17)).trans (card92_17r)
private theorem hcoeff_zero92_18 : coeff (indepPoly (GP 9 2)) 18 = (0 : ℝ) :=
  (coeff_indepPoly_card (G := GP 9 2) (m := 18)).trans (card92_18r)
private theorem hcoeff_lit92_0 (m : ℕ) (h : m = 0) :
    coeff (C (1 : ℝ) + C (18 : ℝ) * X ^ (1 + 0) + C (126 : ℝ) * X ^ (1 + 1) + C (438 : ℝ) * X ^ (1 + 2) + C (801 : ℝ) * X ^ (1 + 3) + C (747 : ℝ) * X ^ (1 + 4) + C (303 : ℝ) * X ^ (1 + 5) + C (27 : ℝ) * X ^ (1 + 6)) m = (1 : ℝ) := by
  subst h
  simp only [coeff_add, coeff_C, coeff_C_mul_X_pow]
  norm_num
private theorem hcoeff_lit92_1 (m : ℕ) (h : m = 1) :
    coeff (C (1 : ℝ) + C (18 : ℝ) * X ^ (1 + 0) + C (126 : ℝ) * X ^ (1 + 1) + C (438 : ℝ) * X ^ (1 + 2) + C (801 : ℝ) * X ^ (1 + 3) + C (747 : ℝ) * X ^ (1 + 4) + C (303 : ℝ) * X ^ (1 + 5) + C (27 : ℝ) * X ^ (1 + 6)) m = (18 : ℝ) := by
  subst h
  simp only [coeff_add, coeff_C, coeff_C_mul_X_pow]
  norm_num
private theorem hcoeff_lit92_2 (m : ℕ) (h : m = 2) :
    coeff (C (1 : ℝ) + C (18 : ℝ) * X ^ (1 + 0) + C (126 : ℝ) * X ^ (1 + 1) + C (438 : ℝ) * X ^ (1 + 2) + C (801 : ℝ) * X ^ (1 + 3) + C (747 : ℝ) * X ^ (1 + 4) + C (303 : ℝ) * X ^ (1 + 5) + C (27 : ℝ) * X ^ (1 + 6)) m = (126 : ℝ) := by
  subst h
  simp only [coeff_add, coeff_C, coeff_C_mul_X_pow]
  norm_num
private theorem hcoeff_lit92_3 (m : ℕ) (h : m = 3) :
    coeff (C (1 : ℝ) + C (18 : ℝ) * X ^ (1 + 0) + C (126 : ℝ) * X ^ (1 + 1) + C (438 : ℝ) * X ^ (1 + 2) + C (801 : ℝ) * X ^ (1 + 3) + C (747 : ℝ) * X ^ (1 + 4) + C (303 : ℝ) * X ^ (1 + 5) + C (27 : ℝ) * X ^ (1 + 6)) m = (438 : ℝ) := by
  subst h
  simp only [coeff_add, coeff_C, coeff_C_mul_X_pow]
  norm_num
private theorem hcoeff_lit92_4 (m : ℕ) (h : m = 4) :
    coeff (C (1 : ℝ) + C (18 : ℝ) * X ^ (1 + 0) + C (126 : ℝ) * X ^ (1 + 1) + C (438 : ℝ) * X ^ (1 + 2) + C (801 : ℝ) * X ^ (1 + 3) + C (747 : ℝ) * X ^ (1 + 4) + C (303 : ℝ) * X ^ (1 + 5) + C (27 : ℝ) * X ^ (1 + 6)) m = (801 : ℝ) := by
  subst h
  simp only [coeff_add, coeff_C, coeff_C_mul_X_pow]
  norm_num
private theorem hcoeff_lit92_5 (m : ℕ) (h : m = 5) :
    coeff (C (1 : ℝ) + C (18 : ℝ) * X ^ (1 + 0) + C (126 : ℝ) * X ^ (1 + 1) + C (438 : ℝ) * X ^ (1 + 2) + C (801 : ℝ) * X ^ (1 + 3) + C (747 : ℝ) * X ^ (1 + 4) + C (303 : ℝ) * X ^ (1 + 5) + C (27 : ℝ) * X ^ (1 + 6)) m = (747 : ℝ) := by
  subst h
  simp only [coeff_add, coeff_C, coeff_C_mul_X_pow]
  norm_num
private theorem hcoeff_lit92_6 (m : ℕ) (h : m = 6) :
    coeff (C (1 : ℝ) + C (18 : ℝ) * X ^ (1 + 0) + C (126 : ℝ) * X ^ (1 + 1) + C (438 : ℝ) * X ^ (1 + 2) + C (801 : ℝ) * X ^ (1 + 3) + C (747 : ℝ) * X ^ (1 + 4) + C (303 : ℝ) * X ^ (1 + 5) + C (27 : ℝ) * X ^ (1 + 6)) m = (303 : ℝ) := by
  subst h
  simp only [coeff_add, coeff_C, coeff_C_mul_X_pow]
  norm_num
private theorem hcoeff_lit92_7 (m : ℕ) (h : m = 7) :
    coeff (C (1 : ℝ) + C (18 : ℝ) * X ^ (1 + 0) + C (126 : ℝ) * X ^ (1 + 1) + C (438 : ℝ) * X ^ (1 + 2) + C (801 : ℝ) * X ^ (1 + 3) + C (747 : ℝ) * X ^ (1 + 4) + C (303 : ℝ) * X ^ (1 + 5) + C (27 : ℝ) * X ^ (1 + 6)) m = (27 : ℝ) := by
  subst h
  simp only [coeff_add, coeff_C, coeff_C_mul_X_pow]
  norm_num
private theorem hcoeff_lit92_8 (m : ℕ) (h : m = 8) :
    coeff (C (1 : ℝ) + C (18 : ℝ) * X ^ (1 + 0) + C (126 : ℝ) * X ^ (1 + 1) + C (438 : ℝ) * X ^ (1 + 2) + C (801 : ℝ) * X ^ (1 + 3) + C (747 : ℝ) * X ^ (1 + 4) + C (303 : ℝ) * X ^ (1 + 5) + C (27 : ℝ) * X ^ (1 + 6)) m = (0 : ℝ) := by
  subst h
  simp only [coeff_add, coeff_C, coeff_C_mul_X_pow]
  norm_num
private theorem hcoeff_lit92_9 (m : ℕ) (h : m = 9) :
    coeff (C (1 : ℝ) + C (18 : ℝ) * X ^ (1 + 0) + C (126 : ℝ) * X ^ (1 + 1) + C (438 : ℝ) * X ^ (1 + 2) + C (801 : ℝ) * X ^ (1 + 3) + C (747 : ℝ) * X ^ (1 + 4) + C (303 : ℝ) * X ^ (1 + 5) + C (27 : ℝ) * X ^ (1 + 6)) m = (0 : ℝ) := by
  subst h
  simp only [coeff_add, coeff_C, coeff_C_mul_X_pow]
  norm_num
private theorem hcoeff_lit92_10 (m : ℕ) (h : m = 10) :
    coeff (C (1 : ℝ) + C (18 : ℝ) * X ^ (1 + 0) + C (126 : ℝ) * X ^ (1 + 1) + C (438 : ℝ) * X ^ (1 + 2) + C (801 : ℝ) * X ^ (1 + 3) + C (747 : ℝ) * X ^ (1 + 4) + C (303 : ℝ) * X ^ (1 + 5) + C (27 : ℝ) * X ^ (1 + 6)) m = (0 : ℝ) := by
  subst h
  simp only [coeff_add, coeff_C, coeff_C_mul_X_pow]
  norm_num
private theorem hcoeff_lit92_11 (m : ℕ) (h : m = 11) :
    coeff (C (1 : ℝ) + C (18 : ℝ) * X ^ (1 + 0) + C (126 : ℝ) * X ^ (1 + 1) + C (438 : ℝ) * X ^ (1 + 2) + C (801 : ℝ) * X ^ (1 + 3) + C (747 : ℝ) * X ^ (1 + 4) + C (303 : ℝ) * X ^ (1 + 5) + C (27 : ℝ) * X ^ (1 + 6)) m = (0 : ℝ) := by
  subst h
  simp only [coeff_add, coeff_C, coeff_C_mul_X_pow]
  norm_num
private theorem hcoeff_lit92_12 (m : ℕ) (h : m = 12) :
    coeff (C (1 : ℝ) + C (18 : ℝ) * X ^ (1 + 0) + C (126 : ℝ) * X ^ (1 + 1) + C (438 : ℝ) * X ^ (1 + 2) + C (801 : ℝ) * X ^ (1 + 3) + C (747 : ℝ) * X ^ (1 + 4) + C (303 : ℝ) * X ^ (1 + 5) + C (27 : ℝ) * X ^ (1 + 6)) m = (0 : ℝ) := by
  subst h
  simp only [coeff_add, coeff_C, coeff_C_mul_X_pow]
  norm_num
private theorem hcoeff_lit92_13 (m : ℕ) (h : m = 13) :
    coeff (C (1 : ℝ) + C (18 : ℝ) * X ^ (1 + 0) + C (126 : ℝ) * X ^ (1 + 1) + C (438 : ℝ) * X ^ (1 + 2) + C (801 : ℝ) * X ^ (1 + 3) + C (747 : ℝ) * X ^ (1 + 4) + C (303 : ℝ) * X ^ (1 + 5) + C (27 : ℝ) * X ^ (1 + 6)) m = (0 : ℝ) := by
  subst h
  simp only [coeff_add, coeff_C, coeff_C_mul_X_pow]
  norm_num
private theorem hcoeff_lit92_14 (m : ℕ) (h : m = 14) :
    coeff (C (1 : ℝ) + C (18 : ℝ) * X ^ (1 + 0) + C (126 : ℝ) * X ^ (1 + 1) + C (438 : ℝ) * X ^ (1 + 2) + C (801 : ℝ) * X ^ (1 + 3) + C (747 : ℝ) * X ^ (1 + 4) + C (303 : ℝ) * X ^ (1 + 5) + C (27 : ℝ) * X ^ (1 + 6)) m = (0 : ℝ) := by
  subst h
  simp only [coeff_add, coeff_C, coeff_C_mul_X_pow]
  norm_num
private theorem hcoeff_lit92_15 (m : ℕ) (h : m = 15) :
    coeff (C (1 : ℝ) + C (18 : ℝ) * X ^ (1 + 0) + C (126 : ℝ) * X ^ (1 + 1) + C (438 : ℝ) * X ^ (1 + 2) + C (801 : ℝ) * X ^ (1 + 3) + C (747 : ℝ) * X ^ (1 + 4) + C (303 : ℝ) * X ^ (1 + 5) + C (27 : ℝ) * X ^ (1 + 6)) m = (0 : ℝ) := by
  subst h
  simp only [coeff_add, coeff_C, coeff_C_mul_X_pow]
  norm_num
private theorem hcoeff_lit92_16 (m : ℕ) (h : m = 16) :
    coeff (C (1 : ℝ) + C (18 : ℝ) * X ^ (1 + 0) + C (126 : ℝ) * X ^ (1 + 1) + C (438 : ℝ) * X ^ (1 + 2) + C (801 : ℝ) * X ^ (1 + 3) + C (747 : ℝ) * X ^ (1 + 4) + C (303 : ℝ) * X ^ (1 + 5) + C (27 : ℝ) * X ^ (1 + 6)) m = (0 : ℝ) := by
  subst h
  simp only [coeff_add, coeff_C, coeff_C_mul_X_pow]
  norm_num
private theorem hcoeff_lit92_17 (m : ℕ) (h : m = 17) :
    coeff (C (1 : ℝ) + C (18 : ℝ) * X ^ (1 + 0) + C (126 : ℝ) * X ^ (1 + 1) + C (438 : ℝ) * X ^ (1 + 2) + C (801 : ℝ) * X ^ (1 + 3) + C (747 : ℝ) * X ^ (1 + 4) + C (303 : ℝ) * X ^ (1 + 5) + C (27 : ℝ) * X ^ (1 + 6)) m = (0 : ℝ) := by
  subst h
  simp only [coeff_add, coeff_C, coeff_C_mul_X_pow]
  norm_num
private theorem hcoeff_lit92_18 (m : ℕ) (h : m = 18) :
    coeff (C (1 : ℝ) + C (18 : ℝ) * X ^ (1 + 0) + C (126 : ℝ) * X ^ (1 + 1) + C (438 : ℝ) * X ^ (1 + 2) + C (801 : ℝ) * X ^ (1 + 3) + C (747 : ℝ) * X ^ (1 + 4) + C (303 : ℝ) * X ^ (1 + 5) + C (27 : ℝ) * X ^ (1 + 6)) m = (0 : ℝ) := by
  subst h
  simp only [coeff_add, coeff_C, coeff_C_mul_X_pow]
  norm_num
private theorem hcoeff_littail92 (m : ℕ) (hm : 8 ≤ m) : coeff (C (1 : ℝ) + C (18 : ℝ) * X ^ (1 + 0) + C (126 : ℝ) * X ^ (1 + 1) + C (438 : ℝ) * X ^ (1 + 2) + C (801 : ℝ) * X ^ (1 + 3) + C (747 : ℝ) * X ^ (1 + 4) + C (303 : ℝ) * X ^ (1 + 5) + C (27 : ℝ) * X ^ (1 + 6)) m = (0 : ℝ) := by
  have hne0 : (m : ℕ) ≠ 0 := by omega
  have hne1 : (m : ℕ) ≠ 1 := by omega
  have hne2 : (m : ℕ) ≠ 2 := by omega
  have hne3 : (m : ℕ) ≠ 3 := by omega
  have hne4 : (m : ℕ) ≠ 4 := by omega
  have hne5 : (m : ℕ) ≠ 5 := by omega
  have hne6 : (m : ℕ) ≠ 6 := by omega
  have hne7 : (m : ℕ) ≠ 7 := by omega
  simp only [coeff_add, coeff_C_mul_X_pow, coeff_C, if_neg hne0, if_neg hne1, if_neg hne2, if_neg hne3, if_neg hne4, if_neg hne5, if_neg hne6, if_neg hne7]
  ring
set_option maxRecDepth 100000 in set_option maxHeartbeats 300000000 in
theorem indepPoly_gp92 :
    indepPoly (GP 9 2) =
      (C (1 : ℝ) + C (18 : ℝ) * X ^ (1 + 0) + C (126 : ℝ) * X ^ (1 + 1) + C (438 : ℝ) * X ^ (1 + 2) + C (801 : ℝ) * X ^ (1 + 3) + C (747 : ℝ) * X ^ (1 + 4) + C (303 : ℝ) * X ^ (1 + 5) + C (27 : ℝ) * X ^ (1 + 6)) := by
  refine Polynomial.ext fun m => ?_
  rcases Nat.lt_or_ge m (19) with hlt | hge
  · interval_cases m
    · exact (hcoeff_indep92_0).trans (hcoeff_lit92_0 0 rfl).symm
    · exact (hcoeff_indep92_1).trans (hcoeff_lit92_1 1 rfl).symm
    · exact (hcoeff_indep92_2).trans (hcoeff_lit92_2 2 rfl).symm
    · exact (hcoeff_indep92_3).trans (hcoeff_lit92_3 3 rfl).symm
    · exact (hcoeff_indep92_4).trans (hcoeff_lit92_4 4 rfl).symm
    · exact (hcoeff_indep92_5).trans (hcoeff_lit92_5 5 rfl).symm
    · exact (hcoeff_indep92_6).trans (hcoeff_lit92_6 6 rfl).symm
    · exact (hcoeff_indep92_7).trans (hcoeff_lit92_7 7 rfl).symm
    · exact (hcoeff_zero92_8).trans (hcoeff_lit92_8 8 rfl).symm
    · exact (hcoeff_zero92_9).trans (hcoeff_lit92_9 9 rfl).symm
    · exact (hcoeff_zero92_10).trans (hcoeff_lit92_10 10 rfl).symm
    · exact (hcoeff_zero92_11).trans (hcoeff_lit92_11 11 rfl).symm
    · exact (hcoeff_zero92_12).trans (hcoeff_lit92_12 12 rfl).symm
    · exact (hcoeff_zero92_13).trans (hcoeff_lit92_13 13 rfl).symm
    · exact (hcoeff_zero92_14).trans (hcoeff_lit92_14 14 rfl).symm
    · exact (hcoeff_zero92_15).trans (hcoeff_lit92_15 15 rfl).symm
    · exact (hcoeff_zero92_16).trans (hcoeff_lit92_16 16 rfl).symm
    · exact (hcoeff_zero92_17).trans (hcoeff_lit92_17 17 rfl).symm
    · exact (hcoeff_zero92_18).trans (hcoeff_lit92_18 18 rfl).symm
  · exact (coeff_indepPoly_card (G := GP 9 2) (m := m)).trans
        (by rw [sideFam_filter_eq_empty (by rw [Fintype.card_fin]; omega),
            Finset.card_empty, Nat.cast_zero, hcoeff_littail92 m (by omega)])
theorem hnd920 : (C (1 : ℝ)).natDegree = 0 := by
  rw [Polynomial.natDegree_C]
theorem hnd921 : (C (1 : ℝ) + C (18 : ℝ) * X ^ 1).natDegree = 1 :=
  ndchainL (k := 0) hnd920.le (by norm_num : (18 : ℝ) ≠ 0)
theorem hnd922 : ((C (1 : ℝ) + C (18 : ℝ) * X ^ (1 + 0)) + C (126 : ℝ) * X ^ 2).natDegree = 2 :=
  ndchainL (k := 1) hnd921.le (by norm_num : (126 : ℝ) ≠ 0)
theorem hnd923 : ((C (1 : ℝ) + C (18 : ℝ) * X ^ (1 + 0) + C (126 : ℝ) * X ^ (1 + 1)) + C (438 : ℝ) * X ^ 3).natDegree = 3 :=
  ndchainL (k := 2) hnd922.le (by norm_num : (438 : ℝ) ≠ 0)
theorem hnd924 : ((C (1 : ℝ) + C (18 : ℝ) * X ^ (1 + 0) + C (126 : ℝ) * X ^ (1 + 1) + C (438 : ℝ) * X ^ (1 + 2)) + C (801 : ℝ) * X ^ 4).natDegree = 4 :=
  ndchainL (k := 3) hnd923.le (by norm_num : (801 : ℝ) ≠ 0)
theorem hnd925 : ((C (1 : ℝ) + C (18 : ℝ) * X ^ (1 + 0) + C (126 : ℝ) * X ^ (1 + 1) + C (438 : ℝ) * X ^ (1 + 2) + C (801 : ℝ) * X ^ (1 + 3)) + C (747 : ℝ) * X ^ 5).natDegree = 5 :=
  ndchainL (k := 4) hnd924.le (by norm_num : (747 : ℝ) ≠ 0)
theorem hnd926 : ((C (1 : ℝ) + C (18 : ℝ) * X ^ (1 + 0) + C (126 : ℝ) * X ^ (1 + 1) + C (438 : ℝ) * X ^ (1 + 2) + C (801 : ℝ) * X ^ (1 + 3) + C (747 : ℝ) * X ^ (1 + 4)) + C (303 : ℝ) * X ^ 6).natDegree = 6 :=
  ndchainL (k := 5) hnd925.le (by norm_num : (303 : ℝ) ≠ 0)
theorem hnd927 : ((C (1 : ℝ) + C (18 : ℝ) * X ^ (1 + 0) + C (126 : ℝ) * X ^ (1 + 1) + C (438 : ℝ) * X ^ (1 + 2) + C (801 : ℝ) * X ^ (1 + 3) + C (747 : ℝ) * X ^ (1 + 4) + C (303 : ℝ) * X ^ (1 + 5)) + C (27 : ℝ) * X ^ 7).natDegree = 7 :=
  ndchainL (k := 6) hnd926.le (by norm_num : (27 : ℝ) ≠ 0)
theorem hnd92 : (indepPoly (GP 9 2)).natDegree = 7 := by rw [indepPoly_gp92, hnd927]


private theorem hcoeff_indep102_0 : coeff (indepPoly (GP 10 2)) 0 = (1 : ℝ) :=
  (coeff_indepPoly_card (G := GP 10 2) (m := 0)).trans (card102_0r)
private theorem hcoeff_indep102_1 : coeff (indepPoly (GP 10 2)) 1 = (20 : ℝ) :=
  (coeff_indepPoly_card (G := GP 10 2) (m := 1)).trans (card102_1r)
private theorem hcoeff_indep102_2 : coeff (indepPoly (GP 10 2)) 2 = (160 : ℝ) :=
  (coeff_indepPoly_card (G := GP 10 2) (m := 2)).trans (card102_2r)
private theorem hcoeff_indep102_3 : coeff (indepPoly (GP 10 2)) 3 = (660 : ℝ) :=
  (coeff_indepPoly_card (G := GP 10 2) (m := 3)).trans (card102_3r)
private theorem hcoeff_indep102_4 : coeff (indepPoly (GP 10 2)) 4 = (1510 : ℝ) :=
  (coeff_indepPoly_card (G := GP 10 2) (m := 4)).trans (card102_4r)
private theorem hcoeff_indep102_5 : coeff (indepPoly (GP 10 2)) 5 = (1912 : ℝ) :=
  (coeff_indepPoly_card (G := GP 10 2) (m := 5)).trans (card102_5r)
private theorem hcoeff_indep102_6 : coeff (indepPoly (GP 10 2)) 6 = (1240 : ℝ) :=
  (coeff_indepPoly_card (G := GP 10 2) (m := 6)).trans (card102_6r)
private theorem hcoeff_indep102_7 : coeff (indepPoly (GP 10 2)) 7 = (320 : ℝ) :=
  (coeff_indepPoly_card (G := GP 10 2) (m := 7)).trans (card102_7r)
private theorem hcoeff_indep102_8 : coeff (indepPoly (GP 10 2)) 8 = (5 : ℝ) :=
  (coeff_indepPoly_card (G := GP 10 2) (m := 8)).trans (card102_8r)
private theorem hcoeff_zero102_9 : coeff (indepPoly (GP 10 2)) 9 = (0 : ℝ) :=
  (coeff_indepPoly_card (G := GP 10 2) (m := 9)).trans (card102_9r)
private theorem hcoeff_zero102_10 : coeff (indepPoly (GP 10 2)) 10 = (0 : ℝ) :=
  (coeff_indepPoly_card (G := GP 10 2) (m := 10)).trans (card102_10r)
private theorem hcoeff_zero102_11 : coeff (indepPoly (GP 10 2)) 11 = (0 : ℝ) :=
  (coeff_indepPoly_card (G := GP 10 2) (m := 11)).trans (card102_11r)
private theorem hcoeff_zero102_12 : coeff (indepPoly (GP 10 2)) 12 = (0 : ℝ) :=
  (coeff_indepPoly_card (G := GP 10 2) (m := 12)).trans (card102_12r)
private theorem hcoeff_zero102_13 : coeff (indepPoly (GP 10 2)) 13 = (0 : ℝ) :=
  (coeff_indepPoly_card (G := GP 10 2) (m := 13)).trans (card102_13r)
private theorem hcoeff_zero102_14 : coeff (indepPoly (GP 10 2)) 14 = (0 : ℝ) :=
  (coeff_indepPoly_card (G := GP 10 2) (m := 14)).trans (card102_14r)
private theorem hcoeff_zero102_15 : coeff (indepPoly (GP 10 2)) 15 = (0 : ℝ) :=
  (coeff_indepPoly_card (G := GP 10 2) (m := 15)).trans (card102_15r)
private theorem hcoeff_zero102_16 : coeff (indepPoly (GP 10 2)) 16 = (0 : ℝ) :=
  (coeff_indepPoly_card (G := GP 10 2) (m := 16)).trans (card102_16r)
private theorem hcoeff_zero102_17 : coeff (indepPoly (GP 10 2)) 17 = (0 : ℝ) :=
  (coeff_indepPoly_card (G := GP 10 2) (m := 17)).trans (card102_17r)
private theorem hcoeff_zero102_18 : coeff (indepPoly (GP 10 2)) 18 = (0 : ℝ) :=
  (coeff_indepPoly_card (G := GP 10 2) (m := 18)).trans (card102_18r)
private theorem hcoeff_zero102_19 : coeff (indepPoly (GP 10 2)) 19 = (0 : ℝ) :=
  (coeff_indepPoly_card (G := GP 10 2) (m := 19)).trans (card102_19r)
private theorem hcoeff_zero102_20 : coeff (indepPoly (GP 10 2)) 20 = (0 : ℝ) :=
  (coeff_indepPoly_card (G := GP 10 2) (m := 20)).trans (card102_20r)
private theorem hcoeff_lit102_0 (m : ℕ) (h : m = 0) :
    coeff (C (1 : ℝ) + C (20 : ℝ) * X ^ (1 + 0) + C (160 : ℝ) * X ^ (1 + 1) + C (660 : ℝ) * X ^ (1 + 2) + C (1510 : ℝ) * X ^ (1 + 3) + C (1912 : ℝ) * X ^ (1 + 4) + C (1240 : ℝ) * X ^ (1 + 5) + C (320 : ℝ) * X ^ (1 + 6) + C (5 : ℝ) * X ^ (1 + 7)) m = (1 : ℝ) := by
  subst h
  simp only [coeff_add, coeff_C, coeff_C_mul_X_pow]
  norm_num
private theorem hcoeff_lit102_1 (m : ℕ) (h : m = 1) :
    coeff (C (1 : ℝ) + C (20 : ℝ) * X ^ (1 + 0) + C (160 : ℝ) * X ^ (1 + 1) + C (660 : ℝ) * X ^ (1 + 2) + C (1510 : ℝ) * X ^ (1 + 3) + C (1912 : ℝ) * X ^ (1 + 4) + C (1240 : ℝ) * X ^ (1 + 5) + C (320 : ℝ) * X ^ (1 + 6) + C (5 : ℝ) * X ^ (1 + 7)) m = (20 : ℝ) := by
  subst h
  simp only [coeff_add, coeff_C, coeff_C_mul_X_pow]
  norm_num
private theorem hcoeff_lit102_2 (m : ℕ) (h : m = 2) :
    coeff (C (1 : ℝ) + C (20 : ℝ) * X ^ (1 + 0) + C (160 : ℝ) * X ^ (1 + 1) + C (660 : ℝ) * X ^ (1 + 2) + C (1510 : ℝ) * X ^ (1 + 3) + C (1912 : ℝ) * X ^ (1 + 4) + C (1240 : ℝ) * X ^ (1 + 5) + C (320 : ℝ) * X ^ (1 + 6) + C (5 : ℝ) * X ^ (1 + 7)) m = (160 : ℝ) := by
  subst h
  simp only [coeff_add, coeff_C, coeff_C_mul_X_pow]
  norm_num
private theorem hcoeff_lit102_3 (m : ℕ) (h : m = 3) :
    coeff (C (1 : ℝ) + C (20 : ℝ) * X ^ (1 + 0) + C (160 : ℝ) * X ^ (1 + 1) + C (660 : ℝ) * X ^ (1 + 2) + C (1510 : ℝ) * X ^ (1 + 3) + C (1912 : ℝ) * X ^ (1 + 4) + C (1240 : ℝ) * X ^ (1 + 5) + C (320 : ℝ) * X ^ (1 + 6) + C (5 : ℝ) * X ^ (1 + 7)) m = (660 : ℝ) := by
  subst h
  simp only [coeff_add, coeff_C, coeff_C_mul_X_pow]
  norm_num
private theorem hcoeff_lit102_4 (m : ℕ) (h : m = 4) :
    coeff (C (1 : ℝ) + C (20 : ℝ) * X ^ (1 + 0) + C (160 : ℝ) * X ^ (1 + 1) + C (660 : ℝ) * X ^ (1 + 2) + C (1510 : ℝ) * X ^ (1 + 3) + C (1912 : ℝ) * X ^ (1 + 4) + C (1240 : ℝ) * X ^ (1 + 5) + C (320 : ℝ) * X ^ (1 + 6) + C (5 : ℝ) * X ^ (1 + 7)) m = (1510 : ℝ) := by
  subst h
  simp only [coeff_add, coeff_C, coeff_C_mul_X_pow]
  norm_num
private theorem hcoeff_lit102_5 (m : ℕ) (h : m = 5) :
    coeff (C (1 : ℝ) + C (20 : ℝ) * X ^ (1 + 0) + C (160 : ℝ) * X ^ (1 + 1) + C (660 : ℝ) * X ^ (1 + 2) + C (1510 : ℝ) * X ^ (1 + 3) + C (1912 : ℝ) * X ^ (1 + 4) + C (1240 : ℝ) * X ^ (1 + 5) + C (320 : ℝ) * X ^ (1 + 6) + C (5 : ℝ) * X ^ (1 + 7)) m = (1912 : ℝ) := by
  subst h
  simp only [coeff_add, coeff_C, coeff_C_mul_X_pow]
  norm_num
private theorem hcoeff_lit102_6 (m : ℕ) (h : m = 6) :
    coeff (C (1 : ℝ) + C (20 : ℝ) * X ^ (1 + 0) + C (160 : ℝ) * X ^ (1 + 1) + C (660 : ℝ) * X ^ (1 + 2) + C (1510 : ℝ) * X ^ (1 + 3) + C (1912 : ℝ) * X ^ (1 + 4) + C (1240 : ℝ) * X ^ (1 + 5) + C (320 : ℝ) * X ^ (1 + 6) + C (5 : ℝ) * X ^ (1 + 7)) m = (1240 : ℝ) := by
  subst h
  simp only [coeff_add, coeff_C, coeff_C_mul_X_pow]
  norm_num
private theorem hcoeff_lit102_7 (m : ℕ) (h : m = 7) :
    coeff (C (1 : ℝ) + C (20 : ℝ) * X ^ (1 + 0) + C (160 : ℝ) * X ^ (1 + 1) + C (660 : ℝ) * X ^ (1 + 2) + C (1510 : ℝ) * X ^ (1 + 3) + C (1912 : ℝ) * X ^ (1 + 4) + C (1240 : ℝ) * X ^ (1 + 5) + C (320 : ℝ) * X ^ (1 + 6) + C (5 : ℝ) * X ^ (1 + 7)) m = (320 : ℝ) := by
  subst h
  simp only [coeff_add, coeff_C, coeff_C_mul_X_pow]
  norm_num
private theorem hcoeff_lit102_8 (m : ℕ) (h : m = 8) :
    coeff (C (1 : ℝ) + C (20 : ℝ) * X ^ (1 + 0) + C (160 : ℝ) * X ^ (1 + 1) + C (660 : ℝ) * X ^ (1 + 2) + C (1510 : ℝ) * X ^ (1 + 3) + C (1912 : ℝ) * X ^ (1 + 4) + C (1240 : ℝ) * X ^ (1 + 5) + C (320 : ℝ) * X ^ (1 + 6) + C (5 : ℝ) * X ^ (1 + 7)) m = (5 : ℝ) := by
  subst h
  simp only [coeff_add, coeff_C, coeff_C_mul_X_pow]
  norm_num
private theorem hcoeff_lit102_9 (m : ℕ) (h : m = 9) :
    coeff (C (1 : ℝ) + C (20 : ℝ) * X ^ (1 + 0) + C (160 : ℝ) * X ^ (1 + 1) + C (660 : ℝ) * X ^ (1 + 2) + C (1510 : ℝ) * X ^ (1 + 3) + C (1912 : ℝ) * X ^ (1 + 4) + C (1240 : ℝ) * X ^ (1 + 5) + C (320 : ℝ) * X ^ (1 + 6) + C (5 : ℝ) * X ^ (1 + 7)) m = (0 : ℝ) := by
  subst h
  simp only [coeff_add, coeff_C, coeff_C_mul_X_pow]
  norm_num
private theorem hcoeff_lit102_10 (m : ℕ) (h : m = 10) :
    coeff (C (1 : ℝ) + C (20 : ℝ) * X ^ (1 + 0) + C (160 : ℝ) * X ^ (1 + 1) + C (660 : ℝ) * X ^ (1 + 2) + C (1510 : ℝ) * X ^ (1 + 3) + C (1912 : ℝ) * X ^ (1 + 4) + C (1240 : ℝ) * X ^ (1 + 5) + C (320 : ℝ) * X ^ (1 + 6) + C (5 : ℝ) * X ^ (1 + 7)) m = (0 : ℝ) := by
  subst h
  simp only [coeff_add, coeff_C, coeff_C_mul_X_pow]
  norm_num
private theorem hcoeff_lit102_11 (m : ℕ) (h : m = 11) :
    coeff (C (1 : ℝ) + C (20 : ℝ) * X ^ (1 + 0) + C (160 : ℝ) * X ^ (1 + 1) + C (660 : ℝ) * X ^ (1 + 2) + C (1510 : ℝ) * X ^ (1 + 3) + C (1912 : ℝ) * X ^ (1 + 4) + C (1240 : ℝ) * X ^ (1 + 5) + C (320 : ℝ) * X ^ (1 + 6) + C (5 : ℝ) * X ^ (1 + 7)) m = (0 : ℝ) := by
  subst h
  simp only [coeff_add, coeff_C, coeff_C_mul_X_pow]
  norm_num
private theorem hcoeff_lit102_12 (m : ℕ) (h : m = 12) :
    coeff (C (1 : ℝ) + C (20 : ℝ) * X ^ (1 + 0) + C (160 : ℝ) * X ^ (1 + 1) + C (660 : ℝ) * X ^ (1 + 2) + C (1510 : ℝ) * X ^ (1 + 3) + C (1912 : ℝ) * X ^ (1 + 4) + C (1240 : ℝ) * X ^ (1 + 5) + C (320 : ℝ) * X ^ (1 + 6) + C (5 : ℝ) * X ^ (1 + 7)) m = (0 : ℝ) := by
  subst h
  simp only [coeff_add, coeff_C, coeff_C_mul_X_pow]
  norm_num
private theorem hcoeff_lit102_13 (m : ℕ) (h : m = 13) :
    coeff (C (1 : ℝ) + C (20 : ℝ) * X ^ (1 + 0) + C (160 : ℝ) * X ^ (1 + 1) + C (660 : ℝ) * X ^ (1 + 2) + C (1510 : ℝ) * X ^ (1 + 3) + C (1912 : ℝ) * X ^ (1 + 4) + C (1240 : ℝ) * X ^ (1 + 5) + C (320 : ℝ) * X ^ (1 + 6) + C (5 : ℝ) * X ^ (1 + 7)) m = (0 : ℝ) := by
  subst h
  simp only [coeff_add, coeff_C, coeff_C_mul_X_pow]
  norm_num
private theorem hcoeff_lit102_14 (m : ℕ) (h : m = 14) :
    coeff (C (1 : ℝ) + C (20 : ℝ) * X ^ (1 + 0) + C (160 : ℝ) * X ^ (1 + 1) + C (660 : ℝ) * X ^ (1 + 2) + C (1510 : ℝ) * X ^ (1 + 3) + C (1912 : ℝ) * X ^ (1 + 4) + C (1240 : ℝ) * X ^ (1 + 5) + C (320 : ℝ) * X ^ (1 + 6) + C (5 : ℝ) * X ^ (1 + 7)) m = (0 : ℝ) := by
  subst h
  simp only [coeff_add, coeff_C, coeff_C_mul_X_pow]
  norm_num
private theorem hcoeff_lit102_15 (m : ℕ) (h : m = 15) :
    coeff (C (1 : ℝ) + C (20 : ℝ) * X ^ (1 + 0) + C (160 : ℝ) * X ^ (1 + 1) + C (660 : ℝ) * X ^ (1 + 2) + C (1510 : ℝ) * X ^ (1 + 3) + C (1912 : ℝ) * X ^ (1 + 4) + C (1240 : ℝ) * X ^ (1 + 5) + C (320 : ℝ) * X ^ (1 + 6) + C (5 : ℝ) * X ^ (1 + 7)) m = (0 : ℝ) := by
  subst h
  simp only [coeff_add, coeff_C, coeff_C_mul_X_pow]
  norm_num
private theorem hcoeff_lit102_16 (m : ℕ) (h : m = 16) :
    coeff (C (1 : ℝ) + C (20 : ℝ) * X ^ (1 + 0) + C (160 : ℝ) * X ^ (1 + 1) + C (660 : ℝ) * X ^ (1 + 2) + C (1510 : ℝ) * X ^ (1 + 3) + C (1912 : ℝ) * X ^ (1 + 4) + C (1240 : ℝ) * X ^ (1 + 5) + C (320 : ℝ) * X ^ (1 + 6) + C (5 : ℝ) * X ^ (1 + 7)) m = (0 : ℝ) := by
  subst h
  simp only [coeff_add, coeff_C, coeff_C_mul_X_pow]
  norm_num
private theorem hcoeff_lit102_17 (m : ℕ) (h : m = 17) :
    coeff (C (1 : ℝ) + C (20 : ℝ) * X ^ (1 + 0) + C (160 : ℝ) * X ^ (1 + 1) + C (660 : ℝ) * X ^ (1 + 2) + C (1510 : ℝ) * X ^ (1 + 3) + C (1912 : ℝ) * X ^ (1 + 4) + C (1240 : ℝ) * X ^ (1 + 5) + C (320 : ℝ) * X ^ (1 + 6) + C (5 : ℝ) * X ^ (1 + 7)) m = (0 : ℝ) := by
  subst h
  simp only [coeff_add, coeff_C, coeff_C_mul_X_pow]
  norm_num
private theorem hcoeff_lit102_18 (m : ℕ) (h : m = 18) :
    coeff (C (1 : ℝ) + C (20 : ℝ) * X ^ (1 + 0) + C (160 : ℝ) * X ^ (1 + 1) + C (660 : ℝ) * X ^ (1 + 2) + C (1510 : ℝ) * X ^ (1 + 3) + C (1912 : ℝ) * X ^ (1 + 4) + C (1240 : ℝ) * X ^ (1 + 5) + C (320 : ℝ) * X ^ (1 + 6) + C (5 : ℝ) * X ^ (1 + 7)) m = (0 : ℝ) := by
  subst h
  simp only [coeff_add, coeff_C, coeff_C_mul_X_pow]
  norm_num
private theorem hcoeff_lit102_19 (m : ℕ) (h : m = 19) :
    coeff (C (1 : ℝ) + C (20 : ℝ) * X ^ (1 + 0) + C (160 : ℝ) * X ^ (1 + 1) + C (660 : ℝ) * X ^ (1 + 2) + C (1510 : ℝ) * X ^ (1 + 3) + C (1912 : ℝ) * X ^ (1 + 4) + C (1240 : ℝ) * X ^ (1 + 5) + C (320 : ℝ) * X ^ (1 + 6) + C (5 : ℝ) * X ^ (1 + 7)) m = (0 : ℝ) := by
  subst h
  simp only [coeff_add, coeff_C, coeff_C_mul_X_pow]
  norm_num
private theorem hcoeff_lit102_20 (m : ℕ) (h : m = 20) :
    coeff (C (1 : ℝ) + C (20 : ℝ) * X ^ (1 + 0) + C (160 : ℝ) * X ^ (1 + 1) + C (660 : ℝ) * X ^ (1 + 2) + C (1510 : ℝ) * X ^ (1 + 3) + C (1912 : ℝ) * X ^ (1 + 4) + C (1240 : ℝ) * X ^ (1 + 5) + C (320 : ℝ) * X ^ (1 + 6) + C (5 : ℝ) * X ^ (1 + 7)) m = (0 : ℝ) := by
  subst h
  simp only [coeff_add, coeff_C, coeff_C_mul_X_pow]
  norm_num
private theorem hcoeff_littail102 (m : ℕ) (hm : 9 ≤ m) : coeff (C (1 : ℝ) + C (20 : ℝ) * X ^ (1 + 0) + C (160 : ℝ) * X ^ (1 + 1) + C (660 : ℝ) * X ^ (1 + 2) + C (1510 : ℝ) * X ^ (1 + 3) + C (1912 : ℝ) * X ^ (1 + 4) + C (1240 : ℝ) * X ^ (1 + 5) + C (320 : ℝ) * X ^ (1 + 6) + C (5 : ℝ) * X ^ (1 + 7)) m = (0 : ℝ) := by
  have hne0 : (m : ℕ) ≠ 0 := by omega
  have hne1 : (m : ℕ) ≠ 1 := by omega
  have hne2 : (m : ℕ) ≠ 2 := by omega
  have hne3 : (m : ℕ) ≠ 3 := by omega
  have hne4 : (m : ℕ) ≠ 4 := by omega
  have hne5 : (m : ℕ) ≠ 5 := by omega
  have hne6 : (m : ℕ) ≠ 6 := by omega
  have hne7 : (m : ℕ) ≠ 7 := by omega
  have hne8 : (m : ℕ) ≠ 8 := by omega
  simp only [coeff_add, coeff_C_mul_X_pow, coeff_C, if_neg hne0, if_neg hne1, if_neg hne2, if_neg hne3, if_neg hne4, if_neg hne5, if_neg hne6, if_neg hne7, if_neg hne8]
  ring
set_option maxRecDepth 100000 in set_option maxHeartbeats 300000000 in
theorem indepPoly_gp102 :
    indepPoly (GP 10 2) =
      (C (1 : ℝ) + C (20 : ℝ) * X ^ (1 + 0) + C (160 : ℝ) * X ^ (1 + 1) + C (660 : ℝ) * X ^ (1 + 2) + C (1510 : ℝ) * X ^ (1 + 3) + C (1912 : ℝ) * X ^ (1 + 4) + C (1240 : ℝ) * X ^ (1 + 5) + C (320 : ℝ) * X ^ (1 + 6) + C (5 : ℝ) * X ^ (1 + 7)) := by
  refine Polynomial.ext fun m => ?_
  rcases Nat.lt_or_ge m (21) with hlt | hge
  · interval_cases m
    · exact (hcoeff_indep102_0).trans (hcoeff_lit102_0 0 rfl).symm
    · exact (hcoeff_indep102_1).trans (hcoeff_lit102_1 1 rfl).symm
    · exact (hcoeff_indep102_2).trans (hcoeff_lit102_2 2 rfl).symm
    · exact (hcoeff_indep102_3).trans (hcoeff_lit102_3 3 rfl).symm
    · exact (hcoeff_indep102_4).trans (hcoeff_lit102_4 4 rfl).symm
    · exact (hcoeff_indep102_5).trans (hcoeff_lit102_5 5 rfl).symm
    · exact (hcoeff_indep102_6).trans (hcoeff_lit102_6 6 rfl).symm
    · exact (hcoeff_indep102_7).trans (hcoeff_lit102_7 7 rfl).symm
    · exact (hcoeff_indep102_8).trans (hcoeff_lit102_8 8 rfl).symm
    · exact (hcoeff_zero102_9).trans (hcoeff_lit102_9 9 rfl).symm
    · exact (hcoeff_zero102_10).trans (hcoeff_lit102_10 10 rfl).symm
    · exact (hcoeff_zero102_11).trans (hcoeff_lit102_11 11 rfl).symm
    · exact (hcoeff_zero102_12).trans (hcoeff_lit102_12 12 rfl).symm
    · exact (hcoeff_zero102_13).trans (hcoeff_lit102_13 13 rfl).symm
    · exact (hcoeff_zero102_14).trans (hcoeff_lit102_14 14 rfl).symm
    · exact (hcoeff_zero102_15).trans (hcoeff_lit102_15 15 rfl).symm
    · exact (hcoeff_zero102_16).trans (hcoeff_lit102_16 16 rfl).symm
    · exact (hcoeff_zero102_17).trans (hcoeff_lit102_17 17 rfl).symm
    · exact (hcoeff_zero102_18).trans (hcoeff_lit102_18 18 rfl).symm
    · exact (hcoeff_zero102_19).trans (hcoeff_lit102_19 19 rfl).symm
    · exact (hcoeff_zero102_20).trans (hcoeff_lit102_20 20 rfl).symm
  · exact (coeff_indepPoly_card (G := GP 10 2) (m := m)).trans
        (by rw [sideFam_filter_eq_empty (by rw [Fintype.card_fin]; omega),
            Finset.card_empty, Nat.cast_zero, hcoeff_littail102 m (by omega)])
theorem hnd1020 : (C (1 : ℝ)).natDegree = 0 := by
  rw [Polynomial.natDegree_C]
theorem hnd1021 : (C (1 : ℝ) + C (20 : ℝ) * X ^ 1).natDegree = 1 :=
  ndchainL (k := 0) hnd1020.le (by norm_num : (20 : ℝ) ≠ 0)
theorem hnd1022 : ((C (1 : ℝ) + C (20 : ℝ) * X ^ (1 + 0)) + C (160 : ℝ) * X ^ 2).natDegree = 2 :=
  ndchainL (k := 1) hnd1021.le (by norm_num : (160 : ℝ) ≠ 0)
theorem hnd1023 : ((C (1 : ℝ) + C (20 : ℝ) * X ^ (1 + 0) + C (160 : ℝ) * X ^ (1 + 1)) + C (660 : ℝ) * X ^ 3).natDegree = 3 :=
  ndchainL (k := 2) hnd1022.le (by norm_num : (660 : ℝ) ≠ 0)
theorem hnd1024 : ((C (1 : ℝ) + C (20 : ℝ) * X ^ (1 + 0) + C (160 : ℝ) * X ^ (1 + 1) + C (660 : ℝ) * X ^ (1 + 2)) + C (1510 : ℝ) * X ^ 4).natDegree = 4 :=
  ndchainL (k := 3) hnd1023.le (by norm_num : (1510 : ℝ) ≠ 0)
theorem hnd1025 : ((C (1 : ℝ) + C (20 : ℝ) * X ^ (1 + 0) + C (160 : ℝ) * X ^ (1 + 1) + C (660 : ℝ) * X ^ (1 + 2) + C (1510 : ℝ) * X ^ (1 + 3)) + C (1912 : ℝ) * X ^ 5).natDegree = 5 :=
  ndchainL (k := 4) hnd1024.le (by norm_num : (1912 : ℝ) ≠ 0)
theorem hnd1026 : ((C (1 : ℝ) + C (20 : ℝ) * X ^ (1 + 0) + C (160 : ℝ) * X ^ (1 + 1) + C (660 : ℝ) * X ^ (1 + 2) + C (1510 : ℝ) * X ^ (1 + 3) + C (1912 : ℝ) * X ^ (1 + 4)) + C (1240 : ℝ) * X ^ 6).natDegree = 6 :=
  ndchainL (k := 5) hnd1025.le (by norm_num : (1240 : ℝ) ≠ 0)
theorem hnd1027 : ((C (1 : ℝ) + C (20 : ℝ) * X ^ (1 + 0) + C (160 : ℝ) * X ^ (1 + 1) + C (660 : ℝ) * X ^ (1 + 2) + C (1510 : ℝ) * X ^ (1 + 3) + C (1912 : ℝ) * X ^ (1 + 4) + C (1240 : ℝ) * X ^ (1 + 5)) + C (320 : ℝ) * X ^ 7).natDegree = 7 :=
  ndchainL (k := 6) hnd1026.le (by norm_num : (320 : ℝ) ≠ 0)
theorem hnd1028 : ((C (1 : ℝ) + C (20 : ℝ) * X ^ (1 + 0) + C (160 : ℝ) * X ^ (1 + 1) + C (660 : ℝ) * X ^ (1 + 2) + C (1510 : ℝ) * X ^ (1 + 3) + C (1912 : ℝ) * X ^ (1 + 4) + C (1240 : ℝ) * X ^ (1 + 5) + C (320 : ℝ) * X ^ (1 + 6)) + C (5 : ℝ) * X ^ 8).natDegree = 8 :=
  ndchainL (k := 7) hnd1027.le (by norm_num : (5 : ℝ) ≠ 0)
theorem hnd102 : (indepPoly (GP 10 2)).natDegree = 8 := by rw [indepPoly_gp102, hnd1028]



end ConjectureDisproofs
