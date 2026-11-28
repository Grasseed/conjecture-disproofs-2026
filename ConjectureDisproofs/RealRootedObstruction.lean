import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Algebraic Obstructions to Real-Rootedness

We prove two elementary, calculus-free algebraic inequalities that every real-rooted
polynomial `P : Polynomial ℝ` (i.e. `P.Splits`) must satisfy:

1. **Top Newton inequality** (`top_newton_of_splits`):
   If `P.Splits` with `d = P.natDegree ≥ 2`, then
   `(d - 1) * (P.coeff (d - 1))^2 ≥ 2 * d * P.coeff (d - 2) * P.coeff d`.

2. **Shifted Laguerre inequality** (`laguerre_of_splits`):
   If `P.Splits` and `P.eval c ≠ 0`, then for `g = P.comp (X + C c)` and `d = P.natDegree`,
   `(d - 1) * (g.coeff 1)^2 ≥ 2 * d * g.coeff 0 * g.coeff 2`.
-/

namespace ConjectureDisproofs

open Polynomial

/-- Algebraic Cauchy–Schwarz on a list of reals:
`l.length * ∑ x^2 ≥ (∑ x)^2`. -/
lemma length_mul_sum_sq_ge_sq_sum (l : List ℝ) :
    (l.length : ℝ) * (l.map (fun x => x ^ 2)).sum ≥ (l.sum) ^ 2 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
    have h1 : (t.length : ℝ) ≥ 0 := Nat.cast_nonneg _
    have h2 : (t.length : ℝ) * a ^ 2 - 2 * a * t.sum + (t.map (fun x => x ^ 2)).sum ≥ 0 := by
      have hdiff : ((t.length : ℝ) * a - t.sum) ^ 2 ≥ 0 := sq_nonneg _
      by_cases ht : (t.length : ℝ) = 0
      · have hnil : t = [] := List.eq_nil_of_length_eq_zero (Nat.cast_eq_zero.mp ht)
        subst hnil; simp
      · have hpos : (t.length : ℝ) > 0 := lt_of_le_of_ne h1 (Ne.symm ht)
        nlinarith
    nlinarith

/-- Degree and leading/top-three coefficients of `∏ (X + C r_i)`. -/
lemma prod_add_linear_coeffs (l : List ℝ) :
    let Q : Polynomial ℝ := (l.map (fun r => X + C r)).prod
    let d := l.length
    Q.natDegree = d ∧
    Q.coeff d = 1 ∧
    (∀ k > d, Q.coeff k = 0) ∧
    (d ≥ 1 → Q.coeff (d - 1) = l.sum) ∧
    (d ≥ 2 → 2 * Q.coeff (d - 2) = l.sum ^ 2 - (l.map (fun x => x ^ 2)).sum) := by
  induction l with
  | nil =>
    refine ⟨by simp, by simp, ?_, by simp, by simp⟩
    intro k hk
    simp only [List.map_nil, List.prod_nil, coeff_one]
    exact if_neg (by simp at hk; omega)
  | cons a t ih =>
    obtain ⟨hdeg, hlead, hgt, h1, h2⟩ := ih
    set Q : Polynomial ℝ := (t.map (fun r => X + C r)).prod
    have hmul : ((a :: t).map (fun r => X + C r)).prod = (X + C a) * Q := by simp [Q]
    have hcoeff0 : ((X + C a) * Q).coeff 0 = a * Q.coeff 0 := by
      simp [add_mul]
    have hcoeffS : ∀ m, ((X + C a) * Q).coeff (m + 1) = Q.coeff m + a * Q.coeff (m + 1) := by
      intro m; simp [add_mul, coeff_X_mul, coeff_C_mul]
    have hQmon : Q.Monic := by
      rw [Monic, leadingCoeff, hdeg, hlead]
    have hdeg_new : ((X + C a) * Q).natDegree = t.length + 1 := by
      rw [natDegree_mul (X_add_C_ne_zero a) hQmon.ne_zero, natDegree_X_add_C, hdeg]
      omega
    rw [hmul]
    refine ⟨hdeg_new, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_cons]
      rw [hcoeffS, hlead, hgt (t.length + 1) (by omega)]
      ring
    · intro k hk
      exact coeff_eq_zero_of_natDegree_lt (by rw [hdeg_new]; exact hk)
    · intro _
      simp only [List.length_cons, Nat.add_sub_cancel, List.sum_cons]
      cases t with
      | nil =>
        have hQ1 : Q = 1 := by simp [Q]
        rw [hQ1]; simp
      | cons b t' =>
        have h1' := h1 (by simp)
        simp only [List.length_cons, Nat.add_sub_cancel] at hlead h1' ⊢
        rw [hcoeffS, hlead, h1']
        ring
    · intro hd2
      simp only [List.length_cons, List.sum_cons, List.map_cons]
      cases t with
      | nil => simp at hd2
      | cons b t' =>
        cases t' with
        | nil =>
          have hQ1 : Q = X + C b := by simp [Q]
          simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.sub_self,
            List.sum_cons, List.sum_nil, add_zero, List.map_cons, List.map_nil]
          rw [hcoeff0, hQ1]; simp; ring
        | cons c t'' =>
          have h1' := h1 (by simp)
          have h2' := h2 (by simp)
          simp only [List.length_cons, Nat.add_sub_cancel] at h1' h2' ⊢
          rw [show t''.length + 1 + 1 + 1 - 2 = t''.length + 1 by omega]
          rw [hcoeffS]
          simp only [show t''.length + 1 + 1 - 2 = t''.length by omega] at h2'
          rw [h1']
          nlinarith

/-- **Top Newton inequality** for any real-rooted polynomial `P : Polynomial ℝ`:
if `P.Splits` and `d = P.natDegree ≥ 2`, then
`(d - 1) * (P.coeff (d - 1))^2 ≥ 2 * d * P.coeff (d - 2) * P.coeff d`. -/
theorem top_newton_of_splits {P : Polynomial ℝ} (hS : P.Splits) (hd : P.natDegree ≥ 2) :
    ((P.natDegree : ℝ) - 1) * (P.coeff (P.natDegree - 1)) ^ 2 ≥
      2 * (P.natDegree : ℝ) * P.coeff (P.natDegree - 2) * P.coeff P.natDegree := by
  have hP0 : P ≠ 0 := by intro h0; subst h0; simp at hd
  obtain ⟨m, hm⟩ := splits_iff_exists_multiset'.mp hS
  obtain ⟨l, hl⟩ := Quotient.exists_rep m
  have hPeq : P = C P.leadingCoeff * (l.map (fun r => X + C r)).prod := by
    conv_lhs => rw [hm]
    rw [← hl]; rfl
  set Q : Polynomial ℝ := (l.map (fun r => X + C r)).prod
  obtain ⟨hdegQ, hleadQ, _, h1Q, h2Q⟩ := prod_add_linear_coeffs l
  have hlc : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP0
  have hdegP : P.natDegree = l.length := by
    conv_lhs => rw [hPeq]
    rw [natDegree_C_mul hlc, hdegQ]
  set c := P.leadingCoeff
  set d := P.natDegree
  have hc_d : P.coeff d = c := by
    conv_lhs => rw [hPeq]
    rw [coeff_C_mul, hdegP, hleadQ, mul_one]
  have hc_d1 : P.coeff (d - 1) = c * l.sum := by
    conv_lhs => rw [hPeq]
    rw [coeff_C_mul, hdegP, h1Q (by omega)]
  have hc_d2 : 2 * P.coeff (d - 2) = c * (l.sum ^ 2 - (l.map (fun x => x ^ 2)).sum) := by
    have hq2 := h2Q (by omega)
    conv_lhs => rw [hPeq]
    rw [coeff_C_mul, hdegP]
    calc 2 * (c * Q.coeff (l.length - 2)) = c * (2 * Q.coeff (l.length - 2)) := by ring
      _ = c * (l.sum ^ 2 - (l.map (fun x => x ^ 2)).sum) := by rw [hq2]
  have hcs := length_mul_sum_sq_ge_sq_sum l
  rw [← hdegP] at hcs
  have hc2 : c ^ 2 ≥ 0 := sq_nonneg c
  rw [hc_d, hc_d1]
  have hkey : ((d : ℝ) - 1) * (c * l.sum) ^ 2 - 2 * (d : ℝ) * P.coeff (d - 2) * c =
      c ^ 2 * ((d : ℝ) * (l.map (fun x => x ^ 2)).sum - l.sum ^ 2) := by
    have : 2 * (d : ℝ) * P.coeff (d - 2) * c = (d : ℝ) * (2 * P.coeff (d - 2)) * c := by ring
    rw [this, hc_d2]
    ring
  nlinarith

/-- Low-coefficient Laguerre inequality for `∏ (X + C r_i)` when all `r_i ≠ 0`. -/
lemma prod_add_linear_low_laguerre (l : List ℝ) (h0 : ∀ r ∈ l, r ≠ 0) :
    let Q : Polynomial ℝ := (l.map (fun r => X + C r)).prod
    let d := l.length
    ((d : ℝ) - 1) * (Q.coeff 1) ^ 2 ≥ 2 * (d : ℝ) * Q.coeff 0 * Q.coeff 2 := by
  have hlow : ∀ (m : List ℝ), (∀ r ∈ m, r ≠ 0) →
      let Q : Polynomial ℝ := (m.map (fun r => X + C r)).prod
      let u := m.map (fun r => r⁻¹)
      Q.coeff 1 = Q.coeff 0 * u.sum ∧
      2 * Q.coeff 2 = Q.coeff 0 * (u.sum ^ 2 - (u.map (fun x => x ^ 2)).sum) := by
    intro m hm
    induction m with
    | nil =>
      simp [coeff_one]
    | cons a t ih =>
      have ha : a ≠ 0 := hm a (by simp)
      have ht : ∀ r ∈ t, r ≠ 0 := fun r hr => hm r (by simp [hr])
      obtain ⟨ih1, ih2⟩ := ih ht
      set Q : Polynomial ℝ := (t.map (fun r => X + C r)).prod
      set u := t.map (fun r => r⁻¹)
      have hmul : ((a :: t).map (fun r => X + C r)).prod = (X + C a) * Q := by simp [Q]
      have hc0 : ((X + C a) * Q).coeff 0 = a * Q.coeff 0 := by simp [add_mul]
      have hc1 : ((X + C a) * Q).coeff 1 = Q.coeff 0 + a * Q.coeff 1 := by
        simp [add_mul, coeff_X_mul]
      have hc2 : ((X + C a) * Q).coeff 2 = Q.coeff 1 + a * Q.coeff 2 := by
        simp [add_mul, coeff_X_mul]
      rw [hmul]
      simp only [List.map_cons, List.sum_cons]
      change ((X + C a) * Q).coeff 1 = ((X + C a) * Q).coeff 0 * (a⁻¹ + u.sum) ∧
        2 * ((X + C a) * Q).coeff 2 =
          ((X + C a) * Q).coeff 0 * ((a⁻¹ + u.sum) ^ 2 - ((a⁻¹) ^ 2 + (u.map (fun x => x ^ 2)).sum))
      constructor
      · rw [hc0, hc1, ih1]
        field_simp [ha]
      · rw [hc0, hc2]
        have hstep : 2 * (Q.coeff 1 + a * Q.coeff 2) = 2 * Q.coeff 1 + a * (2 * Q.coeff 2) := by ring
        rw [hstep, ih1, ih2]
        field_simp [ha]
        ring
  obtain ⟨h1, h2⟩ := hlow l h0
  set Q : Polynomial ℝ := (l.map (fun r => X + C r)).prod
  set u := l.map (fun r => r⁻¹)
  have hcs := length_mul_sum_sq_ge_sq_sum u
  have hulen : u.length = l.length := List.length_map _
  rw [hulen] at hcs
  have hq2 : (Q.coeff 0) ^ 2 ≥ 0 := sq_nonneg _
  have hkey : ((l.length : ℝ) - 1) * (Q.coeff 1) ^ 2 - 2 * (l.length : ℝ) * Q.coeff 0 * Q.coeff 2 =
      (Q.coeff 0) ^ 2 * ((l.length : ℝ) * (u.map (fun x => x ^ 2)).sum - u.sum ^ 2) := by
    rw [h1]
    have : 2 * (l.length : ℝ) * Q.coeff 0 * Q.coeff 2 =
        (l.length : ℝ) * Q.coeff 0 * (2 * Q.coeff 2) := by ring
    rw [this, h2]
    ring
  nlinarith

/-- **Shifted Laguerre inequality** for any real-rooted polynomial `P : Polynomial ℝ`:
if `P.Splits` and `P.eval c ≠ 0`, then for `g = P.comp (X + C c)` and `d = P.natDegree`,
`(d - 1) * (g.coeff 1)^2 ≥ 2 * d * g.coeff 0 * g.coeff 2`. -/
theorem laguerre_of_splits {P : Polynomial ℝ} (hS : P.Splits) (c : ℝ) (hc : P.eval c ≠ 0) :
    let g := P.comp (X + C c)
    let d := P.natDegree
    ((d : ℝ) - 1) * (g.coeff 1) ^ 2 ≥ 2 * (d : ℝ) * g.coeff 0 * g.coeff 2 := by
  have hP0 : P ≠ 0 := by intro h0; subst h0; exact hc (by simp)
  have hlc : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP0
  have hSg : (P.comp (X + C c)).Splits := hS.comp_X_add_C c
  obtain ⟨m, hm⟩ := splits_iff_exists_multiset'.mp hSg
  obtain ⟨l, hl⟩ := Quotient.exists_rep m
  set g := P.comp (X + C c)
  have hgeq : g = C g.leadingCoeff * (l.map (fun r => X + C r)).prod := by
    conv_lhs => rw [hm]
    rw [← hl]; rfl
  set Q : Polynomial ℝ := (l.map (fun r => X + C r)).prod
  obtain ⟨hdegQ, _, _, _, _⟩ := prod_add_linear_coeffs l
  have hg0 : g.eval 0 ≠ 0 := by
    simp only [g, eval_comp, eval_add, eval_X, eval_C, zero_add]
    exact hc
  have hg_ne : g ≠ 0 := by intro h0; rw [h0] at hg0; exact hg0 (by simp)
  have hglc : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hg_ne
  have hdeg_g : g.natDegree = P.natDegree := by
    simp only [g]
    rw [natDegree_comp, natDegree_X_add_C, mul_one]
  have hlen : l.length = P.natDegree := by
    rw [← hdeg_g]
    conv_lhs => rw [← hdegQ, ← natDegree_C_mul hglc]
    rw [← hgeq]
  have hl_nz : ∀ r ∈ l, r ≠ 0 := by
    intro r hr h0
    subst h0
    have hX_mem : (X + C (0 : ℝ)) ∈ l.map (fun a => X + C a) := List.mem_map.mpr ⟨0, hr, rfl⟩
    have hQ0 : Q.eval 0 = 0 := by
      have : ∀ (ls : List (Polynomial ℝ)), (X + C (0 : ℝ)) ∈ ls → ls.prod.eval 0 = 0 := by
        intro ls hmem
        induction ls with
        | nil => simp at hmem
        | cons p ps ih =>
          rw [List.prod_cons, eval_mul]
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · simp
          · rw [ih hmem', mul_zero]
      exact this _ hX_mem
    have : g.eval 0 = 0 := by
      conv_lhs => rw [hgeq]
      rw [eval_mul, eval_C, hQ0, mul_zero]
    exact hg0 this
  have hlag := prod_add_linear_low_laguerre l hl_nz
  rw [hlen] at hlag
  have hcoef : ∀ k, g.coeff k = g.leadingCoeff * Q.coeff k := fun k => by
    conv_lhs => rw [hgeq]
    rw [coeff_C_mul]
  dsimp only
  rw [hcoef 0, hcoef 1, hcoef 2]
  have hlc2 : g.leadingCoeff ^ 2 ≥ 0 := sq_nonneg _
  nlinarith

end ConjectureDisproofs
