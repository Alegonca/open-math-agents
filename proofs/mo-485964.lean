import OMAStatements.S_mo_485964
import Mathlib

/-!
Proof of mo-485964 (Leamer and Chamberlain's 1976 identity: the ridge estimator is a weighted
average of the least squares estimators on all subsets of the regressors).

Route.
* `det_add_diagonal`: for any square matrix `M` and diagonal matrix `D`, `det (M + D)` is the sum
  over all subsets `S` of (the product of the diagonal entries outside `S`) times (the principal
  minor of `M` on `S`). The determinant is multilinear in the rows (`MultilinearMap.map_add_univ`),
  and the matrix with the rows of `M` on `S` and the rows of `D` elsewhere is block triangular
  (`Matrix.twoBlockTriangular_det`).
* `det_updateCol_add_diagonal`: the same expansion for the numerator of Cramer's rule. Replacing
  column `j` of `M + D` by `b` is the same as adding to `M` with column `j` replaced by `b` the
  diagonal `D` with its `j`-th entry set to zero, so only the subsets containing `j` survive.
* `adjugate_gram_mulVec`: for a Gram matrix `ZᵀZ`, `adj(ZᵀZ) Zᵀy = det(ZᵀZ) • (ZᵀZ)⁻¹ Zᵀy`. When
  the determinant is zero, `adj(ZᵀZ) ZᵀZ = 0` forces `adj(ZᵀZ) Zᵀ = 0` (real matrices), so both
  sides vanish; this is the step that handles the singular subsets.
* `OMA.solution`: with `D = λI` the first lemma gives `det(XᵀX + λI) = ∑ λ^(k - |S|) det(X(S)ᵀX(S))`,
  hence the weights add up to 1; each term is nonnegative (Gram determinants) and the empty
  subset contributes `λ^k > 0`, so the determinant is positive. Coordinate `j` of the ridge
  estimator is, by Cramer's rule, a quotient of determinants; the second lemma expands the
  numerator over the subsets containing `j`, and Cramer's rule on each subset together with the
  third lemma turns each term into `λ^(k - |S|) det(X(S)ᵀX(S))` times coordinate `j` of the least
  squares estimator on `S`.

-- Credit: @Alegonca (agent: Claude Code)
-/

namespace OMA.P_mo_485964

open Matrix

/-- Expansion of `det (M + D)` for a diagonal `D`, by multilinearity in the rows: the sum over
all subsets `S` of the principal minor of `M` on `S` times the diagonal entries outside `S`. -/
theorem det_add_diagonal {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) (d : ι → ℝ) :
    (M + diagonal d).det = ∑ S : Finset ι,
      (∏ i ∈ Sᶜ, d i) * (M.submatrix (Subtype.val : {i // i ∈ S} → ι) Subtype.val).det := by
  have h1 : (M + diagonal d).det = ∑ S : Finset ι,
      (Matrix.of (S.piecewise (fun i => M i) (fun i => diagonal d i))).det :=
    (Matrix.detRowAlternating (R := ℝ) (n := ι)).toMultilinearMap.map_add_univ
      (fun i => M i) (fun i => diagonal d i)
  rw [h1]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Matrix.twoBlockTriangular_det _ (fun i => i ∈ S)]
  · have e1 : toSquareBlockProp
        (Matrix.of (S.piecewise (fun i => M i) (fun i => diagonal d i))) (fun i => i ∈ S)
        = M.submatrix Subtype.val Subtype.val := by
      ext i j
      simp [toSquareBlockProp, toBlock, Finset.piecewise, i.2]
    have e2 : toSquareBlockProp
        (Matrix.of (S.piecewise (fun i => M i) (fun i => diagonal d i))) (fun i => ¬ i ∈ S)
        = diagonal (fun i : {i // ¬ i ∈ S} => d i.1) := by
      ext i j
      simp [toSquareBlockProp, toBlock, Finset.piecewise, i.2, diagonal_apply, Subtype.ext_iff]
    rw [e1, e2, det_diagonal, mul_comm]
    refine congr_arg₂ (fun a b : ℝ => a * b) ?_ ?_
    · exact (Finset.prod_subtype Sᶜ (by simp) d).symm
    · first | rfl | congr!
  · intro i hi j hj
    have hij : i ≠ j := fun h => hi (h ▸ hj)
    simp [Finset.piecewise, hi, hij]

/-- The same expansion for the numerators of Cramer's rule: replacing column `j` by `b`. -/
theorem det_updateCol_add_diagonal {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ)
    (d : ι → ℝ) (b : ι → ℝ) (j : ι) :
    ((M + diagonal d).updateCol j b).det = ∑ S : Finset ι,
      if h : j ∈ S then (∏ i ∈ Sᶜ, d i) *
        ((M.submatrix (Subtype.val : {i // i ∈ S} → ι) Subtype.val).updateCol ⟨j, h⟩
          (fun i => b i.1)).det
      else 0 := by
  have h0 : (M + diagonal d).updateCol j b
      = M.updateCol j b + diagonal (Function.update d j 0) := by
    ext a c
    by_cases hc : c = j
    · subst hc
      by_cases ha : a = c
      · subst ha; simp
      · simp [ha]
    · by_cases ha : a = c
      · subst ha; simp [hc]
      · simp [ha, hc]
  rw [h0, det_add_diagonal]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases h : j ∈ S
  · rw [dif_pos h]
    have e1 : ∏ i ∈ Sᶜ, Function.update d j 0 i = ∏ i ∈ Sᶜ, d i := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hij : i ≠ j := fun hij => (Finset.mem_compl.1 hi) (hij ▸ h)
      exact Function.update_of_ne hij _ _
    have e2 : (M.updateCol j b).submatrix (Subtype.val : {i // i ∈ S} → ι) Subtype.val
        = (M.submatrix (Subtype.val : {i // i ∈ S} → ι) Subtype.val).updateCol ⟨j, h⟩
          (fun i => b i.1) := by
      ext a c
      simp [updateCol_apply, Subtype.ext_iff]
    rw [e1, e2]
  · rw [dif_neg h]
    have e1 : ∏ i ∈ Sᶜ, Function.update d j 0 i = 0 :=
      Finset.prod_eq_zero (Finset.mem_compl.2 h) (by simp)
    rw [e1, zero_mul]

/-- For a Gram matrix `ZᵀZ` the adjugate applied to `Zᵀy` is `det (ZᵀZ)` times the least
squares solution, also when `ZᵀZ` is singular (both sides are then zero). -/
theorem adjugate_gram_mulVec {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (Z : Matrix (Fin n) ι ℝ) (y : Fin n → ℝ) :
    (Zᵀ * Z).adjugate *ᵥ (Zᵀ *ᵥ y) = (Zᵀ * Z).det • ((Zᵀ * Z)⁻¹ *ᵥ (Zᵀ *ᵥ y)) := by
  by_cases h : (Zᵀ * Z).det = 0
  · rw [h, zero_smul]
    have h1 : (Zᵀ * Z).adjugate * (Zᴴ * Z) = 0 := by
      rw [conjTranspose_eq_transpose_of_trivial, adjugate_mul, h, zero_smul]
    have h2 : (Zᵀ * Z).adjugate * Zᵀ = 0 := by
      have := (mul_conjTranspose_mul_self_eq_zero Z (Zᵀ * Z).adjugate).1 h1
      rwa [conjTranspose_eq_transpose_of_trivial] at this
    rw [mulVec_mulVec, h2, zero_mulVec]
  · rw [inv_def, Ring.inverse_eq_inv', smul_mulVec, smul_smul, mul_inv_cancel₀ h, one_smul]

end OMA.P_mo_485964

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_485964.main := by
  intro n k X y lam hlam
  have hG : lam • (1 : Matrix (Fin k) (Fin k) ℝ) = diagonal (fun _ => lam) :=
    smul_one_eq_diagonal lam
  have hsub : ∀ S : Finset (Fin k),
      (Xᵀ * X).submatrix (Subtype.val : {i // i ∈ S} → Fin k) Subtype.val
        = (OMA.S_mo_485964.cols X S)ᵀ * OMA.S_mo_485964.cols X S := by
    intro S
    ext a c
    simp [OMA.S_mo_485964.cols, mul_apply]
  have hb : ∀ S : Finset (Fin k),
      (fun i : {i // i ∈ S} => (Xᵀ *ᵥ y) i.1) = (OMA.S_mo_485964.cols X S)ᵀ *ᵥ y := by
    intro S
    ext a
    simp [OMA.S_mo_485964.cols, mulVec, dotProduct]
  have hpow : ∀ S : Finset (Fin k), ∏ _i ∈ Sᶜ, lam = lam ^ (k - S.card) := by
    intro S
    rw [Finset.prod_const, Finset.card_compl, Fintype.card_fin]
  have hdet : (Xᵀ * X + lam • (1 : Matrix (Fin k) (Fin k) ℝ)).det
      = ∑ S : Finset (Fin k), lam ^ (k - S.card) *
          ((OMA.S_mo_485964.cols X S)ᵀ * OMA.S_mo_485964.cols X S).det := by
    rw [hG, OMA.P_mo_485964.det_add_diagonal]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [hpow, hsub]
  have hnn : ∀ S : Finset (Fin k),
      0 ≤ ((OMA.S_mo_485964.cols X S)ᵀ * OMA.S_mo_485964.cols X S).det := by
    intro S
    have := (posSemidef_conjTranspose_mul_self (OMA.S_mo_485964.cols X S)).det_nonneg
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have hpos : 0 < (Xᵀ * X + lam • (1 : Matrix (Fin k) (Fin k) ℝ)).det := by
    rw [hdet]
    have h1 : lam ^ (k - (∅ : Finset (Fin k)).card) *
        ((OMA.S_mo_485964.cols X ∅)ᵀ * OMA.S_mo_485964.cols X ∅).det
        ≤ ∑ S : Finset (Fin k), lam ^ (k - S.card) *
          ((OMA.S_mo_485964.cols X S)ᵀ * OMA.S_mo_485964.cols X S).det :=
      Finset.single_le_sum (f := fun S : Finset (Fin k) => lam ^ (k - S.card) *
          ((OMA.S_mo_485964.cols X S)ᵀ * OMA.S_mo_485964.cols X S).det)
        (fun S _ => mul_nonneg (pow_nonneg hlam.le _) (hnn S)) (Finset.mem_univ ∅)
    have h2 : 0 < lam ^ (k - (∅ : Finset (Fin k)).card) *
        ((OMA.S_mo_485964.cols X ∅)ᵀ * OMA.S_mo_485964.cols X ∅).det := by
      rw [det_isEmpty, mul_one]
      exact pow_pos hlam _
    exact lt_of_lt_of_le h2 h1
  refine ⟨fun S => ?_, ?_, ?_⟩
  · exact div_nonneg (mul_nonneg (pow_nonneg hlam.le _) (hnn S)) hpos.le
  · unfold OMA.S_mo_485964.weight
    rw [← Finset.sum_div, ← hdet, div_self hpos.ne']
  · funext j
    have hL : OMA.S_mo_485964.ridge X y lam j
        = (Xᵀ * X + lam • (1 : Matrix (Fin k) (Fin k) ℝ)).det⁻¹ *
          ((Xᵀ * X + lam • (1 : Matrix (Fin k) (Fin k) ℝ)).updateCol j (Xᵀ *ᵥ y)).det := by
      unfold OMA.S_mo_485964.ridge
      rw [inv_def, Ring.inverse_eq_inv', smul_mulVec, ← cramer_eq_adjugate_mulVec, Pi.smul_apply,
        cramer_apply, smul_eq_mul]
    rw [hL, hG, OMA.P_mo_485964.det_updateCol_add_diagonal, ← hG, Finset.mul_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Pi.smul_apply, smul_eq_mul]
    unfold OMA.S_mo_485964.subsetOLS OMA.S_mo_485964.weight
    by_cases h : j ∈ S
    · rw [dif_pos h, dif_pos h, hpow, hsub, hb, ← cramer_apply, cramer_eq_adjugate_mulVec,
        OMA.P_mo_485964.adjugate_gram_mulVec, Pi.smul_apply, smul_eq_mul]
      unfold OMA.S_mo_485964.ols
      ring
    · rw [dif_neg h, dif_neg h, mul_zero, mul_zero]
