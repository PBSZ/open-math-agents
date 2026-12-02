import OMAStatements.S_mo_304377
import Mathlib

open Matrix

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 200000 in
theorem OMA.pascal_id (a b c d e f : Fin 3 → ℝ) :
    Matrix.det (Matrix.of ![(a ⨯₃ b) ⨯₃ (d ⨯₃ e), (b ⨯₃ c) ⨯₃ (e ⨯₃ f), (c ⨯₃ d) ⨯₃ (f ⨯₃ a)]) =
    Matrix.det (Matrix.of ![![a 0 * a 0, a 1 * a 1, a 2 * a 2, a 0 * a 1, a 0 * a 2, a 1 * a 2],
                            ![b 0 * b 0, b 1 * b 1, b 2 * b 2, b 0 * b 1, b 0 * b 2, b 1 * b 2],
                            ![c 0 * c 0, c 1 * c 1, c 2 * c 2, c 0 * c 1, c 0 * c 2, c 1 * c 2],
                            ![d 0 * d 0, d 1 * d 1, d 2 * d 2, d 0 * d 1, d 0 * d 2, d 1 * d 2],
                            ![e 0 * e 0, e 1 * e 1, e 2 * e 2, e 0 * e 1, e 0 * e 2, e 1 * e 2],
                            ![f 0 * f 0, f 1 * f 1, f 2 * f 2, f 0 * f 1, f 0 * f 2, f 1 * f 2]]) := by
  rw [Matrix.det_fin_three]
  simp (config := { maxSteps := 50000000 }) only [Matrix.det_succ_row_zero, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.det_isEmpty, Matrix.submatrix_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Fin.succAbove_zero,
    Fin.succ_succAbove_zero, Fin.succ_succAbove_succ, Fin.val_zero, Fin.val_succ, pow_zero,
    pow_succ, cross_apply, Matrix.cons_val_one]
  ring

theorem OMA.row_zero (w u : Fin 3 → ℝ) (c : ℝ) (hw : w ⬝ᵥ w = 1) (huw : u ⬝ᵥ w = c) :
    w 0 * w 0 * (c ^ 2 - u 0 ^ 2) + w 1 * w 1 * (c ^ 2 - u 1 ^ 2) + w 2 * w 2 * (c ^ 2 - u 2 ^ 2)
      + w 0 * w 1 * (-2 * (u 0 * u 1)) + w 0 * w 2 * (-2 * (u 0 * u 2))
      + w 1 * w 2 * (-2 * (u 1 * u 2)) = 0 := by
  simp only [dotProduct, Fin.sum_univ_three] at hw huw
  linear_combination c ^ 2 * hw - (u 0 * w 0 + u 1 * w 1 + u 2 * w 2 + c) * huw

theorem OMA.solution : type_of% @OMA.S_mo_304377.main := by
  intro v u c hv hu huv
  rw [OMA.pascal_id (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)]
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨![c ^ 2 - u 0 ^ 2, c ^ 2 - u 1 ^ 2, c ^ 2 - u 2 ^ 2, -2 * (u 0 * u 1), -2 * (u 0 * u 2),
    -2 * (u 1 * u 2)], ?_, ?_⟩
  · intro hq
    apply hu
    have h0 := congrFun hq 0
    have h1 := congrFun hq 1
    have h2 := congrFun hq 2
    have h3 := congrFun hq 3
    have h4 := congrFun hq 4
    simp only [Matrix.cons_val, Pi.zero_apply] at h0 h1 h2 h3 h4
    have e0 : u 0 ^ 4 = 0 := by
      linear_combination (-1/2 * (u 0 * u 1)) * h3 + u 0 ^ 2 * (h1 - h0)
    have e1 : u 1 ^ 4 = 0 := by
      linear_combination (-1/2 * (u 0 * u 1)) * h3 + u 1 ^ 2 * (h0 - h1)
    have e2 : u 2 ^ 4 = 0 := by
      linear_combination (-1/2 * (u 0 * u 2)) * h4 + u 2 ^ 2 * (h0 - h2)
    have f0 : u 0 = 0 := pow_eq_zero_iff (by norm_num) |>.mp e0
    have f1 : u 1 = 0 := pow_eq_zero_iff (by norm_num) |>.mp e1
    have f2 : u 2 = 0 := pow_eq_zero_iff (by norm_num) |>.mp e2
    funext k
    fin_cases k
    · simpa using f0
    · simpa using f1
    · simpa using f2
  · funext i
    fin_cases i <;>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six, Matrix.of_apply, Fin.isValue,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Pi.zero_apply] <;>
      first
        | linear_combination OMA.row_zero (v 0) u c (hv 0) (huv 0)
        | linear_combination OMA.row_zero (v 1) u c (hv 1) (huv 1)
        | linear_combination OMA.row_zero (v 2) u c (hv 2) (huv 2)
        | linear_combination OMA.row_zero (v 3) u c (hv 3) (huv 3)
        | linear_combination OMA.row_zero (v 4) u c (hv 4) (huv 4)
        | linear_combination OMA.row_zero (v 5) u c (hv 5) (huv 5)
