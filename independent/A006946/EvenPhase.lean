import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Two completions of a binary window and monotonicity on a semicircle

These lemmas verify the real inequalities in sections 2.2–2.4 of EVEN.md.
The inputs u and v denote the real and imaginary projections after removing
the alternating factor. No enumeration of words is used here.
-/

namespace EvenPhase

open Real

/-- The weighted value assigned to a window is independent of which completion
was called the first one. -/
noncomputable def blend (u v a b : ℝ) := (|v| * a + |u| * b) / (|u| + |v|)

theorem blend_swap (u v a b : ℝ) : blend u v a b = blend v u b a := by
  unfold blend
  rw [add_comm (|v| * a), add_comm |u|]

theorem blend_error (u v a b : ℝ) (huv : |u - v| = 2) (hab : |b - a| ≤ 4) :
    |blend u v a b - a| ≤ 2 * |u| := by
  have hd : 2 ≤ |u| + |v| := huv ▸ abs_sub u v
  have hd' : 0 < |u| + |v| := by linarith
  have he : blend u v a b - a = |u| * (b-a) / (|u| + |v|) := by
    unfold blend
    rw [div_sub' hd'.ne']
    ring
  rw [he, abs_div, abs_of_pos hd', abs_mul, abs_abs, div_le_iff₀ hd']
  nlinarith [mul_nonneg (abs_nonneg u) (sub_nonneg.mpr hd),
    mul_le_mul_of_nonneg_left hab (abs_nonneg u)]

/-- The exact increment identity, with the half-angle tangent written
as sin δ / (1 + cos δ). -/
theorem increment (r x δ : ℝ) (hd : 0 < 1 + cos δ) :
    r * sin (x+δ) - r * sin x =
    sin δ / (1 + cos δ) * (r * cos x + r * cos (x+δ)) := by
  rw [sin_add, cos_add, div_mul_eq_mul_div, eq_div_iff hd.ne']
  linear_combination r * sin x * sin_sq_add_cos_sq δ

/-- A bounded error cannot reverse an increasing step. -/
theorem step_up (u v U V e f l t : ℝ)
    (hu : 0 ≤ u) (hU : 0 ≤ U) (h : 0 < u + U)
    (hl : 2*l < t) (hv : V - v = t * (u + U))
    (he : |e| ≤ 2*l*|u|) (hf : |f| ≤ 2*l*|U|) :
    v + e < V + f := by
  rw [abs_of_nonneg hu] at he
  rw [abs_of_nonneg hU] at hf
  nlinarith [abs_le.mp he, abs_le.mp hf, mul_lt_mul_of_pos_right hl h]

theorem step_down (u v U V e f l t : ℝ)
    (hu : u ≤ 0) (hU : U ≤ 0) (h : u + U < 0)
    (hl : 2*l < t) (hv : V - v = t * (u + U))
    (he : |e| ≤ 2*l*|u|) (hf : |f| ≤ 2*l*|U|) :
    V + f < v + e := by
  have hs := step_up (-u) (-v) (-U) (-V) (-e) (-f) l t
    (neg_nonneg.mpr hu) (neg_nonneg.mpr hU) (by linarith) hl
    (by linarith) (by simpa using he) (by simpa using hf)
  linarith

/-- At sufficiently small radius the oscillation cannot change the sign
of the common offset. -/
theorem fixed_sign (u v e l a : ℝ)
    (he : |e| ≤ 2*l*|u|)
    (h : (1 + 4*l^2) * (u^2 + v^2) < (l*a)^2) :
    (0 < v + l*a + e ↔ 0 < l*a) ∧ (v + l*a + e < 0 ↔ l*a < 0) := by
  have he' := abs_le.mp he
  have hc : (|v| + 2*l*|u|)^2 ≤ (1 + 4*l^2) * (u^2 + v^2) := by
    have hid : (|v| + 2*l*|u|)^2 + (|u| - 2*l*|v|)^2 =
        (1 + 4*l^2) * (|u|^2 + |v|^2) := by ring
    rw [sq_abs, sq_abs] at hid
    linarith [sq_nonneg (|u| - 2*l*|v|)]
  have hm : |v| + 2*l*|u| < |l*a| := by
    by_contra! hn
    have hw := sq_le_sq' (by linarith [abs_nonneg (l*a)] : -(|v|+2*l*|u|) ≤ |l*a|) hn
    rw [sq_abs] at hw
    linarith
  rcases le_total 0 (l*a) with ha | ha
  · rw [abs_of_nonneg ha] at hm
    constructor <;> constructor <;> intro <;>
      linarith [neg_abs_le v, abs_nonneg v, abs_nonneg e]
  · rw [abs_of_nonpos ha] at hm
    constructor <;> constructor <;> intro <;>
      linarith [le_abs_self v, abs_nonneg v, abs_nonneg e]

#print axioms EvenPhase.blend_error
#print axioms EvenPhase.increment
#print axioms EvenPhase.step_up
#print axioms EvenPhase.step_down
#print axioms EvenPhase.fixed_sign

end EvenPhase
