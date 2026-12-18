import OMAStatements.S_mo_467195

/-!
For the rotation in MathOverflow 467195, the number of additions of
1 - c is exactly the integer correction to x - n*c. The representative
interval is open on the left, so integer arguments are sent to 1.
-/

namespace Rotation467195

open Finset

noncomputable def wraps (c : ℝ) (u : ℕ → ℝ) (n : ℕ) : ℕ :=
  ((range n).filter fun i => u i ≤ c).card

theorem track (c x : ℝ) (u : ℕ → ℝ) (hc : 0 < c) (hc' : c < 1)
    (hx : 0 < x) (hx' : x ≤ 1) (h0 : u 0 = x)
    (lo : ∀ n, u n ≤ c → u (n+1) = u n + (1-c))
    (hi : ∀ n, c < u n → u (n+1) = u n - c) (n : ℕ) :
    0 < u n ∧ u n ≤ 1 ∧ u n = x - n*c + wraps c u n := by
  induction n with
  | zero => simp [wraps, h0, hx, hx']
  | succ n ih =>
    rcases ih with ⟨hp, hb, he⟩
    rcases le_or_gt (u n) c with h | h
    · have hw : wraps c u (n+1) = wraps c u n + 1 := by
        simp [wraps, range_add_one, filter_insert, h]
      rw [lo n h, hw]
      push_cast
      constructor
      · linarith
      constructor <;> linarith
    · have hw : wraps c u (n+1) = wraps c u n := by
        simp [wraps, range_add_one, filter_insert, not_le.mpr h]
      rw [hi n h, hw]
      push_cast
      constructor
      · linarith
      constructor <;> linarith

theorem correction (c x : ℝ) (u : ℕ → ℝ) (n : ℕ)
    (h : 0 < u n ∧ u n ≤ 1 ∧ u n = x - n*c + wraps c u n) :
    ⌈x - n*c⌉ = 1 - (wraps c u n : ℤ) := by
  rcases h with ⟨hp, hb, he⟩
  rw [Int.ceil_eq_iff]
  push_cast
  constructor <;> linarith

end Rotation467195

theorem OMA.solution : type_of% @OMA.S_mo_467195.main := by
  intro c x u hc hc' hx hx' h0 lo hi n
  have h := Rotation467195.track c x u hc hc' hx hx' h0 lo hi n
  rw [Rotation467195.correction c x u n h]
  push_cast
  linarith [h.2.2]
