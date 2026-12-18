import OMAStatements.S_oeis_a392664

/-!
Xin Chen and Yudian Chen, OEIS A392664. Earlier Lean proofs include
#22059, #48746 and #55066. We strengthen the bounds on both parities.

The two coefficients are negative and sum to 2 - 3n. From an even row
this immediately bounds the next interior from above. From an odd row
at least one parent is interior, and its contribution pays for either
endpoint.
-/

open OMA.S_oeis_a392664

private theorem bounds (n : ℕ) : ∀ k, 1 ≤ k → k ≤ n →
    if k = 1 ∨ k = n then T n k = 1
    else if Even n then 1 ≤ T n k else T n k ≤ 2 - 3 * ((n : ℤ) - 1) := by
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro k lo hi
    rw [T]
    split
    · rfl
    · rename_i h
      have hk : 1 < k ∧ k < n + 1 := by omega
      rw [if_pos hk]
      simp only [Nat.even_add_one, Nat.cast_succ]
      have l := ih (k - 1) (by omega) (by omega)
      have r := ih k lo (by omega)
      have u : -3 * ((n : ℤ) + 1) + 3 * k + 1 ≤ -2 := by omega
      have v : -3 * (k : ℤ) + 3 + 1 ≤ -2 := by omega
      by_cases e : Even n
      · rw [if_neg (not_not.mpr e)]
        have hl : 1 ≤ T n (k-1) := by split_ifs at l <;> omega
        have hr : 1 ≤ T n k := by split_ifs at r <;> omega
        nlinarith only [hl, hr, u, v]
      · rw [if_pos e]
        have hn : 3 ≤ (n : ℤ) := by rw [Nat.even_iff] at e; omega
        have hl : T n (k-1) ≤ 1 := by split_ifs at l <;> omega
        have hr : T n k ≤ 1 := by split_ifs at r <;> omega
        have p : T n (k-1) ≤ 2 - 3 * ((n : ℤ) - 1) ∨
            T n k ≤ 2 - 3 * ((n : ℤ) - 1) := by
          split_ifs at l r <;> omega
        rcases p with b | b <;> nlinarith only [hl, hr, hn, b, u, v]

theorem OMA.solution : type_of% @OMA.S_oeis_a392664.main := by
  intro n k e lo hi
  have h := bounds n k lo hi
  split_ifs at h <;> omega
