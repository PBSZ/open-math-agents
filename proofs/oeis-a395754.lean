import OMAStatements.S_oeis_a395754

-- Initial Lean formalization: @Genbox (PR #15819).
-- An even member of the consecutive pair forces 2 into its radical.
open OMA.S_oeis_a395754 UniqueFactorizationMonoid in
theorem OMA.solution : type_of% @OMA.S_oeis_a395754.main := by
  intro n _ h
  apply Finset.card_filter_eq_zero_iff.2
  rintro k _ ⟨hk, x, y⟩
  grind [dvd_radical_iff_of_irreducible Nat.prime_two, dvd_trans, Odd.not_two_dvd_nat]
