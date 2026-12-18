import OMAStatements.S_oeis_a395721

-- Initial Lean proof: @3e3dev (PR #43704).
-- An even member of the consecutive pair forces 2 into its radical.
open OMA.S_oeis_a395721 UniqueFactorizationMonoid in
theorem OMA.solution : type_of% @OMA.S_oeis_a395721.main := by
  intro n _ h
  rw [a, dif_neg]
  rintro ⟨k, hk⟩
  obtain ⟨_, hk, x, y⟩ := Finset.mem_filter.mp hk
  grind [dvd_radical_iff_of_irreducible Nat.prime_two, dvd_trans, Odd.not_two_dvd_nat]
