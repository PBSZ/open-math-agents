import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith

/-!
# The odd de Bruijn graph construction, nonzero Fourier orbits

This proves the sign and counting lemma in Section 2.3 of README.md.
Start at a point in the open upper half-plane. With step δ = π/n, the
imaginary part after k rotations, up to a positive constant, is
(-1)^k sin(φ + kδ). A zero sample may receive either color.

Problem statement: https://oeis.org/A006946
-/

namespace OddOrbit

open Finset Real

private def untwist (c : ℕ → Bool) (i : ℕ) : Bool :=
  if Even i then c i else !(c i)

private theorem same_iff (c : ℕ → Bool) (i : ℕ) :
    c i = c (i + 1) ↔ untwist c i ≠ untwist c (i + 1) := by
  by_cases h : Even i <;> cases hi : c i <;> cases hj : c (i + 1) <;>
    simp [untwist, Nat.even_add_one, h, hi, hj]

/-- If the color changes only once after removing the alternating factor,
there is exactly one equal pair before removing it. -/
private theorem crossing (n : ℕ) (c : ℕ → Bool)
    (h0 : untwist c 0 = true) (hn : untwist c n = false)
    (hmono : ∀ i j : ℕ, i < j → j ≤ n →
      untwist c i = false → untwist c j = false) :
    ∃! i, i < n ∧ c i = c (i + 1) := by
  have hex : ∃ i, untwist c i = false := ⟨n, hn⟩
  let k := Nat.find hex
  have hk : untwist c k = false := Nat.find_spec hex
  have hkn : k ≤ n := Nat.find_min' hex hn
  have hk0 : k ≠ 0 := by
    intro he
    rw [he, h0] at hk
    contradiction
  have prev : k - 1 + 1 = k := by omega
  refine ⟨k - 1, ⟨by omega, (same_iff c _).mpr ?_⟩, ?_⟩
  · rw [prev, hk]
    exact Nat.find_min hex (show k - 1 < k by omega)
  · rintro i ⟨hi, he⟩
    have hd := (same_iff c i).mp he
    have left : untwist c i = true := by
      cases h : untwist c i
      · exact (hd (h.trans (hmono i (i+1) (by omega) hi h).symm)).elim
      · rfl
    have right : untwist c (i+1) = false := by
      cases h : untwist c (i+1)
      · rfl
      · exact (hd (left.trans h.symm)).elim
    have upper : k ≤ i+1 := Nat.find_min' hex right
    have lower : i < k := by
      by_contra! h
      have hf : untwist c i = false :=
        if heq : k = i then heq ▸ hk else hmono k i (by omega) (by omega) hk
      simp [left] at hf
    omega

/-- On a closed Boolean walk with a unique monochromatic edge, the
number of negative-to-positive steps is exactly (n-1)/2. -/
theorem count_rises (n : ℕ) (c : ℕ → Bool) (hclose : c n = c 0)
    (h : ∃! i, i < n ∧ c i = c (i+1)) :
    2 * ((range n).filter fun i => c i = false ∧ c (i+1) = true).card + 1 = n := by
  have hcard : ((range n).filter fun i => c i = c (i+1)).card = 1 := by
    obtain ⟨k, hk, hu⟩ := h
    refine card_eq_one.mpr ⟨k, ?_⟩
    ext i
    simp only [mem_filter, mem_range, mem_singleton]
    exact ⟨hu i, fun he => he.symm ▸ hk⟩
  let b (i : ℕ) : ℤ := if c i then 1 else 0
  have point (i : ℕ) :
      (2 : ℤ) * (if c i = false ∧ c (i+1) = true then 1 else 0) +
        (if c i = c (i+1) then 1 else 0) = 1 + (b (i+1) - b i) := by
    cases hi : c i <;> cases hj : c (i+1) <;> simp [b, hi, hj]
  have hs := sum_congr (s₁ := range n) rfl (fun i _ => point i)
  rw [sum_add_distrib, ← mul_sum, sum_boole, sum_boole, hcard,
      sum_add_distrib, sum_range_sub, show b n = b 0 by simp [b, hclose]] at hs
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one, sub_self, add_zero,
    Nat.cast_one] at hs
  exact_mod_cast hs

/-- The phase step is π/n. No sign is imposed at an exact zero. -/
theorem phase_count (n : ℕ) (hn : Odd n) (φ δ : ℝ)
    (hφ : 0 < φ) (hφπ : φ < π) (hδ : 0 < δ) (hstep : (n : ℝ) * δ = π)
    (c : ℕ → Bool)
    (hp : ∀ k : ℕ, k ≤ n → 0 < (-1 : ℝ)^k * sin (φ + k*δ) → c k = true)
    (hm : ∀ k : ℕ, k ≤ n → (-1 : ℝ)^k * sin (φ + k*δ) < 0 → c k = false) :
    (∃! i, i < n ∧ c i = c (i + 1)) ∧
    2 * ((range n).filter fun i => c i = false ∧ c (i+1) = true).card + 1 = n := by
  have before (k : ℕ) (hk : k ≤ n) (ha : φ + k*δ < π) : untwist c k = true := by
    have hs := sin_pos_of_pos_of_lt_pi
      (add_pos_of_pos_of_nonneg hφ (mul_nonneg (Nat.cast_nonneg k) hδ.le)) ha
    rcases Nat.even_or_odd k with h | h
    · simp [untwist, h, hp k hk (by simpa [h.neg_one_pow] using hs)]
    · simp [untwist, Nat.not_even_iff_odd.mpr h, hm k hk (by simpa [h.neg_one_pow] using hs)]
  have after (k : ℕ) (hk : k ≤ n) (ha : π < φ + k*δ) : untwist c k = false := by
    have hle : (k : ℝ)*δ ≤ π := hstep ▸ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hδ.le
    have hs : sin (φ + k*δ) < 0 := by
      have h := sin_pos_of_pos_of_lt_pi (show 0 < φ + k*δ - π by linarith) (by linarith)
      rw [sin_sub_pi] at h
      exact neg_pos.mp h
    rcases Nat.even_or_odd k with h | h
    · simp [untwist, h, hm k hk (by simpa [h.neg_one_pow] using hs)]
    · simp [untwist, Nat.not_even_iff_odd.mpr h, hp k hk (by simpa [h.neg_one_pow] using hs)]
  have h0 := before 0 (Nat.zero_le n) (by simpa using hφπ)
  have hend := after n le_rfl (by rw [hstep]; linarith)
  have he : ∃! i, i < n ∧ c i = c (i+1) := by
    apply crossing n c h0 hend
    intro i j hij hj hi
    have hl : π ≤ φ + i*δ := by
      by_contra! h
      rw [before i (le_trans hij.le hj) h] at hi
      contradiction
    apply after j hj
    exact lt_of_le_of_lt hl (add_lt_add_right
      (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hδ) φ)
  simp [untwist, Nat.not_even_iff_odd.mpr hn] at hend
  simp [untwist] at h0
  exact ⟨he, count_rises n c (hend.trans h0.symm) he⟩

/-- A nonzero orbit starting in the upper half-plane. The phase decreases
by π-π/n on every left rotation. The color at a real point is unrestricted. -/
theorem rotation_count (n : ℕ) (hn : Odd n) (φ : ℝ)
    (hφ : 0 < φ) (hφπ : φ < π) (c : ℕ → Bool)
    (hp : ∀ k : ℕ, k ≤ n → 0 < sin (φ - k * (π - π/n)) → c k = true)
    (hm : ∀ k : ℕ, k ≤ n → sin (φ - k * (π - π/n)) < 0 → c k = false) :
    (∃! i, i < n ∧ c i = c (i + 1)) ∧
    2 * ((range n).filter fun i => c i = false ∧ c (i+1) = true).card + 1 = n := by
  have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn.pos
  have hs (k : ℕ) :
      sin (φ - k * (π - π/n)) = (-1 : ℝ)^k * sin (φ + k*(π/n)) := by
    rw [← sin_sub_nat_mul_pi, mul_sub, sub_sub_eq_add_sub]
  apply phase_count n hn φ (π/n) hφ hφπ (div_pos pi_pos hpos)
    (mul_div_cancel₀ π hpos.ne') c
  · intro k hk
    rw [← hs]
    exact hp k hk
  · intro k hk
    rw [← hs]
    exact hm k hk

#print axioms OddOrbit.rotation_count

end OddOrbit
