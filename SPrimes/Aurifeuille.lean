import SPrimes.RigidFamilies

namespace SPrimes

theorem phi5_aurifeuille (n : ℕ) :
    ∃ a b : ℕ, 1 < a ∧ 1 < b ∧ Phi 5 (5 ^ 5 ^ n) 1 = a * b := by
  obtain ⟨k, hk⟩ : Odd (5 ^ n) := Odd.pow (by decide)
  set y := 5 ^ k with hy_def
  have hx : 5 ^ 5 ^ n = 5 * y ^ 2 := by
    rw [hk, hy_def]; ring
  have hy : 1 ≤ y := Nat.one_le_pow _ _ (by norm_num)
  have h1 : y ^ 3 ≤ y ^ 4 := Nat.pow_le_pow_right hy (by norm_num)
  have h2 : y ≤ y ^ 2 := by nlinarith
  have h3 : 1 ≤ y ^ 2 := by nlinarith
  have hle : 25 * y ^ 3 + 5 * y ≤ 25 * y ^ 4 + 15 * y ^ 2 + 1 := by omega
  refine ⟨25 * y ^ 4 + 15 * y ^ 2 + 1 - (25 * y ^ 3 + 5 * y),
    25 * y ^ 4 + 25 * y ^ 3 + 15 * y ^ 2 + 5 * y + 1, ?_, ?_, ?_⟩
  · omega
  · nlinarith [hy]
  · simp only [Phi, Finset.sum_range_succ, Finset.sum_range_zero, one_pow, mul_one, zero_add]
    rw [hx]
    zify [hle]
    ring

end SPrimes
