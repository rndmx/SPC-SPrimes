import SPrimes.RigidFamilies

namespace SPrimes

def sqIter (x D : ℕ) : ℕ → ℕ
  | 0 => x
  | n + 1 => sqIter (x * x % D) D n

lemma sqIter_eq (x D : ℕ) : ∀ n, sqIter (x % D) D n = x ^ 2 ^ n % D := by
  intro n
  induction n generalizing x with
  | zero => simp [sqIter]
  | succ n ih =>
    simp only [sqIter]
    rw [← Nat.mul_mod, ← sq, ih, ← pow_mul, ← pow_succ']

def rIter (r x D : ℕ) : ℕ → ℕ
  | 0 => x
  | n + 1 => rIter r (x ^ r % D) D n

lemma rIter_eq (r x D : ℕ) : ∀ n, rIter r (x % D) D n = x ^ r ^ n % D := by
  intro n
  induction n generalizing x with
  | zero => simp [rIter]
  | succ n ih =>
    simp only [rIter]
    rw [← Nat.pow_mod, ih, ← pow_mul, ← pow_succ']

lemma dvd_of_sqIter {x y D n : ℕ} (h : (sqIter (x % D) D n + sqIter (y % D) D n) % D = 0) :
    D ∣ x ^ 2 ^ n + y ^ 2 ^ n := by
  rw [sqIter_eq, sqIter_eq, ← Nat.add_mod] at h
  exact Nat.dvd_of_mod_eq_zero h

theorem test_u_2815 : 93 * 2 ^ 2816 + 1 ∣ (4 * 2815 + 2) ^ 2 ^ 2815 + 1 ^ 2 ^ 2815 :=
  dvd_of_sqIter (by decide +kernel)

end SPrimes
