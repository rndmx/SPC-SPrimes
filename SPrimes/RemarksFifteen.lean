import SPrimes.RigidExamples
import SPrimes.Transfer

/-!
# Remarks of Example 1.1, Section 3 and Proposition 5.3

* Example 1.1 (algebraic factorizations): `add_dvd_pow_add_pow_of_odd`, `phi3_dvd_phi3_pow`,
  `not_pow_of_mem`, `pow_add_one_ne_pow`, `four_mul_add_two_ne_pow`.
* Section 3, after Theorem 3.5 (the case `a = 2`, `P = 15`, `n = 5` of Proposition 3.6):
  `sec3_example`.
* Proposition 5.3: the composite values are infinitely many (`prop_5_3_values`).
-/

namespace SPrimes

open ArithmeticFunction

/-! ### Example 1.1 -/

/-- `a + b ∣ a ^ k + b ^ k` for odd `k`. -/
theorem add_dvd_pow_add_pow_of_odd (a b : ℕ) {k : ℕ} (hk : Odd k) : a + b ∣ a ^ k + b ^ k :=
  hk.nat_add_dvd_pow_add_pow a b

/-- `Φ₃(y) ∣ Φ₃(y ^ k)` for `3 ∤ k`, in every commutative ring (so also in `ℤ[X]`). -/
theorem phi3_dvd_phi3_pow {R : Type*} [CommRing R] (y : R) {k : ℕ} (hk : ¬ 3 ∣ k) :
    y ^ 2 + y + 1 ∣ (y ^ k) ^ 2 + y ^ k + 1 := by
  set m := y ^ 2 + y + 1
  obtain ⟨c, hc⟩ : m ∣ y ^ (3 * (k / 3)) - 1 := by
    have h1 : m ∣ y ^ 3 - 1 := ⟨y - 1, by ring⟩
    have h2 : y ^ 3 - 1 ∣ (y ^ 3) ^ (k / 3) - 1 ^ (k / 3) := sub_dvd_pow_sub_pow _ _ _
    rw [one_pow, ← pow_mul] at h2
    exact h1.trans h2
  have hY : y ^ (3 * (k / 3)) = 1 + m * c := by rw [← hc]; ring
  have hk' : k % 3 = 1 ∨ k % 3 = 2 := by omega
  have hsplit : y ^ k = y ^ (3 * (k / 3)) * y ^ (k % 3) := by
    rw [← pow_add, Nat.div_add_mod]
  rw [hsplit, hY]
  rcases hk' with h | h <;> rw [h]
  · exact ⟨1 + c * (2 * y ^ 2 + m * c * y ^ 2 + y), by simp only [m]; ring⟩
  · exact ⟨(y ^ 2 - y + 1) + c * (2 * y ^ 4 + m * c * y ^ 4 + y ^ 2), by simp only [m]; ring⟩

/-- The bases `2, 3, 5, 6, 10` are not `k`-th powers for `k ≥ 2`. -/
theorem not_pow_of_mem {n : ℕ} (hn : n ∈ ({2, 3, 5, 6, 10} : Finset ℕ)) {a k : ℕ} (hk : 2 ≤ k) :
    a ^ k ≠ n := by
  intro h
  have hn' : n = 2 ∨ n = 3 ∨ n = 5 ∨ n = 6 ∨ n = 10 := by simpa using hn
  have hd : a ^ 2 ∣ n := h ▸ pow_dvd_pow a hk
  have hle : a ^ 2 ≤ 10 := (Nat.le_of_dvd (by omega) hd).trans (by omega)
  have ha : a ≤ 3 := by nlinarith
  interval_cases a
  · rw [zero_pow (by omega)] at h; omega
  · rw [one_pow] at h; omega
  · norm_num at hd; omega
  · norm_num at hd; omega

/-- Two consecutive positive integers are not both `k`-th powers, `k ≥ 2`. -/
lemma pow_add_one_lt_succ_pow {a k : ℕ} (ha : 1 ≤ a) (hk : 2 ≤ k) : a ^ k + 1 < (a + 1) ^ k := by
  induction k, hk using Nat.le_induction with
  | base => nlinarith
  | succ k hk ih =>
    have : a ^ k * a + 1 < (a + 1) ^ k * (a + 1) := by nlinarith [Nat.one_le_pow k a ha]
    simpa [pow_succ] using this

theorem pow_add_one_ne_pow {a b k : ℕ} (ha : 1 ≤ a) (hk : 2 ≤ k) : b ^ k ≠ a ^ k + 1 := by
  intro h
  have hlt := pow_add_one_lt_succ_pow ha hk
  rcases Nat.lt_or_ge a b with hab | hab
  · have := Nat.pow_le_pow_left (show a + 1 ≤ b by omega) k; omega
  · have := Nat.pow_le_pow_left hab k; omega

/-- `4n + 2` is never a `k`-th power with `k ≥ 2`. -/
theorem four_mul_add_two_ne_pow (n : ℕ) {a k : ℕ} (hk : 2 ≤ k) : a ^ k ≠ 4 * n + 2 := by
  intro h
  rcases Nat.even_or_odd a with ⟨b, rfl⟩ | ho
  · have : 4 ∣ (b + b) ^ k := by
      have h4 : (b + b) ^ 2 ∣ (b + b) ^ k := pow_dvd_pow _ hk
      exact (Dvd.intro (b ^ 2) (by ring)).trans h4
    omega
  · have := (ho.pow (n := k)); rw [h] at this
    obtain ⟨c, hc⟩ := this; omega

/-! ### Section 3: `a = 2`, `P = 15`, `n = 5` -/

lemma sec3_q_prime : (2 ^ 2 ^ 5 + 15 : ℕ).Prime := by norm_num

lemma sec3_carmichael_q : carmichael (2 ^ 2 ^ 5 + 15) = 2 * 3 ^ 2 * 5 * 131 * 364289 := by
  rw [carmichael_prime sec3_q_prime]; norm_num

lemma sec3_carmichael_two :
    carmichael (2 * 3 ^ 2 * 5 * 131 * 364289) = 2 ^ 8 * 277485 := by
  have h364 : (364289 : ℕ).Prime := by norm_num
  rw [carmichael_mul, carmichael_mul, carmichael_mul, carmichael_mul,
    carmichael_prime Nat.prime_two, carmichael_pow_of_prime_ne_two 2 Nat.prime_three (by norm_num),
    carmichael_prime (by norm_num : (5 : ℕ).Prime), carmichael_prime (by norm_num : (131 : ℕ).Prime),
    carmichael_prime h364, Nat.totient_prime_pow Nat.prime_three (by norm_num)]
  all_goals norm_num

lemma factorization_two_mul_odd {e m : ℕ} (hm : ¬ 2 ∣ m) : (2 ^ e * m).factorization 2 = e := by
  have hm0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero 2)
  rw [Nat.factorization_mul (by positivity) hm0, Finsupp.add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd hm, add_zero]

/-- The case `a = 2`, `P = 15`, `n = 5` of Proposition 3.6: `|P(n) - 1| = 14 < 2 ^ (n + 1)`,
`q = f(5) = 2 ^ 32 + 15` is prime, `v₂(q - 1) = 1 ≤ n v₂(a)`, and `v₂(λ⁽²⁾(q)) = 8 > n`; so the
hypothesis of Theorem 3.2 (`recurring_prime_divisors`) fails at `q`. -/
theorem sec3_example :
    |(15 : ℤ) - 1| = 14 ∧ (14 : ℕ) < 2 ^ (5 + 1) ∧ (2 ^ 2 ^ 5 + 15 : ℕ).Prime ∧
      (2 ^ 2 ^ 5 + 15 - 1 : ℕ).factorization 2 = 1 ∧
      ((⇑carmichael)^[2] (2 ^ 2 ^ 5 + 15)).factorization 2 = 8 ∧
      ¬ (∀ i, 1 ≤ i → ∀ r, r.Prime → ((⇑carmichael)^[i] (2 ^ 2 ^ 5 + 15)).factorization r ≤ 5) := by
  have h2 : (⇑carmichael)^[2] (2 ^ 2 ^ 5 + 15) = 2 ^ 8 * 277485 := by
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    rw [sec3_carmichael_q, sec3_carmichael_two]
  have hv : ((⇑carmichael)^[2] (2 ^ 2 ^ 5 + 15)).factorization 2 = 8 := by
    rw [h2]; exact factorization_two_mul_odd (by norm_num)
  refine ⟨by norm_num, by norm_num, sec3_q_prime, ?_, hv, fun h => ?_⟩
  · have : (2 ^ 2 ^ 5 + 15 - 1 : ℕ) = 2 ^ 1 * 2147483655 := by norm_num
    rw [this]; exact factorization_two_mul_odd (by norm_num)
  · have := h 2 (by norm_num) 2 Nat.prime_two; omega

/-! ### Proposition 5.3: infinitely many composite values -/

/-- The composite values of `(α n + β) ^ h(n) + 1` in Proposition 5.3 are infinitely many: they
come from infinitely many `n`, and `f(n) > n`. -/
theorem prop_5_3_values {α β : ℕ} (hα : 1 ≤ α)
    (hcop : Nat.Coprime (Nat.gcd α β) (α / Nat.gcd α β)) (h : ℕ+ → ℕ+) :
    {v : ℕ | ∃ n : ℕ+, v = (α * (n : ℕ) + β) ^ (h n : ℕ) + 1 ∧ ¬ v.Prime}.Infinite := by
  set S := {n : ℕ+ | ¬ ((α * (n : ℕ) + β) ^ (h n : ℕ) + 1).Prime}
  have hS : S.Infinite := prop_5_3_aux hα hcop
  have hgt : ∀ n : ℕ+, (n : ℕ) < (α * (n : ℕ) + β) ^ (h n : ℕ) + 1 := fun n => by
    have h1 : (n : ℕ) ≤ α * n + β := by nlinarith
    have h2 : α * (n : ℕ) + β ≤ (α * n + β) ^ (h n : ℕ) := Nat.le_self_pow (h n).ne_zero _
    omega
  intro hfin
  obtain ⟨B, hB⟩ := hfin.bddAbove
  apply hS
  refine (Set.finite_le_nat B).preimage (f := fun n : ℕ+ => (n : ℕ))
    (fun a _ b _ hab => PNat.coe_injective hab) |>.subset ?_
  intro n hn
  have := hB ⟨n, rfl, hn⟩
  have := hgt n
  show (n : ℕ) ≤ B
  omega

end SPrimes
