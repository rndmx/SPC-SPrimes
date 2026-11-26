import SPrimes.SylowPowers

namespace SPrimes

open SPCL ArithmeticFunction Finset

lemma zmod_ne_zero_of_lt {p a : ℕ} (ha : 0 < a) (hap : a < p) : (a : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]; intro h; exact absurd (Nat.le_of_dvd ha h) (by omega)

lemma zmod_ne_zero_of_prime_ne {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (q : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]; intro h
  exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)

lemma zmod_ne_of_sub {p a b : ℕ} (hab : b ≤ a) (h : ((a - b : ℕ) : ZMod p) ≠ 0) :
    (a : ZMod p) ≠ (b : ZMod p) := by
  intro e; apply h; rw [Nat.cast_sub hab, e, sub_self]

lemma rel_neg_one {k ℓ m p : ℕ} (hpe : p = k * ℓ ^ m + 1) :
    (k : ZMod p) * (ℓ : ZMod p) ^ m + 1 = 0 := by
  have h0 : ((k * ℓ ^ m + 1 : ℕ) : ZMod p) = 0 := by rw [← hpe]; exact ZMod.natCast_self p
  push_cast at h0; exact h0

lemma exists_half {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : ∃ w : ZMod p, 2 * w = 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by exact_mod_cast zmod_ne_zero_of_prime_ne hp Nat.prime_two hp2
  exact ⟨2⁻¹, mul_inv_cancel₀ h2⟩

lemma three_eq_neg {m p : ℕ} (hpe : p = 3 * 2 ^ m + 1) {w : ZMod p} (hw : 2 * w = 1) :
    (3 : ZMod p) = -w ^ m := by
  have h0 := rel_neg_one (k := 3) (ℓ := 2) hpe
  push_cast at h0
  have hwm : (2 * w) ^ m = 1 := by rw [hw, one_pow]
  linear_combination w ^ m * h0 - 3 * hwm

theorem thm_6_2_1a {m p : ℕ} (hp : p.Prime) (hpe : p = 3 * 2 ^ m + 1) (hm : m % 3 = 2) :
    (∃! n, p ∣ 2 ^ 2 ^ n + 3 ^ 2 ^ n) ∧ (∃! n, p ∣ 12 ^ 2 ^ n + 1) ∧
      (∃! n, p ∣ 18 ^ 2 ^ n + 1) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hm1 : 1 ≤ m := by omega
  have hp13 : 13 ≤ p := by
    have : 4 ≤ 2 ^ m :=
      le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 2 ≤ m))
    omega
  have hp3 : p % 3 = 1 := by omega
  obtain ⟨w, hw⟩ := exists_half hp (by omega)
  have h3 := three_eq_neg hpe hw
  obtain ⟨t, rfl⟩ : ∃ t, m = 3 * t + 2 := ⟨m / 3, by omega⟩
  have hc : Nat.Coprime 3 2 := by norm_num
  have h2inv : (2 : ZMod p)⁻¹ = w := (eq_inv_of_mul_eq_one_right hw).symm
  have nz : ∀ a : ℕ, 0 < a → a < 13 → ((a : ℕ) : ZMod p) ≠ 0 := fun a ha hap =>
    zmod_ne_zero_of_lt ha (by omega)
  have nzq : ∀ q : ℕ, q.Prime → q % 3 = 2 → ((q : ℕ) : ZMod p) ≠ 0 := fun q hq hq3 =>
    zmod_ne_zero_of_prime_ne hp hq (fun h => by subst h; omega)
  have nz2 : ((2 : ℕ) : ZMod p) ≠ 0 := nz 2 (by norm_num) (by norm_num)
  have nz3 : ((3 : ℕ) : ZMod p) ≠ 0 := nz 3 (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · have hS : ∃ y : ZMod p, y ^ 3 = ((3 : ℕ) : ZMod p) / ((2 : ℕ) : ZMod p) :=
      ⟨-(w ^ (t + 1)), by push_cast; rw [div_eq_mul_inv, h2inv, h3]; ring⟩
    have := (lemma_6_1_dvd (ℓ := 2) (k := 3) (A := 3) (B := 2) Nat.prime_two hc hm1 hpe
      nz3 nz2 (zmod_ne_of_sub (by norm_num) (nz 1 (by norm_num) (by norm_num))) hS).2
    simpa [Phi_two, add_comm] using this
  · have hS : ∃ y : ZMod p, y ^ 3 = ((12 : ℕ) : ZMod p) / ((1 : ℕ) : ZMod p) :=
      ⟨-(w ^ t), by
        push_cast; rw [div_one, show (12 : ZMod p) = 4 * 3 by norm_num, h3]
        linear_combination (w ^ (3 * t) * (2 * w + 1)) * hw⟩
    have h12 : ((12 : ℕ) : ZMod p) ≠ 0 := by
      have : ((12 : ℕ) : ZMod p) = ((2 : ℕ) : ZMod p) ^ 2 * ((3 : ℕ) : ZMod p) := by
        push_cast; ring
      rw [this]; exact mul_ne_zero (pow_ne_zero _ nz2) nz3
    have := (lemma_6_1_dvd (ℓ := 2) (k := 3) (A := 12) (B := 1) Nat.prime_two hc hm1 hpe
      h12 (nz 1 (by norm_num) (by norm_num))
      (zmod_ne_of_sub (by norm_num) (nzq 11 (by norm_num) (by norm_num))) hS).2
    simpa [Phi_two] using this
  · have hS : ∃ y : ZMod p, y ^ 3 = ((18 : ℕ) : ZMod p) / ((1 : ℕ) : ZMod p) :=
      ⟨w ^ (2 * t + 1), by
        push_cast; rw [div_one, show (18 : ZMod p) = 2 * 3 ^ 2 by norm_num, h3]
        linear_combination (-(w ^ (6 * t + 3))) * hw⟩
    have h18 : ((18 : ℕ) : ZMod p) ≠ 0 := by
      have : ((18 : ℕ) : ZMod p) = ((2 : ℕ) : ZMod p) * ((3 : ℕ) : ZMod p) ^ 2 := by
        push_cast; ring
      rw [this]; exact mul_ne_zero nz2 (pow_ne_zero _ nz3)
    have := (lemma_6_1_dvd (ℓ := 2) (k := 3) (A := 18) (B := 1) Nat.prime_two hc hm1 hpe
      h18 (nz 1 (by norm_num) (by norm_num))
      (zmod_ne_of_sub (by norm_num) (nzq 17 (by norm_num) (by norm_num))) hS).2
    simpa [Phi_two] using this

theorem thm_6_2_1b {m p : ℕ} (hp : p.Prime) (hpe : p = 3 * 2 ^ m + 1) (hm : m % 3 = 0) :
    ∃! n, p ∣ 24 ^ 2 ^ n + 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; norm_num at hpe; subst hpe; exact absurd hp (by decide)
    · exact h
  have hm3 : 3 ≤ m := by omega
  have hp25 : 25 ≤ p := by
    have : 8 ≤ 2 ^ m := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hm3)
    omega
  obtain ⟨w, hw⟩ := exists_half hp (by omega)
  have h3 := three_eq_neg hpe hw
  obtain ⟨s, rfl⟩ : ∃ s, m = 3 * s + 3 := ⟨m / 3 - 1, by omega⟩
  have hS : ∃ y : ZMod p, y ^ 3 = ((24 : ℕ) : ZMod p) / ((1 : ℕ) : ZMod p) :=
    ⟨-(w ^ s), by
      push_cast; rw [div_one, show (24 : ZMod p) = 8 * 3 by norm_num, h3]
      linear_combination (w ^ (3 * s) * (4 * w ^ 2 + 2 * w + 1)) * hw⟩
  have := (lemma_6_1_dvd (ℓ := 2) (k := 3) (A := 24) (B := 1) Nat.prime_two (by norm_num) hm1
    hpe (zmod_ne_zero_of_lt (by norm_num) (by omega)) (zmod_ne_zero_of_lt (by norm_num) (by omega))
    (zmod_ne_of_sub (by norm_num) (zmod_ne_zero_of_lt (by norm_num) (by omega))) hS).2
  simpa [Phi_two] using this

theorem thm_6_2_2a {m p : ℕ} (hp : p.Prime) (hpe : p = 2 * 3 ^ m + 1) (hm : m % 2 = 1) :
    ∃! n, p ∣ Phi 3 (2 ^ 3 ^ n) 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hm1 : 1 ≤ m := by omega
  have hp7 : 7 ≤ p := by
    have : 3 ≤ 3 ^ m := Nat.le_self_pow (by omega) 3
    omega
  have hp8 : p % 8 = 7 := by
    obtain ⟨s, rfl⟩ : ∃ s, m = 2 * s + 1 := ⟨m / 2, by omega⟩
    have : 3 ^ (2 * s + 1) % 8 = 3 := by
      rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
    omega
  obtain ⟨r, hr⟩ := (ZMod.exists_sq_eq_two_iff (p := p) (by omega)).mpr (Or.inr hp8)
  have hS : ∃ y : ZMod p, y ^ 2 = ((2 : ℕ) : ZMod p) / ((1 : ℕ) : ZMod p) :=
    ⟨r, by push_cast; rw [div_one, hr, sq]⟩
  have := (lemma_6_1_dvd (ℓ := 3) (k := 2) (A := 2) (B := 1) Nat.prime_three (by norm_num) hm1
    hpe (zmod_ne_zero_of_lt (by norm_num) (by omega)) (zmod_ne_zero_of_lt (by norm_num)
      (by omega)) (zmod_ne_of_sub (by norm_num) (zmod_ne_zero_of_lt (by norm_num) (by omega)))
    hS).2
  simpa using this

theorem thm_6_2_2b {ℓ m p : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hp : p.Prime)
    (hpe : p = 4 * ℓ ^ m + 1) (hm : m % 2 = 1) : ∃! n, p ∣ Phi ℓ (ℓ ^ ℓ ^ n) 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hm1 : 1 ≤ m := by omega
  have hℓ3 : 3 ≤ ℓ := by have := hℓ.two_le; omega
  have hℓm : ℓ ≤ ℓ ^ m := Nat.le_self_pow (by omega) ℓ
  have hp4 : p % 4 = 1 := by omega
  obtain ⟨w, hw⟩ := exists_half hp (by omega)
  obtain ⟨i, hi⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr (by omega)
  have h0 := rel_neg_one (k := 4) (ℓ := ℓ) hpe
  push_cast at h0
  have hL0 : (ℓ : ZMod p) ≠ 0 := zmod_ne_zero_of_lt hℓ.pos (by omega)

  have hz : (ℓ : ZMod p) ^ m = ((1 + i) * w) ^ 4 := by
    linear_combination (w ^ 2) * h0 + ((w ^ 2 - (ℓ : ZMod p) ^ m) * (2 * w + 1)) * hw +
      (w ^ 4 * (5 + 4 * i + i ^ 2)) * hi
  obtain ⟨s, rfl⟩ : ∃ s, m = 2 * s + 1 := ⟨m / 2, by omega⟩
  have hS : ∃ y : ZMod p, y ^ 4 = ((ℓ : ℕ) : ZMod p) / ((1 : ℕ) : ZMod p) := by
    refine ⟨((1 + i) * w) ^ (2 * s + 1) * (((ℓ : ZMod p) ^ (s ^ 2 + s))⁻¹), ?_⟩
    push_cast
    rw [div_one, mul_pow, inv_pow, ← pow_mul, mul_comm (2 * s + 1) 4, pow_mul, ← hz, ← pow_mul,
      ← pow_mul]
    have he : (2 * s + 1) * (2 * s + 1) = (s ^ 2 + s) * 4 + 1 := by ring
    rw [he, pow_succ, mul_comm, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hL0), one_mul]
  have := (lemma_6_1_dvd (ℓ := ℓ) (k := 4) (A := ℓ) (B := 1) hℓ
    (Nat.Coprime.pow_left 2 ((Nat.coprime_primes Nat.prime_two hℓ).mpr hℓ2.symm)) hm1
    hpe hL0 (zmod_ne_zero_of_lt (by norm_num) (by omega))
    (zmod_ne_of_sub (by omega) (zmod_ne_zero_of_lt (by omega) (by omega))) hS).2
  simpa using this

lemma gcd_two_pow_of_le {a N : ℕ} (hN : N ≠ 0) (h : N.factorization 2 ≤ a) :
    Nat.gcd (2 ^ a) N = 2 ^ N.factorization 2 := by
  obtain ⟨o, ho, hNo⟩ : ∃ o, ¬ 2 ∣ o ∧ N = 2 ^ N.factorization 2 * o :=
    ⟨N / 2 ^ N.factorization 2, Nat.not_dvd_ordCompl Nat.prime_two hN,
      (Nat.ordProj_mul_ordCompl_eq_self N 2).symm⟩
  have hco : Nat.Coprime (2 ^ a) o :=
    Nat.Coprime.pow_left a ((Nat.prime_two.coprime_iff_not_dvd).mpr ho)
  conv_lhs => rw [hNo]
  rw [Nat.Coprime.gcd_mul _ (Nat.Coprime.pow_left _ ((Nat.prime_two.coprime_iff_not_dvd).mpr ho)),
    hco.gcd_eq_one, mul_one, Nat.gcd_eq_right (pow_dvd_pow 2 h)]

lemma pow_two_pow_eq_neg_one {p : ℕ} [Fact p.Prime] {c : ZMod p} {j : ℕ}
    (h : orderOf c = 2 ^ (j + 1)) : c ^ 2 ^ j = -1 := by
  apply eq_neg_one_of_orderOf_two
  rw [orderOf_pow_of_dvd (pow_ne_zero _ two_ne_zero) (h ▸ pow_dvd_pow 2 (Nat.le_succ j)), h,
    pow_succ, Nat.mul_div_cancel_left _ (pow_pos two_pos j)]

lemma orderOf_two_pow {p n' N : ℕ} [Fact p.Prime] (hord : orderOf (2 : ZMod p) = 2 ^ (n' + 1))
    (hN : N ≠ 0) (hv : N.factorization 2 ≤ n') :
    orderOf ((2 : ZMod p) ^ N) = 2 ^ ((n' - N.factorization 2) + 1) := by
  rw [orderOf_pow' _ hN, hord, gcd_two_pow_of_le hN (by omega), Nat.pow_div (by omega) two_pos]
  congr 1; omega

theorem thm_6_2_3 {k m p n' : ℕ} (hp : p.Prime) (hpe : p = k * 2 ^ m + 1) (hk : ¬ 2 ∣ k)
    (hn' : 1 ≤ n') (hpF : p ∣ 2 ^ 2 ^ n' + 1) :
    p ∣ (2 * k) ^ 2 ^ (n' - (m - 1).factorization 2) + 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hFodd : ¬ 2 ∣ 2 ^ 2 ^ n' + 1 := by
    rw [Nat.dvd_add_right (dvd_pow_self 2 (by positivity))]; decide
  have hp2 : p ≠ 2 := by rintro rfl; exact hFodd hpF
  have hord := orderOf_of_dvd_pow_two_pow_add_one (c := 2) hp hp2 hpF
  push_cast at hord
  have hk0 : 0 < k := Nat.pos_of_ne_zero fun h => hk (h ▸ dvd_zero 2)

  have h2 : (2 : ZMod p) ≠ 0 := by exact_mod_cast zmod_ne_zero_of_prime_ne hp Nat.prime_two hp2
  have hdvd : 2 ^ (n' + 1) ∣ k * 2 ^ m := by
    rw [← hord, show k * 2 ^ m = p - 1 by omega]; exact ZMod.orderOf_dvd_card_sub_one h2
  have hm : n' + 1 ≤ m := by
    have := (Nat.Coprime.pow_left (n' + 1) ((Nat.prime_two.coprime_iff_not_dvd).mpr hk)
      ).dvd_of_dvd_mul_left hdvd
    exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp this

  have hmF : m ≤ 2 ^ n' := by
    have h1 : p ≤ 2 ^ 2 ^ n' + 1 := Nat.le_of_dvd (by positivity) hpF
    have h2' : 2 ^ m ≤ 2 ^ 2 ^ n' := by
      have : 2 ^ m ≤ k * 2 ^ m := Nat.le_mul_of_pos_left _ hk0
      omega
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h2'
  set v := (m - 1).factorization 2
  have hm10 : m - 1 ≠ 0 := by omega
  have hv : v < n' := by
    have h1 : 2 ^ v ≤ m - 1 := Nat.ordProj_le 2 hm10
    have h2' : m - 1 < 2 ^ n' := by omega
    exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp (by omega)

  have hc := pow_two_pow_eq_neg_one (orderOf_two_pow hord hm10 hv.le)

  have h0 := rel_neg_one (k := k) (ℓ := 2) hpe
  push_cast at h0
  have hrel : (2 * (k : ZMod p)) * (2 : ZMod p) ^ (m - 1) = -1 := by
    have : (2 : ZMod p) * 2 ^ (m - 1) = 2 ^ m := by
      rw [← pow_succ']; congr 1; omega
    linear_combination (k : ZMod p) * this + h0
  set j := n' - v
  have hj : 1 ≤ j := by omega
  have heven : Even (2 ^ j) := (Nat.even_pow.mpr ⟨even_two, by omega⟩)
  have hprod : ((2 * (k : ZMod p)) * (2 : ZMod p) ^ (m - 1)) ^ 2 ^ j = 1 := by
    rw [hrel, heven.neg_one_pow]
  rw [mul_pow, hc] at hprod
  rw [← ZMod.natCast_eq_zero_iff]; push_cast
  linear_combination -hprod

theorem thm_6_2_3_three {m p n' : ℕ} (hp : p.Prime) (hpe : p = 3 * 2 ^ m + 1) (hn' : 1 ≤ n')
    (hpF : p ∣ 2 ^ 2 ^ n' + 1) :
    p ∣ 2 ^ 2 ^ (n' - (m + 1).factorization 2) + 3 ^ 2 ^ (n' - (m + 1).factorization 2) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hFodd : ¬ 2 ∣ 2 ^ 2 ^ n' + 1 := by
    rw [Nat.dvd_add_right (dvd_pow_self 2 (by positivity))]; decide
  have hp2 : p ≠ 2 := by rintro rfl; exact hFodd hpF
  have hord := orderOf_of_dvd_pow_two_pow_add_one (c := 2) hp hp2 hpF
  push_cast at hord

  have hmF : m + 1 < 2 ^ n' := by
    have h1 : p ≤ 2 ^ 2 ^ n' + 1 := Nat.le_of_dvd (by positivity) hpF
    have hpos : 0 < 2 ^ m := by positivity
    have h2' : 2 ^ (m + 1) < 2 ^ 2 ^ n' := by rw [pow_succ]; omega
    exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2'
  set v := (m + 1).factorization 2
  have hv : v < n' := by
    have h1 : 2 ^ v ≤ m + 1 := Nat.ordProj_le 2 (by omega)
    exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp (by omega)
  have hc := pow_two_pow_eq_neg_one (orderOf_two_pow hord (by omega : m + 1 ≠ 0) hv.le)
  have h0 := rel_neg_one (k := 3) (ℓ := 2) hpe
  push_cast at h0

  have hrel : (3 : ZMod p) * (2 : ZMod p) ^ (m + 1) = -2 := by
    rw [pow_succ]; linear_combination 2 * h0
  set j := n' - v
  have hj : 1 ≤ j := by omega
  have heven : Even (2 ^ j) := (Nat.even_pow.mpr ⟨even_two, by omega⟩)
  have hprod : ((3 : ZMod p) * (2 : ZMod p) ^ (m + 1)) ^ 2 ^ j = (2 : ZMod p) ^ 2 ^ j := by
    rw [hrel, heven.neg_pow]
  rw [mul_pow, hc] at hprod
  rw [← ZMod.natCast_eq_zero_iff]; push_cast
  linear_combination -hprod

theorem thm_6_2_4 {a c K e m p : ℕ} (hK : 1 < K) (hKodd : ¬ 2 ∣ K) (ha : 1 ≤ a) (hc : 1 ≤ c)
    (he : 1 ≤ e) (hKe : Nat.Coprime e K) (hp : p.Prime) (hpe : p = K ^ e * 2 ^ m + 1)
    (hpb : 2 ^ a * K ^ c < p) (hdiv : ((K ^ e : ℕ) : ℤ) ∣ (a * e : ℤ) - m * c) :
    ∃! n, p ∣ (2 ^ a * K ^ c) ^ 2 ^ n + 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  set b := 2 ^ a * K ^ c with hb
  have hb2 : 2 ≤ b := by
    have : 2 ≤ 2 ^ a := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) ha)
    have : 1 ≤ K ^ c := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · exfalso
      subst h
      have hKe2 : ¬ 2 ∣ K ^ e := fun h2 => hKodd (Nat.prime_two.dvd_of_dvd_pow h2)
      have : 2 ∣ p := by rw [hpe, pow_zero, mul_one]; omega
      have h2p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp this
      have : 3 ≤ K ^ e := le_trans (by omega) (Nat.le_self_pow (by omega) K)
      omega
    · exact h
  have hkodd : Nat.Coprime (K ^ e) 2 :=
    Nat.Coprime.pow_left e (Nat.coprime_comm.mp ((Nat.prime_two.coprime_iff_not_dvd).mpr hKodd))
  have hb0 : (b : ZMod p) ≠ 0 := zmod_ne_zero_of_lt (by omega) hpb
  have hp1 : p - 1 = K ^ e * 2 ^ m := by omega

  have h2ne : (2 : ZMod p) ≠ 0 := by
    exact_mod_cast zmod_ne_zero_of_lt (p := p) (a := 2) (by norm_num) (by omega)
  have h2p : (2 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne
  have h0 := rel_neg_one (k := K ^ e) (ℓ := 2) hpe
  push_cast at h0

  have hid : ((b : ZMod p) ^ e) ^ 2 ^ m * (2 : ZMod p) ^ (m * c * 2 ^ m) =
      (2 : ZMod p) ^ (a * e * 2 ^ m) := by
    have hKe' : ((K : ZMod p) ^ e * 2 ^ m) ^ (c * 2 ^ m) = 1 := by
      have : (K : ZMod p) ^ e * 2 ^ m = -1 := by linear_combination h0
      rw [this, pow_mul, ← pow_mul, mul_comm, pow_mul,
        (Nat.even_pow.mpr ⟨even_two, by omega⟩ : Even (2 ^ m)).neg_one_pow, one_pow]
    calc ((b : ZMod p) ^ e) ^ 2 ^ m * (2 : ZMod p) ^ (m * c * 2 ^ m)
        = (2 : ZMod p) ^ (a * e * 2 ^ m) * ((K : ZMod p) ^ e * 2 ^ m) ^ (c * 2 ^ m) := by
          rw [hb]; push_cast; ring
      _ = (2 : ZMod p) ^ (a * e * 2 ^ m) := by rw [hKe', mul_one]
  have hmod : a * e * 2 ^ m ≡ m * c * 2 ^ m [MOD p - 1] := by
    rw [hp1, Nat.modEq_iff_dvd]
    push_cast
    obtain ⟨s, hs⟩ := hdiv
    refine ⟨-s, ?_⟩
    have e1 : (m : ℤ) * c * 2 ^ m - a * e * 2 ^ m = -(((a : ℤ) * e - m * c) * 2 ^ m) := by ring
    rw [e1, hs]; push_cast; ring
  have h2eq : (2 : ZMod p) ^ (a * e * 2 ^ m) = (2 : ZMod p) ^ (m * c * 2 ^ m) := by
    rw [pow_eq_pow_mod h2p, pow_eq_pow_mod h2p (m * c * 2 ^ m), hmod]
  have hbe : (b : ZMod p) ^ (e * 2 ^ m) = 1 := by
    rw [pow_mul]
    rw [h2eq] at hid
    exact (mul_eq_right₀ (pow_ne_zero _ h2ne)).mp hid
  have hbK : (b : ZMod p) ^ (K ^ e * 2 ^ m) = 1 := by
    rw [← hp1]; exact ZMod.pow_card_sub_one_eq_one hb0
  have hord : orderOf (b : ZMod p) ∣ 2 ^ m := by
    have h1 := orderOf_dvd_of_pow_eq_one hbe
    have h2' := orderOf_dvd_of_pow_eq_one hbK
    have := Nat.dvd_gcd h1 h2'
    rwa [Nat.gcd_mul_right, (Nat.Coprime.pow_right e hKe).gcd_eq_one, one_mul] at this
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hord
  have hS : ∃ y : ZMod p, y ^ (K ^ e) = ((b : ℕ) : ZMod p) / ((1 : ℕ) : ZMod p) := by
    rw [Nat.cast_one, div_one]
    exact (lemma_6_1_powers Nat.prime_two hkodd hm1 hp hpe _ hb0).mp ⟨j, hj⟩
  have := (lemma_6_1_dvd (ℓ := 2) (k := K ^ e) (A := b) (B := 1) Nat.prime_two hkodd hm1 hpe
    hb0 (zmod_ne_zero_of_lt (by norm_num) (by omega))
    (zmod_ne_of_sub (by omega) (zmod_ne_zero_of_lt (by omega) (by omega))) hS).2
  simpa [Phi_two] using this

theorem thm_6_2_4_six {m p : ℕ} (hp : p.Prime) (hpe : p = 9 * 2 ^ m + 1) (hm : m % 9 = 2) :
    ∃! n, p ∣ 6 ^ 2 ^ n + 1 := by
  have h := thm_6_2_4 (a := 1) (c := 1) (K := 3) (e := 2) (m := m) (by norm_num) (by norm_num)
    le_rfl le_rfl (by norm_num) (by norm_num) hp (by rw [hpe]; norm_num)
    (by have : 4 ≤ 2 ^ m := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num)
          (by omega : 2 ≤ m))
        omega)
    (by
      obtain ⟨q, rfl⟩ : ∃ q, m = 9 * q + 2 := ⟨m / 9, by omega⟩
      exact ⟨-q, by push_cast; ring⟩)
  simpa using h

end SPrimes
