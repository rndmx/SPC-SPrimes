import SPrimes.PrimeFamilies

/-!
# Section 6: the converse after Lemma 6.1 and the paragraph after Theorem 6.2

* Converse after Lemma 6.1: `lemma_6_1_converse`, and the resulting criterion
  `lemma_6_1_criterion` (`p` divides some `Φ_ℓ(A^{ℓ^n}, B^{ℓ^n})` iff `A/B ∈ S`).
* Paragraph after Theorem 6.2:
  `six_cube_of_mod_three_eq_one`, `seven_dvd_of_mod_three_eq_one`, `eq_seven_of_mod_three_eq_one`
  (the case `m ≡ 1 (mod 3)` of (1));
  `thm_6_2_1_as_4_twelve`, `_eighteen`, `_twentyfour` (the cases `b = 12, 18, 24` of (1) are the
  case `K = 3`, `e = 1` of (4), except `p = 13` for `b = 18`);
  `three_dvd_four_pow_add_one`, `five_dvd_four_pow_add_one`, `thm_6_2_2b_existence`,
  `thm_6_2_2b_examples`, `fixed_divisor_four_pow_add_one` (only `3` and `5` divide `4ℓ^m+1` for
  every odd `m`).
-/

namespace SPrimes

open SPCL Finset

section converse

variable {ℓ k m p : ℕ}

/-- Converse after Lemma 6.1: if `A, B` are prime to `p` and `p` divides
`Φ_ℓ(A^{ℓ^n}, B^{ℓ^n})` for some `n ≥ 0`, then `(A/B)^{ℓ^n}` has order `ℓ` modulo `p`, so `A/B`
has `ℓ`-power order and lies in `S` (the subgroup of `k`-th powers). -/
theorem lemma_6_1_converse [hpf : Fact p.Prime] (hℓ : ℓ.Prime) (hkℓ : Nat.Coprime k ℓ)
    (hm : 1 ≤ m) (hpe : p = k * ℓ ^ m + 1) {A B : ℕ} (hA : (A : ZMod p) ≠ 0)
    (hB : (B : ZMod p) ≠ 0) {n : ℕ} (hdvd : p ∣ Phi ℓ (A ^ ℓ ^ n) (B ^ ℓ ^ n)) :
    orderOf (((A : ZMod p) / (B : ZMod p)) ^ ℓ ^ n) = ℓ ∧
      (∃ j, orderOf ((A : ZMod p) / (B : ZMod p)) = ℓ ^ j) ∧
      ∃ y : ZMod p, y ^ k = (A : ZMod p) / (B : ZMod p) := by
  have hp : p.Prime := hpf.out
  have hk0 : 0 < k := Nat.pos_of_ne_zero fun h => by
    subst h; exact hℓ.one_lt.ne' (Nat.coprime_zero_left _ |>.mp hkℓ)
  have hℓp : (ℓ : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    have h1 : ℓ < p := by
      have : ℓ ≤ ℓ ^ m := Nat.le_self_pow (by omega) ℓ
      have : ℓ ^ m ≤ k * ℓ ^ m := Nat.le_mul_of_pos_left _ hk0
      omega
    exact absurd (Nat.le_of_dvd hℓ.pos h) (by omega)
  set θ : ZMod p := (A : ZMod p) / (B : ZMod p) with hθ
  have hθ0 : θ ≠ 0 := div_ne_zero hA hB
  have h0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  rw [Phi_cast] at h0
  push_cast at h0
  rw [geom_two_var _ _ (pow_ne_zero _ hB), mul_eq_zero, ← div_pow, ← hθ,
    geom_eq_zero_iff hℓ hℓp] at h0
  have hord : orderOf (θ ^ ℓ ^ n) = ℓ :=
    h0.resolve_left (pow_ne_zero _ (pow_ne_zero _ hB))
  have hpow : θ ^ ℓ ^ (n + 1) = 1 := by
    have h1 := pow_orderOf_eq_one (θ ^ ℓ ^ n)
    rw [hord] at h1
    rw [pow_succ, pow_mul]; exact h1
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hℓ).mp (orderOf_dvd_of_pow_eq_one hpow)
  exact ⟨hord, ⟨j, hj⟩, (lemma_6_1_powers hℓ hkℓ hm hp hpe θ hθ0).mp ⟨j, hj⟩⟩

/-- The criterion: for `A, B` prime to `p` with `A ≢ B (mod p)`, `p` divides some
`Φ_ℓ(A^{ℓ^n}, B^{ℓ^n})` if and only if `A/B` is a `k`-th power modulo `p`. For `ℓ = 2` this is
the criterion "`p` divides some `A^{2^n}+B^{2^n}` iff `A/B` is a `k`-th power modulo `p`". -/
theorem lemma_6_1_criterion [hpf : Fact p.Prime] (hℓ : ℓ.Prime) (hkℓ : Nat.Coprime k ℓ)
    (hm : 1 ≤ m) (hpe : p = k * ℓ ^ m + 1) {A B : ℕ} (hA : (A : ZMod p) ≠ 0)
    (hB : (B : ZMod p) ≠ 0) (hAB : (A : ZMod p) ≠ (B : ZMod p)) :
    (∃ n, p ∣ Phi ℓ (A ^ ℓ ^ n) (B ^ ℓ ^ n)) ↔
      ∃ y : ZMod p, y ^ k = (A : ZMod p) / (B : ZMod p) := by
  constructor
  · rintro ⟨n, hn⟩
    exact (lemma_6_1_converse hℓ hkℓ hm hpe hA hB hn).2.2
  · intro hS
    exact (lemma_6_1_dvd hℓ hkℓ hm hpe hA hB hAB hS).2.exists

/-- The case `ℓ = 2`, written with `A^{2^n} + B^{2^n}`. -/
theorem lemma_6_1_criterion_two [hpf : Fact p.Prime] (hk : ¬ 2 ∣ k) (hm : 1 ≤ m)
    (hpe : p = k * 2 ^ m + 1) {A B : ℕ} (hA : (A : ZMod p) ≠ 0) (hB : (B : ZMod p) ≠ 0)
    (hAB : (A : ZMod p) ≠ (B : ZMod p)) :
    (∃ n, p ∣ A ^ 2 ^ n + B ^ 2 ^ n) ↔ ∃ y : ZMod p, y ^ k = (A : ZMod p) / (B : ZMod p) := by
  have hkc : Nat.Coprime k 2 := (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd
    Nat.prime_two).mpr hk))
  have := lemma_6_1_criterion Nat.prime_two hkc hm hpe hA hB hAB
  simpa only [Phi_two] using this

/-- In `F_p^×` with `p = kℓ^m + 1`, an element of order `ℓ^e` (`e ≥ 1`) is an `ℓ^t`-th power if and
only if `e + t ≤ m`. -/
theorem pow_root_iff [hpf : Fact p.Prime] (hℓ : ℓ.Prime) (hkℓ : Nat.Coprime k ℓ)
    (hpe : p = k * ℓ ^ m + 1) {θ : ZMod p} (hθ0 : θ ≠ 0) {e t : ℕ} (he : orderOf θ = ℓ ^ e)
    (he1 : 1 ≤ e) : (∃ y : ZMod p, y ^ ℓ ^ t = θ) ↔ e + t ≤ m := by
  have hp1 : p - 1 = k * ℓ ^ m := by omega
  have hcop : ∀ j, Nat.Coprime (ℓ ^ j) k := fun j => Nat.Coprime.pow_left j hkℓ.symm
  constructor
  · rintro ⟨y, rfl⟩
    have hy0 : y ≠ 0 := by rintro rfl; exact hθ0 (zero_pow (pow_ne_zero _ hℓ.ne_zero))
    have hy1 : y ^ (k * ℓ ^ m) = 1 := by rw [← hp1]; exact ZMod.pow_card_sub_one_eq_one hy0
    by_contra hcon
    rcases le_or_gt t m with htm | htm
    · have h1 : (y ^ ℓ ^ t) ^ (k * ℓ ^ (m - t)) = 1 := by
        rw [← pow_mul, show ℓ ^ t * (k * ℓ ^ (m - t)) = k * ℓ ^ m by
          rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' htm]]
        exact hy1
      have h2 := orderOf_dvd_of_pow_eq_one h1
      rw [he] at h2
      have h3 := (hcop e).dvd_of_dvd_mul_left h2
      have := (Nat.pow_dvd_pow_iff_le_right hℓ.one_lt).mp h3
      omega
    · have h1 : (y ^ ℓ ^ t) ^ k = 1 := by
        rw [← pow_mul, show ℓ ^ t * k = (k * ℓ ^ m) * ℓ ^ (t - m) by
          rw [mul_comm (ℓ ^ t), mul_assoc, ← pow_add, Nat.add_sub_cancel' htm.le], pow_mul, hy1,
          one_pow]
      have h2 := orderOf_dvd_of_pow_eq_one h1
      rw [he] at h2
      have h3 : ℓ ^ e ∣ 1 := by
        have := (hcop e).dvd_of_dvd_mul_left (show ℓ ^ e ∣ k * 1 by rwa [mul_one])
        exact this
      have := Nat.le_of_dvd one_pos h3
      have : ℓ ^ 1 ≤ ℓ ^ e := Nat.pow_le_pow_right hℓ.pos he1
      rw [pow_one] at this
      have := hℓ.two_le
      omega
  · intro het
    have hp : p.Prime := hpf.out
    set θu : (ZMod p)ˣ := Units.mk0 θ hθ0
    have hNc : Nat.card (ZMod p)ˣ = k * ℓ ^ m := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units, hp1]
    have htm : t ≤ m := by omega
    set d := k * ℓ ^ (m - t)
    have hdN : d * ℓ ^ t = k * ℓ ^ m := by
      simp only [d]; rw [mul_assoc, ← pow_add, Nat.sub_add_cancel htm]
    have hle : (powMonoidHom (ℓ ^ t) : (ZMod p)ˣ →* (ZMod p)ˣ).range ≤
        (powMonoidHom d : (ZMod p)ˣ →* (ZMod p)ˣ).ker := by
      rintro x ⟨y, rfl⟩
      rw [MonoidHom.mem_ker, powMonoidHom_apply, powMonoidHom_apply, ← pow_mul, mul_comm, hdN,
        ← hNc]
      exact pow_card_eq_one'
    have hk0 : 0 < k := Nat.pos_of_ne_zero fun h => by
      subst h; exact hℓ.one_lt.ne' (Nat.coprime_zero_left _ |>.mp hkℓ)
    have hcard_ker : Nat.card (powMonoidHom d : (ZMod p)ˣ →* (ZMod p)ˣ).ker = d := by
      rw [IsCyclic.card_powMonoidHom_ker, hNc, ← hdN]
      exact Nat.gcd_eq_right (dvd_mul_right d _)
    have hcard_range : Nat.card (powMonoidHom (ℓ ^ t) : (ZMod p)ˣ →* (ZMod p)ˣ).range = d := by
      rw [IsCyclic.card_powMonoidHom_range, hNc, ← hdN, Nat.gcd_eq_right (dvd_mul_left _ d),
        Nat.mul_div_cancel _ (pow_pos hℓ.pos t)]
    have heq := Subgroup.eq_of_le_of_card_ge hle (by rw [hcard_ker, hcard_range])
    have hmem : θu ∈ (powMonoidHom d : (ZMod p)ˣ →* (ZMod p)ˣ).ker := by
      rw [MonoidHom.mem_ker, powMonoidHom_apply]
      apply orderOf_dvd_iff_pow_eq_one.mp
      rw [← orderOf_units, Units.val_mk0, he]
      exact Dvd.dvd.mul_left (pow_dvd_pow ℓ (by omega)) k
    rw [← heq] at hmem
    obtain ⟨y, hy⟩ := hmem
    refine ⟨(y : ZMod p), ?_⟩
    rw [powMonoidHom_apply] at hy
    rw [← Units.val_pow_eq_pow_val, hy, Units.val_mk0]

/-- The index of [BR, Thm. 2.1], for every prime `ℓ`: if `A/B ∈ S` is an `ℓ^t`-th power but not an
`ℓ^{t+1}`-th power modulo `p = kℓ^m+1`, then `t < m` and `p` divides `Φ_ℓ(A^{ℓ^n}, B^{ℓ^n})`
exactly for `n = m - t - 1`. -/
theorem lemma_6_1_index_formula [hpf : Fact p.Prime] (hℓ : ℓ.Prime) (hkℓ : Nat.Coprime k ℓ)
    (hm : 1 ≤ m) (hpe : p = k * ℓ ^ m + 1) {A B : ℕ} (hA : (A : ZMod p) ≠ 0)
    (hB : (B : ZMod p) ≠ 0) (hAB : (A : ZMod p) ≠ (B : ZMod p))
    (hS : ∃ y : ZMod p, y ^ k = (A : ZMod p) / (B : ZMod p)) {t : ℕ}
    (ht : ∃ y : ZMod p, y ^ ℓ ^ t = (A : ZMod p) / (B : ZMod p))
    (hnt : ¬ ∃ y : ZMod p, y ^ ℓ ^ (t + 1) = (A : ZMod p) / (B : ZMod p)) :
    t < m ∧ ∀ n, p ∣ Phi ℓ (A ^ ℓ ^ n) (B ^ ℓ ^ n) ↔ n = m - t - 1 := by
  have hp : p.Prime := hpf.out
  set θ : ZMod p := (A : ZMod p) / (B : ZMod p) with hθ
  have hθ0 : θ ≠ 0 := div_ne_zero hA hB
  have hθ1 : θ ≠ 1 := fun h => hAB (by rw [hθ, div_eq_one_iff_eq hB] at h; exact h)
  obtain ⟨e, he⟩ := (lemma_6_1_powers hℓ hkℓ hm hp hpe θ hθ0).mpr hS
  have he1 : 1 ≤ e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · rw [h, pow_zero, orderOf_eq_one_iff] at he; exact absurd he hθ1
    · exact h
  have h1 := (pow_root_iff hℓ hkℓ hpe hθ0 he he1).mp ht
  have h2 : ¬ e + (t + 1) ≤ m := fun h => hnt ((pow_root_iff hℓ hkℓ hpe hθ0 he he1).mpr h)
  refine ⟨by omega, fun n => ?_⟩
  rw [(lemma_6_1_dvd hℓ hkℓ hm hpe hA hB hAB hS).1 n, ← hθ, he]
  constructor
  · intro h; have := Nat.pow_right_injective hℓ.two_le h; omega
  · intro h; congr 1; omega

end converse

/-! ### The paragraph after Theorem 6.2 -/

/-- In (1), if `m ≡ 1 (mod 3)` then `7` divides `3·2^m+1`. -/
theorem seven_dvd_of_mod_three_eq_one {m : ℕ} (hm : m % 3 = 1) : 7 ∣ 3 * 2 ^ m + 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, m = 3 * j + 1 := ⟨m / 3, by omega⟩
  rw [Nat.dvd_iff_mod_eq_zero, pow_succ, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.mul_mod (_ ^ j),
    Nat.pow_mod]
  norm_num

/-- Hence a prime `p = 3·2^m+1` with `m ≡ 1 (mod 3)` is `7`. -/
theorem eq_seven_of_mod_three_eq_one {m p : ℕ} (hp : p.Prime) (hpe : p = 3 * 2 ^ m + 1)
    (hm : m % 3 = 1) : p = 7 :=
  ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp (hpe ▸ seven_dvd_of_mod_three_eq_one hm)).symm

/-- In (1), `6 ≡ -2^{1-m}` is a cube modulo `p = 3·2^m+1` when `m ≡ 1 (mod 3)`. -/
theorem six_cube_of_mod_three_eq_one {m p : ℕ} (hp : p.Prime) (hpe : p = 3 * 2 ^ m + 1)
    (hm : m % 3 = 1) : ∃ w : ZMod p, 2 * w = 1 ∧ (6 : ZMod p) = -w ^ (m - 1) ∧
      ∃ y : ZMod p, y ^ 3 = 6 := by
  obtain ⟨w, hw⟩ := exists_half hp (by rw [hpe]; have : 1 ≤ 2 ^ m := Nat.one_le_two_pow; omega)
  have h3 := three_eq_neg hpe hw
  obtain ⟨j, hj⟩ : ∃ j, m = 3 * j + 1 := ⟨m / 3, by omega⟩
  have h6 : (6 : ZMod p) = -w ^ (m - 1) := by
    rw [show (6 : ZMod p) = 2 * 3 by norm_num, h3, hj, show 3 * j + 1 - 1 = 3 * j by omega,
      pow_succ]
    linear_combination (-w ^ (3 * j)) * hw
  refine ⟨w, hw, h6, -w ^ j, ?_⟩
  rw [h6, hj, show 3 * j + 1 - 1 = 3 * j by omega, neg_pow, pow_mul]
  ring

/-- `b = 12 = 2^2·3`: the condition `K^e ∣ ae - mc` of (4) (`a = 2, c = 1, K = 3, e = 1`) is
`m ≡ 2 (mod 3)`, the condition of (1)(a), and `p > 12`. -/
theorem thm_6_2_1_as_4_twelve (m : ℕ) :
    (((3 ^ 1 : ℕ) : ℤ) ∣ (2 * 1 : ℤ) - m * 1 ↔ m % 3 = 2) ∧
      (m % 3 = 2 → 2 ^ 2 * 3 ^ 1 < 3 * 2 ^ m + 1) := by
  refine ⟨by omega, fun hm => ?_⟩
  have : 2 ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- `b = 18 = 2·3^2`: the condition of (4) (`a = 1, c = 2`) is `m ≡ 2 (mod 3)`, and `p > 18`
except for `m = 2`, `p = 13`. -/
theorem thm_6_2_1_as_4_eighteen (m : ℕ) :
    (((3 ^ 1 : ℕ) : ℤ) ∣ (1 * 1 : ℤ) - m * 2 ↔ m % 3 = 2) ∧
      (m % 3 = 2 → (2 ^ 1 * 3 ^ 2 < 3 * 2 ^ m + 1 ↔ m ≠ 2)) ∧ 3 * 2 ^ 2 + 1 = 13 := by
  refine ⟨by omega, fun hm => ⟨fun h h2 => by subst h2; norm_num at h, fun h => ?_⟩, by norm_num⟩
  have : 2 ^ 5 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- `b = 24 = 2^3·3`: the condition of (4) (`a = 3, c = 1`) is `m ≡ 0 (mod 3)`, and `p > 24`
(`m ≥ 1`). -/
theorem thm_6_2_1_as_4_twentyfour (m : ℕ) :
    (((3 ^ 1 : ℕ) : ℤ) ∣ (3 * 1 : ℤ) - m * 1 ↔ m % 3 = 0) ∧
      (1 ≤ m → m % 3 = 0 → 2 ^ 3 * 3 ^ 1 < 3 * 2 ^ m + 1) := by
  refine ⟨by omega, fun h1 hm => ?_⟩
  have : 2 ^ 3 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- In (2)(b): if `ℓ ≡ 2 (mod 3)`, then `3 ∣ 4ℓ^m+1` for every odd `m`. -/
theorem three_dvd_four_pow_add_one {ℓ m : ℕ} (hℓ : ℓ % 3 = 2) (hm : m % 2 = 1) :
    3 ∣ 4 * ℓ ^ m + 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, m = 2 * j + 1 := ⟨m / 2, by omega⟩
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod, Nat.pow_mod, hℓ, pow_succ, pow_mul]
  norm_num
  have h4 : 4 ^ j % 3 = 1 := by rw [Nat.pow_mod]; norm_num
  omega

/-- In (2)(b): if `ℓ ≡ 1 (mod 5)`, then `5 ∣ 4ℓ^m+1` for every `m`. -/
theorem five_dvd_four_pow_add_one {ℓ m : ℕ} (hℓ : ℓ % 5 = 1) : 5 ∣ 4 * ℓ ^ m + 1 := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod, Nat.pow_mod, hℓ]
  norm_num

/-- As `p > 5`, primes `p = 4ℓ^m+1` (`ℓ` an odd prime, `m` odd) exist only for
`ℓ ≢ 2 (mod 3)` and `ℓ ≢ 1 (mod 5)`. -/
theorem thm_6_2_2b_existence {ℓ m p : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hp : p.Prime)
    (hpe : p = 4 * ℓ ^ m + 1) (hm : m % 2 = 1) : 5 < p ∧ ℓ % 3 ≠ 2 ∧ ℓ % 5 ≠ 1 := by
  have hℓ3 : 3 ≤ ℓ := by have := hℓ.two_le; omega
  have hℓm : ℓ ≤ ℓ ^ m := Nat.le_self_pow (by omega) ℓ
  have hp5 : 5 < p := by omega
  refine ⟨hp5, fun h => ?_, fun h => ?_⟩
  · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (hpe ▸ three_dvd_four_pow_add_one h hm)
    omega
  · have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp (hpe ▸ five_dvd_four_pow_add_one h)
    omega

/-- The examples `13 = 4·3+1`, `29 = 4·7+1`, `53 = 4·13+1`. -/
theorem thm_6_2_2b_examples :
    (13 = 4 * 3 ^ 1 + 1 ∧ (13 : ℕ).Prime) ∧ (29 = 4 * 7 ^ 1 + 1 ∧ (29 : ℕ).Prime) ∧
      (53 = 4 * 13 ^ 1 + 1 ∧ (53 : ℕ).Prime) := by
  norm_num

/-- No prime other than `3` and `5` divides `4ℓ^m+1` for every odd `m`. -/
theorem fixed_divisor_four_pow_add_one {ℓ q : ℕ} (hq : q.Prime)
    (h : ∀ m, m % 2 = 1 → q ∣ 4 * ℓ ^ m + 1) : q = 3 ∨ q = 5 := by
  haveI : Fact q.Prime := ⟨hq⟩
  have h1 := (ZMod.natCast_eq_zero_iff _ _).mpr (h 1 rfl)
  have h3 := (ZMod.natCast_eq_zero_iff _ _).mpr (h 3 rfl)
  push_cast at h1 h3
  have h4 : (4 * (ℓ : ZMod q)) * ((ℓ : ZMod q) ^ 2 - 1) = 0 := by linear_combination h3 - h1
  have h4ℓ : (4 * (ℓ : ZMod q)) ≠ 0 := by
    intro h0; rw [pow_one, h0, zero_add] at h1; exact one_ne_zero h1
  have hsq := (mul_eq_zero.mp h4).resolve_left h4ℓ
  have hpm : (ℓ : ZMod q) = 1 ∨ (ℓ : ZMod q) = -1 := by
    have : ((ℓ : ZMod q) - 1) * ((ℓ : ZMod q) + 1) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp this with h | h
    · left; linear_combination h
    · right; linear_combination h
  rcases hpm with he | he
  · rw [pow_one, he] at h1
    have : ((5 : ℕ) : ZMod q) = 0 := by push_cast; linear_combination h1
    right
    exact ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp
      ((ZMod.natCast_eq_zero_iff _ _).mp this))
  · rw [pow_one, he] at h1
    have : ((3 : ℕ) : ZMod q) = 0 := by push_cast; linear_combination -h1
    left
    exact ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp
      ((ZMod.natCast_eq_zero_iff _ _).mp this))

#print axioms lemma_6_1_converse
#print axioms lemma_6_1_criterion
#print axioms lemma_6_1_criterion_two
#print axioms pow_root_iff
#print axioms lemma_6_1_index_formula
#print axioms seven_dvd_of_mod_three_eq_one
#print axioms eq_seven_of_mod_three_eq_one
#print axioms six_cube_of_mod_three_eq_one
#print axioms thm_6_2_1_as_4_twelve
#print axioms thm_6_2_1_as_4_eighteen
#print axioms thm_6_2_1_as_4_twentyfour
#print axioms three_dvd_four_pow_add_one
#print axioms five_dvd_four_pow_add_one
#print axioms thm_6_2_2b_existence
#print axioms thm_6_2_2b_examples
#print axioms fixed_divisor_four_pow_add_one

end SPrimes
