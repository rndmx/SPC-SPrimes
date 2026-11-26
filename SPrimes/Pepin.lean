import SPrimes.RigidExamples
import SPrimes.Certificates

namespace SPrimes

open SPCL ArithmeticFunction

lemma fermat_mod_eight {K : ℕ} (hK : 2 ≤ K) : (2 ^ 2 ^ K + 1) % 8 = 1 := by
  have h3 : 3 ≤ 2 ^ K := by
    calc 3 ≤ 2 ^ 2 := by norm_num
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hK
  have : 8 ∣ 2 ^ 2 ^ K := (pow_dvd_pow 2 h3 : 2 ^ 3 ∣ 2 ^ 2 ^ K)
  omega

lemma fermat_mod_four {K : ℕ} (hK : 2 ≤ K) : (2 ^ 2 ^ K + 1) % 4 = 1 := by
  have := fermat_mod_eight hK; omega

lemma fermat_mod_three {K : ℕ} (hK : 1 ≤ K) : (2 ^ 2 ^ K + 1) % 3 = 2 := by
  obtain ⟨j, rfl⟩ : ∃ j, K = j + 1 := ⟨K - 1, by omega⟩
  have : 2 ^ 2 ^ (j + 1) = 4 ^ 2 ^ j := by
    rw [pow_succ, pow_mul']; norm_num
  rw [this, Nat.add_mod, Nat.pow_mod]; norm_num

lemma fermat_div_two (K : ℕ) (hK : 1 ≤ K) : (2 ^ 2 ^ K + 1) / 2 = 2 ^ (2 ^ K - 1) := by
  have : 2 ^ 2 ^ K = 2 * 2 ^ (2 ^ K - 1) := by
    rw [← pow_succ']; congr 1; have := Nat.one_le_two_pow (n := K); omega
  omega

lemma fermat_ne_two (K : ℕ) : 2 ^ 2 ^ K + 1 ≠ 2 := by
  have : 1 < 2 ^ 2 ^ K := Nat.one_lt_two_pow (by positivity)
  omega

lemma legendre_two_fermat {K : ℕ} (hK : 2 ≤ K) [Fact (2 ^ 2 ^ K + 1).Prime] :
    legendreSym (2 ^ 2 ^ K + 1) 2 = 1 := by
  rw [legendreSym.at_two (fermat_ne_two K), ZMod.χ₈_nat_mod_eight, fermat_mod_eight hK]
  rfl

lemma legendre_three_fermat {K : ℕ} (hK : 2 ≤ K) [Fact (2 ^ 2 ^ K + 1).Prime] :
    legendreSym (2 ^ 2 ^ K + 1) 3 = -1 := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hqr := legendreSym.quadratic_reciprocity_one_mod_four (p := 2 ^ 2 ^ K + 1) (q := 3)
    (fermat_mod_four hK) (by norm_num)
  have : legendreSym 3 ((2 ^ 2 ^ K + 1 : ℕ) : ℤ) = -1 := by
    rw [legendreSym.mod]
    have h3 : (((2 ^ 2 ^ K + 1 : ℕ) : ℤ) % (3 : ℕ)) = 2 := by
      have := fermat_mod_three (K := K) (by omega)
      exact_mod_cast this
    rw [h3, jacobiSym.legendreSym.to_jacobiSym]; norm_num
  have h := hqr.symm.trans this
  simpa using h

lemma two_pow_fermat_eq_neg_one (K : ℕ) :
    (2 : ZMod (2 ^ 2 ^ K + 1)) ^ 2 ^ K = -1 := by
  have : ((2 ^ 2 ^ K + 1 : ℕ) : ZMod (2 ^ 2 ^ K + 1)) = 0 := ZMod.natCast_self _
  push_cast at this; exact eq_neg_of_add_eq_zero_left this

lemma orderOf_of_dvd_pow_two_pow_add_one {q c n : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (h : q ∣ c ^ 2 ^ n + 1) : orderOf (c : ZMod q) = 2 ^ (n + 1) := by
  haveI : Fact q.Prime := ⟨hq⟩
  haveI : Fact (2 < q) := ⟨by have := hq.two_le; omega⟩
  have hm1 : (c : ZMod q) ^ 2 ^ n = -1 := by
    have : ((c ^ 2 ^ n + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
    push_cast at this; exact eq_neg_of_add_eq_zero_left this
  apply orderOf_eq_prime_pow
  · rw [hm1]; exact fun h1 => ZMod.neg_one_ne_one h1
  · rw [pow_succ, pow_mul, hm1]; norm_num

lemma fermat_prime_of_dvd {K c : ℕ} (hK : 1 ≤ K) (h : 2 ^ 2 ^ K + 1 ∣ c ^ 2 ^ (2 ^ K - 1) + 1) :
    (2 ^ 2 ^ K + 1).Prime := by
  set F := 2 ^ 2 ^ K + 1 with hFdef
  have hF2 : 2 ≤ F := by have : 1 ≤ 2 ^ 2 ^ K := Nat.one_le_two_pow; omega
  obtain ⟨q, hq, hqF⟩ := Nat.exists_prime_and_dvd (show F ≠ 1 by omega)
  have hFodd : ¬ 2 ∣ F := by
    rw [hFdef, Nat.dvd_add_right (dvd_pow_self 2 (by positivity))]; decide
  have hq2 : q ≠ 2 := by rintro rfl; exact hFodd hqF
  haveI : Fact q.Prime := ⟨hq⟩
  have hord := orderOf_of_dvd_pow_two_pow_add_one hq hq2 (hqF.trans h)
  have hK1 : 2 ^ K - 1 + 1 = 2 ^ K := by have := Nat.one_le_two_pow (n := K); omega
  rw [hK1] at hord
  have hc0 : (c : ZMod q) ≠ 0 := by
    intro h0
    rw [h0, orderOf_zero] at hord
    exact (pow_pos (by norm_num : 0 < 2) _).ne' hord.symm
  have hdvd : 2 ^ 2 ^ K ∣ q - 1 := hord ▸ ZMod.orderOf_dvd_card_sub_one hc0
  have h1 : 2 ^ 2 ^ K ≤ q - 1 := Nat.le_of_dvd (by have := hq.two_le; omega) hdvd
  have h2 : q ≤ F := Nat.le_of_dvd (by omega) hqF
  have : q = F := by omega
  rw [← this]; exact hq

theorem thm_5_6 (K : ℕ) (hK : 2 ≤ K) :
    ((2 ^ 2 ^ K + 1).Prime ↔
      2 ^ 2 ^ K + 1 ∣ (2 + 2 ^ (2 ^ K - 1)) ^ 2 ^ (2 ^ K - 1) + 1) ∧
    ((2 ^ 2 ^ K + 1).Prime ↔
      2 ^ 2 ^ K + 1 ∣ (2 ^ (2 ^ K - 1 + 1) + 4) ^ 2 ^ (2 ^ K - 1) + 1) := by
  set F := 2 ^ 2 ^ K + 1 with hFdef
  set n := 2 ^ K - 1 with hndef
  have hn1 : n + 1 = 2 ^ K := by have := Nat.one_le_two_pow (n := K); omega
  have key : F.Prime → (2 : ZMod F) ^ (n + 1) = -1 ∧ ((3 : ℤ) : ZMod F) ^ (F / 2) = -1 ∧
      ((2 : ℤ) : ZMod F) ^ (F / 2) = 1 := by
    intro hF
    haveI : Fact F.Prime := ⟨hF⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hn1]; exact two_pow_fermat_eq_neg_one K
    · rw [← legendreSym.eq_pow, legendre_three_fermat hK]; push_cast; rfl
    · rw [← legendreSym.eq_pow, legendre_two_fermat hK]; push_cast; rfl
  have hFn : F / 2 = 2 ^ n := fermat_div_two K (by omega)
  refine ⟨⟨fun hF => ?_, fun h => fermat_prime_of_dvd (by omega) h⟩,
    ⟨fun hF => ?_, fun h => fermat_prime_of_dvd (by omega) h⟩⟩
  · haveI : Fact F.Prime := ⟨hF⟩
    obtain ⟨h1, h3, h2⟩ := key hF
    rw [← ZMod.natCast_eq_zero_iff]; push_cast
    rw [hFn] at h3 h2; push_cast at h3 h2
    have h2c : (2 : ZMod F) * (2 + 2 ^ n) = 3 := by
      rw [mul_add, ← pow_succ', h1]; norm_num
    have hc : ((2 : ZMod F) + 2 ^ n) ^ 2 ^ n = -1 := by
      have := congrArg (· ^ 2 ^ n) h2c
      simp only [mul_pow, h2, one_mul, h3] at this
      exact this
    rw [hc]; ring
  · haveI : Fact F.Prime := ⟨hF⟩
    obtain ⟨h1, h3, -⟩ := key hF
    rw [← ZMod.natCast_eq_zero_iff]; push_cast
    rw [hFn] at h3; push_cast at h3
    rw [h1, show (-1 : ZMod F) + 4 = 3 by ring, h3]; ring

theorem thm_5_6_not_both (K : ℕ) (hK : 2 ≤ K) :
    ¬ ((2 ^ 2 ^ K + 1).Prime ∧ ((2 + 2 ^ (2 ^ K - 1)) ^ 2 ^ (2 ^ K - 1) + 1).Prime) := by
  rintro ⟨hF, hh⟩
  have hdvd := (thm_5_6 K hK).1.mp hF
  have hlt : 2 ^ 2 ^ K + 1 < (2 + 2 ^ (2 ^ K - 1)) ^ 2 ^ (2 ^ K - 1) + 1 := by
    have hn1 : 2 ^ K - 1 + 1 = 2 ^ K := by have := Nat.one_le_two_pow (n := K); omega
    have h1 : 2 ^ (2 ^ K - 1) * 2 ^ (2 ^ K - 1) ≥ 2 ^ 2 ^ K := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by
        have : 2 ^ K ≥ 2 := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hK)
        omega)
    have h2 : (2 + 2 ^ (2 ^ K - 1)) ^ 2 ^ (2 ^ K - 1) ≥ (2 ^ (2 ^ K - 1)) ^ 2 := by
      have hb : 2 ^ (2 ^ K - 1) < 2 + 2 ^ (2 ^ K - 1) := by omega
      have he : 2 ≤ 2 ^ (2 ^ K - 1) := by
        have : 1 ≤ 2 ^ K - 1 := by
          have : 2 ^ K ≥ 4 := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hK)
          omega
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (2 ^ K - 1) := Nat.pow_le_pow_right (by norm_num) this
      calc (2 ^ (2 ^ K - 1)) ^ 2 ≤ (2 + 2 ^ (2 ^ K - 1)) ^ 2 :=
            Nat.pow_le_pow_left hb.le 2
        _ ≤ (2 + 2 ^ (2 ^ K - 1)) ^ 2 ^ (2 ^ K - 1) := Nat.pow_le_pow_right (by omega) he
    have h3 : (2 ^ (2 ^ K - 1)) ^ 2 < (2 + 2 ^ (2 ^ K - 1)) ^ 2 ^ (2 ^ K - 1) := by
      have hb : 2 ^ (2 ^ K - 1) < 2 + 2 ^ (2 ^ K - 1) := by omega
      have he : 2 ≤ 2 ^ (2 ^ K - 1) := by
        have : 1 ≤ 2 ^ K - 1 := by
          have : 2 ^ K ≥ 4 := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hK)
          omega
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (2 ^ K - 1) := Nat.pow_le_pow_right (by norm_num) this
      calc (2 ^ (2 ^ K - 1)) ^ 2 < (2 + 2 ^ (2 ^ K - 1)) ^ 2 := Nat.pow_lt_pow_left hb (by norm_num)
        _ ≤ (2 + 2 ^ (2 ^ K - 1)) ^ 2 ^ (2 ^ K - 1) := Nat.pow_le_pow_right (by omega) he
    rw [sq] at h3
    omega
  rcases hh.eq_one_or_self_of_dvd _ hdvd with h | h
  · have : 1 < 2 ^ 2 ^ K := Nat.one_lt_two_pow (by positivity); omega
  · omega

def Jsym (K : ℕ) : ℤ := jacobiSym ((2 ^ K - 1 : ℕ) : ℤ) (2 ^ 2 ^ K + 1)

lemma two_pow_sub_one_odd {K : ℕ} (hK : 1 ≤ K) : Odd (2 ^ K - 1) := by
  have : 2 ≤ 2 ^ K := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hK)
  have he : Even (2 ^ K) := (Nat.even_pow.mpr ⟨even_two, by omega⟩)
  obtain ⟨m, hm⟩ := he
  exact ⟨m - 1, by omega⟩

theorem lemma_5_7 (K : ℕ) (hK : 2 ≤ K) :
    Jsym K = jacobiSym ((2 ^ (2 ^ K % K) + 1 : ℕ) : ℤ) (2 ^ K - 1) := by
  unfold Jsym
  set m := 2 ^ K - 1
  have hm1 : 2 ^ K = m + 1 := by have := Nat.one_le_two_pow (n := K); omega
  rw [jacobiSym.quadratic_reciprocity_one_mod_four' (two_pow_sub_one_odd (by omega))
    (fermat_mod_four hK)]
  apply jacobiSym.mod_left'
  have hN : (2 ^ 2 ^ K + 1) % m = (2 ^ (2 ^ K % K) + 1) % m := by
    have hred : 2 ^ 2 ^ K % m = 2 ^ (2 ^ K % K) % m :=
      pow_mod_reduce (t := K) _ (by rw [hm1, Nat.add_mod_left])
    rw [Nat.add_mod, hred, ← Nat.add_mod]
  have := congrArg (fun x : ℕ => (x : ℤ)) hN
  push_cast [Int.natCast_mod] at this
  exact this

theorem lemma_5_7_prime {K : ℕ} (hK : K.Prime) (hK4 : K % 4 = 3) : Jsym K = -1 := by
  haveI : Fact K.Prime := ⟨hK⟩
  have hK3 : 3 ≤ K := by have := hK.two_le; omega
  rw [lemma_5_7 K (by omega)]
  have hρ : 2 ^ K % K = 2 := by
    have : (2 : ZMod K) ^ K = 2 := ZMod.pow_card _
    have h2 : ((2 ^ K : ℕ) : ZMod K) = ((2 : ℕ) : ZMod K) := by push_cast; exact this
    rw [ZMod.natCast_eq_natCast_iff'] at h2
    rw [h2]; exact Nat.mod_eq_of_lt (by omega)
  rw [hρ]
  have h5 : jacobiSym ((2 ^ 2 + 1 : ℕ) : ℤ) (2 ^ K - 1) = jacobiSym ((2 ^ K - 1 : ℕ) : ℤ) 5 :=
    jacobiSym.quadratic_reciprocity_one_mod_four (by norm_num) (two_pow_sub_one_odd (by omega))
  rw [h5, jacobiSym.mod_left]
  have hmod : 2 ^ K % 5 = 3 := by
    rw [pow_mod_reduce (t := 4) _ (by norm_num), hK4]; norm_num
  have : (((2 ^ K - 1 : ℕ) : ℤ) % ((5 : ℕ) : ℤ)) = 2 := by
    have h1 : (2 ^ K - 1) % 5 = 2 := by have := Nat.one_le_two_pow (n := K); omega
    exact_mod_cast h1
  rw [this]; norm_num

theorem lemma_5_7_two_mul {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : Jsym (2 * p) = -1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hpodd : p % 2 = 1 := hp.eq_one_or_self_of_dvd 2 |> fun _ =>
    Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  rw [lemma_5_7 (2 * p) (by omega)]
  set ρ := 2 ^ (2 * p) % (2 * p)
  have hρlt : ρ < 2 * p := Nat.mod_lt _ (by omega)
  have hρ2 : ρ % 2 = 0 := by
    have : ρ % 2 = 2 ^ (2 * p) % 2 := Nat.mod_mod_of_dvd _ (dvd_mul_right 2 p)
    rw [this]; exact Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega))
  have hρp : ρ % p = 4 % p := by
    have h1 : ρ % p = 2 ^ (2 * p) % p := Nat.mod_mod_of_dvd _ (dvd_mul_left p 2)
    rw [h1]
    have : (2 : ZMod p) ^ (2 * p) = 4 := by
      rw [mul_comm, pow_mul, ZMod.pow_card]; norm_num
    have h2 : ((2 ^ (2 * p) : ℕ) : ZMod p) = ((4 : ℕ) : ZMod p) := by push_cast; exact this
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp h2
  have hρ4 : ρ = 4 := by
    have hd := Nat.div_add_mod ρ p
    have hq : ρ / p < 2 := Nat.div_lt_of_lt_mul (by omega)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hq) with h | h
    · rw [h, mul_zero, zero_add] at hd
      rcases (show p = 3 ∨ 5 ≤ p by omega) with h3 | h5
      · subst h3; omega
      · rw [Nat.mod_eq_of_lt (by omega : 4 < p)] at hρp; omega
    · rw [h, mul_one] at hd
      rcases (show p = 3 ∨ 5 ≤ p by omega) with h3 | h5
      · subst h3; omega
      · rw [Nat.mod_eq_of_lt (by omega : 4 < p)] at hρp; omega
  rw [hρ4]
  have h17 : jacobiSym ((2 ^ 4 + 1 : ℕ) : ℤ) (2 ^ (2 * p) - 1) =
      jacobiSym ((2 ^ (2 * p) - 1 : ℕ) : ℤ) 17 :=
    jacobiSym.quadratic_reciprocity_one_mod_four (by norm_num) (two_pow_sub_one_odd (by omega))
  rw [h17, jacobiSym.mod_left]
  have hmod : 2 ^ (2 * p) % 17 = 4 ∨ 2 ^ (2 * p) % 17 = 13 := by
    rw [pow_mod_reduce (t := 8) _ (by norm_num)]
    have : 2 * p % 8 = 2 ∨ 2 * p % 8 = 6 := by omega
    rcases this with h | h <;> rw [h] <;> norm_num
  have h1 : 1 ≤ 2 ^ (2 * p) := Nat.one_le_two_pow
  rcases hmod with h | h
  · have : (((2 ^ (2 * p) - 1 : ℕ) : ℤ) % ((17 : ℕ) : ℤ)) = 3 := by
      have : (2 ^ (2 * p) - 1) % 17 = 3 := by omega
      exact_mod_cast this
    rw [this]; norm_num
  · have : (((2 ^ (2 * p) - 1 : ℕ) : ℤ) % ((17 : ℕ) : ℤ)) = 12 := by
      have : (2 ^ (2 * p) - 1) % 17 = 12 := by omega
      exact_mod_cast this
    rw [this]; norm_num

theorem thm_5_8 {K : ℕ} (hK : 2 ≤ K) (hJ : Jsym K = -1) (hF : (2 ^ 2 ^ K + 1).Prime) :
    2 ^ 2 ^ K + 1 ∣ (2 * (2 ^ K - 1)) ^ 2 ^ (2 ^ K - 1) + 1 ∧
      2 ^ 2 ^ K + 1 < (2 * (2 ^ K - 1)) ^ 2 ^ (2 ^ K - 1) + 1 := by
  haveI : Fact (2 ^ 2 ^ K + 1).Prime := ⟨hF⟩
  have h4 : 4 ≤ 2 ^ K := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hK)
  constructor
  · have hleg : legendreSym (2 ^ 2 ^ K + 1) (2 * ((2 ^ K - 1 : ℕ) : ℤ)) = -1 := by
      rw [legendreSym.mul, legendre_two_fermat hK, one_mul,
        jacobiSym.legendreSym.to_jacobiSym]
      exact hJ
    have h := legendreSym.eq_pow (2 ^ 2 ^ K + 1) (2 * ((2 ^ K - 1 : ℕ) : ℤ))
    rw [hleg, fermat_div_two K (by omega)] at h
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast at h ⊢
    rw [← h]; ring
  · have hc : 2 < 2 * (2 ^ K - 1) := by omega
    have hK' : K < 2 ^ K := Nat.lt_two_pow_self
    have he : 2 ^ K ≤ 2 ^ (2 ^ K - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h1 : 2 ^ 2 ^ (2 ^ K - 1) < (2 * (2 ^ K - 1)) ^ 2 ^ (2 ^ K - 1) :=
      Nat.pow_lt_pow_left hc (by positivity)
    have h2 : 2 ^ 2 ^ K ≤ 2 ^ 2 ^ (2 ^ K - 1) := Nat.pow_le_pow_right (by norm_num) he
    omega

theorem thm_5_8_not_both_prime {K : ℕ}
    (hK : (K.Prime ∧ K % 4 = 3) ∨ ∃ p, p.Prime ∧ p ≠ 2 ∧ K = 2 * p) :
    ¬ ((2 ^ 2 ^ K + 1).Prime ∧ ((2 * (2 ^ K - 1)) ^ 2 ^ (2 ^ K - 1) + 1).Prime) := by
  rintro ⟨hF, hm⟩
  have hK2 : 2 ≤ K := by
    rcases hK with ⟨h, -⟩ | ⟨p, hp, -, rfl⟩
    · exact h.two_le
    · have := hp.two_le; omega
  have hJ : Jsym K = -1 := by
    rcases hK with ⟨h, h4⟩ | ⟨p, hp, hp2, rfl⟩
    · exact lemma_5_7_prime h h4
    · exact lemma_5_7_two_mul hp hp2
  obtain ⟨hdvd, hlt⟩ := thm_5_8 hK2 hJ hF
  rcases hm.eq_one_or_self_of_dvd _ hdvd with h | h
  · have : 1 < 2 ^ 2 ^ K := Nat.one_lt_two_pow (by positivity); omega
  · omega

theorem example_K_two : Jsym 2 = -1 ∧ 17 ∣ 6 ^ 8 + 1 := by
  refine ⟨?_, by norm_num⟩
  unfold Jsym; norm_num

end SPrimes
