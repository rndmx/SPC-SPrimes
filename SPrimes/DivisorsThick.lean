import Mathlib.NumberTheory.Fermat
import Mathlib.NumberTheory.Multiplicity

/-!
# Section 11 (paper-v65): divisors of the form `1 + C * 2^G`

Proposition `prop:thick` and Theorem `thm:thick` (a), (b), (c).
-/

namespace SPrimes

/-! ### Proposition `prop:thick` -/

/-- Proposition `prop:thick`. -/
theorem prop_thick {C G k N B : ℕ} (hC : 3 ≤ C) (hCo : Odd C) (hG : 1 ≤ G) (hk : 1 ≤ k)
    (hCk : C ^ (k - 1) < 2 ^ G) (hN : k * G ≤ N) (hAB : (1 + C * 2 ^ G) * B = 2 ^ N + 1)
    (hB1 : 1 ≤ B) (hB : B < 2 ^ (k * G)) :
    Even k ∧ 2 ^ (N - k * G) - 1 = C * (2 ^ G - C ^ (k - 1)) := by
  set j := N - k * G with hj
  set A := 1 + C * 2 ^ G with hA
  have hNj : N = j + k * G := by omega
  have hCk' : C ^ k = C * C ^ (k - 1) := by
    rw [← pow_succ']; congr 1; omega
  -- `A ∣ 2^j + (-C)^k`
  have hdvd : (A : ℤ) ∣ 2 ^ j + (-(C : ℤ)) ^ k := by
    have h1 : (A : ℤ) ∣ 2 ^ N + 1 := ⟨B, by exact_mod_cast hAB.symm⟩
    have h2 : (A : ℤ) ∣ C * 2 ^ G + 1 := ⟨1, by rw [hA]; push_cast; ring⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h1 h2 ⊢
    push_cast at h1 h2 ⊢
    have e2 : (C : ZMod A) * 2 ^ G = -1 := eq_neg_of_add_eq_zero_left h2
    have e1 : (2 : ZMod A) ^ N = -1 := eq_neg_of_add_eq_zero_left h1
    have e3 : (C : ZMod A) ^ k * 2 ^ N = 2 ^ j * (-1) ^ k := by
      rw [hNj, pow_add, pow_mul, ← e2]; ring
    rw [e1] at e3
    have : ((-1 : ZMod A) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    calc (2 : ZMod A) ^ j + (-(C : ZMod A)) ^ k
        = 2 ^ j * ((-1) ^ k) ^ 2 + (-1) ^ k * C ^ k := by rw [this, neg_pow]; ring
      _ = (-1) ^ k * (2 ^ j * (-1) ^ k + C ^ k) := by ring
      _ = 0 := by rw [← e3]; ring
  -- bounds
  have h2jA : 2 ^ j < A := by
    have h1 : 2 ^ N + 1 ≤ A * (2 ^ (k * G) - 1) := by
      rw [← hAB]; exact Nat.mul_le_mul_left _ (by omega)
    have h3 : 2 ^ N = 2 ^ j * 2 ^ (k * G) := by rw [hNj, pow_add]
    have hpos : 0 < 2 ^ (k * G) := by positivity
    by_contra hc
    push Not at hc
    have : A * 2 ^ (k * G) ≤ 2 ^ j * 2 ^ (k * G) := Nat.mul_le_mul_right _ hc
    have : A * (2 ^ (k * G) - 1) + A = A * 2 ^ (k * G) := by
      rw [Nat.mul_sub, mul_one]; have : A ≤ A * 2 ^ (k * G) := Nat.le_mul_of_pos_right _ hpos
      omega
    omega
  have hCkA : C ^ k < A := by
    rw [hCk', hA]
    have : C * C ^ (k - 1) < C * 2 ^ G := Nat.mul_lt_mul_of_pos_left hCk (by omega)
    omega
  have hCodd : Odd (C ^ k) := hCo.pow
  rcases Nat.even_or_odd k with hke | hko
  · refine ⟨hke, ?_⟩
    rw [hke.neg_pow] at hdvd
    obtain ⟨q, hq⟩ := hdvd
    have hApos : (0 : ℤ) < A := by positivity
    have hq1 : q = 1 := by
      have hlo : (0 : ℤ) < (A : ℤ) * q := by rw [← hq]; positivity
      have hhi : (A : ℤ) * q < A * 2 := by
        rw [← hq]; push_cast
        have : ((2 ^ j : ℕ) : ℤ) < A := by exact_mod_cast h2jA
        have : ((C ^ k : ℕ) : ℤ) < A := by exact_mod_cast hCkA
        push_cast at *; linarith
      have := pos_of_mul_pos_right hlo hApos.le
      have := lt_of_mul_lt_mul_left hhi hApos.le
      omega
    rw [hq1, mul_one] at hq
    have hq' : 2 ^ j + C ^ k = A := by exact_mod_cast hq
    rw [hCk', hA] at hq'
    rw [Nat.mul_sub]
    have : C * C ^ (k - 1) ≤ C * 2 ^ G := Nat.mul_le_mul_left _ hCk.le
    omega
  · exfalso
    rw [hko.neg_pow] at hdvd
    have h0 : (2 : ℤ) ^ j + -(C : ℤ) ^ k = 0 := by
      apply Int.eq_zero_of_abs_lt_dvd hdvd
      rw [abs_lt]
      have : ((2 ^ j : ℕ) : ℤ) < A := by exact_mod_cast h2jA
      have : ((C ^ k : ℕ) : ℤ) < A := by exact_mod_cast hCkA
      push_cast at *
      constructor <;> nlinarith [pow_pos (show (0 : ℤ) < 2 by norm_num) j,
        pow_pos (show (0 : ℤ) < C by omega) k]
    have h0' : 2 ^ j = C ^ k := by
      have : (2 : ℤ) ^ j = (C : ℤ) ^ k := by linarith
      exact_mod_cast this
    rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · rw [hj0, pow_zero] at h0'
      have : C ≤ C ^ k := Nat.le_self_pow (by omega) C
      omega
    · have : Even (2 ^ j) := (Nat.even_pow' (by omega)).mpr even_two
      rw [h0'] at this
      exact (Nat.not_even_iff_odd.mpr hCodd) this

/-! ### Theorem `thm:thick` (a) -/

lemma two_pow_dvd_sq_sub_one {C G : ℕ} (hCo : Odd C) (hG : 2 ≤ G) (h : 2 ^ G ∣ C ^ 2 - 1) :
    2 ^ (G - 1) ∣ C - 1 ∨ 2 ^ (G - 1) ∣ C + 1 := by
  obtain ⟨u, rfl⟩ := hCo
  have e : (2 * u + 1) ^ 2 - 1 = 2 ^ 2 * (u * (u + 1)) := by ring_nf; omega
  rw [e, show G = (G - 2) + 2 by omega, pow_add, mul_comm] at h
  have h' : 2 ^ (G - 2) ∣ u * (u + 1) := Nat.dvd_of_mul_dvd_mul_left (by norm_num) h
  have hcop : ∀ v, Odd v → Nat.Coprime (2 ^ (G - 2)) v :=
    fun v hv => Nat.Coprime.pow_left _ ((Nat.coprime_two_left).mpr hv)
  rcases Nat.even_or_odd u with hu | hu
  · have hu1 : Odd (u + 1) := hu.add_one
    have := (hcop _ hu1).dvd_of_dvd_mul_right h'
    left
    rw [show G - 1 = (G - 2) + 1 by omega, pow_succ, show 2 * u + 1 - 1 = u * 2 by omega]
    exact Nat.mul_dvd_mul_right this 2
  · have := (hcop _ hu).dvd_of_dvd_mul_left h'
    right
    rw [show G - 1 = (G - 2) + 1 by omega, pow_succ, show 2 * u + 1 + 1 = (u + 1) * 2 by omega]
    exact Nat.mul_dvd_mul_right this 2

/-- Theorem `thm:thick` (a): the case `k = 2`. With `N = j + 2G`, either `C = 2^G - 1` and
`N = 3G`, or `C = 2^(G-1) ± 1` and `N = 4G - 2`; in both cases `N` is not a power of `2`. -/
theorem thm_thick_a {C G j : ℕ} (hC : 3 ≤ C) (hCo : Odd C) (hG : 1 ≤ G) (hCG : C ^ (2 - 1) < 2 ^ G)
    (heq : 2 ^ j - 1 = C * (2 ^ G - C ^ (2 - 1))) :
    ((C = 2 ^ G - 1 ∧ j + 2 * G = 3 * G) ∨
      ((C = 2 ^ (G - 1) + 1 ∨ C = 2 ^ (G - 1) - 1) ∧ j + 2 * G = 4 * G - 2)) ∧
    ∀ s, j + 2 * G ≠ 2 ^ s := by
  simp only [pow_one, show 2 - 1 = 1 from rfl] at hCG heq
  obtain ⟨g, rfl⟩ : ∃ g, G = g + 1 := ⟨G - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hpow : ∀ a b : ℕ, 2 ^ a = 2 ^ b → a = b := fun a b h => Nat.pow_right_injective le_rfl h
  rw [pow_succ] at hCG heq ⊢
  obtain ⟨H, hH⟩ : ∃ H, 2 ^ g = H := ⟨_, rfl⟩
  rw [hH] at hCG heq ⊢
  obtain ⟨D, hD⟩ : ∃ D, H * 2 - C = D := ⟨_, rfl⟩
  rw [hD] at heq
  have hD1 : 1 ≤ D := by omega
  have hH2 : 2 ≤ H := by omega
  have hg1 : 1 ≤ g := by
    rcases Nat.eq_zero_or_pos g with h | h
    · rw [h] at hH; simp at hH; omega
    · exact h
  have h2j : 2 ^ j = C * D + 1 := by have := Nat.one_le_two_pow (n := j); omega
  have hX : H * 2 = C + D := by omega
  have hCD : H * 2 ≤ C * D + 1 := by nlinarith
  have hjG : g + 1 ≤ j := by
    by_contra h
    have : 2 ^ j ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  -- `2^(g+1) ∣ C^2 - 1`
  have hsq : 2 ^ (g + 1) ∣ C ^ 2 - 1 := by
    have h1 : ((2 ^ (g + 1) : ℕ) : ℤ) ∣ (C : ℤ) ^ 2 - 1 := by
      have e : (C : ℤ) ^ 2 - 1 = C * (H * 2 : ℕ) - (2 ^ j : ℕ) := by
        rw [h2j, hX]; push_cast; ring
      rw [e]
      refine dvd_sub (dvd_mul_of_dvd_right ?_ _) ?_
      · rw [pow_succ, hH]
      · exact Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 2 hjG)
    have h2 : ((C ^ 2 - 1 : ℕ) : ℤ) = (C : ℤ) ^ 2 - 1 := by
      rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega))]; push_cast; ring
    rw [← h2] at h1
    exact Int.natCast_dvd_natCast.mp h1
  have hcases : C = H * 2 - 1 ∨ C = H + 1 ∨ C = H - 1 := by
    have h := two_pow_dvd_sq_sub_one hCo (G := g + 1) (by omega) hsq
    simp only [Nat.add_sub_cancel, hH] at h
    rcases h with ⟨q, hq⟩ | ⟨q, hq⟩
    · have : q < 2 := by
        by_contra hq2; push Not at hq2
        have : H * 2 ≤ H * q := Nat.mul_le_mul_left _ hq2
        omega
      interval_cases q <;> omega
    · have : q ≤ 2 := by
        by_contra hq2; push Not at hq2
        have : H * 3 ≤ H * q := Nat.mul_le_mul_left _ hq2
        omega
      interval_cases q <;> omega
  have hHH : C * D + 1 = H * H → j = g + g := by
    intro h
    have : 2 ^ j = 2 ^ (g + g) := by rw [h2j, h, pow_add, hH]
    exact hpow _ _ this
  have hmain : (C = H * 2 - 1 ∧ j + 2 * (g + 1) = 3 * (g + 1)) ∨
      ((C = H + 1 ∨ C = H - 1) ∧ j + 2 * (g + 1) = 4 * (g + 1) - 2) := by
    rcases hcases with h | h | h
    · left
      refine ⟨h, ?_⟩
      have hD' : D = 1 := by omega
      rw [hD', mul_one] at h2j
      have : 2 ^ j = 2 ^ (g + 1) := by rw [pow_succ, hH]; omega
      have := hpow _ _ this
      omega
    · right
      refine ⟨Or.inl h, ?_⟩
      have hD' : D = H - 1 := by omega
      obtain ⟨h', rfl⟩ : ∃ h', H = h' + 1 := ⟨H - 1, by omega⟩
      have := hHH (by rw [h, hD']; simp only [Nat.add_sub_cancel]; ring)
      omega
    · right
      refine ⟨Or.inr h, ?_⟩
      have hD' : D = H + 1 := by omega
      obtain ⟨h', rfl⟩ : ∃ h', H = h' + 1 := ⟨H - 1, by omega⟩
      have := hHH (by rw [h, hD']; simp only [Nat.add_sub_cancel]; ring)
      omega
  refine ⟨hmain, fun s hs => ?_⟩
  rcases hmain with ⟨-, hN⟩ | ⟨-, hN⟩
  · rw [hN] at hs
    have h3 : 3 ∣ 2 ^ s := ⟨g + 1, hs.symm⟩
    have := (Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3)
    omega
  · rw [hN] at hs
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · rw [h0] at hs; omega
    · have e : 2 ^ s = 2 * 2 ^ (s - 1) := by rw [← pow_succ']; congr 1; omega
      rw [e] at hs
      have h' : 2 * (g + 1) - 1 = 2 ^ (s - 1) := by omega
      rcases Nat.eq_zero_or_pos (s - 1) with h1 | h1
      · rw [h1] at h'; omega
      · have : Even (2 ^ (s - 1)) := (Nat.even_pow' (by omega)).mpr even_two
        rw [← h'] at this
        obtain ⟨r, hr⟩ := this
        omega

/-- Theorem `thm:thick` (a), converse: for `C = 2^G - 1` (with `j = G`) and `C = 2^(G-1) ± 1`
(with `j = 2G - 2`), `eq:thick` holds with `k = 2`, and `1 + C * 2^G` is a factor in
`2^(3G) + 1 = (2^G + 1)(2^(2G) - 2^G + 1)` or in the Aurifeuillian factorization
`2^(4G-2) + 1 = (2^(2G-1) + 2^G + 1)(2^(2G-1) - 2^G + 1)`. -/
theorem thm_thick_a_converse {G : ℕ} (hG : 2 ≤ G) :
    (2 ^ G - 1 = (2 ^ G - 1) * (2 ^ G - (2 ^ G - 1) ^ (2 - 1)) ∧
      (2 : ℤ) ^ (3 * G) + 1 = (2 ^ G + 1) * (1 + (2 ^ G - 1) * 2 ^ G)) ∧
    (2 ^ (2 * G - 2) - 1 = (2 ^ (G - 1) + 1) * (2 ^ G - (2 ^ (G - 1) + 1) ^ (2 - 1)) ∧
      2 ^ (2 * G - 2) - 1 = (2 ^ (G - 1) - 1) * (2 ^ G - (2 ^ (G - 1) - 1) ^ (2 - 1)) ∧
      (2 : ℤ) ^ (4 * G - 2) + 1 =
        (1 + (2 ^ (G - 1) + 1) * 2 ^ G) * (1 + (2 ^ (G - 1) - 1) * 2 ^ G)) := by
  obtain ⟨g, rfl⟩ : ∃ g, G = g + 1 := ⟨G - 1, by omega⟩
  simp only [Nat.add_sub_cancel, pow_one, show 2 - 1 = 1 from rfl]
  rw [show 2 * (g + 1) - 2 = g + g by omega, show 4 * (g + 1) - 2 = 4 * g + 2 by omega,
    show 3 * (g + 1) = 3 * g + 3 by omega]
  refine ⟨⟨?_, by ring⟩, ?_, ?_, by ring⟩
  · rw [pow_succ]
    have : 1 ≤ 2 ^ g := Nat.one_le_two_pow
    rw [show 2 ^ g * 2 - (2 ^ g * 2 - 1) = 1 by omega, mul_one]
  · rw [pow_add, pow_succ]
    obtain ⟨h, hh⟩ : ∃ h, 2 ^ g = h + 1 := ⟨2 ^ g - 1, by have := Nat.one_le_two_pow (n := g); omega⟩
    rw [hh, show (h + 1) * 2 - (h + 1 + 1) = h by omega]
    exact Nat.sub_eq_of_eq_add (by ring)
  · rw [pow_add, pow_succ]
    have h2 : 2 ≤ 2 ^ g := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) (by omega)
    obtain ⟨h, hh⟩ : ∃ h, 2 ^ g = h + 2 := ⟨2 ^ g - 2, by omega⟩
    rw [hh, show (h + 2) * 2 - (h + 2 - 1) = h + 3 by omega, show h + 2 - 1 = h + 1 by omega]
    exact Nat.sub_eq_of_eq_add (by ring)

/-! ### Theorem `thm:thick` (c) -/

lemma pow_ge_of_three {C : ℕ} (hC : 3 ≤ C) : ∀ m, 3 ≤ m → (m + 1) * (C + 1) ≤ C ^ m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => nlinarith [show C ^ 3 = C * C * C by ring]
  | succ m hm ih =>
    rw [pow_succ]
    have := Nat.mul_le_mul ih hC
    nlinarith

lemma two_pow_le_of_padicValNat {n : ℕ} (hn : n ≠ 0) : 2 ^ padicValNat 2 n ≤ n :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hn) pow_padicValNat_dvd

set_option maxHeartbeats 1000000 in
/-- Detailed form of Theorem `thm:thick` (c). With `e = v₂(k)`, `a = v₂(C - 1)`, `b = v₂(C + 1)`
and `D = 2^G - C^(k-1)`: `j < G`, `j = v₂(C^k - 1) = a + b + e - 1`, `min(a, b) = 1`, `C * D = 2^j - 1`,
`3 ≤ D`, `3D < 4k`, `2^j ≤ 2^e (D + 1)`, `3C < 4 * 2^e` and `3 * 2^j < 2^e (4k + 3)`. -/
theorem thm_thick_c_aux {C G j k : ℕ} (hC : 3 ≤ C) (hCo : Odd C) (hG : 1 ≤ G) (hke : Even k)
    (hk : 4 ≤ k) (hCk : C ^ (k - 1) < 2 ^ G) (heq : 2 ^ j - 1 = C * (2 ^ G - C ^ (k - 1))) :
    j < G ∧ j = padicValNat 2 (C ^ k - 1) ∧
      j + 1 = padicValNat 2 (C - 1) + padicValNat 2 (C + 1) + padicValNat 2 k ∧
      padicValNat 2 (C ^ 2 - 1) = padicValNat 2 (C - 1) + padicValNat 2 (C + 1) ∧
      C * (2 ^ G - C ^ (k - 1)) = 2 ^ j - 1 ∧
      3 ≤ 2 ^ G - C ^ (k - 1) ∧ 3 * (2 ^ G - C ^ (k - 1)) < 4 * k ∧
      2 ^ j ≤ 2 ^ padicValNat 2 k * (2 ^ G - C ^ (k - 1) + 1) ∧
      3 * C < 4 * 2 ^ padicValNat 2 k ∧
      3 * 2 ^ j < 2 ^ padicValNat 2 k * (4 * k + 3) := by
  set D := 2 ^ G - C ^ (k - 1) with hD
  set e := padicValNat 2 k with he
  set a := padicValNat 2 (C - 1) with ha
  set b := padicValNat 2 (C + 1) with hb
  set v := padicValNat 2 (C ^ k - 1) with hv
  have hC2 : ¬ 2 ∣ C := by rwa [← even_iff_two_dvd, Nat.not_even_iff_odd]
  have hk0 : k ≠ 0 := by omega
  have lte := padicValNat.pow_two_sub_one (by omega : 1 < C) hC2 hk0 hke
  have lte2 := padicValNat.pow_two_sub_one (by omega : 1 < C) hC2 (n := 2) (by norm_num) even_two
  rw [padicValNat_self] at lte2
  have he1 : 1 ≤ e := by
    have : 2 ∣ k := even_iff_two_dvd.mp hke
    exact (padicValNat_dvd_iff_le hk0).mp (by simpa using this)
  have h2e : 2 ^ e ≤ k := two_pow_le_of_padicValNat hk0
  have hCm1 : C - 1 ≠ 0 := by omega
  have ha1 : 1 ≤ a := by
    have : 2 ∣ C - 1 := by obtain ⟨u, hu⟩ := hCo; exact ⟨u, by omega⟩
    exact (padicValNat_dvd_iff_le hCm1).mp (by simpa using this)
  have hb1 : 1 ≤ b := by
    have : 2 ∣ C + 1 := by obtain ⟨u, hu⟩ := hCo; exact ⟨u + 1, by omega⟩
    exact (padicValNat_dvd_iff_le (by omega)).mp (by simpa using this)
  have hab : a = 1 ∨ b = 1 := by
    by_contra h
    push Not at h
    have h4a : 4 ∣ C - 1 := by
      have := (padicValNat_dvd_iff_le (p := 2) hCm1).mpr (show 2 ≤ a by omega)
      simpa using this
    have h4b : 4 ∣ C + 1 := by
      have := (padicValNat_dvd_iff_le (p := 2) (show C + 1 ≠ 0 by omega)).mpr (show 2 ≤ b by omega)
      simpa using this
    omega
  have hvab : v + 1 = b + a + e := lte
  -- `2^v ≤ (C + 1) 2^e`
  have h2a : 2 ^ a ≤ C - 1 := two_pow_le_of_padicValNat hCm1
  have h2b : 2 ^ b ≤ C + 1 := two_pow_le_of_padicValNat (by omega)
  have h2v : 2 ^ v ≤ (C + 1) * 2 ^ e := by
    rcases hab with h | h
    · rw [show v = b + e by omega, pow_add]; exact Nat.mul_le_mul_right _ h2b
    · rw [show v = a + e by omega, pow_add]; exact Nat.mul_le_mul_right _ (by omega)
  have hCk' : C ^ k = C * C ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
  have hD1 : 1 ≤ D := by omega
  have hCD : C * D = C * 2 ^ G - C ^ k := by rw [hD, Nat.mul_sub, hCk']
  have hCkle : C * C ^ (k - 1) ≤ C * 2 ^ G := Nat.mul_le_mul_left _ hCk.le
  have h2jCD : 2 ^ j = C * D + 1 := by have := Nat.one_le_two_pow (n := j); omega
  have hCk1 : 1 ≤ C ^ k := Nat.one_le_pow _ _ (by omega)
  have hkey : C ^ k + 2 ^ j = C * 2 ^ G + 1 := by
    have := h2jCD; rw [hCD] at this; omega
  -- `j < G`
  have hjG : j < G := by
    by_contra hjG
    push Not at hjG
    have hdvd : 2 ^ G ∣ C ^ k - 1 := by
      have e1 : C ^ k - 1 = 2 ^ G * (C - 2 ^ (j - G)) := by
        have : 2 ^ j = 2 ^ G * 2 ^ (j - G) := by rw [← pow_add]; congr 1; omega
        rw [Nat.mul_sub]
        have := mul_comm C (2 ^ G)
        omega
      rw [e1]; exact dvd_mul_right _ _
    have hne : C ^ k - 1 ≠ 0 := by
      have : C ≤ C ^ k := Nat.le_self_pow hk0 C
      omega
    have hGv : G ≤ v := (padicValNat_dvd_iff_le hne).mp hdvd
    have : 2 ^ G ≤ 2 ^ v := Nat.pow_le_pow_right (by norm_num) hGv
    have hbig := pow_ge_of_three hC (k - 1) (by omega)
    have : (C + 1) * 2 ^ e ≤ (C + 1) * k := Nat.mul_le_mul_left _ h2e
    have : k - 1 + 1 = k := by omega
    nlinarith
  -- `v = j`
  have hj1 : 1 ≤ j := by
    by_contra h0
    have : j = 0 := by omega
    rw [this] at h2jCD
    simp at h2jCD
    have : 1 ≤ C * D := Nat.mul_pos (by omega) hD1
    omega
  have hvj : v = j := by
    have e1 : C ^ k - 1 = 2 ^ j * (C * 2 ^ (G - j) - 1) := by
      have : 2 ^ G = 2 ^ j * 2 ^ (G - j) := by rw [← pow_add]; congr 1; omega
      rw [Nat.mul_sub, mul_one, mul_left_comm, ← this]
      omega
    have hodd : ¬ 2 ∣ C * 2 ^ (G - j) - 1 := by
      have : 2 ∣ C * 2 ^ (G - j) := dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) C
      have : 1 ≤ C * 2 ^ (G - j) := Nat.mul_pos (by omega) (by positivity)
      omega
    have hpos : C * 2 ^ (G - j) - 1 ≠ 0 := by
      intro h; apply hodd; rw [h]; exact dvd_zero 2
    rw [hv, e1, padicValNat.mul (by positivity) hpos, padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd hodd, add_zero]
  -- `3D < 4k`
  have h2j : 2 ^ j ≤ (C + 1) * k := by
    rw [← hvj]; exact h2v.trans (Nat.mul_le_mul_left _ h2e)
  have h3D : 3 * D < 4 * k := by nlinarith
  -- `D ≠ 1`
  have hD_ne1 : D ≠ 1 := by
    intro h1
    rw [h1, mul_one] at h2jCD
    have hbj : b = j := by
      rw [hb, show C + 1 = 2 ^ j by omega, padicValNat.prime_pow]
    omega
  have hDodd : Odd D := by
    have hodd : ¬ 2 ∣ C * D := by
      intro h
      have : 2 ∣ 2 ^ j := dvd_pow_self 2 (by omega)
      omega
    exact (Nat.odd_mul.mp (Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp hodd))).2
  have hD3 : 3 ≤ D := by obtain ⟨r, hr⟩ := hDodd; omega
  have hjD : 2 ^ j ≤ 2 ^ e * (D + 1) := by
    rcases hab with h | h
    · have hbj : j = e + b := by omega
      have h1 : 2 ^ b ∣ D - 1 := by
        have e1 : D - 1 = (C + 1) * D - 2 ^ j := by rw [add_mul, one_mul]; omega
        rw [e1]
        exact Nat.dvd_sub (dvd_mul_of_dvd_left pow_padicValNat_dvd D)
          (Nat.pow_dvd_pow 2 (by omega))
      have := Nat.le_of_dvd (by omega) h1
      rw [hbj, pow_add]; exact Nat.mul_le_mul_left _ (by omega)
    · have haj : j = e + a := by omega
      have h1 : 2 ^ a ∣ D + 1 := by
        have e1 : D + 1 = 2 ^ j - (C - 1) * D := by
          rw [Nat.sub_mul, one_mul]
          have : D ≤ C * D := Nat.le_mul_of_pos_left D (by omega)
          omega
        rw [e1]
        exact Nat.dvd_sub (Nat.pow_dvd_pow 2 (by omega))
          (dvd_mul_of_dvd_left pow_padicValNat_dvd D)
      have := Nat.le_of_dvd (by omega) h1
      rw [haj, pow_add]; exact Nat.mul_le_mul_left _ this
  have h3C : 3 * C < 4 * 2 ^ e := by
    have a2 : 2 ^ e * 3 ≤ 2 ^ e * D := Nat.mul_le_mul_left _ hD3
    have h1 : 3 * (C * D) < 3 * (2 ^ e * (D + 1)) := by omega
    have h2 : 3 * (2 ^ e * (D + 1)) ≤ 4 * 2 ^ e * D := by
      have e1 : 3 * (2 ^ e * (D + 1)) = 3 * (2 ^ e * D) + 2 ^ e * 3 := by ring
      have e2 : 4 * 2 ^ e * D = 4 * (2 ^ e * D) := by ring
      omega
    have h3 : 3 * C * D < 4 * 2 ^ e * D := by rw [mul_assoc]; omega
    exact Nat.lt_of_mul_lt_mul_right h3
  refine ⟨hjG, hvj.symm, by omega, by omega, by omega, hD3, h3D, hjD, h3C, ?_⟩
  have : 3 * 2 ^ j ≤ 2 ^ e * (3 * D + 3) := by
    have : 2 ^ e * (3 * D + 3) = 3 * (2 ^ e * (D + 1)) := by ring
    omega
  have : 2 ^ e * (3 * D + 3) < 2 ^ e * (4 * k + 3) :=
    Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
  omega

/-- Theorem `thm:thick` (c): for `k ≥ 4`, `j < G`, `j = v₂(C^k - 1)`, `D = 2^G - C^(k-1)`
satisfies `3 ≤ D < 4k/3`, and `2^j < 2^(v₂ k) (4k/3 + 1)` (all multiplied by `3`). -/
theorem thm_thick_c {C G j k : ℕ} (hC : 3 ≤ C) (hCo : Odd C) (hG : 1 ≤ G) (hke : Even k)
    (hk : 4 ≤ k) (hCk : C ^ (k - 1) < 2 ^ G) (heq : 2 ^ j - 1 = C * (2 ^ G - C ^ (k - 1))) :
    j < G ∧ j = padicValNat 2 (C ^ k - 1) ∧ 3 ≤ 2 ^ G - C ^ (k - 1) ∧
      3 * (2 ^ G - C ^ (k - 1)) < 4 * k ∧ 3 * 2 ^ j < 2 ^ padicValNat 2 k * (4 * k + 3) := by
  obtain ⟨h1, h2, -, -, -, h3, h4, -, -, h5⟩ := thm_thick_c_aux hC hCo hG hke hk hCk heq
  exact ⟨h1, h2, h3, h4, h5⟩

/-! ### Theorem `thm:thick` (b) -/

/-- Theorem `thm:thick` (b): for `k = 4`, `(C, G, N) = (3, 5, 24)` or `(5, 7, 32)` with
`N = j + 4G`; `97 = 1 + 3 * 2^5` divides `2^24 + 1` and `641 = 1 + 5 * 2^7` divides `F₅`. -/
theorem thm_thick_b {C G j : ℕ} (hC : 3 ≤ C) (hCo : Odd C) (hG : 1 ≤ G)
    (hCk : C ^ (4 - 1) < 2 ^ G) (heq : 2 ^ j - 1 = C * (2 ^ G - C ^ (4 - 1))) :
    (C = 3 ∧ G = 5 ∧ j + 4 * G = 24) ∨ (C = 5 ∧ G = 7 ∧ j + 4 * G = 32) := by
  obtain ⟨-, -, -, -, hCD, hD3, h3D, -, -, h2j⟩ :=
    thm_thick_c_aux hC hCo hG (by decide) le_rfl hCk heq
  have hv4 : padicValNat 2 4 = 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, padicValNat.prime_pow]
  rw [hv4] at h2j
  norm_num at hCk h3D h2j hCD hD3 ⊢
  set D := 2 ^ G - C ^ 3 with hD
  have hj : j ≤ 4 := by
    by_contra h
    have : 2 ^ 5 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hDle : D ≤ 5 := by omega
  have hCle : C ≤ 5 := by
    have : 2 ^ j ≤ 16 := by
      calc 2 ^ j ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) hj
        _ = 16 := by norm_num
    have : C * 3 ≤ C * D := Nat.mul_le_mul_left C hD3
    omega
  have hG' : 2 ^ G = C ^ 3 + D := by omega
  clear_value D
  have key : (C = 3 ∧ D = 5 ∨ C = 5 ∧ D = 3) ∧ j = 4 := by
    have hC3 : 3 ≤ C := hC
    interval_cases j <;> interval_cases C <;> interval_cases D <;> omega
  obtain ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, rfl⟩ := key
  · left
    have := Nat.pow_right_injective (le_refl 2) (show 2 ^ G = 2 ^ 5 by omega)
    omega
  · right
    have := Nat.pow_right_injective (le_refl 2) (show 2 ^ G = 2 ^ 7 by omega)
    omega

theorem thm_thick_b_divisors :
    1 + 3 * 2 ^ 5 = 97 ∧ 97 ∣ 2 ^ 24 + 1 ∧ 1 + 5 * 2 ^ 7 = 641 ∧ 641 ∣ Nat.fermatNumber 5 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  rw [Nat.fermatNumber]; norm_num

end SPrimes

#print axioms SPrimes.prop_thick
#print axioms SPrimes.thm_thick_a
#print axioms SPrimes.thm_thick_a_converse
#print axioms SPrimes.thm_thick_b
#print axioms SPrimes.thm_thick_b_divisors
#print axioms SPrimes.thm_thick_c
#print axioms SPrimes.thm_thick_c_aux
