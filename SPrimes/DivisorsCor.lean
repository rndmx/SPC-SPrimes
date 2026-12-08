import SPrimes.DivisorsCheck

/-!
# Section 11 (paper-v65): Corollary `cor:thick`, the remark after it, Proposition `prop:tele`
-/

namespace SPrimes

/-! ### Corollary `cor:thick` -/

/-- Common part of the proof of Corollary `cor:thick`: if the cofactor `B = F_s / A` is
`< 2^(kG)`, there is an even `k' ∈ [2, k]` with `C^(k'-1) < 2^G` satisfying `eq:thick` with
`N = 2^s = j + k'G`. -/
theorem cor_thick_core {C G s k : ℕ} (hC : 3 ≤ C) (hCo : Odd C)
    (hdvd : 1 + C * 2 ^ G ∣ Nat.fermatNumber s) (hlt : 1 + C * 2 ^ G < Nat.fermatNumber s)
    (hk2 : 2 ≤ k) (hCk : C ^ (k - 1) < 2 ^ G)
    (hB : Nat.fermatNumber s / (1 + C * 2 ^ G) < 2 ^ (k * G)) :
    ∃ k', 2 ≤ k' ∧ k' ≤ k ∧ Even k' ∧ C ^ (k' - 1) < 2 ^ G ∧ k' * G ≤ 2 ^ s ∧
      2 ^ (2 ^ s - k' * G) - 1 = C * (2 ^ G - C ^ (k' - 1)) := by
  set A := 1 + C * 2 ^ G with hA
  set B := Nat.fermatNumber s / A with hBdef
  set N := 2 ^ s with hN
  have hF : Nat.fermatNumber s = 2 ^ N + 1 := by rw [hN, Nat.fermatNumber]
  have hAB : A * B = 2 ^ N + 1 := by rw [hBdef, Nat.mul_div_cancel' hdvd]; exact hF
  have hG1 : 1 ≤ G := by
    by_contra h0
    have : G = 0 := by omega
    rw [this] at hCk
    have : 1 ≤ C ^ (k - 1) := Nat.one_le_pow _ _ (by omega)
    simp at hCk; omega
  have hApos : 0 < A := by omega
  have hB2 : 2 ≤ B := by
    by_contra h
    have : B ≤ 1 := by omega
    have : A * B ≤ A := by nlinarith
    omega
  have hAG : 2 ^ G < A := by rw [hA]; nlinarith [Nat.one_le_two_pow (n := G)]
  have hNG : G ≤ N := by
    by_contra h
    have : 2 ^ N < 2 ^ G := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have : A ≤ A * B := Nat.le_mul_of_pos_right _ (by omega)
    omega
  -- `B ≡ 1 [MOD 2^G]`, so `B > 2^G`
  have hBmod : 2 ^ G ∣ B - 1 := by
    have e : B - 1 = 2 ^ N - C * 2 ^ G * B := by
      have : A * B = B + C * 2 ^ G * B := by rw [hA]; ring
      omega
    rw [e]
    exact Nat.dvd_sub (Nat.pow_dvd_pow 2 hNG) (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have hBG : 2 ^ G < B := by
    have := Nat.le_of_dvd (by omega) hBmod
    omega
  -- least `k'` with `B < 2^(k'G)`
  have hex : ∃ k', 2 ≤ k' ∧ B < 2 ^ (k' * G) := ⟨k, hk2, hB⟩
  classical
  let k' := Nat.find hex
  have hk' : 2 ≤ k' ∧ B < 2 ^ (k' * G) := Nat.find_spec hex
  have hk'k : k' ≤ k := Nat.find_min' hex ⟨hk2, hB⟩
  have hBlow : 2 ^ ((k' - 1) * G) ≤ B := by
    by_cases h : k' = 2
    · rw [h]; simp; omega
    · have hmin := Nat.find_min hex (show k' - 1 < k' by omega)
      push Not at hmin
      exact hmin (by omega)
  have hNk' : k' * G ≤ N := by
    have e : 2 ^ (k' * G) = 2 ^ G * 2 ^ ((k' - 1) * G) := by
      rw [← pow_add]; congr 1
      obtain ⟨m, hm⟩ : ∃ m, k' = m + 1 := ⟨k' - 1, by omega⟩
      rw [hm]; simp; ring
    have : 2 ^ (k' * G) < 2 ^ N + 1 := by
      rw [e, ← hAB]
      exact Nat.mul_lt_mul_of_lt_of_le hAG hBlow (by positivity)
    by_contra h
    have : 2 ^ (N + 1) ≤ 2 ^ (k' * G) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ] at this
    have := Nat.one_le_two_pow (n := N)
    omega
  have hCk' : C ^ (k' - 1) < 2 ^ G :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by omega)) hCk
  obtain ⟨hev, heq⟩ := prop_thick hC hCo hG1 (by omega) hCk' hNk' hAB (by omega) hk'.2
  exact ⟨k', hk'.1, hk'k, hev, hCk', hNk', heq⟩

/-- Corollary `cor:thick` (b). -/
theorem cor_thick_b {C G s k : ℕ} (hC : 3 ≤ C) (hCo : Odd C)
    (hdvd : 1 + C * 2 ^ G ∣ Nat.fermatNumber s) (hlt : 1 + C * 2 ^ G < Nat.fermatNumber s)
    (h641 : 1 + C * 2 ^ G ≠ 641) (hk2 : 2 ≤ k) (hk : k ≤ 40001) (hCk : C ^ (k - 1) < 2 ^ G) :
    2 ^ (k * G) ≤ Nat.fermatNumber s / (1 + C * 2 ^ G) := by
  by_contra hB
  push Not at hB
  obtain ⟨k', hk'2, hk'k, hev, hCk', hNk', heq⟩ := cor_thick_core hC hCo hdvd hlt hk2 hCk hB
  have hG1 : 1 ≤ G := by
    by_contra h0
    have : G = 0 := by omega
    rw [this] at hCk'
    have : 1 ≤ C ^ (k' - 1) := Nat.one_le_pow _ _ (by omega)
    simp at hCk'; omega
  have hj : 2 ^ s - k' * G + k' * G = 2 ^ s := by omega
  rcases (show k' = 2 ∨ k' = 4 ∨ 6 ≤ k' by obtain ⟨r, hr⟩ := hev; omega) with h | h | h
  · subst h
    exact (thm_thick_a hC hCo hG1 hCk' heq).2 s (by omega)
  · subst h
    rcases thm_thick_b hC hCo hG1 hCk' heq with ⟨-, -, hN⟩ | ⟨rfl, rfl, -⟩
    · -- `2^s = 24` is impossible
      have h24 : 2 ^ s = 24 := by omega
      have : s < 5 := by
        by_contra hs
        have : 2 ^ 5 ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      interval_cases s <;> norm_num at h24
    · exact h641 (by norm_num)
  · exact thm_thick_d hC hCo hG1 hev h (by obtain ⟨r, hr⟩ := hev; omega) hCk' heq

/-- Corollary `cor:thick` (a). -/
theorem cor_thick_a {C G s : ℕ} (hC : 3 ≤ C) (hCo : Odd C)
    (hdvd : 1 + C * 2 ^ G ∣ Nat.fermatNumber s) (hlt : 1 + C * 2 ^ G < Nat.fermatNumber s)
    (hCG : C < 2 ^ G) :
    2 ^ (2 * G) ≤ Nat.fermatNumber s / (1 + C * 2 ^ G) ∧ 1 + C * 2 ^ G < 2 ^ (2 * G) := by
  have hG1 : 1 ≤ G := by
    by_contra h0
    have : G = 0 := by omega
    rw [this] at hCG; simp at hCG; omega
  refine ⟨?_, ?_⟩
  · by_contra hB
    push Not at hB
    obtain ⟨k', hk'2, hk'k, -, hCk', hNk', heq⟩ :=
      cor_thick_core hC hCo hdvd hlt le_rfl (by simpa using hCG) hB
    have h : k' = 2 := by omega
    subst h
    exact (thm_thick_a hC hCo hG1 hCk' heq).2 s (by omega)
  · have : C * 2 ^ G ≤ (2 ^ G - 1) * 2 ^ G := Nat.mul_le_mul_right _ (by omega)
    have e : 2 ^ (2 * G) = 2 ^ G * 2 ^ G := by rw [two_mul, pow_add]
    rw [e, Nat.sub_mul, one_mul] at *
    have : 2 ^ G ≤ 2 ^ G * 2 ^ G := Nat.le_mul_of_pos_left _ (by positivity)
    omega

/-- Corollary `cor:thick` (c): no Fermat number is a product of two integers `1 + C * 2^G` with
`C` odd and `3 ≤ C < 2^G`. -/
theorem cor_thick_c (s : ℕ) :
    ¬ ∃ C G C' G' : ℕ, 3 ≤ C ∧ Odd C ∧ C < 2 ^ G ∧ 3 ≤ C' ∧ Odd C' ∧ C' < 2 ^ G' ∧
      Nat.fermatNumber s = (1 + C * 2 ^ G) * (1 + C' * 2 ^ G') := by
  rintro ⟨C, G, C', G', hC, hCo, hCG, hC', hCo', hCG', hF⟩
  have key : ∀ C G C' G' : ℕ, 3 ≤ C → C < 2 ^ G → 3 ≤ C' → Odd C' → C' < 2 ^ G' → G ≤ G' →
      Nat.fermatNumber s = (1 + C * 2 ^ G) * (1 + C' * 2 ^ G') → False := by
    intro C G C' G' hC hCG hC' hCo' hCG' hGG hF
    have hA1 : 1 < 1 + C * 2 ^ G := by have := Nat.one_le_two_pow (n := G); nlinarith
    have hA1' : 1 < 1 + C' * 2 ^ G' := by have := Nat.one_le_two_pow (n := G'); nlinarith
    have hdvd : 1 + C' * 2 ^ G' ∣ Nat.fermatNumber s := ⟨1 + C * 2 ^ G, by rw [hF]; ring⟩
    have hlt : 1 + C' * 2 ^ G' < Nat.fermatNumber s := by rw [hF]; nlinarith
    have h := cor_thick_a hC' hCo' hdvd hlt hCG'
    have hq : Nat.fermatNumber s / (1 + C' * 2 ^ G') = 1 + C * 2 ^ G := by
      rw [hF, Nat.mul_div_cancel _ (by omega)]
    rw [hq] at h
    have h2 : 1 + C * 2 ^ G < 2 ^ (2 * G) := by
      have : C * 2 ^ G ≤ (2 ^ G - 1) * 2 ^ G := Nat.mul_le_mul_right _ (by omega)
      have e : 2 ^ (2 * G) = 2 ^ G * 2 ^ G := by rw [two_mul, pow_add]
      rw [e, Nat.sub_mul, one_mul] at *
      have : 2 ^ G ≤ 2 ^ G * 2 ^ G := Nat.le_mul_of_pos_left _ (by positivity)
      omega
    have h3 : 2 ^ (2 * G) ≤ 2 ^ (2 * G') := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  rcases le_total G G' with h | h
  · exact key C G C' G' hC hCG hC' hCo' hCG' h hF
  · exact key C' G' C G hC' hCG' hC hCo hCG h (by rw [hF]; ring)

/-! ### The remark after Corollary `cor:thick` -/

/-- Remark after `cor:thick`: for `c ≥ 3` odd, `T = 2^t`, `2 ≤ k ≤ 40001` and `c^(k-1) < 2^g`, a
proper divisor `(c * 2^g)^T + 1 ≠ 641` of a Fermat number has cofactor at least `2^(k g T)`. -/
theorem rem_thick {c g t s k : ℕ} (hc : 3 ≤ c) (hco : Odd c) (hk2 : 2 ≤ k) (hk : k ≤ 40001)
    (hck : c ^ (k - 1) < 2 ^ g)
    (hdvd : (c * 2 ^ g) ^ 2 ^ t + 1 ∣ Nat.fermatNumber s)
    (hlt : (c * 2 ^ g) ^ 2 ^ t + 1 < Nat.fermatNumber s)
    (h641 : (c * 2 ^ g) ^ 2 ^ t + 1 ≠ 641) :
    2 ^ (k * g * 2 ^ t) ≤ Nat.fermatNumber s / ((c * 2 ^ g) ^ 2 ^ t + 1) := by
  have e : (c * 2 ^ g) ^ 2 ^ t + 1 = 1 + c ^ 2 ^ t * 2 ^ (g * 2 ^ t) := by
    rw [mul_pow, ← pow_mul]; ring
  rw [e] at hdvd hlt h641 ⊢
  have hT : 2 ^ t ≠ 0 := by positivity
  have hC : 3 ≤ c ^ 2 ^ t := le_trans hc (Nat.le_self_pow hT c)
  have hCk : (c ^ 2 ^ t) ^ (k - 1) < 2 ^ (g * 2 ^ t) := by
    rw [← pow_mul, mul_comm, pow_mul, pow_mul (2 : ℕ)]
    exact Nat.pow_lt_pow_left hck hT
  rw [show k * g * 2 ^ t = k * (g * 2 ^ t) by ring]
  exact cor_thick_b hC hco.pow hdvd hlt h641 hk2 hk hCk

/-- Remark after `cor:thick`: for `t ≥ 1` the number `(c * 2^g)^(2^t) + 1` is not `641`. -/
theorem rem_thick_ne_641 {c g t : ℕ} (hc : 3 ≤ c) (hco : Odd c) (ht : 1 ≤ t) :
    (c * 2 ^ g) ^ 2 ^ t + 1 ≠ 641 := by
  intro h
  have h640 : c ^ 2 ^ t * 2 ^ (g * 2 ^ t) = 2 ^ 7 * 5 := by
    have h' : (c * 2 ^ g) ^ 2 ^ t = 640 := by omega
    rw [mul_pow, ← pow_mul] at h'
    rw [h']; norm_num
  have hcop : Nat.Coprime (c ^ 2 ^ t) (2 ^ 7) :=
    Nat.Coprime.pow _ _ (Nat.coprime_two_right.mpr hco)
  have hd : c ^ 2 ^ t ∣ 5 := by
    have : c ^ 2 ^ t ∣ 2 ^ 7 * 5 := ⟨2 ^ (g * 2 ^ t), by rw [← h640]⟩
    exact hcop.dvd_of_dvd_mul_left this
  have : c ^ 2 ≤ c ^ 2 ^ t := Nat.pow_le_pow_right (by omega)
    (by calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht)
  have := Nat.le_of_dvd (by norm_num) hd
  nlinarith

/-- Remark after `cor:thick`, the version for `t ≥ 1` (no exception). -/
theorem rem_thick_t_pos {c g t s k : ℕ} (hc : 3 ≤ c) (hco : Odd c) (ht : 1 ≤ t) (hk2 : 2 ≤ k)
    (hk : k ≤ 40001) (hck : c ^ (k - 1) < 2 ^ g)
    (hdvd : (c * 2 ^ g) ^ 2 ^ t + 1 ∣ Nat.fermatNumber s)
    (hlt : (c * 2 ^ g) ^ 2 ^ t + 1 < Nat.fermatNumber s) :
    2 ^ (k * g * 2 ^ t) ≤ Nat.fermatNumber s / ((c * 2 ^ g) ^ 2 ^ t + 1) :=
  rem_thick hc hco hk2 hk hck hdvd hlt (rem_thick_ne_641 hc hco ht)

/-- Remark after `cor:thick`, the exception `t = 0`, `c = 5`, `g = 7`, `k = 4`: `641 ∣ F₅` with
cofactor `6700417 < 2^28`. -/
theorem rem_thick_exception :
    (5 * 2 ^ 7) ^ 2 ^ 0 + 1 = 641 ∧ 5 ^ (4 - 1) < 2 ^ 7 ∧ 641 * 6700417 = Nat.fermatNumber 5 ∧
      Nat.fermatNumber 5 / 641 = 6700417 ∧ 6700417 < 2 ^ (4 * 7 * 2 ^ 0) := by
  refine ⟨by norm_num, by norm_num, ?_, ?_, by norm_num⟩ <;> rw [Nat.fermatNumber] <;> norm_num

/-! ### Proposition `prop:tele` -/

lemma prod_pow_two_pow_add_one (b m₁ : ℕ) (hb : 1 ≤ b) :
    ∀ m, m₁ ≤ m → (∏ i ∈ Finset.Ico m₁ m, (b ^ 2 ^ i + 1)) * (b ^ 2 ^ m₁ - 1) = b ^ 2 ^ m - 1 := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.prod_Ico_succ_top hm, mul_comm _ (b ^ 2 ^ m + 1), mul_assoc, ih]
    have h1 : 1 ≤ b ^ 2 ^ m := Nat.one_le_pow _ _ hb
    have e : b ^ 2 ^ (m + 1) = b ^ 2 ^ m * b ^ 2 ^ m := by rw [pow_succ, pow_mul, sq]
    rw [e]
    zify [h1, Nat.one_le_pow _ _ (by positivity : 0 < b ^ 2 ^ m * b ^ 2 ^ m) |>.trans le_rfl,
      show 1 ≤ b ^ 2 ^ m * b ^ 2 ^ m from Nat.one_le_iff_ne_zero.mpr (by positivity)]
    ring

lemma pow_two_pow_mod {b i m : ℕ} (him : i < m) :
    (b : ℤ) ^ 2 ^ m + 1 ≡ 2 [ZMOD (b ^ 2 ^ i + 1 : ℕ)] := by
  have h1 : (b : ℤ) ^ 2 ^ i ≡ -1 [ZMOD (b ^ 2 ^ i + 1 : ℕ)] := by
    rw [Int.modEq_iff_dvd]; exact ⟨-1, by push_cast; ring⟩
  have e : (b : ℤ) ^ 2 ^ m = ((b : ℤ) ^ 2 ^ i) ^ 2 ^ (m - i) := by
    rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' him.le]
  have h2 := h1.pow (2 ^ (m - i))
  rw [← e, (Nat.even_pow' (by omega)).mpr even_two |>.neg_one_pow] at h2
  have := h2.add_right 1
  simpa [one_add_one_eq_two] using this

/-- Proposition `prop:tele`. Here `s` is strictly increasing on `{m₁, m₁ + 1, ...}`, `A m = b^(2^m) + 1`
divides `F_(s m)`, and `B m = F_(s m) / A m`. -/
theorem prop_tele {b m₁ : ℕ} (hb : 2 ≤ b) {s : ℕ → ℕ} (hs : StrictMonoOn s (Set.Ici m₁))
    (hA : ∀ m, m₁ ≤ m → b ^ 2 ^ m + 1 ∣ Nat.fermatNumber (s m)) :
    Even b ∧
    (∀ m, m₁ < m →
      ∏ i ∈ Finset.Ico m₁ m, (b ^ 2 ^ i + 1) = (b ^ 2 ^ m - 1) / (b ^ 2 ^ m₁ - 1) ∧
      Nat.fermatNumber (s m) / (b ^ 2 ^ m + 1) ≡ 1 [MOD ∏ i ∈ Finset.Ico m₁ m, (b ^ 2 ^ i + 1)] ∧
      (Nat.fermatNumber (s m) / (b ^ 2 ^ m + 1) = 1 ∨
        (b ^ 2 ^ m - 1) / (b ^ 2 ^ m₁ - 1) < Nat.fermatNumber (s m) / (b ^ 2 ^ m + 1))) ∧
    (∀ ℓ n i : ℕ, ℓ.Prime → ℓ ∣ Nat.fermatNumber n → orderOf (b : ZMod ℓ) = 2 ^ (i + 1) →
      m₁ ≤ i → n = s i ∧ ℓ ∣ b ^ 2 ^ i + 1) := by
  have hAodd : ∀ m, m₁ ≤ m → Odd (b ^ 2 ^ m + 1) :=
    fun m hm => Odd.of_dvd_nat (Nat.odd_fermatNumber _) (hA m hm)
  refine ⟨?_, ?_, ?_⟩
  · have h := hAodd m₁ le_rfl
    rw [Nat.odd_add_one, Nat.not_odd_iff_even] at h
    exact (Nat.even_pow' (by positivity)).mp h
  · intro m hm
    set B := Nat.fermatNumber (s m) / (b ^ 2 ^ m + 1) with hBdef
    have hFpos : 0 < Nat.fermatNumber (s m) := by have := Nat.three_le_fermatNumber (s m); omega
    have hAB : (b ^ 2 ^ m + 1) * B = Nat.fermatNumber (s m) := Nat.mul_div_cancel' (hA m hm.le)
    have hB1 : 1 ≤ B := Nat.div_pos (Nat.le_of_dvd hFpos (hA m hm.le)) (by positivity)
    have hprod := prod_pow_two_pow_add_one b m₁ (by omega) m hm.le
    have hpos : 0 < b ^ 2 ^ m₁ - 1 := by
      have : 2 ≤ b ^ 2 ^ m₁ := le_trans hb (Nat.le_self_pow (by positivity) b)
      omega
    have hdiv : ∏ i ∈ Finset.Ico m₁ m, (b ^ 2 ^ i + 1) = (b ^ 2 ^ m - 1) / (b ^ 2 ^ m₁ - 1) :=
      (Nat.div_eq_of_eq_mul_left hpos hprod.symm).symm
    -- each `A i` divides `B - 1`
    have hdvdi : ∀ i ∈ Finset.Ico m₁ m, ((b ^ 2 ^ i + 1 : ℕ) : ℤ) ∣ (B : ℤ) - 1 := by
      intro i hi
      rw [Finset.mem_Ico] at hi
      have hsi : s i < s m := hs (Set.mem_Ici.mpr hi.1) (Set.mem_Ici.mpr hm.le) hi.2
      have hF2 : (Nat.fermatNumber (s m) : ℤ) ≡ 2 [ZMOD (b ^ 2 ^ i + 1 : ℕ)] := by
        rw [Int.modEq_iff_dvd]
        have h1 : b ^ 2 ^ i + 1 ∣ Nat.fermatNumber (s m) - 2 := by
          rw [← Nat.prod_fermatNumber]
          exact (hA i hi.1).trans (Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hsi))
        have h2 : ((Nat.fermatNumber (s m) - 2 : ℕ) : ℤ) = Nat.fermatNumber (s m) - 2 := by
          rw [Nat.cast_sub (Nat.two_lt_fermatNumber _).le]; push_cast; ring
        rw [← dvd_neg, neg_sub, ← h2]
        exact_mod_cast h1
      have hAm := pow_two_pow_mod (b := b) hi.2
      have h3 : (((b ^ 2 ^ m + 1 : ℕ) : ℤ) * B) ≡ 2 * B [ZMOD (b ^ 2 ^ i + 1 : ℕ)] := by
        push_cast; exact hAm.mul_right _
      rw [← Nat.cast_mul, hAB] at h3
      have h4 : (2 : ℤ) * B ≡ 2 * 1 [ZMOD (b ^ 2 ^ i + 1 : ℕ)] := by
        rw [mul_one]; exact h3.symm.trans hF2
      have hcop : IsCoprime ((b ^ 2 ^ i + 1 : ℕ) : ℤ) 2 := by
        rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by norm_num, Nat.isCoprime_iff_coprime]
        exact (Nat.coprime_two_right).mpr (hAodd i hi.1)
      have h5 : (B : ℤ) ≡ 1 [ZMOD (b ^ 2 ^ i + 1 : ℕ)] := by
        rw [Int.modEq_iff_dvd] at h4 ⊢
        have : ((b ^ 2 ^ i + 1 : ℕ) : ℤ) ∣ 2 * (1 - B) := by rw [mul_sub]; simpa using h4
        exact hcop.dvd_of_dvd_mul_left this
      rw [Int.modEq_iff_dvd] at h5
      rw [← dvd_neg, neg_sub]; exact h5
    have hpair : (↑(Finset.Ico m₁ m) : Set ℕ).Pairwise
        (Function.onFun IsCoprime fun i => ((b ^ 2 ^ i + 1 : ℕ) : ℤ)) := by
      intro i hi i' hi' hne
      simp only [Finset.coe_Ico, Set.mem_Ico] at hi hi'
      simp only [Function.onFun]
      rw [Nat.isCoprime_iff_coprime]
      have key : ∀ x y, m₁ ≤ x → x < y → Nat.Coprime (b ^ 2 ^ x + 1) (b ^ 2 ^ y + 1) := by
        intro x y hx hxy
        have h := pow_two_pow_mod (b := b) hxy
        rw [Int.ModEq] at h
        have hd : b ^ 2 ^ x + 1 ∣ b ^ 2 ^ y + 1 - 2 := by
          have h' := (Int.ModEq.dvd h.symm)
          have hge : 2 ≤ b ^ 2 ^ y + 1 := by have := Nat.one_le_pow (2 ^ y) b (by omega); omega
          have : ((b ^ 2 ^ y + 1 - 2 : ℕ) : ℤ) = (b : ℤ) ^ 2 ^ y + 1 - 2 := by
            rw [Nat.cast_sub hge]; push_cast; ring
          exact_mod_cast (this ▸ h')
        set g := Nat.gcd (b ^ 2 ^ x + 1) (b ^ 2 ^ y + 1)
        have hg1 : g ∣ b ^ 2 ^ y + 1 - 2 := (Nat.gcd_dvd_left _ _).trans hd
        have hg2 : g ∣ b ^ 2 ^ y + 1 := Nat.gcd_dvd_right _ _
        have hge : 2 ≤ b ^ 2 ^ y + 1 := by have := Nat.one_le_pow (2 ^ y) b (by omega); omega
        have hg : g ∣ 2 := by
          have := Nat.dvd_sub hg2 hg1
          rwa [Nat.sub_sub_self hge] at this
        have hgo : Odd g := Odd.of_dvd_nat (hAodd x hx) (Nat.gcd_dvd_left _ _)
        rcases (Nat.dvd_prime Nat.prime_two).mp hg with h | h
        · exact h
        · rw [h] at hgo; exact absurd hgo (by decide)
      rcases lt_or_gt_of_ne hne with h | h
      · exact key i i' hi.1 h
      · exact (key i' i hi'.1 h).symm
    have hprodvd : ((∏ i ∈ Finset.Ico m₁ m, (b ^ 2 ^ i + 1) : ℕ) : ℤ) ∣ (B : ℤ) - 1 := by
      push_cast
      exact Finset.prod_dvd_of_coprime hpair hdvdi
    have hprodvd' : ∏ i ∈ Finset.Ico m₁ m, (b ^ 2 ^ i + 1) ∣ B - 1 := by
      have : ((B - 1 : ℕ) : ℤ) = (B : ℤ) - 1 := by rw [Nat.cast_sub hB1]; simp
      rw [← this] at hprodvd; exact_mod_cast hprodvd
    refine ⟨hdiv, (Nat.modEq_iff_dvd' hB1).mpr hprodvd' |>.symm, ?_⟩
    by_cases h1 : B = 1
    · exact Or.inl h1
    · right
      rw [← hdiv]
      have := Nat.le_of_dvd (by omega) hprodvd'
      omega
  · intro ℓ n i hℓ hℓF hord hi
    haveI : Fact ℓ.Prime := ⟨hℓ⟩
    have hx2 : ((b : ZMod ℓ) ^ 2 ^ i) ^ 2 = 1 := by
      rw [← pow_mul, ← pow_succ, ← hord]; exact pow_orderOf_eq_one _
    have hx1 : (b : ZMod ℓ) ^ 2 ^ i ≠ 1 := by
      apply pow_ne_one_of_lt_orderOf (by positivity)
      rw [hord, pow_succ]; have := Nat.one_le_two_pow (n := i); omega
    have hxm : (b : ZMod ℓ) ^ 2 ^ i = -1 := by
      have h0 : ((b : ZMod ℓ) ^ 2 ^ i - 1) * ((b : ZMod ℓ) ^ 2 ^ i + 1) = 0 := by
        have e : ((b : ZMod ℓ) ^ 2 ^ i - 1) * ((b : ZMod ℓ) ^ 2 ^ i + 1) =
            ((b : ZMod ℓ) ^ 2 ^ i) ^ 2 - 1 := by ring
        rw [e, hx2, sub_self]
      rcases mul_eq_zero.mp h0 with h | h
      · exact absurd (sub_eq_zero.mp h) hx1
      · exact eq_neg_of_add_eq_zero_left h
    have hℓA : ℓ ∣ b ^ 2 ^ i + 1 := by
      rw [← ZMod.natCast_eq_zero_iff]; push_cast; rw [hxm]; ring
    refine ⟨?_, hℓA⟩
    by_contra hne
    have hcop := Nat.coprime_fermatNumber_fermatNumber hne
    have hg := Nat.dvd_gcd hℓF (hℓA.trans (hA i hi))
    rw [hcop] at hg
    exact hℓ.one_lt.ne' (Nat.dvd_one.mp hg)

/-- Proposition `prop:tele` (b), "in particular": if `n` is not a value `s i` (`i ≥ m₁`), no prime
factor `ℓ` of `F_n` has `ord_ℓ(b)` equal to a power of `2` larger than `2^m₁`. -/
theorem prop_tele_b_not_value {b m₁ : ℕ} (hb : 2 ≤ b) {s : ℕ → ℕ}
    (hs : StrictMonoOn s (Set.Ici m₁))
    (hA : ∀ m, m₁ ≤ m → b ^ 2 ^ m + 1 ∣ Nat.fermatNumber (s m)) {n : ℕ}
    (hn : ∀ i, m₁ ≤ i → s i ≠ n) {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓF : ℓ ∣ Nat.fermatNumber n) :
    ¬ ∃ r, m₁ < r ∧ orderOf (b : ZMod ℓ) = 2 ^ r := by
  rintro ⟨r, hr, hord⟩
  obtain ⟨i, rfl⟩ : ∃ i, r = i + 1 := ⟨r - 1, by omega⟩
  have := ((prop_tele hb hs hA).2.2 ℓ n i hℓ hℓF hord (by omega)).1
  exact hn i (by omega) this.symm

/-- The example after `prop:tele`: for `b = 2^(2^c)`, `A m = F_(m+c)`. -/
theorem prop_tele_example (c m : ℕ) : (2 ^ 2 ^ c) ^ 2 ^ m + 1 = Nat.fermatNumber (m + c) := by
  rw [Nat.fermatNumber, ← pow_mul, ← pow_add, Nat.add_comm m c]

end SPrimes

#print axioms SPrimes.cor_thick_a
#print axioms SPrimes.cor_thick_b
#print axioms SPrimes.cor_thick_c
#print axioms SPrimes.rem_thick
#print axioms SPrimes.rem_thick_t_pos
#print axioms SPrimes.rem_thick_exception
#print axioms SPrimes.prop_tele
#print axioms SPrimes.prop_tele_b_not_value
#print axioms SPrimes.prop_tele_example
