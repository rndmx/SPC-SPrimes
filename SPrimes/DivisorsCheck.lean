import SPrimes.DivisorsCheckData
import SPrimes.DivisorsThick

/-!
# Section 11 (paper-v65): Theorem `thm:thick` (d)

The reduction of (d) to the finite search `SPrimes.ThickCheck.eOK` (kernel-checked in
`DivisorsCheckData.lean`), through the detailed form `thm_thick_c_aux` of part (c).
-/

namespace SPrimes

namespace ThickCheck

lemma allBelow_succ (p : ℕ → Bool) (n : ℕ) : allBelow p (n + 1) = (p n && allBelow p n) := rfl

lemma allBelow_spec {p : ℕ → Bool} {n : ℕ} (h : allBelow p n = true) : ∀ i < n, p i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [allBelow_succ, Bool.and_eq_true] at h
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact ih h.2 i hi
    · exact h.1

lemma v2f_succ (f x : ℕ) :
    v2f (f + 1) x = if (x % 2 == 0 && x != 0) = true then v2f f (x / 2) + 1 else 0 := rfl

lemma v2f_spec : ∀ a fuel x : ℕ, a < fuel → x ≠ 0 → 2 ^ a ∣ x → ¬ 2 ^ (a + 1) ∣ x →
    v2f fuel x = a := by
  intro a
  induction a with
  | zero =>
    intro fuel x hf hx _ h2
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    rw [v2f_succ, if_neg]
    simp only [zero_add, pow_one] at h2
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, not_and, not_not]
    intro h; exact absurd (Nat.dvd_of_mod_eq_zero h) h2
  | succ a ih =>
    intro fuel x hf hx h1 h2
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have h2x : 2 ∣ x := (Nat.pow_dvd_pow 2 (by omega : 1 ≤ a + 1)).trans h1 |>.trans (by simp)
    rw [v2f_succ, if_pos (by simp [Nat.mod_eq_zero_of_dvd h2x, hx])]
    obtain ⟨y, rfl⟩ := h2x
    rw [Nat.mul_div_cancel_left _ (by norm_num)]
    congr 1
    apply ih f y (by omega) (by omega)
    · rw [pow_succ'] at h1; exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) h1
    · intro h; apply h2; rw [pow_succ' 2 (a + 1)]; exact Nat.mul_dvd_mul_left 2 h

lemma notPow2_spec {x : ℕ} (h : notPow2 x = true) (G : ℕ) : x ≠ 2 ^ G := by
  rintro rfl
  simp only [notPow2, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  rcases le_or_gt 64 G with hG | hG
  · exact h.1 (Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 hG))
  · rw [Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) hG)] at h
    exact h.2 (Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 hG.le))

lemma kOK_spec {e C D m : ℕ} (h : kOK e C D m = true) (h1 : m % 2 = 1) (h2 : 6 ≤ 2 ^ e * m)
    (h3 : 2 ^ e * m ≤ 40000) (h4 : 3 * D < 4 * (2 ^ e * m)) :
    notPow2 (C ^ (2 ^ e * m - 1) + D) = true := by
  simpa [kOK, h1, h2, h3, h4] using h

lemma cOK_spec {e C j D : ℕ} (h : cOK e C = true) (h1 : C % 2 = 1) (h2 : 3 ≤ C)
    (h3 : 3 * C < 4 * 2 ^ e) (hj : v2f 64 (C * C - 1) + e - 1 = j) (h4 : (2 ^ j - 1) % C = 0)
    (hD : (2 ^ j - 1) / C = D) (h5 : 3 ≤ D) :
    allBelow (kOK e C D) (40000 / 2 ^ e + 1) = true := by
  subst hj hD
  simpa [cOK, h1, h2, h3, h4, h5] using h

theorem eOK_all : ∀ e, 1 ≤ e → e < 16 → eOK e = true := by
  intro e h1 h2
  interval_cases e
  exacts [eOK_1, eOK_2, eOK_3, eOK_4, eOK_5, eOK_6, eOK_7, eOK_8, eOK_9, eOK_10, eOK_11,
    eOK_12, eOK_13, eOK_14, eOK_15]

end ThickCheck

open ThickCheck in
/-- Theorem `thm:thick` (d): there is no solution of `eq:thick` with `k` even, `6 ≤ k ≤ 40000`
(the computer search of the paper, here kernel-checked: `ThickCheck.eOK_all`). -/
theorem thm_thick_d {C G j k : ℕ} (hC : 3 ≤ C) (hCo : Odd C) (hG : 1 ≤ G) (hke : Even k)
    (hk6 : 6 ≤ k) (hk : k ≤ 40000) (hCk : C ^ (k - 1) < 2 ^ G)
    (heq : 2 ^ j - 1 = C * (2 ^ G - C ^ (k - 1))) : False := by
  obtain ⟨-, -, hjab, hsq, hCD, hD3, h3D, -, h3C, -⟩ :=
    thm_thick_c_aux hC hCo hG hke (by omega) hCk heq
  set D := 2 ^ G - C ^ (k - 1) with hD
  set e := padicValNat 2 k with he
  have hk0 : k ≠ 0 := by omega
  have h2e : 2 ^ e ∣ k := pow_padicValNat_dvd
  have he1 : 1 ≤ e := by
    have : 2 ∣ k := even_iff_two_dvd.mp hke
    exact (padicValNat_dvd_iff_le hk0).mp (by simpa using this)
  have he16 : e < 16 := by
    by_contra h
    have : 2 ^ 16 ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := Nat.le_of_dvd (by omega) h2e
    omega
  have hE := allBelow_spec (eOK_all e he1 he16) C
  have h2e15 : 2 ^ e ≤ 2 ^ 15 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hCb : C < 4 * 2 ^ e / 3 + 1 := by omega
  have hc := hE hCb
  -- the valuation `v₂(C² - 1)`
  have hC2 : C * C - 1 ≠ 0 := by have : 9 ≤ C * C := by nlinarith
                                 omega
  have hCC : C * C - 1 = C ^ 2 - 1 := by ring_nf
  have hv : v2f 64 (C * C - 1) = padicValNat 2 (C ^ 2 - 1) := by
    rw [hCC] at hC2 ⊢
    apply v2f_spec _ _ _ _ hC2 pow_padicValNat_dvd (pow_succ_padicValNat_not_dvd hC2)
    by_contra h64
    have h1 : 2 ^ 64 ≤ 2 ^ padicValNat 2 (C ^ 2 - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 := Nat.le_of_dvd (by omega) (pow_padicValNat_dvd (p := 2) (n := C ^ 2 - 1))
    have : C < 2 ^ 16 := by omega
    have : C ^ 2 < (2 ^ 16) ^ 2 := Nat.pow_lt_pow_left this (by norm_num)
    omega
  have hj : v2f 64 (C * C - 1) + e - 1 = j := by rw [hv]; omega
  have hCodd : C % 2 = 1 := Nat.odd_iff.mp hCo
  have hdivD : (2 ^ j - 1) / C = D := by rw [← hCD, Nat.mul_div_cancel_left _ (by omega)]
  have hmodD : (2 ^ j - 1) % C = 0 := by rw [← hCD]; simp
  have hK := allBelow_spec (cOK_spec hc hCodd hC h3C hj hmodD hdivD hD3)
  -- the odd part `m` of `k`
  obtain ⟨m, hm⟩ := h2e
  have hmodd : m % 2 = 1 := by
    by_contra h
    have h2m : 2 ∣ m := by omega
    apply pow_succ_padicValNat_not_dvd (p := 2) hk0
    rw [← he, hm, pow_succ]
    exact Nat.mul_dvd_mul_left _ h2m
  have hmb : m < 40000 / 2 ^ e + 1 := by
    have : m ≤ 40000 / 2 ^ e := by
      rw [Nat.le_div_iff_mul_le (by positivity)]; rw [hm] at hk; linarith
    omega
  have hn := kOK_spec (hK m hmb) hmodd (hm ▸ hk6) (hm ▸ hk) (hm ▸ h3D)
  rw [← hm] at hn
  exact notPow2_spec hn G (by omega)

end SPrimes

#print axioms SPrimes.ThickCheck.eOK_all
#print axioms SPrimes.thm_thick_d
