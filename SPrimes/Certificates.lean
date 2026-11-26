import SPrimes.Transfer

namespace SPrimes

open SPCL ArithmeticFunction

lemma factorization_le_of_lt_two_pow {x n r : ℕ} (hx : 0 < x) (h : x < 2 ^ (n + 1)) :
    x.factorization r ≤ n := by
  by_contra hcon
  push Not at hcon
  by_cases hr : r.Prime
  · have h1 : r ^ (n + 1) ≤ x :=
      le_trans (Nat.pow_le_pow_right hr.pos hcon) (Nat.ordProj_le r hx.ne')
    have h2 : 2 ^ (n + 1) ≤ r ^ (n + 1) := Nat.pow_le_pow_left hr.two_le _
    omega
  · rw [Nat.factorization_eq_zero_of_not_prime _ hr] at hcon; omega

lemma pow_mod_reduce {a t m : ℕ} (e : ℕ) (h : a ^ t % m = 1 % m) :
    a ^ e % m = a ^ (e % t) % m := by
  have h' : a ^ t ≡ 1 [MOD m] := h
  have : a ^ e ≡ a ^ (e % t) [MOD m] := by
    conv_lhs => rw [← Nat.div_add_mod e t, pow_add, pow_mul]
    calc (a ^ t) ^ (e / t) * a ^ (e % t) ≡ 1 ^ (e / t) * a ^ (e % t) [MOD m] :=
          (h'.pow _).mul_right _
      _ = a ^ (e % t) := by rw [one_pow, one_mul]
  exact this

lemma carmichael_two : carmichael 2 = 1 := by rw [carmichael_prime Nat.prime_two]
lemma carmichael_four : carmichael 4 = 2 := by
  rw [show (4 : ℕ) = 2 ^ 2 from rfl, carmichael_two_pow_of_le_two (le_refl 2)]; rfl

def listChain (l : List ℕ) (j : ℕ) : ℕ := l.getD j 1

lemma chain_of_list {l : List ℕ} (hpos : ∀ x ∈ l, 0 < x)
    (hcl : ∀ j < l.length, carmichael (listChain l j) ∣ listChain l (j + 1)) :
    (∀ j, 0 < listChain l j) ∧ ∀ j, carmichael (listChain l j) ∣ listChain l (j + 1) := by
  constructor
  · intro j
    unfold listChain
    rcases Nat.lt_or_ge j l.length with h | h
    · rw [List.getD_eq_getElem _ _ h]; exact hpos _ (List.getElem_mem h)
    · rw [List.getD_eq_default _ _ h]; exact one_pos
  · intro j
    rcases Nat.lt_or_ge j l.length with h | h
    · exact hcl j h
    · unfold listChain
      rw [List.getD_eq_default _ _ h, carmichael_one]; exact one_dvd _

def f93 : ℕ+ → ℕ+ := fun n => (2 : ℕ+) ^ (((2 : ℕ+) ^ (n : ℕ) : ℕ+) : ℕ) + 93

lemma f93_isNatural : IsNatural f93 :=
  IsNatural.add (IsNatural.elev (IsNatural.const 2) (IsNatural.elev (IsNatural.const 2)
    IsNatural.id)) (IsNatural.const 93)

lemma f93_val (n : ℕ+) : (f93 n : ℕ) = 2 ^ 2 ^ (n : ℕ) + 93 := by
  simp [f93, PNat.add_coe, PNat.pow_coe]

theorem example_3_4_f93 (k : ℕ) : 53 ∣ (f93 ⟨7 + k * 8268, by omega⟩ : ℕ) := by
  have hl := chain_of_list (l := [53, 52, 12, 2]) (by decide) (by
    intro j hj
    simp only [List.length_cons, List.length_nil] at hj
    interval_cases j <;> simp only [listChain, List.getD_cons_succ, List.getD_cons_zero,
      List.getD_nil]
    · rw [carmichael_prime (by norm_num)]
    · rw [show (52 : ℕ) = 4 * 13 from rfl, carmichael_mul (by norm_num), carmichael_four,
        carmichael_prime (by norm_num)]; decide
    · rw [show (12 : ℕ) = 4 * 3 from rfl, carmichael_mul (by norm_num), carmichael_four,
        carmichael_prime (by norm_num)]; decide
    · rw [carmichael_two])
  have h7 : 53 ∣ (f93 7 : ℕ) := by rw [f93_val]; decide
  refine recurring_chain f93_isNatural 7 (by norm_num) h7 (listChain [53, 52, 12, 2]) rfl
    hl.1 hl.2 (fun j r => factorization_le_of_lt_two_pow (hl.1 j) ?_) (fun j => ?_) k
  · unfold listChain
    rcases Nat.lt_or_ge j 4 with h | h
    · interval_cases j <;> decide
    · rw [List.getD_eq_default _ _ (by simpa using h)]; decide
  · unfold listChain
    rcases Nat.lt_or_ge j 4 with h | h
    · interval_cases j <;> decide
    · rw [List.getD_eq_default _ _ (by simpa using h)]; exact one_dvd _

def f332 : ℕ+ → ℕ+ :=
  fun n => (3 : ℕ+) ^ (((3 : ℕ+) ^ (((3 : ℕ+) ^ (n : ℕ) : ℕ+) : ℕ) : ℕ+) : ℕ) + 2

lemma f332_isNatural : IsNatural f332 :=
  IsNatural.add (IsNatural.elev (IsNatural.const 3) (IsNatural.elev (IsNatural.const 3)
    (IsNatural.elev (IsNatural.const 3) IsNatural.id))) (IsNatural.const 2)

lemma f332_val (n : ℕ+) : (f332 n : ℕ) = 3 ^ 3 ^ 3 ^ (n : ℕ) + 2 := by
  simp only [f332, PNat.add_coe, PNat.pow_coe, PNat.val_ofNat]

theorem example_3_4_f332 (k : ℕ) : 11 ∣ (f332 ⟨3 + k * 220, by omega⟩ : ℕ) := by
  have hl := chain_of_list (l := [11, 10, 4, 2]) (by decide) (by
    intro j hj
    simp only [List.length_cons, List.length_nil] at hj
    interval_cases j <;> simp only [listChain, List.getD_cons_succ, List.getD_cons_zero,
      List.getD_nil]
    · rw [carmichael_prime (by norm_num)]
    · rw [show (10 : ℕ) = 2 * 5 from rfl, carmichael_mul (by norm_num), carmichael_two,
        carmichael_prime (by norm_num)]; decide
    · rw [carmichael_four]
    · rw [carmichael_two])
  have h3 : 11 ∣ (f332 3 : ℕ) := by
    rw [f332_val]
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, pow_mod_reduce (t := 5) _ (by norm_num)]
    norm_num
  refine recurring_chain f332_isNatural 3 (by norm_num) h3 (listChain [11, 10, 4, 2]) rfl
    hl.1 hl.2 (fun j r => factorization_le_of_lt_two_pow (hl.1 j) ?_) (fun j => ?_) k
  · unfold listChain
    rcases Nat.lt_or_ge j 4 with h | h
    · interval_cases j <;> decide
    · rw [List.getD_eq_default _ _ (by simpa using h)]; decide
  · unfold listChain
    rcases Nat.lt_or_ge j 4 with h | h
    · interval_cases j <;> decide
    · rw [List.getD_eq_default _ _ (by simpa using h)]; exact one_dvd _

def f223 : ℕ+ → ℕ+ :=
  fun n => (2 : ℕ+) ^ (((2 : ℕ+) ^ (((2 : ℕ+) ^ (n : ℕ) : ℕ+) : ℕ) : ℕ+) : ℕ) + 3

lemma f223_isNatural : IsNatural f223 :=
  IsNatural.add (IsNatural.elev (IsNatural.const 2) (IsNatural.elev (IsNatural.const 2)
    (IsNatural.elev (IsNatural.const 2) IsNatural.id))) (IsNatural.const 3)

lemma f223_val (n : ℕ+) : (f223 n : ℕ) = 2 ^ 2 ^ 2 ^ (n : ℕ) + 3 := by
  simp only [f223, PNat.add_coe, PNat.pow_coe, PNat.val_ofNat]

theorem example_3_4_f223 (k : ℕ) : 19 ∣ (f223 ⟨5 + k * 342, by omega⟩ : ℕ) := by
  have hl := chain_of_list (l := [19, 18, 6, 2]) (by decide) (by
    intro j hj
    simp only [List.length_cons, List.length_nil] at hj
    interval_cases j <;> simp only [listChain, List.getD_cons_succ, List.getD_cons_zero,
      List.getD_nil]
    · rw [carmichael_prime (by norm_num)]
    · rw [show (18 : ℕ) = 2 * 3 ^ 2 from rfl, carmichael_mul (by norm_num), carmichael_two,
        carmichael_pow_of_prime_ne_two 2 Nat.prime_three (by norm_num)]; decide
    · rw [show (6 : ℕ) = 2 * 3 from rfl, carmichael_mul (by norm_num), carmichael_two,
        carmichael_prime Nat.prime_three]; decide
    · rw [carmichael_two])
  have h5 : 19 ∣ (f223 5 : ℕ) := by
    rw [f223_val]
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, pow_mod_reduce (t := 18) _ (by norm_num)]
    norm_num
  refine recurring_chain f223_isNatural 5 (by norm_num) h5 (listChain [19, 18, 6, 2]) rfl
    hl.1 hl.2 (fun j r => factorization_le_of_lt_two_pow (hl.1 j) ?_) (fun j => ?_) k
  · unfold listChain
    rcases Nat.lt_or_ge j 4 with h | h
    · interval_cases j <;> decide
    · rw [List.getD_eq_default _ _ (by simpa using h)]; decide
  · unfold listChain
    rcases Nat.lt_or_ge j 4 with h | h
    · interval_cases j <;> decide
    · rw [List.getD_eq_default _ _ (by simpa using h)]; exact one_dvd _

def f952 : ℕ+ → ℕ+ := fun n => (9 : ℕ+) ^ (((5 : ℕ+) ^ (n : ℕ) : ℕ+) : ℕ) + 2

lemma f952_isNatural : IsNatural f952 :=
  IsNatural.add (IsNatural.elev (IsNatural.const 9) (IsNatural.elev (IsNatural.const 5)
    IsNatural.id)) (IsNatural.const 2)

lemma f952_val (n : ℕ+) : (f952 n : ℕ) = 9 ^ 5 ^ (n : ℕ) + 2 := by
  simp only [f952, PNat.add_coe, PNat.pow_coe, PNat.val_ofNat]

theorem example_3_4_f952 (k : ℕ) : 139 ∣ (f952 ⟨8 + k * 2110020, by omega⟩ : ℕ) := by
  have hl := chain_of_list (l := [139, 138, 22, 10, 4, 2]) (by decide) (by
    intro j hj
    simp only [List.length_cons, List.length_nil] at hj
    interval_cases j <;> simp only [listChain, List.getD_cons_succ, List.getD_cons_zero,
      List.getD_nil]
    · rw [carmichael_prime (by norm_num)]
    · rw [show (138 : ℕ) = 2 * (3 * 23) from rfl, carmichael_mul (by norm_num), carmichael_two,
        carmichael_mul (by norm_num), carmichael_prime Nat.prime_three,
        carmichael_prime (by norm_num)]; decide
    · rw [show (22 : ℕ) = 2 * 11 from rfl, carmichael_mul (by norm_num), carmichael_two,
        carmichael_prime (by norm_num)]; decide
    · rw [show (10 : ℕ) = 2 * 5 from rfl, carmichael_mul (by norm_num), carmichael_two,
        carmichael_prime (by norm_num)]; decide
    · rw [carmichael_four]
    · rw [carmichael_two])
  have h8 : 139 ∣ (f952 8 : ℕ) := by
    rw [f952_val]
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, pow_mod_reduce (t := 138) _ (by norm_num)]
    norm_num
  refine recurring_chain f952_isNatural 8 (by norm_num) h8
    (listChain [139, 138, 22, 10, 4, 2]) rfl hl.1 hl.2
    (fun j r => factorization_le_of_lt_two_pow (hl.1 j) ?_) (fun j => ?_) k
  · unfold listChain
    rcases Nat.lt_or_ge j 6 with h | h
    · interval_cases j <;> decide
    · rw [List.getD_eq_default _ _ (by simpa using h)]; decide
  · unfold listChain
    rcases Nat.lt_or_ge j 6 with h | h
    · interval_cases j <;> decide
    · rw [List.getD_eq_default _ _ (by simpa using h)]; exact one_dvd _

end SPrimes
