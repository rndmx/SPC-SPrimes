import SPrimes.Pepin

namespace SPrimes

open SPCL ArithmeticFunction Finset

section field

variable {F : Type*} [Field F]

lemma geom_two_var (a b : F) (hb : b ≠ 0) (r : ℕ) :
    ∑ i ∈ range r, a ^ i * b ^ (r - 1 - i) = b ^ (r - 1) * ∑ i ∈ range r, (a / b) ^ i := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ r - 1 := by have := Finset.mem_range.mp hi; omega
  rw [div_pow, show b ^ (r - 1) = b ^ (r - 1 - i) * b ^ i by rw [← pow_add]; congr 1; omega]
  field_simp

lemma geom_eq_zero_iff {u : F} {r : ℕ} (hr : r.Prime) (hrF : (r : F) ≠ 0) :
    ∑ i ∈ range r, u ^ i = 0 ↔ orderOf u = r := by
  haveI : Fact r.Prime := ⟨hr⟩
  constructor
  · intro h
    have hur : u ^ r = 1 := by
      have := geom_sum_mul u r; rw [h, zero_mul] at this; exact (sub_eq_zero.mp this.symm)
    have hu1 : u ≠ 1 := by
      rintro rfl; simp at h; exact hrF h
    exact orderOf_eq_prime hur hu1
  · intro h
    have hur : u ^ r = 1 := h ▸ pow_orderOf_eq_one u
    have hu1 : u - 1 ≠ 0 := by
      intro h1; rw [sub_eq_zero] at h1; rw [h1, orderOf_one] at h; exact hr.one_lt.ne h
    have := geom_sum_mul u r
    rw [hur, sub_self] at this
    exact (mul_eq_zero.mp this).resolve_right hu1

lemma eq_neg_one_of_orderOf_two {z : F} (h : orderOf z = 2) : z = -1 := by
  have h2 : z ^ 2 = 1 := h ▸ pow_orderOf_eq_one z
  rcases sq_eq_one_iff.mp h2 with h1 | h1
  · rw [h1, orderOf_one] at h; omega
  · exact h1

end field

lemma pow_eq_pow_mod {M : Type*} [Monoid M] {x : M} {N : ℕ} (hx : x ^ N = 1) (a : ℕ) :
    x ^ a = x ^ (a % N) := by
  conv_lhs => rw [← Nat.div_add_mod a N, pow_add, pow_mul, hx, one_pow, one_mul]

section lemma71

variable {ℓ k m p : ℕ}

theorem lemma_6_1_powers (hℓ : ℓ.Prime) (hkℓ : Nat.Coprime k ℓ) (hm : 1 ≤ m) (hp : p.Prime)
    (hpe : p = k * ℓ ^ m + 1) (x : ZMod p) (hx : x ≠ 0) :
    (∃ j, orderOf x = ℓ ^ j) ↔ ∃ y, y ^ k = x := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp1 : p - 1 = k * ℓ ^ m := by omega
  have hcop : Nat.Coprime k (ℓ ^ m) := Nat.Coprime.pow_right _ hkℓ
  constructor
  · rintro ⟨j, hj⟩
    have h1 : orderOf x ∣ k * ℓ ^ m := hp1 ▸ ZMod.orderOf_dvd_card_sub_one hx
    have h2 : orderOf x ∣ ℓ ^ m := by
      rw [hj] at h1 ⊢
      exact (Nat.Coprime.pow_left j (Nat.Coprime.symm hkℓ)).dvd_of_dvd_mul_left h1
    have hxl : x ^ ℓ ^ m = 1 := orderOf_dvd_iff_pow_eq_one.mp h2
    have hl1 : 1 < ℓ ^ m := Nat.one_lt_pow (by omega) hℓ.one_lt
    obtain ⟨k', -, hk'⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hl1
    refine ⟨x ^ k', ?_⟩
    rw [← pow_mul, mul_comm, pow_eq_pow_mod hxl, hk', pow_one]
  · rintro ⟨y, rfl⟩
    have hk0 : k ≠ 0 := by
      rintro rfl; exact hℓ.one_lt.ne' (Nat.coprime_zero_left _ |>.mp hkℓ)
    have hy : y ≠ 0 := fun h => hx (by rw [h]; exact zero_pow hk0)
    have h1 : (y ^ k) ^ ℓ ^ m = 1 := by
      rw [← pow_mul, ← hp1]; exact ZMod.pow_card_sub_one_eq_one hy
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hℓ).mp (orderOf_dvd_of_pow_eq_one h1)
    exact ⟨j, hj⟩

theorem lemma_6_1_index (hp : p.Prime) (hpe : p = k * ℓ ^ m + 1) :
    (powMonoidHom k : (ZMod p)ˣ →* (ZMod p)ˣ).range.index = k := by
  haveI : Fact p.Prime := ⟨hp⟩
  rw [IsCyclic.index_powMonoidHom_range, Nat.card_eq_fintype_card, ZMod.card_units,
    show p - 1 = k * ℓ ^ m by omega]
  exact Nat.gcd_mul_right_left (ℓ ^ m) k

theorem lemma_6_1_dvd [hpf : Fact p.Prime] (hℓ : ℓ.Prime) (hkℓ : Nat.Coprime k ℓ) (hm : 1 ≤ m)
    (hpe : p = k * ℓ ^ m + 1) {A B : ℕ} (hA : (A : ZMod p) ≠ 0) (hB : (B : ZMod p) ≠ 0)
    (hAB : (A : ZMod p) ≠ (B : ZMod p)) (hS : ∃ y : ZMod p, y ^ k = (A : ZMod p) / (B : ZMod p)) :
    (∀ n, p ∣ Phi ℓ (A ^ ℓ ^ n) (B ^ ℓ ^ n) ↔
      orderOf ((A : ZMod p) / (B : ZMod p)) = ℓ ^ (n + 1)) ∧
      ∃! n, p ∣ Phi ℓ (A ^ ℓ ^ n) (B ^ ℓ ^ n) := by
  have hp : p.Prime := hpf.out
  set θ : ZMod p := (A : ZMod p) / (B : ZMod p) with hθ
  have hθ0 : θ ≠ 0 := div_ne_zero hA hB
  have hθ1 : θ ≠ 1 := fun h => hAB (by rw [hθ, div_eq_one_iff_eq hB] at h; exact h)
  obtain ⟨e, he⟩ := (lemma_6_1_powers hℓ hkℓ hm hp hpe θ hθ0).mpr hS
  have he0 : e ≠ 0 := by
    rintro rfl; rw [pow_zero, orderOf_eq_one_iff] at he; exact hθ1 he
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
  have key : ∀ n, p ∣ Phi ℓ (A ^ ℓ ^ n) (B ^ ℓ ^ n) ↔ orderOf θ = ℓ ^ (n + 1) := by
    intro n
    rw [← ZMod.natCast_eq_zero_iff, Phi_cast]
    push_cast
    rw [geom_two_var _ _ (pow_ne_zero _ hB), mul_eq_zero, ← div_pow, ← hθ,
      geom_eq_zero_iff hℓ hℓp]
    simp only [pow_eq_zero_iff', hB, ne_eq, false_and, false_or]
    rw [he]
    rcases Nat.lt_or_ge n e with hne | hne
    · rw [orderOf_pow_of_dvd (pow_ne_zero _ hℓ.ne_zero) (he ▸ pow_dvd_pow ℓ hne.le), he,
        Nat.pow_div hne.le hℓ.pos]
      constructor
      · intro h
        have : e - n = 1 := by
          have := Nat.pow_right_injective hℓ.two_le (h.trans (pow_one ℓ).symm); exact this
        congr 1; omega
      · intro h
        have := Nat.pow_right_injective hℓ.two_le h
        rw [show e - n = 1 by omega, pow_one]
    · have h1 : θ ^ ℓ ^ n = 1 := by
        rw [← orderOf_dvd_iff_pow_eq_one, he]; exact pow_dvd_pow ℓ hne
      rw [h1, orderOf_one]
      constructor
      · intro h; exact absurd h hℓ.one_lt.ne
      · intro h; have := Nat.pow_right_injective hℓ.two_le h; omega
  refine ⟨key, e - 1, (key _).mpr (by rw [he]; congr 1; omega), fun n hn => ?_⟩
  have := (key n).mp hn
  rw [he] at this
  have := Nat.pow_right_injective hℓ.two_le this
  omega

end lemma71

end SPrimes
