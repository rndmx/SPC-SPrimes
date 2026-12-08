import SPrimes.Table1
import SPrimes.DivisorForms

/-!
# Section 7: primality of the divisors `D` of Tables 1 and 2, and the values below the searches

* The criterion of Section 7 (`D` has the form `k·M + 1`, all prime factors of `D` are `≡ 1 mod M`,
  and `D < (M+1)^2`): `prime_of_factors_modEq`; its two instances
  `prime_of_dvd_two_tower` (`D = k·2^{n+1}+1` dividing `X^{2^n}+Y^{2^n}`, `gcd(X,Y) = 1`) and
  `prime_of_dvd_phi` (`D = 2k·r^{n+1}+1` dividing `Φ_r(b^{r^n})`).
* Table 2 (`tab:small`): every `D` is prime: `table2_u_prime`, ..., `table2_p52_prime`.
* Table 1 (`tab:large`): every `D` is prime as soon as it divides the stated value
  (`table1_*_prime`); for `Φ_5(2^{5^n})`, `n = 1145`, the divisibility is kernel-checked and the
  primality is unconditional (`table1_phi5_1145_prime`).
* The values below the start of each search: `below_*`.
-/

namespace SPrimes

open Finset

/-- The criterion of Section 7. -/
theorem prime_of_factors_modEq {D M : ℕ} (hM : 1 ≤ M) (hD1 : M < D) (hD : D < (M + 1) ^ 2)
    (h : ∀ q, q.Prime → q ∣ D → q ≡ 1 [MOD M]) : D.Prime := by
  by_contra hnp
  have hD0 : 0 < D := by omega
  set q := D.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hqD : q ∣ D := Nat.minFac_dvd D
  have hsq : q ^ 2 ≤ D := Nat.minFac_sq_le_self hD0 hnp
  have hMq : M ∣ q - 1 := (Nat.modEq_iff_dvd' hq.one_le).mp (h q hq hqD).symm
  have hq1 : M + 1 ≤ q := by
    have := Nat.le_of_dvd (by have := hq.two_le; omega) hMq
    omega
  have : (M + 1) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hq1 2
  omega

lemma lt_sq_of_lt {k M : ℕ} (hM : 1 ≤ M) (hk : k < M + 2) : k * M + 1 < (M + 1) ^ 2 := by
  have h1 : k * M ≤ (M + 1) * M := Nat.mul_le_mul_right M (by omega)
  have h2 : (M + 1) ^ 2 = (M + 1) * M + (M + 1) := by rw [sq, Nat.mul_succ]
  omega

/-- Instance for `X^{2^n} + Y^{2^n}`, `D = k·2^{n+1} + 1`. -/
theorem prime_of_dvd_two_tower {X Y n k : ℕ} (hcop : Nat.Coprime X Y) (hk1 : 1 ≤ k)
    (hk : k < 2 ^ (n + 1) + 2) (hD : k * 2 ^ (n + 1) + 1 ∣ X ^ 2 ^ n + Y ^ 2 ^ n) :
    (k * 2 ^ (n + 1) + 1).Prime := by
  have hM : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
  refine prime_of_factors_modEq hM (by nlinarith) (lt_sq_of_lt hM hk) fun q hq hqD => ?_
  have hq2 : q ≠ 2 := by
    rintro rfl
    have h2 : 2 ∣ k * 2 ^ (n + 1) := Dvd.dvd.mul_left (dvd_pow_self 2 (by omega)) k
    omega
  exact prime_dvd_two_tower hcop hq hq2 (hqD.trans hD)

/-- Instance for `X^{2^n} + 1`. -/
theorem prime_of_dvd_two_tower_one {X n k : ℕ} (hk1 : 1 ≤ k) (hk : k < 2 ^ (n + 1) + 2)
    (hD : k * 2 ^ (n + 1) + 1 ∣ X ^ 2 ^ n + 1) : (k * 2 ^ (n + 1) + 1).Prime :=
  prime_of_dvd_two_tower (Y := 1) (Nat.coprime_one_right X) hk1 hk (by rwa [one_pow])

/-- Instance for `Φ_r(b^{r^n})`, `r` an odd prime, `D = 2k·r^{n+1} + 1`. -/
theorem prime_of_dvd_phi {r b n k : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hk1 : 1 ≤ k)
    (hk : k < 2 * r ^ (n + 1) + 2) (hD : 2 * k * r ^ (n + 1) + 1 ∣ Phi r (b ^ r ^ n) 1) :
    (2 * k * r ^ (n + 1) + 1).Prime := by
  have hM : 1 ≤ 2 * r ^ (n + 1) := by have := pow_pos hr.pos (n + 1); omega
  have he : 2 * k * r ^ (n + 1) + 1 = k * (2 * r ^ (n + 1)) + 1 := by ring
  rw [he] at hD ⊢
  refine prime_of_factors_modEq hM (by nlinarith) (lt_sq_of_lt hM hk) fun q hq hqD => ?_
  have hqr : q ≠ r := by
    rintro rfl
    have h2 : q ∣ k * (2 * q ^ (n + 1)) :=
      Dvd.dvd.mul_left (Dvd.dvd.mul_left (dvd_pow_self q (by omega)) 2) k
    have := (Nat.dvd_add_right h2).mp hqD
    exact hq.one_lt.ne' (Nat.dvd_one.mp this)
  exact prime_dvd_phi_odd hr hr2 hq hqr (hqD.trans hD)

/-- Variant with `D = c·2^N + 1`, `N = (n+1) + a`, `k = c·2^a`. -/
theorem prime_of_dvd_two_tower' {X Y n k c a N : ℕ} (hcop : Nat.Coprime X Y) (hN : N = n + 1 + a)
    (hck : c * 2 ^ a = k) (hk1 : 1 ≤ k) (hk : k < 2 ^ (n + 1) + 2)
    (hD : c * 2 ^ N + 1 ∣ X ^ 2 ^ n + Y ^ 2 ^ n) : (c * 2 ^ N + 1).Prime := by
  have e : c * 2 ^ N = k * 2 ^ (n + 1) := by rw [hN, pow_add, ← hck]; ring
  rw [e] at hD ⊢
  exact prime_of_dvd_two_tower hcop hk1 hk hD

theorem prime_of_dvd_two_tower_one' {X n k c a N : ℕ} (hN : N = n + 1 + a)
    (hck : c * 2 ^ a = k) (hk1 : 1 ≤ k) (hk : k < 2 ^ (n + 1) + 2)
    (hD : c * 2 ^ N + 1 ∣ X ^ 2 ^ n + 1) : (c * 2 ^ N + 1).Prime :=
  prime_of_dvd_two_tower' (Y := 1) (Nat.coprime_one_right X) hN hck hk1 hk (by rwa [one_pow])

/-- Variant with `D = c·r^N + 1`, `N = (n+1) + a`, `c·r^a = 2k`. -/
theorem prime_of_dvd_phi' {r b n k c a N : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hN : N = n + 1 + a)
    (hck : c * r ^ a = 2 * k) (hk1 : 1 ≤ k) (hk : k < 2 * r ^ (n + 1) + 2)
    (hD : c * r ^ N + 1 ∣ Phi r (b ^ r ^ n) 1) : (c * r ^ N + 1).Prime := by
  have e : c * r ^ N = 2 * k * r ^ (n + 1) := by rw [hN, pow_add, ← hck]; ring
  rw [e] at hD ⊢
  exact prime_of_dvd_phi hr hr2 hk1 hk hD

/-! ### Table 2: every divisor is prime -/

theorem table2_u_prime : ∀ n k : ℕ, (n, k) ∈ list_u → (k * 2 ^ (n + 1) + 1).Prime := by
  have hb : list_u.all (fun e => decide (1 ≤ e.2 ∧ e.2 < 2 ^ (e.1 + 1) + 2)) = true := by
    decide +kernel
  intro n k he
  have h := List.all_eq_true.mp hb (n, k) he
  simp only [decide_eq_true_eq] at h
  exact prime_of_dvd_two_tower_one h.1 h.2 (table2_u n k he).1

theorem table2_v_prime : ∀ n k : ℕ, (n, k) ∈ list_v → (k * 2 ^ (n + 1) + 1).Prime := by
  have hb : list_v.all (fun e => decide (1 ≤ e.2 ∧ e.2 < 2 ^ (e.1 + 1) + 2)) = true := by
    decide +kernel
  intro n k he
  have h := List.all_eq_true.mp hb (n, k) he
  simp only [decide_eq_true_eq] at h
  exact prime_of_dvd_two_tower_one h.1 h.2 (table2_v n k he).1

theorem table2_w_prime : ∀ n k : ℕ, (n, k) ∈ list_w → (k * 2 ^ (n + 1) + 1).Prime := by
  have hb : list_w.all (fun e => decide (1 ≤ e.2 ∧ e.2 < 2 ^ (e.1 + 1) + 2)) = true := by
    decide +kernel
  intro n k he
  have h := List.all_eq_true.mp hb (n, k) he
  simp only [decide_eq_true_eq] at h
  have hcop : Nat.Coprime n (n + 1) := by simp
  exact prime_of_dvd_two_tower hcop h.1 h.2 (table2_w n k he).1

theorem table2_h_prime : ∀ n k : ℕ, (n, k) ∈ list_h → (k * 2 ^ (n + 1) + 1).Prime := by
  have hb : list_h.all (fun e => decide (1 ≤ e.2 ∧ e.2 < 2 ^ (e.1 + 1) + 2)) = true := by
    decide +kernel
  intro n k he
  have h := List.all_eq_true.mp hb (n, k) he
  simp only [decide_eq_true_eq] at h
  exact prime_of_dvd_two_tower_one h.1 h.2 (table2_h n k he).1

theorem table2_gf6_prime : ∀ n k : ℕ, (n, k) ∈ list_gf6 → (k * 2 ^ (n + 1) + 1).Prime := by
  have hb : list_gf6.all (fun e => decide (1 ≤ e.2 ∧ e.2 < 2 ^ (e.1 + 1) + 2)) = true := by
    decide +kernel
  intro n k he
  have h := List.all_eq_true.mp hb (n, k) he
  simp only [decide_eq_true_eq] at h
  exact prime_of_dvd_two_tower_one h.1 h.2 (table2_gf6 n k he).1

theorem table2_s23_prime : ∀ n k : ℕ, (n, k) ∈ list_s23 → (k * 2 ^ (n + 1) + 1).Prime := by
  have hb : list_s23.all (fun e => decide (1 ≤ e.2 ∧ e.2 < 2 ^ (e.1 + 1) + 2)) = true := by
    decide +kernel
  intro n k he
  have h := List.all_eq_true.mp hb (n, k) he
  simp only [decide_eq_true_eq] at h
  exact prime_of_dvd_two_tower (by norm_num) h.1 h.2 (table2_s23 n k he).1

theorem table2_p32_prime : ∀ n k : ℕ, (n, k) ∈ list_p32 → (2 * k * 3 ^ (n + 1) + 1).Prime := by
  have hb : list_p32.all (fun e => decide (1 ≤ e.2 ∧ e.2 < 2 * 3 ^ (e.1 + 1) + 2)) = true := by
    decide +kernel
  intro n k he
  have h := List.all_eq_true.mp hb (n, k) he
  simp only [decide_eq_true_eq] at h
  exact prime_of_dvd_phi Nat.prime_three (by norm_num) h.1 h.2 (table2_p32 n k he).1

theorem table2_p33_prime : ∀ n k : ℕ, (n, k) ∈ list_p33 → (2 * k * 3 ^ (n + 1) + 1).Prime := by
  have hb : list_p33.all (fun e => decide (1 ≤ e.2 ∧ e.2 < 2 * 3 ^ (e.1 + 1) + 2)) = true := by
    decide +kernel
  intro n k he
  have h := List.all_eq_true.mp hb (n, k) he
  simp only [decide_eq_true_eq] at h
  exact prime_of_dvd_phi Nat.prime_three (by norm_num) h.1 h.2 (table2_p33 n k he).1

theorem table2_p52_prime : ∀ n k : ℕ, (n, k) ∈ list_p52 → (2 * k * 5 ^ (n + 1) + 1).Prime := by
  have hb : list_p52.all (fun e => decide (1 ≤ e.2 ∧ e.2 < 2 * 5 ^ (e.1 + 1) + 2)) = true := by
    decide +kernel
  intro n k he
  have h := List.all_eq_true.mp hb (n, k) he
  simp only [decide_eq_true_eq] at h
  exact prime_of_dvd_phi (by norm_num) (by norm_num) h.1 h.2 (table2_p52 n k he).1

/-! ### Table 1: every divisor is prime (given the divisibility of the table) -/

lemma lt_two_pow_of_le {k n m : ℕ} (hm : m ≤ n + 1) (hk : k ≤ 2 ^ m) : k < 2 ^ (n + 1) + 2 := by
  have : 2 ^ m ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) hm
  omega

lemma coprime_succ (n : ℕ) : Nat.Coprime n (n + 1) := by simp

theorem table1_u_prime (h : 3 * 2 ^ 709968 + 1 ∣ (4 * 709967 + 2) ^ 2 ^ 709967 + 1) :
    (3 * 2 ^ 709968 + 1).Prime := by
  rw [show (709968 : ℕ) = 709967 + 1 from rfl] at h ⊢
  exact prime_of_dvd_two_tower_one (by norm_num) (lt_two_pow_of_le (m := 2) (by norm_num)
    (by norm_num)) h

theorem table1_v_prime
    (h : 5 * 2 ^ 240937 + 1 ∣ (240936 ^ 2 + 240936) ^ 2 ^ 240936 + 1) :
    (5 * 2 ^ 240937 + 1).Prime := by
  rw [show (240937 : ℕ) = 240936 + 1 from rfl] at h ⊢
  exact prime_of_dvd_two_tower_one (by norm_num) (lt_two_pow_of_le (m := 3) (by norm_num)
    (by norm_num)) h

theorem table1_w_prime
    (h : 9 * 2 ^ 384990 + 1 ∣ 384989 ^ 2 ^ 384989 + (384989 + 1) ^ 2 ^ 384989) :
    (9 * 2 ^ 384990 + 1).Prime := by
  rw [show (384990 : ℕ) = 384989 + 1 from rfl] at h ⊢
  exact prime_of_dvd_two_tower (coprime_succ 384989) (by norm_num)
    (lt_two_pow_of_le (m := 4) (by norm_num) (by norm_num)) h

theorem table1_h_304606_prime
    (h : 9 * 2 ^ 304607 + 1 ∣ (2 + 2 ^ 304606) ^ 2 ^ 304606 + 1) :
    (9 * 2 ^ 304607 + 1).Prime := by
  rw [show (304607 : ℕ) = 304606 + 1 from rfl] at h ⊢
  exact prime_of_dvd_two_tower_one (by norm_num) (lt_two_pow_of_le (m := 4) (by norm_num)
    (by norm_num)) h

theorem table1_h_55181_prime
    (h : 3 * 2 ^ 55182 + 1 ∣ (2 + 2 ^ 55181) ^ 2 ^ 55181 + 1) :
    (3 * 2 ^ 55182 + 1).Prime := by
  rw [show (55182 : ℕ) = 55181 + 1 from rfl] at h ⊢
  exact prime_of_dvd_two_tower_one (by norm_num) (lt_two_pow_of_le (m := 2) (by norm_num)
    (by norm_num)) h

theorem table1_gf6_382443_prime (h : 3 * 2 ^ 382449 + 1 ∣ 6 ^ 2 ^ 382443 + 1) :
    (3 * 2 ^ 382449 + 1).Prime := by
  exact prime_of_dvd_two_tower_one' (n := 382443) (a := 5) (k := 96) rfl (by norm_num)
    (by norm_num) (lt_two_pow_of_le (m := 7) (by norm_num) (by norm_num)) h

theorem table1_gf6_304604_prime (h : 9 * 2 ^ 304607 + 1 ∣ 6 ^ 2 ^ 304604 + 1) :
    (9 * 2 ^ 304607 + 1).Prime := by
  exact prime_of_dvd_two_tower_one' (n := 304604) (a := 2) (k := 36) rfl (by norm_num)
    (by norm_num) (lt_two_pow_of_le (m := 6) (by norm_num) (by norm_num)) h

theorem table1_gf6_67941_prime (h : 9 * 2 ^ 67943 + 1 ∣ 6 ^ 2 ^ 67941 + 1) :
    (9 * 2 ^ 67943 + 1).Prime := by
  exact prime_of_dvd_two_tower_one' (n := 67941) (a := 1) (k := 18) rfl (by norm_num)
    (by norm_num) (lt_two_pow_of_le (m := 5) (by norm_num) (by norm_num)) h

theorem table1_s23_382446_prime (h : 3 * 2 ^ 382449 + 1 ∣ 2 ^ 2 ^ 382446 + 3 ^ 2 ^ 382446) :
    (3 * 2 ^ 382449 + 1).Prime := by
  exact prime_of_dvd_two_tower' (n := 382446) (a := 2) (k := 12) (by norm_num) rfl (by norm_num)
    (by norm_num) (lt_two_pow_of_le (m := 4) (by norm_num) (by norm_num)) h

theorem table1_s23_362762_prime (h : 3 * 2 ^ 362765 + 1 ∣ 2 ^ 2 ^ 362762 + 3 ^ 2 ^ 362762) :
    (3 * 2 ^ 362765 + 1).Prime := by
  exact prime_of_dvd_two_tower' (n := 362762) (a := 2) (k := 12) (by norm_num) rfl (by norm_num)
    (by norm_num) (lt_two_pow_of_le (m := 4) (by norm_num) (by norm_num)) h

lemma lt_two_mul_pow {k r N m : ℕ} (hr : 1 ≤ r) (hm : m ≤ N) (hk : k ≤ 2 * r ^ m) :
    k < 2 * r ^ N + 2 := by
  have : r ^ m ≤ r ^ N := Nat.pow_le_pow_right hr hm
  omega

theorem table1_p32_prime (h : 2 * 3 ^ 152529 + 1 ∣ Phi 3 (2 ^ 3 ^ 152527) 1) :
    (2 * 3 ^ 152529 + 1).Prime := by
  exact prime_of_dvd_phi' (n := 152527) (a := 1) (k := 3) Nat.prime_three (by norm_num) rfl
    (by norm_num) (by norm_num) (lt_two_mul_pow (m := 1) (by norm_num) (by norm_num)
    (by norm_num)) h

theorem table1_p33_prime (h : 4 * 3 ^ 233583 + 1 ∣ Phi 3 (3 ^ 3 ^ 233581) 1) :
    (4 * 3 ^ 233583 + 1).Prime := by
  exact prime_of_dvd_phi' (n := 233581) (a := 1) (k := 6) Nat.prime_three (by norm_num) rfl
    (by norm_num) (by norm_num) (lt_two_mul_pow (m := 1) (by norm_num) (by norm_num)
    (by norm_num)) h

/-- The divisor `928·5^{1146}+1` of `Φ_5(2^{5^{1145}})` is prime (unconditionally: the
divisibility is kernel-checked in `table1_phi5_1145`). -/
theorem table1_phi5_1145_prime : (928 * 5 ^ 1146 + 1).Prime := by
  rw [show (1146 : ℕ) = 1145 + 1 from rfl, show (928 : ℕ) = 2 * 464 from rfl]
  exact prime_of_dvd_phi (by norm_num) (by norm_num) (by norm_num)
    (lt_two_mul_pow (m := 4) (by norm_num) (by norm_num) (by norm_num)) table1_phi5_1145.1

/-! ### Values below the start of each search -/

lemma not_prime_of_mod {d N : ℕ} (h2 : 2 ≤ d) (hlt : d < N) (h : N % d = 0) : ¬ N.Prime :=
  Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero h) h2 hlt

lemma Phi_three_eq (X : ℕ) : Phi 3 X 1 = 1 + X + X ^ 2 := by
  simp [Phi, Finset.sum_range_succ]

lemma Phi_five_eq (X : ℕ) : Phi 5 X 1 = 1 + X + X ^ 2 + X ^ 3 + X ^ 4 := by
  simp [Phi, Finset.sum_range_succ]

/-- `u(n) = (4n+2)^{2^n}+1`: `u(1)` prime, `u(2), u(3), u(4)` composite. -/
theorem below_u : ((4 * 1 + 2) ^ 2 ^ 1 + 1).Prime ∧ ¬ ((4 * 2 + 2) ^ 2 ^ 2 + 1).Prime ∧
    ¬ ((4 * 3 + 2) ^ 2 ^ 3 + 1).Prime ∧ ¬ ((4 * 4 + 2) ^ 2 ^ 4 + 1).Prime :=
  ⟨by norm_num, not_prime_of_mod (d := 73) (by norm_num) (by norm_num) (by norm_num),
    not_prime_of_mod (d := 17) (by norm_num) (by norm_num) (by norm_num),
    not_prime_of_mod (d := 3930785153) (by norm_num) (by norm_num) (by norm_num)⟩

/-- `v(n) = (n^2+n)^{2^n}+1`: `v(1), v(2)` prime, `v(3), v(4)` composite. -/
theorem below_v : ((1 ^ 2 + 1) ^ 2 ^ 1 + 1).Prime ∧ ((2 ^ 2 + 2) ^ 2 ^ 2 + 1).Prime ∧
    ¬ ((3 ^ 2 + 3) ^ 2 ^ 3 + 1).Prime ∧ ¬ ((4 ^ 2 + 4) ^ 2 ^ 4 + 1).Prime :=
  ⟨by norm_num, by norm_num, not_prime_of_mod (d := 17) (by norm_num) (by norm_num) (by norm_num),
    not_prime_of_mod (d := 97) (by norm_num) (by norm_num) (by norm_num)⟩

/-- `w(n) = n^{2^n}+(n+1)^{2^n}`: `w(1), w(2)` prime, `w(3), w(4)` composite. -/
theorem below_w : (1 ^ 2 ^ 1 + 2 ^ 2 ^ 1).Prime ∧ (2 ^ 2 ^ 2 + 3 ^ 2 ^ 2).Prime ∧
    ¬ (3 ^ 2 ^ 3 + 4 ^ 2 ^ 3).Prime ∧ ¬ (4 ^ 2 ^ 4 + 5 ^ 2 ^ 4).Prime :=
  ⟨by norm_num, by norm_num, not_prime_of_mod (d := 17) (by norm_num) (by norm_num) (by norm_num),
    not_prime_of_mod (d := 4801) (by norm_num) (by norm_num) (by norm_num)⟩

/-- `h_1(n) = (2+2^n)^{2^n}+1`: `h_1(1), h_1(2)` prime, `h_1(3), h_1(4)` composite. -/
theorem below_h : ((2 + 2 ^ 1) ^ 2 ^ 1 + 1).Prime ∧ ((2 + 2 ^ 2) ^ 2 ^ 2 + 1).Prime ∧
    ¬ ((2 + 2 ^ 3) ^ 2 ^ 3 + 1).Prime ∧ ¬ ((2 + 2 ^ 4) ^ 2 ^ 4 + 1).Prime :=
  ⟨by norm_num, by norm_num, not_prime_of_mod (d := 17) (by norm_num) (by norm_num) (by norm_num),
    not_prime_of_mod (d := 3930785153) (by norm_num) (by norm_num) (by norm_num)⟩

/-- `6^{2^n}+1`: prime for `n = 1, 2`, composite for `n = 3, 4`. -/
theorem below_gf6 : (6 ^ 2 ^ 1 + 1).Prime ∧ (6 ^ 2 ^ 2 + 1).Prime ∧
    ¬ (6 ^ 2 ^ 3 + 1).Prime ∧ ¬ (6 ^ 2 ^ 4 + 1).Prime :=
  ⟨by norm_num, by norm_num, not_prime_of_mod (d := 17) (by norm_num) (by norm_num) (by norm_num),
    not_prime_of_mod (d := 353) (by norm_num) (by norm_num) (by norm_num)⟩

/-- `2^{2^n}+3^{2^n}`: prime for `n = 1, 2`, composite for `n = 3, 4`. -/
theorem below_s23 : (2 ^ 2 ^ 1 + 3 ^ 2 ^ 1).Prime ∧ (2 ^ 2 ^ 2 + 3 ^ 2 ^ 2).Prime ∧
    ¬ (2 ^ 2 ^ 3 + 3 ^ 2 ^ 3).Prime ∧ ¬ (2 ^ 2 ^ 4 + 3 ^ 2 ^ 4).Prime :=
  ⟨by norm_num, by norm_num, not_prime_of_mod (d := 17) (by norm_num) (by norm_num) (by norm_num),
    not_prime_of_mod (d := 3041) (by norm_num) (by norm_num) (by norm_num)⟩

/-- `Φ_3(2^{3^n})`: prime for `n = 1, 2`. -/
theorem below_p32 : (Phi 3 (2 ^ 3 ^ 1) 1).Prime ∧ (Phi 3 (2 ^ 3 ^ 2) 1).Prime := by
  rw [Phi_three_eq, Phi_three_eq]; constructor <;> norm_num

/-- `Φ_3(3^{3^n})`: `Φ_3(3^3) = 757` is prime; `Φ_3(3^9) = 109·433·8209` is composite, with
`109 = 2·2·3^3+1`. -/
theorem below_p33 : Phi 3 (3 ^ 3 ^ 1) 1 = 757 ∧ (757 : ℕ).Prime ∧
    Phi 3 (3 ^ 3 ^ 2) 1 = 109 * 433 * 8209 ∧ ¬ (Phi 3 (3 ^ 3 ^ 2) 1).Prime ∧
    (109 : ℕ) = 2 * 2 * 3 ^ 3 + 1 ∧ (109 : ℕ).Prime ∧ (433 : ℕ).Prime ∧ (8209 : ℕ).Prime := by
  rw [Phi_three_eq, Phi_three_eq]
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, by norm_num, by norm_num, by norm_num,
    by norm_num⟩
  exact not_prime_of_mod (d := 109) (by norm_num) (by norm_num) (by norm_num)

/-- `Φ_5(2^{5^n})`: `Φ_5(2^5) = 601·1801` is composite, with `601 = 2·12·5^2+1`. -/
theorem below_p52 : Phi 5 (2 ^ 5 ^ 1) 1 = 601 * 1801 ∧ ¬ (Phi 5 (2 ^ 5 ^ 1) 1).Prime ∧
    (601 : ℕ) = 2 * 12 * 5 ^ 2 + 1 ∧ (601 : ℕ).Prime ∧ (1801 : ℕ).Prime := by
  rw [Phi_five_eq]
  refine ⟨by norm_num, ?_, by norm_num, by norm_num, by norm_num⟩
  exact not_prime_of_mod (d := 601) (by norm_num) (by norm_num) (by norm_num)

#print axioms prime_of_factors_modEq
#print axioms prime_of_dvd_two_tower
#print axioms prime_of_dvd_phi
#print axioms table2_u_prime
#print axioms table2_v_prime
#print axioms table2_w_prime
#print axioms table2_h_prime
#print axioms table2_gf6_prime
#print axioms table2_s23_prime
#print axioms table2_p32_prime
#print axioms table2_p33_prime
#print axioms table2_p52_prime
#print axioms table1_u_prime
#print axioms table1_v_prime
#print axioms table1_w_prime
#print axioms table1_h_304606_prime
#print axioms table1_h_55181_prime
#print axioms table1_gf6_382443_prime
#print axioms table1_gf6_304604_prime
#print axioms table1_gf6_67941_prime
#print axioms table1_s23_382446_prime
#print axioms table1_s23_362762_prime
#print axioms table1_p32_prime
#print axioms table1_p33_prime
#print axioms table1_phi5_1145_prime
#print axioms below_u
#print axioms below_v
#print axioms below_w
#print axioms below_h
#print axioms below_gf6
#print axioms below_s23
#print axioms below_p32
#print axioms below_p33
#print axioms below_p52

end SPrimes
