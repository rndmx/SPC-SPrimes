import SPrimes.InfinityIndex
import SPrimes.RigidFamilies
import SPrimes.Pepin
import SPrimes.AroundProblemBasic

/-!
# Section 10 (paper v65): Examples 10.6 (`ex:eleven`) and 10.7 (`ex:six`)

* `iota_five`, `iota_ten`, `iota_eleven`: `ι(5) = 2`, `ι(10) = 2`, `ι(11) = 2`, `λ(10) = 4`.
* Example 10.6: `ex_eleven_*` for `h(n) = (2^{2^n}+9)^n`, `f = Φ_5(4^h)`.
* Example 10.7: `ex_six` (`ι(F_K) = 2^K` and `F_K ∣ 6^{2^{n}}+1` at `n = ι(F_K) - 1`),
  and `IsRigid.lt_iota_of_dvd` (a prime dividing a value at `n` of a rigid function has `n < ι(p)`).
* The remark after Proposition 10.11: `ex_eleven_mod_25` (`f(1) ≡ 21 (mod 25)`).
-/

namespace SPrimes

open SPCL ArithmeticFunction Filter

/-! ### Small indices -/

lemma maxv_le_one_of_squarefree {n : ℕ} (hn : n ≠ 0) (h : Squarefree n) : maxv n ≤ 1 :=
  maxv_le_iff.mpr ((Nat.squarefree_iff_factorization_le_one hn).mp h)

lemma one_le_iota {m : ℕ} (hm : 2 ≤ m) : 1 ≤ iota m := by
  obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
  have := le_iota (m := m) (by omega) 0 q
  have h2 : 1 ≤ m.factorization q := (hq.dvd_iff_one_le_factorization (by omega)).mp hqm
  simp only [lamIt_zero] at this; omega

theorem iota_five : iota 5 = 2 := by
  rw [iota_prime_eq (by norm_num), show (5 - 1 : ℕ) = 2 ^ 2 by norm_num, iota_two_pow]; rfl

theorem carmichael_ten : carmichael 10 = 4 := by
  rw [show (10 : ℕ) = Nat.lcm 2 5 by norm_num, carmichael_lcm, carmichael_prime Nat.prime_two,
    carmichael_prime (by norm_num)]
  norm_num

theorem iota_ten : iota 10 = 2 := by
  rw [iota_eq_max (by norm_num), carmichael_ten, show (4 : ℕ) = 2 ^ 2 by norm_num, iota_two_pow]
  have : maxv 10 ≤ 1 := maxv_le_one_of_squarefree (by norm_num) (by
    rw [show (10 : ℕ) = 2 * 5 by norm_num, Nat.squarefree_mul_iff]
    exact ⟨by norm_num, Irreducible.squarefree (Nat.prime_iff.mp Nat.prime_two).irreducible,
      Irreducible.squarefree (Nat.prime_iff.mp (by norm_num)).irreducible⟩)
  omega

/-- `ι(11) = 2`, coming from `λ(10) = 4` although `10 = 11 - 1` is squarefree. -/
theorem iota_eleven : iota 11 = 2 := by
  rw [iota_prime_eq (by norm_num), show (11 - 1 : ℕ) = 10 by norm_num, iota_ten]; rfl

/-! ### Example 10.6 -/

/-- `n ↦ (2^{2^n}+9)^n`. -/
def hEleven (n : ℕ+) : ℕ := (2 ^ 2 ^ (n : ℕ) + 9) ^ (n : ℕ)

lemma hEleven_isNatFn : IsNatFn hEleven :=
  ((IsNatFn.const' (by norm_num : 0 < 2)).pow ((IsNatFn.const' (by norm_num : 0 < 2)).pow IsNatFn.id')
    |>.add (IsNatFn.const' (by norm_num : 0 < 9))).pow IsNatFn.id'

/-- `h` as a natural function. -/
def hE : ℕ+ → ℕ+ := pf hEleven

lemma hE_isNatural : IsNatural hE := hEleven_isNatFn.isNatural_pf

lemma hE_val (n : ℕ+) : (hE n : ℕ) = (2 ^ 2 ^ (n : ℕ) + 9) ^ (n : ℕ) :=
  pf_val (fun n => hEleven_isNatFn.pos n) n

/-- `f = Φ_5(4^h)`. -/
def fEleven : ℕ+ → ℕ := phiFn 5 (fun _ => 4) (fun _ => 1) hE

lemma five_dvd_base {n : ℕ} (hn : 2 ≤ n) : 5 ∣ 2 ^ 2 ^ n + 9 := by
  have h16 : 2 ^ 2 ^ n = 16 ^ 2 ^ (n - 2) := by
    rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul]
    congr 1
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
  have : 16 ^ 2 ^ (n - 2) ≡ 1 [MOD 5] := by
    have := (show 16 ≡ 1 [MOD 5] by decide).pow (2 ^ (n - 2)); rwa [one_pow] at this
  rw [h16]
  exact (Nat.modEq_zero_iff_dvd).mp ((this.add_right 9).trans (by decide))

/-- Example 10.6: `v_5(h(n)) ≥ n` for `n ≥ 2`. -/
theorem ex_eleven_v5 (n : ℕ+) (hn : 2 ≤ (n : ℕ)) : (n : ℕ) ≤ (hE n : ℕ).factorization 5 := by
  rw [hE_val, Nat.factorization_pow]
  have h1 : 1 ≤ (2 ^ 2 ^ (n : ℕ) + 9).factorization 5 :=
    ((by norm_num : (5 : ℕ).Prime).dvd_iff_one_le_factorization (by positivity)).mp (five_dvd_base hn)
  simp only [Finsupp.smul_apply, smul_eq_mul]
  nlinarith

theorem ex_eleven_tendsto : Tendsto (fun n => (hE n : ℕ).factorization 5) atTop atTop := by
  rw [tendsto_atTop]
  intro b
  filter_upwards [eventually_ge_atTop (⟨b + 2, by omega⟩ : ℕ+)] with n hn
  have : b + 2 ≤ (n : ℕ) := hn
  have := ex_eleven_v5 n (by omega)
  omega

/-- Example 10.6: `h(n)` is odd, so `4^{h(n)} ≡ -1 (mod 5)` and `5 ∤ f(n)`. -/
theorem ex_eleven_not_dvd (n : ℕ+) : ¬ 5 ∣ fEleven n := by
  have hodd : Odd (hE n : ℕ) := by
    rw [hE_val]; apply Odd.pow
    exact Even.add_odd ((Nat.even_pow.mpr ⟨even_two, by positivity⟩)) (by decide)
  obtain ⟨j, hj⟩ := hodd
  unfold fEleven phiFn
  rw [r_dvd_Phi_iff (by norm_num)]
  show ¬ 4 ^ (hE n : ℕ) ≡ 1 ^ (hE n : ℕ) [MOD 5]
  rw [one_pow, hj, pow_succ, pow_mul]
  intro h
  have h16 : (4 ^ 2) ^ j ≡ 1 [MOD 5] := by
    have := (show 4 ^ 2 ≡ 1 [MOD 5] by decide).pow j; rwa [one_pow] at this
  have := (h16.mul_right 4).symm.trans h
  simp [Nat.ModEq] at this

/-- Example 10.6: `f = Φ_5(4^h)` is rigid (Theorem 5.1(iii)). -/
theorem ex_eleven_rigid : IsRigid (pf fEleven) :=
  phiFn_isRigid (by norm_num) (IsNatural.const 4) (IsNatural.const 1) hE_isNatural
    (fun _ => by norm_num) ex_eleven_tendsto (Eventually.of_forall ex_eleven_not_dvd)

lemma hE_one : (hE 1 : ℕ) = 13 := by rw [hE_val]; norm_num

/-- Example 10.6: `11 ∣ f(1) = Φ_5(4^{13})`. -/
theorem ex_eleven_eleven_dvd : 11 ∣ fEleven 1 := by
  unfold fEleven phiFn
  rw [hE_one]
  simp only [PNat.val_ofNat, Phi, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

/-- Example 10.6: `4^{13} ≡ 9 (mod 11)` has order `5`. -/
theorem ex_eleven_order : 4 ^ 13 % 11 = 9 ∧ orderOf (9 : ZMod 11) = 5 := by
  refine ⟨by norm_num, ?_⟩
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  apply orderOf_eq_prime
  · decide
  · decide

/-- Example 10.6: `h(1) = 13` has `v_5 = 0 < 1`, while `ι(5) = 2`: the condition `n ≥ ι(r)` of
Corollary 10.5 cannot be dropped. -/
theorem ex_eleven_gap_sharp : (hE 1 : ℕ).factorization 5 < 1 ∧ (1 : ℕ) < iota 5 := by
  rw [hE_one, iota_five]
  refine ⟨?_, by norm_num⟩
  rw [Nat.factorization_eq_zero_of_not_dvd (by norm_num)]; norm_num

/-- Remark after Proposition 10.11: `f(1) ≡ 21 (mod 25)` for `f = Φ_5(4^h)`, so the condition
`n ≥ ι(r)` of Proposition 10.11(a) cannot be dropped. -/
theorem ex_eleven_mod_25 : fEleven 1 ≡ 21 [MOD 25] := by
  unfold fEleven phiFn
  rw [hE_one]
  simp only [Phi, Finset.sum_range_succ, Finset.sum_range_zero]
  decide

/-! ### Example 10.7 -/

/-- A prime dividing the value at `n ≥ ι(p)` of a natural function divides infinitely many values
(Theorem 10.3); so for a rigid function, `p ∣ f(n)` forces `n < ι(p)`. -/
theorem IsRigid.lt_iota_of_dvd {f : ℕ+ → ℕ+} (hr : IsRigid f) {p : ℕ} (hp : p.Prime) {n : ℕ+}
    (hpn : p ∣ (f n : ℕ)) : (n : ℕ) < iota p := by
  by_contra hle
  push Not at hle
  apply (hr.2.2 p hp).not_infinite
  refine infinite_of_progression (S := {n : ℕ+ | p ∣ (f n : ℕ)}) (N := n) (T := period p)
    (period_pos hp.pos) (fun k => ?_)
  show p ∣ (f _ : ℕ)
  have := thm_index hr.1 hp.pos (n := ⟨n + k * period p, by have := n.pos; omega⟩) (n' := n)
    (by show iota p ≤ (n : ℕ) + k * period p; omega) hle
    (by show (n : ℕ) + k * period p ≡ n [MOD period p]; simp [Nat.ModEq])
  exact (this.dvd_iff (dvd_refl p)).mpr hpn

/-- Example 10.7: for `K ≥ 2` with `F_K` prime, `ι(F_K) = 2^K`, and `F_K` divides the value
`6^{2^n} + 1` at `n = 2^K - 1 = ι(F_K) - 1` of the rigid function `6^{2^n} + 1`. -/
theorem ex_six {K : ℕ} (hK : 2 ≤ K) (hF : (2 ^ 2 ^ K + 1).Prime) :
    iota (2 ^ 2 ^ K + 1) = 2 ^ K ∧ 2 ^ K - 1 = iota (2 ^ 2 ^ K + 1) - 1 ∧
      2 ^ 2 ^ K + 1 ∣ 6 ^ 2 ^ (2 ^ K - 1) + 1 := by
  have hF2 : 2 ^ 2 ^ K + 1 ≠ 2 := fermat_ne_two K
  have hι : iota (2 ^ 2 ^ K + 1) = 2 ^ K := by
    have := (two_pow_iota_prime_eq_iff_fermat hF hF2).mpr ⟨K, rfl⟩
    rw [Nat.add_sub_cancel] at this
    exact Nat.pow_right_injective le_rfl this
  refine ⟨hι, by rw [hι], ?_⟩
  haveI : Fact (2 ^ 2 ^ K + 1).Prime := ⟨hF⟩
  have hleg : legendreSym (2 ^ 2 ^ K + 1) (2 * 3) = -1 := by
    rw [legendreSym.mul, legendre_two_fermat hK, legendre_three_fermat hK]; norm_num
  have h := legendreSym.eq_pow (2 ^ 2 ^ K + 1) (2 * 3)
  rw [hleg, fermat_div_two K (by omega)] at h
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast at h ⊢
  rw [← h]; ring

end SPrimes

#print axioms SPrimes.iota_five
#print axioms SPrimes.iota_eleven
#print axioms SPrimes.carmichael_ten
#print axioms SPrimes.ex_eleven_v5
#print axioms SPrimes.ex_eleven_not_dvd
#print axioms SPrimes.ex_eleven_rigid
#print axioms SPrimes.ex_eleven_eleven_dvd
#print axioms SPrimes.ex_eleven_order
#print axioms SPrimes.ex_eleven_gap_sharp
#print axioms SPrimes.ex_eleven_mod_25
#print axioms SPrimes.IsRigid.lt_iota_of_dvd
#print axioms SPrimes.ex_six
