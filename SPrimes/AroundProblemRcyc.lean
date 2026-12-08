import SPrimes.AroundProblemR

/-!
# Proposition 13.2 (`prop:Rcyc`) and its consequences (paper v44, Section 13)

`f(n) = Φ_d(b ^ (r ^ n))`, `r` prime, `b ≥ 2`, `d ≥ 2`, `r ∣ d`, `d = r ^ a d'` with `r ∤ d'`;
here `a = d.factorization r` and `d' = ordCompl[r] d`. `ω = omega r b ∈ ℤ_[r]`.

* `prop_Rcyc_a`: every prime `p ≠ r` dividing `f(n)` satisfies `p ≡ 1 (mod r ^ (n + a))`.
* `prop_Rcyc_b_one`, `prop_Rcyc_b_dvd`: part (b).
* `prop_Rcyc_c`, `prop_Rcyc_c_dvd`: part (c).
* `cyclotomic_prime_pow_eval`: `Φ_{r^k}(b^{r^n}) = Φ_r(b^{r^{n+k-1}})`.
* `phi6_three_isRigidMap`: `Φ_6(3^{2^n}) = 9^{2^n} - 3^{2^n} + 1` is rigid.
* `rigid_iff_cyclotomic_of_A`: the conditional classification after statement (A).
-/

namespace SPrimes

open Filter Polynomial

lemma cyclotomic_dvd_geom (R : Type*) [CommRing R] [IsDomain R] {r d : ℕ} (hr : r.Prime)
    (hrd : r ∣ d) (hd : 0 < d) :
    cyclotomic d R ∣ ∑ i ∈ Finset.range r, ((X : R[X]) ^ (d / r)) ^ i := by
  set e := d / r
  have hde : d = e * r := (Nat.div_mul_cancel hrd).symm
  have he : 0 < e := Nat.div_pos (Nat.le_of_dvd hd hrd) hr.pos
  have hmem : e ∈ d.properDivisors := by
    rw [Nat.mem_properDivisors]
    refine ⟨⟨r, hde⟩, ?_⟩
    rw [hde]; exact lt_mul_of_one_lt_right he hr.one_lt
  have h1 := X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd R hmem
  have h2 : (X : R[X]) ^ d - 1 = ((X : R[X]) ^ e - 1) * ∑ i ∈ Finset.range r, ((X : R[X]) ^ e) ^ i := by
    rw [mul_geom_sum, ← pow_mul, ← hde]
  rw [h2] at h1
  have hne : (X : R[X]) ^ e - 1 ≠ 0 := X_pow_sub_C_ne_zero he 1
  exact (mul_dvd_mul_iff_left hne).mp h1

lemma factorization_div_prime {r d : ℕ} (hr : r.Prime) (hrd : r ∣ d) (hd : 0 < d) :
    (d / r).factorization r + 1 = d.factorization r := by
  have hde : d = (d / r) * r := (Nat.div_mul_cancel hrd).symm
  have he : d / r ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hd hrd) hr.pos).ne'
  conv_rhs => rw [hde]
  rw [Nat.factorization_mul he hr.ne_zero, Finsupp.add_apply, hr.factorization_self]

/-- **Proposition 13.2(a).** -/
theorem prop_Rcyc_a {r : ℕ} (hr : r.Prime) {b d : ℕ} (_hb : 2 ≤ b) (hd : 2 ≤ d) (hrd : r ∣ d)
    (n : ℕ) {p : ℕ} (hp : p.Prime) (hpr : p ≠ r)
    (hpf : (p : ℤ) ∣ (cyclotomic d ℤ).eval ((b : ℤ) ^ r ^ n)) :
    p ≡ 1 [MOD r ^ (n + d.factorization r)] := by
  set e := d / r
  have he : 0 < e := Nat.div_pos (Nat.le_of_dvd (by omega) hrd) hr.pos
  obtain ⟨G, hG⟩ := cyclotomic_dvd_geom ℤ hr hrd (by omega)
  have h1 : (p : ℤ) ∣ ∑ i ∈ Finset.range r, (((b : ℤ) ^ r ^ n) ^ e) ^ i := by
    have := congrArg (eval ((b : ℤ) ^ r ^ n)) hG
    simp only [eval_finsetSum, eval_pow, eval_X, eval_mul] at this
    rw [this]; exact Dvd.dvd.mul_right hpf _
  set H := r ^ n * e
  have hH : 0 < H := Nat.mul_pos (pow_pos hr.pos n) he
  have h2 : p ∣ Phi r (b ^ H) (1 ^ H) := by
    rw [← Int.natCast_dvd_natCast]
    simp only [Phi, one_pow, mul_one, Nat.cast_sum, Nat.cast_pow]
    convert h1 using 3 with i
    rw [← pow_mul]
  have h3 := prime_dvd_Phi hr (Nat.coprime_one_right b) hH hp hpr h2
  have hv : H.factorization r + 1 = n + d.factorization r := by
    rw [Nat.factorization_mul (pow_pos hr.pos n).ne' he.ne', Finsupp.add_apply,
      hr.factorization_pow, Finsupp.single_eq_same, add_assoc,
      factorization_div_prime hr hrd (by omega)]
  rwa [hv] at h3

/-- `expand (r^j) Φ_{d'} = Φ_{d' r^j} · expand (r^(j-1)) Φ_{d'}` for `j ≥ 1`, `r ∤ d'`. -/
lemma expand_cyclotomic_pow (R : Type*) [CommRing R] {r d' : ℕ} (hr : r.Prime) (hd' : ¬ r ∣ d') :
    ∀ j : ℕ, expand R (r ^ (j + 1)) (cyclotomic d' R) =
      cyclotomic (d' * r ^ (j + 1)) R * expand R (r ^ j) (cyclotomic d' R) := by
  intro j
  induction j with
  | zero => simp [cyclotomic_expand_eq_cyclotomic_mul hr hd']
  | succ j ih =>
    have e1 : expand R (r ^ (j + 1 + 1)) (cyclotomic d' R) =
        expand R r (expand R (r ^ (j + 1)) (cyclotomic d' R)) := by rw [← expand_mul, ← pow_succ']
    have e2 : expand R r (expand R (r ^ j) (cyclotomic d' R)) =
        expand R (r ^ (j + 1)) (cyclotomic d' R) := by rw [← expand_mul, ← pow_succ']
    conv_lhs => rw [e1, ih, map_mul,
      cyclotomic_expand_eq_cyclotomic hr (Dvd.dvd.mul_left (dvd_pow_self r (by omega)) _), e2,
      show d' * r ^ (j + 1) * r = d' * r ^ (j + 1 + 1) by ring]

variable {r : ℕ} [hr : Fact r.Prime]

lemma omega_pow_pow (b : ℤ) (j : ℕ) : omega r b ^ r ^ j = omega r b := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, pow_mul, ih, omega_pow]

lemma aeval_cyclotomic (x : ℤ_[r]) (d : ℕ) :
    aeval x (cyclotomic d ℤ) = (cyclotomic d ℤ_[r]).eval x := by
  rw [aeval_def, ← eval_map, map_cyclotomic]

/-- The identity `Φ_d(ω) Φ_{d'}(ω) = Φ_{d'}(ω)` (proof of 13.2(b)). -/
lemma cyclotomic_omega_identity (b : ℤ) {d : ℕ} (hd : d ≠ 0) (ha : 1 ≤ d.factorization r) :
    (cyclotomic d ℤ_[r]).eval (omega r b) * (cyclotomic (ordCompl[r] d) ℤ_[r]).eval (omega r b) =
      (cyclotomic (ordCompl[r] d) ℤ_[r]).eval (omega r b) := by
  have hd' : ¬ r ∣ ordCompl[r] d := Nat.not_dvd_ordCompl hr.out hd
  obtain ⟨j, hj⟩ : ∃ j, d.factorization r = j + 1 := ⟨d.factorization r - 1, by omega⟩
  have hdd : d = ordCompl[r] d * r ^ (j + 1) := by
    rw [← hj, mul_comm]; exact (Nat.ordProj_mul_ordCompl_eq_self d r).symm
  have key := congrArg (eval (omega r b)) (expand_cyclotomic_pow ℤ_[r] hr.out hd' j)
  rw [eval_mul, expand_eval, expand_eval, omega_pow_pow, omega_pow_pow, ← hdd] at key
  exact key.symm

/-- **Proposition 13.2(b)**, first case: if `ω = 0`, or `ω ≠ 0` has order different from `d'`,
then `Φ_d(ω) = 1`. -/
theorem prop_Rcyc_b_one (b : ℕ) {d : ℕ} (hd : 2 ≤ d) (hrd : r ∣ d)
    (h : omega r b = 0 ∨ (omega r b ≠ 0 ∧ orderOf (omega r b) ≠ ordCompl[r] d)) :
    aeval (omega r b) (cyclotomic d ℤ) = 1 := by
  rw [aeval_cyclotomic]
  rcases h with h0 | ⟨_, hord⟩
  · rw [h0, ← coeff_zero_eq_eval_zero, cyclotomic_coeff_zero _ (by omega)]
  · have ha : 1 ≤ d.factorization r :=
      (hr.out.dvd_iff_one_le_factorization (by omega)).mp hrd
    have hid := cyclotomic_omega_identity (r := r) b (by omega) ha
    have hne : (cyclotomic (ordCompl[r] d) ℤ_[r]).eval (omega r b) ≠ 0 := by
      intro h0
      have hprim := (isRoot_cyclotomic_iff_charZero (Nat.ordCompl_pos r (by omega))).mp h0
      exact hord hprim.eq_orderOf.symm
    exact (mul_eq_right₀ hne).mp hid

/-- **Proposition 13.2(b)**, second case: if `ω ≠ 0` has order `d'`, then `r ∣ Φ_d(ω)`. -/
theorem prop_Rcyc_b_dvd (b : ℕ) {d : ℕ} (hd : 2 ≤ d) (hrd : r ∣ d)
    (hord : orderOf (omega r b) = ordCompl[r] d) :
    (r : ℤ_[r]) ∣ aeval (omega r b) (cyclotomic d ℤ) := by
  rw [aeval_cyclotomic]
  have hd0 : d ≠ 0 := by omega
  have hd' : ¬ r ∣ ordCompl[r] d := Nat.not_dvd_ordCompl hr.out hd0
  have ha : 1 ≤ d.factorization r := (hr.out.dvd_iff_one_le_factorization hd0).mp hrd
  have hprim : IsPrimitiveRoot (omega r b) (ordCompl[r] d) := hord ▸ IsPrimitiveRoot.orderOf _
  have h0 : (cyclotomic (ordCompl[r] d) ℤ_[r]).eval (omega r b) = 0 :=
    (isRoot_cyclotomic_iff_charZero (Nat.ordCompl_pos r hd0)).mpr hprim
  set φ : ℤ_[r] →+* ZMod r := PadicInt.toZMod
  have hdd : d = r ^ d.factorization r * ordCompl[r] d :=
    (Nat.ordProj_mul_ordCompl_eq_self d r).symm
  have hmod : φ ((cyclotomic d ℤ_[r]).eval (omega r b)) = 0 := by
    rw [← eval₂_at_apply, ← eval_map, map_cyclotomic, hdd,
      cyclotomic_mul_prime_pow_eq (ZMod r) hd' (by omega : 0 < d.factorization r), eval_pow,
      ← map_cyclotomic _ φ, eval_map, eval₂_at_apply, h0, map_zero]
    apply zero_pow
    have : r ^ (d.factorization r - 1) < r ^ d.factorization r :=
      Nat.pow_lt_pow_right hr.out.one_lt (by omega)
    omega
  have hker : (cyclotomic d ℤ_[r]).eval (omega r b) ∈ RingHom.ker φ := hmod
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hker
  exact hker

/-- The values `Φ_d(b^(r^n))` are `≥ 1`. -/
lemma cyclotomic_eval_pos {b d : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    1 ≤ (cyclotomic d ℤ).eval ((b : ℤ) ^ r ^ n) := by
  have : (1 : ℤ) < (b : ℤ) ^ r ^ n :=
    one_lt_pow₀ (by exact_mod_cast hb) (pow_pos hr.out.pos n).ne'
  exact cyclotomic_pos' d this

/-- The map `n ↦ Φ_d(b^(r^n))` as a map `ℕ+ → ℕ`. -/
noncomputable def cycMap (r b d : ℕ) (n : ℕ+) : ℕ := ((cyclotomic d ℤ).eval ((b : ℤ) ^ r ^ (n : ℕ))).toNat

/-- **Proposition 13.2(c)**: the map is rigid iff `Φ_d(ω) = 1`. -/
theorem prop_Rcyc_c {b d : ℕ} (hb : 2 ≤ b) (hd : 2 ≤ d) (hrd : r ∣ d) :
    IsRigidMap (cycMap r b d) ↔ aeval (omega r b) (cyclotomic d ℤ) = 1 := by
  have hpos : ∀ n : ℕ+, 1 ≤ (cyclotomic d ℤ).eval ((b : ℤ) ^ r ^ (n : ℕ)) :=
    fun n => cyclotomic_eval_pos hb n
  have hdeg : 0 < (cyclotomic d ℤ).degree := by
    rw [degree_cyclotomic]; exact_mod_cast Nat.totient_pos.mpr (by omega)
  constructor
  · intro hrig
    exact prop_R (cyclotomic d ℤ) hdeg hb hpos hrig
  · intro h1
    refine ⟨tendsto_eval_pow _ hdeg hb hpos, fun p hp => ?_⟩
    unfold cycMap
    rw [setOf_dvd_toNat hpos]
    apply (Set.finite_Iio (⟨p, hp.pos⟩ : ℕ+)).subset
    intro n hn
    by_cases hpr : p = r
    · exfalso
      rw [hpr] at hn
      have h2 := eval_sub_omega_dvd (r := r) (cyclotomic d ℤ) b n
      rw [h1] at h2
      have h3 : (r : ℤ_[r]) ∣ (((cyclotomic d ℤ).eval ((b : ℤ) ^ r ^ (n : ℕ)) : ℤ) : ℤ_[r]) := by
        have := map_dvd (Int.castRingHom ℤ_[r]) hn
        rwa [eq_intCast, eq_intCast, Int.cast_natCast] at this
      have h4 : (r : ℤ_[r]) ∣ 1 := by
        have := dvd_sub h3 ((dvd_pow_self _ (by omega)).trans h2)
        rwa [sub_sub_cancel] at this
      exact PadicInt.p_nonunit (isUnit_of_dvd_one h4)
    · have h2 := prop_Rcyc_a hr.out hb hd hrd n hp hpr (by exact_mod_cast hn)
      have h3 : r ^ ((n : ℕ) + d.factorization r) ∣ p - 1 :=
        (Nat.modEq_iff_dvd' hp.one_le).mp h2.symm
      have h4 := Nat.le_of_dvd (by have := hp.two_le; omega) h3
      have h5 : (n : ℕ) < r ^ (n : ℕ) := Nat.lt_pow_self hr.out.one_lt
      have h6 : r ^ (n : ℕ) ≤ r ^ ((n : ℕ) + d.factorization r) :=
        Nat.pow_le_pow_right hr.out.pos (by omega)
      show (n : ℕ) < p
      omega

/-- **Proposition 13.2(c)**, second part: if `Φ_d(ω) ≠ 1`, `r` divides every value. -/
theorem prop_Rcyc_c_dvd {b d : ℕ} (hd : 2 ≤ d) (hrd : r ∣ d)
    (h1 : aeval (omega r b) (cyclotomic d ℤ) ≠ 1) (n : ℕ) :
    (r : ℤ) ∣ (cyclotomic d ℤ).eval ((b : ℤ) ^ r ^ n) := by
  have hdvd : (r : ℤ_[r]) ∣ aeval (omega r b) (cyclotomic d ℤ) := by
    by_cases hord : orderOf (omega r b) = ordCompl[r] d
    · exact prop_Rcyc_b_dvd b hd hrd hord
    · exfalso; apply h1
      by_cases h0 : omega r b = 0
      · exact prop_Rcyc_b_one b hd hrd (Or.inl h0)
      · exact prop_Rcyc_b_one b hd hrd (Or.inr ⟨h0, hord⟩)
  have h2 := eval_sub_omega_dvd (r := r) (cyclotomic d ℤ) b n
  have h3 : (r : ℤ_[r]) ∣ (((cyclotomic d ℤ).eval ((b : ℤ) ^ r ^ n) : ℤ) : ℤ_[r]) := by
    have := dvd_add ((dvd_pow_self _ (by omega)).trans h2) hdvd
    rwa [sub_add_cancel] at this
  have := (PadicInt.pow_p_dvd_int_iff 1 _).mp (by simpa using h3)
  simpa using this

/-- For `d = r^k`, `Φ_{r^k}(b^{r^n}) = Φ_r(b^{r^{n+k-1}})`. -/
theorem cyclotomic_prime_pow_eval (b : ℤ) (n k : ℕ) :
    (cyclotomic (r ^ (k + 1)) ℤ).eval (b ^ r ^ n) = (cyclotomic r ℤ).eval (b ^ r ^ (n + k)) := by
  rw [cyclotomic_prime_pow_eq_geom_sum hr.out, cyclotomic_prime ℤ r]
  simp only [eval_finsetSum, eval_pow, eval_X]
  congr 1; ext i; rw [← pow_mul, ← pow_mul, pow_add, ← pow_mul, mul_assoc]

/-- `Φ_6(3^{2^n}) = 9^{2^n} - 3^{2^n} + 1` is rigid (`ω = 1` has order `1 ≠ 3`). -/
theorem phi6_three_isRigidMap [Fact (Nat.Prime 2)] : IsRigidMap (cycMap 2 3 6) := by
  rw [prop_Rcyc_c (by norm_num) (by norm_num) (by norm_num)]
  apply prop_Rcyc_b_one 3 (by norm_num) (by norm_num)
  right
  have h1 : omega 2 ((3 : ℕ) : ℤ) = 1 := omega_two_odd (by decide)
  refine ⟨by rw [h1]; exact one_ne_zero, ?_⟩
  rw [h1, orderOf_one]
  have : ordCompl[2] 6 = 3 := by
    rw [show (6 : ℕ) = 2 ^ 1 * 3 by norm_num, Nat.ordCompl_mul, Nat.ordCompl_self_pow Nat.prime_two]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ 2 ∣ 3 by decide)]
  rw [this]; decide

lemma phi6_eval (x : ℤ) : (cyclotomic 6 ℤ).eval x = x ^ 2 - x + 1 := by
  have h := cyclotomic_six ℤ
  rw [h]; simp only [eval_add, eval_sub, eval_pow, eval_X, eval_one]

/-- The conditional classification after statement (A): if (A) holds for every non-constant
irreducible `Q ≠ y` not of the form `Φ_d` with `r ∣ d`, with `Q(ω) = 1` and `Q(b^(r^n)) ≥ 1`,
then for every non-constant irreducible `Q ≠ y` with `Q(b^(r^n)) ≥ 1` the map `Q(b^(r^n))` is
rigid iff `Q = Φ_d` with `r ∣ d` and `Φ_d(ω) = 1`. -/
theorem rigid_iff_cyclotomic_of_A {b : ℕ} (hb : 2 ≤ b)
    (hA : ∀ Q : ℤ[X], 0 < Q.degree → Irreducible Q → Q ≠ X →
      (¬ ∃ d, r ∣ d ∧ Q = cyclotomic d ℤ) → aeval (omega r b) Q = 1 →
      (∀ n : ℕ+, 1 ≤ Q.eval ((b : ℤ) ^ r ^ (n : ℕ))) → StatementA Q b r)
    (Q : ℤ[X]) (hQ : 0 < Q.degree) (hirr : Irreducible Q) (hX : Q ≠ X)
    (hpos : ∀ n : ℕ+, 1 ≤ Q.eval ((b : ℤ) ^ r ^ (n : ℕ))) :
    IsRigidMap (fun n : ℕ+ => (Q.eval ((b : ℤ) ^ r ^ (n : ℕ))).toNat) ↔
      ∃ d, r ∣ d ∧ Q = cyclotomic d ℤ ∧ aeval (omega r b) (cyclotomic d ℤ) = 1 := by
  have hd2 : ∀ d, r ∣ d → Q = cyclotomic d ℤ → 2 ≤ d := by
    intro d hrd hQd
    rcases Nat.lt_or_ge d 2 with h | h
    · interval_cases d
      · subst hQd; simp at hQ
      · exact absurd hrd hr.out.not_dvd_one
    · exact h
  constructor
  · intro hrig
    have hω := prop_R Q hQ hb hpos hrig
    by_contra hno
    have hcyc : ¬ ∃ d, r ∣ d ∧ Q = cyclotomic d ℤ := by
      rintro ⟨d, hrd, hQd⟩
      exact hno ⟨d, hrd, hQd, hQd ▸ hω⟩
    exact statementA_not_rigidMap Q b hpos (hA Q hQ hirr hX hcyc hω hpos) hrig
  · rintro ⟨d, hrd, hQd, h1⟩
    have := (prop_Rcyc_c hb (hd2 d hrd hQd) hrd).mpr h1
    subst hQd
    exact this

end SPrimes

#print axioms SPrimes.prop_Rcyc_a
#print axioms SPrimes.prop_Rcyc_b_one
#print axioms SPrimes.prop_Rcyc_b_dvd
#print axioms SPrimes.prop_Rcyc_c
#print axioms SPrimes.prop_Rcyc_c_dvd
#print axioms SPrimes.cyclotomic_prime_pow_eval
#print axioms SPrimes.phi6_three_isRigidMap
#print axioms SPrimes.rigid_iff_cyclotomic_of_A
