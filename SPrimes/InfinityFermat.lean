import SPrimes.InfinityBoundary

/-!
# Section 10.3 (paper v65): the examples after Proposition 10.11

* `fermat_at_infinity`: for the Fermat function `F_n = Φ_2(2^{2^n}, 1)`, `\hat F(μ)_2 = 1` and `\hat F(μ)` is a
  unit of `Ẑ` for every `μ` (Example 2.5 read at infinity).
* `npow_at_infinity`: for `F(n) = n^{2^n} + 1`, `\hat F(μ)_2 = 2` if `μ_2` is odd and `1` if `μ_2` is even.
-/

namespace SPrimes

open SPCL ArithmeticFunction Filter

private def cst (c : ℕ+) : ℕ+ → ℕ+ := fun _ => c
private def twoPow : ℕ+ → ℕ+ := fun n => (2 : ℕ+) ^ (n : ℕ)

private lemma twoPow_isNatural : IsNatural twoPow :=
  IsNatural.elev (f := fun _ => 2) (g := fun n => n) (IsNatural.const 2) IsNatural.id

private lemma twoPow_tendsto : Tendsto (fun n => (twoPow n : ℕ).factorization 2) atTop atTop := by
  have : (fun n => (twoPow n : ℕ).factorization 2) = fun n : ℕ+ => (n : ℕ) := by
    funext n; simp [twoPow, Nat.Prime.factorization_self Nat.prime_two]
  rw [this, tendsto_atTop]
  intro b
  filter_upwards [eventually_ge_atTop (⟨b + 1, by omega⟩ : ℕ+)] with n hn
  have : b + 1 ≤ (n : ℕ) := hn; omega


lemma period_two : period 2 = 2 :=
  Nat.dvd_antisymm (period_dvd_of_closed (by norm_num) (by rw [carmichael_2]; norm_num) dvd_rfl)
    (dvd_period_self (by norm_num))

/-- Admissible `n` for `m = 2` have the parity of `μ_2`. -/
lemma cast_two_of_admissible (μ : Zhat) (n : ℕ+)
    (hμ : ((n : ℕ) : ZMod (perP (pP 2))) = μ.1 (perP (pP 2))) :
    ((n : ℕ) : ZMod (pP 2)) = μ.1 (pP 2) := by
  have h : ((pP 2 : ℕ+) : ℕ) ∣ (perP (pP 2) : ℕ+) := by
    show 2 ∣ period 2; rw [period_two]
  rw [← μ.compat h, ← hμ, map_natCast]

section Fermat

private lemma hcopF : ∀ n, Nat.Coprime (cst 2 n) (cst 1 n) := fun _ => by simp [cst]

private lemma phiF_fermat (n : ℕ+) : phiFn 2 (cst 2) (cst 1) twoPow n = 2 ^ 2 ^ (n : ℕ) + 1 := by
  simp [phiFn, Phi_two, cst, twoPow]

/-- The Fermat function at infinity: `\hat F(μ)_2 = 1`, and `\hat F(μ)` is a unit of `Ẑ`. -/
theorem fermat_at_infinity (μ : Zhat) :
    pcomp 2 (fhat (phiF_isNatural Nat.prime_two (IsNatural.const 2) (IsNatural.const 1)
      twoPow_isNatural hcopF twoPow_tendsto) μ) = 1 ∧
    IsUnit (fhat (phiF_isNatural Nat.prime_two (IsNatural.const 2) (IsNatural.const 1)
      twoPow_isNatural hcopF twoPow_tendsto) μ) := by
  have hK := prop_Kbdry_b_r Nat.prime_two (IsNatural.const 2) (IsNatural.const 1)
    twoPow_isNatural hcopF twoPow_tendsto μ
  have hodd : ∀ n, ¬ 2 ∣ phiFn 2 (cst 2) (cst 1) twoPow n := by
    intro n h
    rw [phiF_fermat] at h
    have : 2 ∣ 2 ^ 2 ^ (n : ℕ) := dvd_pow_self 2 (by positivity)
    omega
  have h1 : pcomp 2 (fhat (phiF_isNatural Nat.prime_two (IsNatural.const 2) (IsNatural.const 1)
      twoPow_isNatural hcopF twoPow_tendsto) μ) = 1 := by
    rcases hK.1 with h | h
    · exact h
    · exfalso
      set n₀ := rep μ (perP (pP 2)) (iota 2)
      exact hodd n₀ (hK.2.mp h n₀ (lt_rep _ _ _).le (rep_cast _ _ _))
  refine ⟨h1, ?_⟩
  have hrig : IsRigid (pf (phiFn 2 (cst 2) (cst 1) twoPow)) :=
    phiFn_isRigid Nat.prime_two (IsNatural.const 2) (IsNatural.const 1) twoPow_isNatural hcopF
      twoPow_tendsto (Eventually.of_forall hodd)
  exact (prop_bdry_b_rigid _ hrig.2.1).mp hrig μ

end Fermat

section NPow

private lemma hcopN : ∀ n, Nat.Coprime (((fun n : ℕ+ => n) n : ℕ+) : ℕ) (cst 1 n) :=
  fun _ => by simp [cst]

private lemma phiF_npow (n : ℕ+) :
    phiFn 2 (fun n => n) (cst 1) twoPow n = (n : ℕ) ^ 2 ^ (n : ℕ) + 1 := by
  simp [phiFn, Phi_two, cst, twoPow]

private lemma two_dvd_npow (n : ℕ+) : 2 ∣ (n : ℕ) ^ 2 ^ (n : ℕ) + 1 ↔ ¬ 2 ∣ (n : ℕ) := by
  have h0 : 2 ^ (n : ℕ) ≠ 0 := by positivity
  constructor
  · intro h h2
    have : 2 ∣ (n : ℕ) ^ 2 ^ (n : ℕ) := dvd_pow h2 h0
    omega
  · intro h
    have : ¬ 2 ∣ (n : ℕ) ^ 2 ^ (n : ℕ) := fun h' => h (Nat.prime_two.dvd_of_dvd_pow h')
    omega

open Classical in
/-- For `F(n) = n^{2^n} + 1`: `\hat F(μ)_2 = 1` if `μ_2` is even and `2` if `μ_2` is odd. -/
theorem npow_at_infinity (μ : Zhat) :
    pcomp 2 (fhat (phiF_isNatural Nat.prime_two IsNatural.id (IsNatural.const 1)
      twoPow_isNatural hcopN twoPow_tendsto) μ) =
      if (2 : ℤ_[2]) ∣ pcomp 2 μ then 1 else 2 := by
  have hK := prop_Kbdry_b_r Nat.prime_two IsNatural.id (IsNatural.const 1)
    twoPow_isNatural hcopN twoPow_tendsto μ
  have hdv : (2 : ℤ_[2]) ∣ pcomp 2 μ ↔ μ.1 (pP 2) = 0 := by
    have := dvd_pcomp_iff 2 μ; simpa using this
  set n₀ := rep μ (perP (pP 2)) (iota 2)
  have hn₀ := (lt_rep μ (perP (pP 2)) (iota 2)).le
  have hc₀ := rep_cast μ (perP (pP 2)) (iota 2)
  -- divisibility of `F(n)` at an admissible `n` is read off `μ_2`
  have key : ∀ n : ℕ+, iota 2 ≤ n → ((n : ℕ) : ZMod (perP (pP 2))) = μ.1 (perP (pP 2)) →
      (2 ∣ phiFn 2 (fun n => n) (cst 1) twoPow n ↔ μ.1 (pP 2) ≠ 0) := by
    intro n _ hμ
    rw [phiF_npow, two_dvd_npow, ← cast_two_of_admissible μ n hμ, Ne, ZMod.natCast_eq_zero_iff]
    rfl
  split_ifs with h
  · rcases hK.1 with h1 | h1
    · exact h1
    · exfalso
      have := (key n₀ hn₀ hc₀).mp (hK.2.mp h1 n₀ hn₀ hc₀)
      exact this (hdv.mp h)
  · exact_mod_cast hK.2.mpr fun n hn hμ => (key n hn hμ).mpr fun h0 => h (hdv.mpr h0)

end NPow

end SPrimes

#print axioms SPrimes.fermat_at_infinity
#print axioms SPrimes.npow_at_infinity
