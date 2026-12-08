import SPrimes.Transfer
import Mathlib.NumberTheory.Fermat
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Section 11 (paper-v65): divisors of rigid functions and of Fermat numbers

Proposition 11.1 (`prop:div`), Corollary 11.2 (`cor:div`), Proposition 11.3 (`prop:euler`),
Example 11.4 (`ex:641`), Proposition 11.5 (`prop:2adic`), Corollary 11.6 (`cor:2adic`).
-/

namespace SPrimes

open SPCL Polynomial

/-! ### Proposition `prop:div` -/

/-- Proposition `prop:div`. -/
theorem prop_div {f : ℕ+ → ℕ+} (hf : IsRigid f) {σ : ℕ+ → ℕ+}
    (hσ : ∀ n, {m | σ m = n}.Finite) {A : ℕ+ → ℤ} (hA : ∀ m, A m ∣ (f (σ m) : ℤ))
    (p : ℕ) (hp : p.Prime) : {m : ℕ+ | (p : ℤ) ∣ A m}.Finite := by
  refine ((hf.2.2 p hp).biUnion fun n _ => hσ n).subset ?_
  intro m hm
  simp only [Set.mem_iUnion, Set.mem_setOf_eq]
  exact ⟨σ m, Int.natCast_dvd_natCast.mp ((show (p : ℤ) ∣ A m from hm).trans (hA m)), rfl⟩

/-! ### Corollary `cor:div` -/

/-- Corollary `cor:div` (a): a non-constant natural divisor `A` of a rigid function is rigid, has
depth `≥ 2` (i.e. no reduced expression of depth `≤ 1`), and every prime factor of `A n` exceeds
`2^(n+1)`. -/
theorem cor_div_a {f A : ℕ+ → ℕ+} (hf : IsRigid f) (hA : IsNatural A)
    (hnc : ¬ ∃ c, ∀ n, A n = c) (hdvd : ∀ n, (A n : ℕ) ∣ f n) :
    IsRigid A ∧ ¬ HasDepthLE A 1 ∧
      ∀ (n : ℕ+) (p : ℕ), p.Prime → p ∣ (A n : ℕ) → 2 ^ ((n : ℕ) + 1) < p := by
  have hr : IsRigid A := by
    refine ⟨hA, hnc, fun p hp => ?_⟩
    have h := prop_div hf (σ := id)
      (fun n => (Set.finite_singleton n).subset (fun m hm => by simpa using hm))
      (A := fun n => (A n : ℤ)) (fun m => by exact_mod_cast hdvd m) p hp
    simpa only [Int.natCast_dvd_natCast] using h
  exact ⟨hr, fun hd => (depth_le_one hd hnc).1 hr, fun n p hp h => hr.prime_factor_gt n hp h⟩

lemma pow_sub_pow_dvd_of_prime {ℓ : ℕ} (hℓ : ℓ.Prime) (c : ℤ) {m₀ m : ℕ} (hm₀ : 1 ≤ m₀)
    (j : ℕ) (hm : m = m₀ + j * (ℓ * (ℓ - 1))) : (ℓ : ℤ) ∣ c ^ m - c ^ m₀ := by
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [sub_eq_zero]
  by_cases hc : (c : ZMod ℓ) = 0
  · rw [hc, zero_pow (by omega), zero_pow (by omega)]
  · have h1 : (c : ZMod ℓ) ^ (ℓ - 1) = 1 := ZMod.pow_card_sub_one_eq_one hc
    rw [hm, pow_add, show j * (ℓ * (ℓ - 1)) = (ℓ - 1) * (j * ℓ) by ring, pow_mul, h1, one_pow,
      mul_one]

/-- Corollary `cor:div` (b). -/
theorem cor_div_b {f : ℕ+ → ℕ+} (hf : IsRigid f) {σ : ℕ+ → ℕ+}
    (hσ : ∀ n, {m | σ m = n}.Finite) {r : ℕ} (P : Fin r → ℤ[X]) (c : Fin r → ℤ)
    (hA : ∀ m : ℕ+, (∑ i, (P i).eval (m : ℤ) * c i ^ (m : ℕ)) ∣ (f (σ m) : ℤ)) (m : ℕ+) :
    ∑ i, (P i).eval (m : ℤ) * c i ^ (m : ℕ) = 1 ∨
      ∑ i, (P i).eval (m : ℤ) * c i ^ (m : ℕ) = -1 := by
  set A : ℕ+ → ℤ := fun m => ∑ i, (P i).eval (m : ℤ) * c i ^ (m : ℕ) with hAdef
  show A m = 1 ∨ A m = -1
  by_contra hne
  push Not at hne
  have hA0 : A m ≠ 0 := by
    intro h0
    have := hA m
    rw [show (∑ i, (P i).eval (m : ℤ) * c i ^ (m : ℕ)) = A m from rfl, h0, zero_dvd_iff] at this
    have := (f (σ m)).pos
    omega
  have hab : (A m).natAbs ≠ 1 := by
    intro h1
    rcases Int.natAbs_eq_iff.mp h1 with h | h
    · exact hne.1 h
    · exact hne.2 h
  obtain ⟨ℓ, hℓ, hℓA⟩ := Nat.exists_prime_and_dvd hab
  have hℓA' : (ℓ : ℤ) ∣ A m := Int.natCast_dvd.mpr hℓA
  have key : ∀ j : ℕ, (ℓ : ℤ) ∣ A ⟨m + j * (ℓ * (ℓ - 1)), by have := m.pos; omega⟩ := by
    intro j
    set m' : ℕ+ := ⟨m + j * (ℓ * (ℓ - 1)), by have := m.pos; omega⟩
    have hdiff : (ℓ : ℤ) ∣ A m' - A m := by
      simp only [hAdef, ← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun i _ => ?_
      have e : (P i).eval (m' : ℤ) * c i ^ (m' : ℕ) - (P i).eval (m : ℤ) * c i ^ (m : ℕ) =
          ((P i).eval (m' : ℤ) - (P i).eval (m : ℤ)) * c i ^ (m' : ℕ) +
            (P i).eval (m : ℤ) * (c i ^ (m' : ℕ) - c i ^ (m : ℕ)) := by ring
      rw [e]
      refine dvd_add (dvd_mul_of_dvd_left ?_ _) (dvd_mul_of_dvd_right ?_ _)
      · refine dvd_trans ?_ (Polynomial.sub_dvd_eval_sub _ _ _)
        refine ⟨(j : ℤ) * ((ℓ : ℤ) - 1), ?_⟩
        have hℓ1 : 1 ≤ ℓ := hℓ.one_le
        simp only [m', PNat.mk_coe]
        push_cast [Nat.cast_sub hℓ1]
        ring
      · exact pow_sub_pow_dvd_of_prime hℓ _ m.pos j rfl
    have := dvd_add hdiff hℓA'
    simpa using this
  have hinf : {n : ℕ+ | (ℓ : ℤ) ∣ A n}.Infinite := by
    have hinj : Function.Injective
        (fun j : ℕ => (⟨m + j * (ℓ * (ℓ - 1)), by have := m.pos; omega⟩ : ℕ+)) := by
      intro j₁ j₂ h
      have h' := congrArg PNat.val h
      simp only [PNat.mk_coe] at h'
      have hpos : 0 < ℓ * (ℓ - 1) := Nat.mul_pos hℓ.pos (by have := hℓ.two_le; omega)
      exact Nat.eq_of_mul_eq_mul_right hpos (by omega)
    exact Set.infinite_of_injective_forall_mem hinj key
  exact hinf (prop_div hf hσ (A := A) hA ℓ hℓ)

lemma fermatFn_coe (n : ℕ+) : (fermatFn n : ℕ) = 2 ^ 2 ^ (n : ℕ) + 1 := by
  simp only [fermatFn, PNat.add_coe, PNat.pow_coe, PNat.val_ofNat]

/-- Corollary `cor:div` (c): for `k ≥ 1`, the set of `n ∈ ℕ+` such that `k * 2^n + 1` divides a
Fermat number contains no infinite arithmetic progression `{a + j b : j ≥ 0}` (`a, b ≥ 1`). -/
theorem cor_div_c (k : ℕ) (hk : 1 ≤ k) :
    ¬ ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧
      ∀ j : ℕ, a + j * b ∈ {n : ℕ | 1 ≤ n ∧ ∃ s, k * 2 ^ n + 1 ∣ Nat.fermatNumber s} := by
  rintro ⟨a, b, ha, hb, h⟩
  have h' : ∀ j : ℕ+, ∃ s : ℕ, k * 2 ^ (a + (j : ℕ) * b) + 1 ∣ Nat.fermatNumber s :=
    fun j => (h j).2
  choose s hs using h'
  have hge5 : ∀ j : ℕ+, 5 ≤ k * 2 ^ (a + (j : ℕ) * b) + 1 := by
    intro j
    have : 4 ≤ 2 ^ (a + (j : ℕ) * b) := by
      have := j.pos
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (a + (j : ℕ) * b) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    nlinarith
  have hs1 : ∀ j, 1 ≤ s j := by
    intro j
    by_contra h0
    have h0 : s j = 0 := by omega
    have := Nat.le_of_dvd (by norm_num [Nat.fermatNumber]) (hs j)
    rw [h0] at this
    have := hge5 j
    norm_num [Nat.fermatNumber] at *
    omega
  set σ : ℕ+ → ℕ+ := fun j => ⟨s j, hs1 j⟩
  have hσ : ∀ n, {m | σ m = n}.Finite := by
    intro n
    refine (Set.finite_Iic (⟨Nat.fermatNumber n, by have := Nat.three_le_fermatNumber n; omega⟩ :
      ℕ+)).subset ?_
    intro j hj
    simp only [Set.mem_setOf_eq, σ] at hj
    have hsj : s j = n := congrArg PNat.val hj
    have hle := Nat.le_of_dvd (by have := Nat.three_le_fermatNumber (s j); omega) (hs j)
    rw [hsj] at hle
    show (j : ℕ) ≤ Nat.fermatNumber n
    have : (j : ℕ) < 2 ^ (a + (j : ℕ) * b) := by
      calc (j : ℕ) < 2 ^ (j : ℕ) := Nat.lt_two_pow_self
        _ ≤ 2 ^ (a + (j : ℕ) * b) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    have h2 : 2 ^ (a + (j : ℕ) * b) ≤ k * 2 ^ (a + (j : ℕ) * b) := Nat.le_mul_of_pos_left _ (by omega)
    exact le_of_lt (lt_of_lt_of_le this (le_trans h2 (le_trans (Nat.le_succ _) hle)))
  have hb' := cor_div_b fermatFn_isRigid hσ (r := 2) ![Polynomial.C ((k : ℤ) * 2 ^ a), 1]
    ![(2 : ℤ) ^ b, 1] ?_ 1
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, eval_C, eval_one,
      one_mul, one_pow, PNat.one_coe, pow_one] at hb'
    have := hge5 1
    simp only [PNat.one_coe, one_mul] at this
    have e : ((k : ℤ) * 2 ^ a * 2 ^ b + 1) = ((k * 2 ^ (a + b) + 1 : ℕ) : ℤ) := by
      push_cast; ring
    rw [e] at hb'
    omega
  · intro m
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, eval_C, eval_one,
      one_mul, one_pow]
    rw [fermatFn_coe]
    have := hs m
    simp only [σ, PNat.mk_coe]
    rw [Nat.fermatNumber] at this
    have e : (k : ℤ) * 2 ^ a * (2 ^ b) ^ (m : ℕ) + 1 = ((k * 2 ^ (a + (m : ℕ) * b) + 1 : ℕ) : ℤ) := by
      push_cast; ring
    rw [e]
    exact_mod_cast this

/-! ### Proposition `prop:euler` and Example `ex:641` -/

/-- Proposition `prop:euler` (the hypotheses `x, y ≥ 1`, `A > 1`, `M ≥ 1` of the paper are not
needed). -/
theorem prop_euler {x y t A M a j : ℕ} (hcop : Nat.Coprime x y)
    (hA : A ∣ x ^ 2 ^ t + y ^ 2 ^ t) (ha : Odd a) (hcong : 2 ^ M * y ^ a ≡ x ^ a [MOD A])
    (hMT : M * 2 ^ t = 2 ^ j) : A ∣ Nat.fermatNumber j := by
  set T := 2 ^ t
  have hcopA : Nat.Coprime (y ^ (a * T)) A := by
    have h1 : Nat.Coprime (y ^ T) (x ^ T + y ^ T) :=
      Nat.coprime_add_self_right.mpr (Nat.Coprime.pow T T hcop.symm)
    rw [pow_mul']
    exact (Nat.Coprime.pow_left a (h1.coprime_dvd_right hA))
  have hu : IsUnit ((y ^ (a * T) : ℕ) : ZMod A) := (ZMod.unitOfCoprime _ hcopA).isUnit
  have hxT : ((x : ZMod A)) ^ T = -((y : ZMod A) ^ T) := by
    have : ((x ^ T + y ^ T : ℕ) : ZMod A) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hA
    push_cast at this
    exact eq_neg_of_add_eq_zero_left this
  have hc : (2 : ZMod A) ^ M * (y : ZMod A) ^ a = (x : ZMod A) ^ a := by
    have := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hcong
    push_cast at this
    exact this
  have h2 : (2 : ZMod A) ^ (M * T) * (y : ZMod A) ^ (a * T) = (x : ZMod A) ^ (a * T) := by
    rw [pow_mul, pow_mul, pow_mul, ← mul_pow, hc]
  have hxa : (x : ZMod A) ^ (a * T) = -((y : ZMod A) ^ (a * T)) := by
    rw [mul_comm a T, pow_mul, hxT, neg_pow, ha.neg_one_pow, ← pow_mul]
    ring
  have key : ((2 : ZMod A) ^ (M * T) + 1) * ((y ^ (a * T) : ℕ) : ZMod A) = 0 := by
    push_cast
    rw [add_mul, h2, hxa]
    ring
  have h0 : (2 : ZMod A) ^ (M * T) + 1 = 0 := (hu.mul_left_eq_zero).mp key
  rw [hMT] at h0
  rw [← ZMod.natCast_eq_zero_iff, Nat.fermatNumber]
  push_cast
  exact h0

/-- Example `ex:641`: Euler's divisibility `641 ∣ F₅` from Proposition `prop:euler` with
`x = 5`, `y = 2`, `T = 4`, `M = 8`, `a = 3`. -/
theorem ex_641 : 641 ∣ Nat.fermatNumber 5 :=
  prop_euler (x := 5) (y := 2) (t := 2) (M := 8) (a := 3) (by norm_num) (by norm_num)
    (by decide) (by decide) (by norm_num)

theorem ex_641_data : 641 = 5 ^ 4 + 2 ^ 4 ∧ 2 ^ 8 * 2 ^ 3 = 2048 ∧ 2048 % 641 = 125 ∧
    125 = 5 ^ 3 ∧ 641 = 5 * 2 ^ 7 + 1 ∧ (5 ^ 4 + 2 ^ 4) % 641 = 0 := by decide

end SPrimes

namespace SPrimes

/-! ### Proposition `prop:2adic` -/

lemma modEq_one_of_prime_factors {m : ℕ} :
    ∀ A : ℕ, A ≠ 0 → (∀ p, p.Prime → p ∣ A → p ≡ 1 [MOD m]) → A ≡ 1 [MOD m] := by
  intro A
  induction A using Nat.strong_induction_on with
  | _ A ih =>
    intro hA hp
    by_cases h1 : A = 1
    · subst h1; rfl
    · obtain ⟨p, hpp, hpA⟩ := Nat.exists_prime_and_dvd h1
      obtain ⟨B, rfl⟩ := hpA
      have hB0 : B ≠ 0 := by rintro rfl; simp at hA
      have hBlt : B < p * B := by
        have := hpp.two_le
        have : 0 < B := Nat.pos_of_ne_zero hB0
        nlinarith
      have hB := ih B hBlt hB0 (fun q hq hqB => hp q hq (dvd_mul_of_dvd_right hqB p))
      have := (hp p hpp (dvd_mul_right p B)).mul hB
      simpa using this

/-- Proposition `prop:2adic`. -/
theorem prop_2adic {s A : ℕ} (hs : 2 ≤ s) (hA : 1 < A) (hdvd : A ∣ Nat.fermatNumber s) :
    s + 2 ≤ padicValNat 2 (A - 1) ∧
      Real.logb 2 ((A : ℝ) - 1) ≤ 2 ^ (padicValNat 2 (A - 1) - 2) := by
  have hmod : A ≡ 1 [MOD 2 ^ (s + 2)] := by
    refine modEq_one_of_prime_factors A (by omega) fun p hp hpA => ?_
    obtain ⟨k, hk⟩ := Nat.fermat_primeFactors_one_lt s p (by omega) hp (hpA.trans hdvd)
    refine ((Nat.modEq_iff_dvd' hp.one_le).mpr ⟨k, ?_⟩).symm
    rw [hk, Nat.add_sub_cancel, mul_comm]
  have hdv : 2 ^ (s + 2) ∣ A - 1 := (Nat.modEq_iff_dvd' (by omega)).mp hmod.symm
  have hv : s + 2 ≤ padicValNat 2 (A - 1) := (padicValNat_dvd_iff_le (by omega)).mp hdv
  refine ⟨hv, ?_⟩
  have hle : A - 1 ≤ 2 ^ 2 ^ s := by
    have := Nat.le_of_dvd (by have := Nat.three_le_fermatNumber s; omega) hdvd
    rw [Nat.fermatNumber] at this
    omega
  have hcast : ((A : ℝ) - 1) = ((A - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [hcast]
  have hpos : (0 : ℝ) < ((A - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < A - 1 by omega)
  calc Real.logb 2 ((A - 1 : ℕ) : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ 2 ^ s) := by
        apply Real.logb_le_logb_of_le (by norm_num) hpos
        exact_mod_cast hle
    _ = (2 : ℝ) ^ s := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]; push_cast; ring
    _ ≤ 2 ^ (padicValNat 2 (A - 1) - 2) :=
        pow_le_pow_right₀ (by norm_num) (by omega)

/-! ### Corollary `cor:2adic` -/

lemma padicValNat_two_eq_of_dvd {n v : ℕ} (hn : n ≠ 0) (h1 : 2 ^ v ∣ n) (h2 : ¬ 2 ^ (v + 1) ∣ n) :
    padicValNat 2 n = v := by
  have a := (padicValNat_dvd_iff_le hn).mp h1
  have b : ¬ v + 1 ≤ padicValNat 2 n := fun h => h2 ((padicValNat_dvd_iff_le hn).mpr h)
  omega

/-- Corollary `cor:2adic`. Here `logb 2 (max x y)` is `log₂ max(x, y)`. -/
theorem cor_2adic {x y t : ℕ} (hx3 : 3 ≤ x) (hxo : Odd x) (hy2 : 2 ≤ y) (hye : Even y)
    (hcop : Nat.Coprime x y) (ht : 1 ≤ t)
    (hv : padicValNat 2 (x ^ 2 - 1) + t - 1 < 2 ^ t * padicValNat 2 y)
    (hlog : (2 : ℝ) ^ (padicValNat 2 (x ^ 2 - 1) - 3) ≤ Real.logb 2 (max x y)) (s : ℕ) :
    ¬ x ^ 2 ^ t + y ^ 2 ^ t ∣ Nat.fermatNumber s := by
  intro hdvd
  set w := padicValNat 2 (x ^ 2 - 1) with hw
  set T := 2 ^ t with hT
  have hx2 : ¬ 2 ∣ x := by rwa [← even_iff_two_dvd, Nat.not_even_iff_odd]
  -- LTE for exponents `2` and `T`
  have lte2 := padicValNat.pow_two_sub_one (by omega : 1 < x) hx2 (n := 2) (by norm_num) even_two
  have lteT := padicValNat.pow_two_sub_one (by omega : 1 < x) hx2 (n := T) (by positivity)
    ((Nat.even_pow' (by omega)).mpr even_two)
  have hvT : padicValNat 2 T = t := by rw [hT, padicValNat.prime_pow]
  have hv2 : padicValNat 2 2 = 1 := padicValNat_self
  have hw3 : 3 ≤ w := by
    have h8 : 8 ∣ x ^ 2 - 1 := by
      obtain ⟨u, rfl⟩ := hxo
      have : (2 * u + 1) ^ 2 - 1 = 4 * (u * (u + 1)) := by ring_nf; omega
      rw [this]
      obtain ⟨v, hv⟩ := Nat.even_mul_succ_self u
      rw [hv]; exact ⟨v, by ring⟩
    have : x ^ 2 - 1 ≠ 0 := by have : 9 ≤ x ^ 2 := by nlinarith
                               omega
    exact (padicValNat_dvd_iff_le this).mp (by simpa using h8)
  have hxT1 : padicValNat 2 (x ^ T - 1) = w + t - 1 := by omega
  have hTpos : 2 ≤ T := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ T := Nat.pow_le_pow_right (by norm_num) ht
  have hxT0 : x ^ T - 1 ≠ 0 := by
    have : x ≤ x ^ T := Nat.le_self_pow (by omega) x
    omega
  have hxTge : 1 ≤ x ^ T := Nat.one_le_pow _ _ (by omega)
  -- `v_2(A - 1) = w + t - 1`
  set A := x ^ T + y ^ T with hAdef
  have hA1 : A - 1 = (x ^ T - 1) + y ^ T := by omega
  have hyT : 2 ^ (w + t) ∣ y ^ T := by
    have h := pow_padicValNat_dvd (p := 2) (n := y)
    have h' : 2 ^ (T * padicValNat 2 y) ∣ y ^ T := by
      rw [pow_mul']; exact pow_dvd_pow_of_dvd h T
    exact (Nat.pow_dvd_pow 2 (by omega)).trans h'
  have hvA : padicValNat 2 (A - 1) = w + t - 1 := by
    have hne : x ^ T - 1 ≠ 0 := hxT0
    apply padicValNat_two_eq_of_dvd (by omega)
    · rw [hA1]
      refine dvd_add ?_ ((Nat.pow_dvd_pow 2 (by omega)).trans hyT)
      rw [← hxT1]; exact pow_padicValNat_dvd
    · rw [hA1]
      intro h
      have h' : 2 ^ (w + t - 1 + 1) ∣ x ^ T - 1 := by
        have h3 : 2 ^ (w + t - 1 + 1) ∣ y ^ T := (Nat.pow_dvd_pow 2 (by omega)).trans hyT
        exact (Nat.dvd_add_left h3).mp h
      rw [← hxT1] at h'
      exact pow_succ_padicValNat_not_dvd hne h'
  -- size
  have hyT4 : 4 ≤ y ^ T := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ y ^ 2 := Nat.pow_le_pow_left hy2 2
      _ ≤ y ^ T := Nat.pow_le_pow_right (by omega) hTpos
  have hxT4 : 4 ≤ x ^ T := by
    calc 4 ≤ 3 ^ 2 := by norm_num
      _ ≤ x ^ 2 := Nat.pow_le_pow_left hx3 2
      _ ≤ x ^ T := Nat.pow_le_pow_right (by omega) hTpos
  have hA13 : 13 ≤ A := by
    have : 9 ≤ x ^ T := by
      calc 9 = 3 ^ 2 := by norm_num
        _ ≤ x ^ 2 := Nat.pow_le_pow_left hx3 2
        _ ≤ x ^ T := Nat.pow_le_pow_right (by omega) hTpos
    omega
  have hmax : (max x y) ^ T < A - 1 := by
    rcases le_total x y with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; omega
  have hs : 2 ≤ s := by
    by_contra hs
    have := Nat.le_of_dvd (by have := Nat.three_le_fermatNumber s; omega) hdvd
    interval_cases s <;> norm_num [Nat.fermatNumber] at this <;> omega
  have h2a := (prop_2adic hs (by omega) hdvd).2
  rw [hvA] at h2a
  have hmpos : (0 : ℝ) < ((max x y : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < max x y by omega)
  have hlt : Real.logb 2 (((max x y : ℕ) : ℝ) ^ T) < Real.logb 2 ((A : ℝ) - 1) := by
    apply Real.logb_lt_logb (by norm_num) (by positivity)
    have : (((max x y) ^ T : ℕ) : ℝ) < ((A - 1 : ℕ) : ℝ) := by exact_mod_cast hmax
    rw [Nat.cast_sub (by omega)] at this
    push_cast at this
    simpa using this
  rw [Real.logb_pow] at hlt
  have hlog' : (2 : ℝ) ^ (w - 3) ≤ Real.logb 2 ((max x y : ℕ) : ℝ) := by
    simpa [Nat.cast_max] using hlog
  have hTr : ((T : ℕ) : ℝ) = (2 : ℝ) ^ t := by rw [hT]; push_cast; ring
  have key : (2 : ℝ) ^ (w + t - 1 - 2) ≤ (T : ℝ) * Real.logb 2 ((max x y : ℕ) : ℝ) := by
    rw [hTr, show w + t - 1 - 2 = t + (w - 3) by omega, pow_add]
    exact mul_le_mul_of_nonneg_left hlog' (by positivity)
  linarith

/-- Corollary `cor:2adic`, special case: `2^(2^n) + 3^(2^n)` divides no Fermat number (`n ≥ 1`). -/
theorem two_three_not_dvd_fermat {n : ℕ} (hn : 1 ≤ n) (s : ℕ) :
    ¬ 2 ^ 2 ^ n + 3 ^ 2 ^ n ∣ Nat.fermatNumber s := by
  rw [add_comm]
  rcases (show n = 1 ∨ n = 2 ∨ 3 ≤ n by omega) with rfl | rfl | h3
  · -- `13`: `ord_13(2) = 12`
    intro h
    have hp : (13 : ℕ).Prime := by norm_num
    have hord := orderOf_two_of_dvd_fermat hp (by simpa [Nat.fermatNumber] using h)
    have h12 : orderOf (2 : ZMod 13) = 12 := by
      rw [orderOf_eq_iff (by norm_num)]; decide
    rw [h12] at hord
    have h4 : (2 : ℕ) ^ (s + 1) ∣ 12 := hord ▸ dvd_refl _
    have : s + 1 ≤ 3 := by
      by_contra hc
      have : 2 ^ 4 ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have := Nat.le_of_dvd (by norm_num) h4
      omega
    have hs : s ≤ 4 := by omega
    interval_cases s <;> norm_num at hord
  · intro h
    have hp : (97 : ℕ).Prime := by norm_num
    have hord := orderOf_two_of_dvd_fermat hp (by simpa [Nat.fermatNumber] using h)
    have h48 : orderOf (2 : ZMod 97) = 48 := by
      rw [orderOf_eq_iff (by norm_num)]; decide
    rw [h48] at hord
    have h4 : (2 : ℕ) ^ (s + 1) ∣ 48 := hord ▸ dvd_refl _
    have : s + 1 ≤ 5 := by
      by_contra hc
      have : 2 ^ 6 ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have := Nat.le_of_dvd (by norm_num) h4
      omega
    have hs : s ≤ 4 := by omega
    interval_cases s <;> norm_num at hord
  · have hw : padicValNat 2 (3 ^ 2 - 1) = 3 := by
      rw [show 3 ^ 2 - 1 = 2 ^ 3 by norm_num, padicValNat.prime_pow]
    have hy : padicValNat 2 2 = 1 := padicValNat_self
    refine cor_2adic (x := 3) (y := 2) le_rfl (by decide) le_rfl even_two (by norm_num)
      (by omega) ?_ ?_ s
    · rw [hw, hy, mul_one]
      have : ∀ m, m + 5 < 2 ^ (m + 3) := by
        intro m
        induction m with
        | zero => norm_num
        | succ m ih => rw [pow_succ]; omega
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      have := this m
      omega
    · rw [hw]
      norm_num
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by norm_num)]
      norm_num

end SPrimes

#print axioms SPrimes.prop_div
#print axioms SPrimes.cor_div_a
#print axioms SPrimes.cor_div_b
#print axioms SPrimes.cor_div_c
#print axioms SPrimes.prop_euler
#print axioms SPrimes.ex_641
#print axioms SPrimes.prop_2adic
#print axioms SPrimes.cor_2adic
#print axioms SPrimes.two_three_not_dvd_fermat
