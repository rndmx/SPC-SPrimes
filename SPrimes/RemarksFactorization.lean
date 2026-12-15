import SPrimes.Factorization
import SPrimes.RigidFamilies

/-!
# Remark 9.4 (b), explicit form, and the paragraph after Corollary 11.2

* `rem_fact_b_explicit`: `P(F) = X_l + 1`, `P(2^n) = X_j` and `P(f) = X_l X_{l'} + 1` with
  `l' = ν(X_l + 2, X_j)`, for `f(n) = (2F_n + 2)^{2^n} + 1`.
* `not_dvd_X_mul_X_add_one`, `rem_fact_b_of_not_dvd`: `X_l + 1 ∤ X_l X_{l'} + 1` in `ℤ[X]`, hence
  `f` is not the product of `F` and a natural function.
* `IsRigid.elev`, `IsRigid.comp`, `fermat_pow_self_isRigid`: `g^h` and `g ∘ s` are rigid when `g`
  is rigid; `n ↦ F_n^n` is rigid.
* `nf_fermat_pow_input`, `fermat_pow_input_addAtomic`, `fermat_pow_input_ne_phiNF`:
  `P(F_n^n) = X_{ν(X_l + 1, X_0)}` is a single variable, so `F_n^n` is not a sum of two natural
  functions, in particular not of the form `Φ_r(X^h, Y^h)`.
-/

open Natfunbasis MvPolynomial
open Natfunbasis.NormalForm.ExpressionNormalizerAssembly (evaluateReal evaluateReal_X evaluateReal_mul
  evaluateReal_add evaluateReal_pow evaluateReal_one)

namespace SPrimes.Factorization

noncomputable section

local notation "tau" => Wilkie.canonicalGeneratorSequence.canonicalRealization.tau

/-! ## The bases `X_l + c` -/

/-- The base `X_l + c` at stage `l + 1`. -/
def pShift (l c : ℕ) : Wilkie.StagePolynomial (l + 1) := X (Fin.last l).succ + C (c : ℤ)

theorem pShift_irreducible (l c : ℕ) : Irreducible (pShift l c) := by
  apply MvPolynomial.irreducible_of_totalDegree_eq_one
  · rw [pShift, totalDegree_add_eq_left_of_totalDegree_lt, totalDegree_X]
    rw [totalDegree_C, totalDegree_X]; norm_num
  · intro x hx
    have h := hx (Finsupp.single (Fin.last l).succ 1)
    rw [pShift, coeff_add, coeff_X, coeff_C, if_neg (Finsupp.single_ne_zero.mpr one_ne_zero).symm,
      add_zero, if_pos rfl] at h
    exact isUnit_of_dvd_one h

theorem pShift_adm (l : ℕ) {c : ℕ} (hc : 0 < c) : Wilkie.IsAdmissibleIrreducible (pShift l c) where
  positive := by
    intro a ha
    have h1 := ha (Fin.last l).succ
    have h2 : (0 : ℝ) < c := by exact_mod_cast hc
    rw [pShift, Wilkie.StagePolynomial.evalReal, eval₂_add, eval₂_X, eval₂_C]
    simp only [eq_intCast, Int.cast_natCast]
    linarith
  irreducible := pShift_irreducible l c
  ne_one := Wilkie.ne_one_of_irreducible (pShift_irreducible l c)
  ne_variable := by
    intro i h
    have := congrArg constantCoeff h
    simp only [pShift, map_add, constantCoeff_X, constantCoeff_C, zero_add] at this
    omega

/-- The generators `(X_l + c)^μ`. -/
theorem exists_index_shift (l : ℕ) {c : ℕ} (hc : 0 < c) (μ : ℕ →₀ ℕ) (hμ : μ ≠ 0) :
    ∃ i, ∀ y, tau i y = Real.rpow (tau l y + c) (evaluateReal (monomial μ 1) y) := by
  obtain ⟨i, -, h⟩ := exists_index (Wilkie.Base.irreducible (pShift l c) (pShift_adm l hc))
    (monoAt μ hμ)
  refine ⟨i, fun y ↦ ?_⟩
  rw [h y, monoAt_eval]
  congr 1
  show eval₂ (Int.castRingHom ℝ) (Wilkie.recursiveAssignment tau (l + 1) y) (pShift l c) = _
  rw [pShift, eval₂_add, eval₂_X, eval₂_C, Wilkie.recursiveAssignment_auxiliary]
  simp

/-! ## Remark 9.4 (b) -/

/-- `P(2^n) = X_j`, with `τ_j(y) = 2^y`. -/
theorem nf_two_pow_input :
    ∃ j, nf (two ^ NaturalFunction.input) = X (j + 1) ∧ ∀ y, tau j y = Real.rpow 2 y.1 := by
  obtain ⟨j, hj⟩ := exists_index_two (Finsupp.single 0 1) (by simp)
  have hj' : ∀ y, tau j y = Real.rpow 2 y.1 := fun y ↦ by
    rw [hj y, ← X_eq_monomial, evaluateReal_X_zero]
  exact ⟨j, X_eq_of_tau fun y ↦ by rw [hj' y, eval_nf_pow, eval_two, eval_input], hj'⟩

/-- `P(F) = X_l + 1` and `P(2^n) = X_j`, with `τ_l = 2^{τ_j}`. -/
theorem nf_fermat_tau : ∃ l j, nf fermat = X (l + 1) + 1 ∧
    nf (two ^ NaturalFunction.input) = X (j + 1) ∧ ∀ y, tau l y = Real.rpow 2 (tau j y) := by
  obtain ⟨l, hl⟩ := nf_fermat
  obtain ⟨j, hj, -⟩ := nf_two_pow_input
  refine ⟨l, j, hl, hj, fun y ↦ ?_⟩
  have h := congrArg (fun p ↦ evaluateReal p y) hl
  simp only [fermat, fermatComp, eval_nf_add, eval_nf_pow, eval_two, hj, eval_one',
    evaluateReal_add, evaluateReal_one, evaluateReal_X_succ] at h
  linarith

/-- **Remark 9.4 (b)**, explicit form: `P(F) = X_l + 1`, `P(2^n) = X_j`, and
`P(f) = X_l X_{l'} + 1` where `τ_{l'} = (τ_l + 2)^{τ_j}`, i.e. `l' = ν(X_l + 2, X_j)`. -/
theorem rem_fact_b_explicit : ∃ l j l', nf fermat = X (l + 1) + 1 ∧
    nf (two ^ NaturalFunction.input) = X (j + 1) ∧
    (∀ y, tau l' y = Real.rpow (tau l y + 2) (tau j y)) ∧
    nf fB = X (l + 1) * X (l' + 1) + 1 := by
  obtain ⟨l, j, hl, hj, hlj⟩ := nf_fermat_tau
  obtain ⟨l', hl'⟩ := exists_index_shift l (c := 2) (by norm_num) (Finsupp.single (j + 1) 1)
    (by simp)
  have hl'' : ∀ y, tau l' y = Real.rpow (tau l y + 2) (tau j y) := fun y ↦ by
    rw [hl' y, ← X_eq_monomial, evaluateReal_X_succ]; norm_num
  refine ⟨l, j, l', hl, hj, hl'', ?_⟩
  rw [fB, nf_add, nf_one]
  congr 1
  apply evaluateReal_injective
  intro y
  have hbase : evaluateReal (nf (two * fermat + two)) y = 2 * (tau l y + 2) := by
    rw [eval_nf_add, eval_nf_mul, eval_two, hl, evaluateReal_add, evaluateReal_X_succ,
      evaluateReal_one]
    ring
  rw [eval_nf_pow, hbase, hj, evaluateReal_mul, evaluateReal_X_succ, evaluateReal_X_succ,
    evaluateReal_X_succ, hl'' y, hlj y]
  simp only [Real.rpow_eq_pow]
  rw [Real.mul_rpow (by norm_num) (by positivity)]

/-- `X_l + 1` does not divide `X_l X_{l'} + 1` in `ℤ[X]`: evaluate at `X_l = -1` and the other
variables `0`. -/
theorem not_dvd_X_mul_X_add_one (l l' : ℕ) :
    ¬ (X l + 1 : MvPolynomial ℕ ℤ) ∣ X l * X l' + 1 := by
  intro h
  have h' := map_dvd (MvPolynomial.eval fun i : ℕ ↦ if i = l then (-1 : ℤ) else 0) h
  by_cases hll : l' = l
  · subst hll; simp at h'
  · simp [hll] at h'

/-- Remark 9.4 (b), the argument of the text: since `P(F) = X_l + 1` does not divide
`P(f) = X_l X_{l'} + 1` in `ℤ[X]`, `f` is not the product of `F` and a natural function. -/
theorem rem_fact_b_of_not_dvd (h : NaturalFunction) : fB ≠ fermat * h := by
  intro hfh
  obtain ⟨l, -, l', hl, -, -, hf⟩ := rem_fact_b_explicit
  have hdvd : nf fermat ∣ nf fB := ⟨nf h, by rw [hfh, nf_mul]⟩
  rw [hl, hf] at hdvd
  have := map_dvd (MvPolynomial.map (Nat.castRingHom ℤ)) hdvd
  simp only [map_add, map_mul, map_X, map_one] at this
  exact not_dvd_X_mul_X_add_one (l + 1) (l' + 1) this

/-! ## The paragraph after Corollary 11.2: `F_n^n` -/

/-- `P(F_n^n) = X_i` with `τ_i(y) = (τ_l(y) + 1)^y`, i.e. `i = ν(X_l + 1, X_0)`. -/
theorem nf_fermat_pow_input : ∃ l i, nf fermat = X (l + 1) + 1 ∧
    (∀ y, tau i y = Real.rpow (tau l y + 1) y.1) ∧
    nf (fermat ^ NaturalFunction.input) = X (i + 1) := by
  obtain ⟨l, hl⟩ := nf_fermat
  obtain ⟨i, hi⟩ := exists_index_shift l (c := 1) one_pos (Finsupp.single 0 1) (by simp)
  have hi' : ∀ y, tau i y = Real.rpow (tau l y + 1) y.1 := fun y ↦ by
    rw [hi y, ← X_eq_monomial, evaluateReal_X_zero]; norm_num
  refine ⟨l, i, hl, hi', X_eq_of_tau fun y ↦ ?_⟩
  rw [hi' y, eval_nf_pow, hl, eval_input, evaluateReal_add, evaluateReal_X_succ, evaluateReal_one]

/-- `F_n^n` is not a sum of two natural functions. -/
theorem fermat_pow_input_addAtomic :
    NaturalFunction.AddAtomic (fermat ^ NaturalFunction.input) := by
  rintro ⟨a, b, hab⟩
  obtain ⟨-, i, -, -, hi⟩ := nf_fermat_pow_input
  have h := congrArg wt (congrArg nf hab)
  rw [hi, nf_add, wt_add, X_eq_monomial, wt_monomial] at h
  have ha := one_le_wt (nf_ne_zero a)
  have hb := one_le_wt (nf_ne_zero b)
  omega

/-- `Φ_r(x, y) = Σ_{i<r} x^i y^{r-1-i}` for natural functions, through
`Φ_{r+2} = x^{r+1} + y Φ_{r+1}`. -/
def phiNF : ℕ → NaturalFunction → NaturalFunction → NaturalFunction
  | 0, _, _ => 1
  | 1, _, _ => 1
  | r + 2, x, y => x ^ (r + 1) + y * phiNF (r + 1) x y

theorem npow_apply (x : NaturalFunction) (k : ℕ) (n : PosNat) : (x ^ k) n = x n ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, NaturalFunction.mul_apply, ih, pow_succ]

theorem Phi_succ_succ (r a b : ℕ) : Phi (r + 2) a b = a ^ (r + 1) + b * Phi (r + 1) a b := by
  unfold Phi
  rw [Finset.sum_range_succ, Finset.mul_sum, add_comm]
  congr 1
  · simp
  · apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [show r + 2 - 1 - i = (r + 1 - 1 - i) + 1 by omega, pow_succ]
    ring

theorem phiNF_apply {r : ℕ} (hr : 1 ≤ r) (x y : NaturalFunction) (n : PosNat) :
    phiNF r x y n = Phi r (x n) (y n) := by
  induction r, hr using Nat.le_induction with
  | base => simp [phiNF, Phi]
  | succ r hr ih =>
    obtain ⟨r, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    rw [phiNF, NaturalFunction.add_apply, NaturalFunction.mul_apply, ih, npow_apply, Phi_succ_succ]

/-- `F_n^n` is not of the form `Φ_r(X^h, Y^h)`, `r ≥ 2`. -/
theorem fermat_pow_input_ne_phiNF {r : ℕ} (hr : 2 ≤ r) (X Y h : NaturalFunction) :
    fermat ^ NaturalFunction.input ≠ phiNF r (X ^ h) (Y ^ h) := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 2 := ⟨r - 2, by omega⟩
  intro e
  exact fermat_pow_input_addAtomic ⟨_, _, e⟩

end

end SPrimes.Factorization

namespace SPrimes

open SPCL

/-- If `g` is rigid, then `g^h` is rigid for every natural function `h`. -/
theorem IsRigid.elev {g h : ℕ+ → ℕ+} (hg : IsRigid g) (hh : IsNatural h) :
    IsRigid (fun n => g n ^ (h n : ℕ)) := by
  refine ⟨IsNatural.elev hg.1 hh, ?_, fun p hp => (hg.2.2 p hp).subset fun n hn => ?_⟩
  · rintro ⟨c, hc⟩
    have h1 := hg.1.le_apply hg.2.1 (c + 1)
    have h2 : g (c + 1) ≤ g (c + 1) ^ (h (c + 1) : ℕ) := by
      have : ((g (c + 1) : ℕ)) ≤ (g (c + 1) : ℕ) ^ (h (c + 1) : ℕ) :=
        Nat.le_self_pow (h (c + 1)).ne_zero _
      exact_mod_cast this
    have hc' := hc (c + 1)
    simp only at hc'
    rw [hc'] at h2
    have : (c : ℕ) + 1 ≤ c := by exact_mod_cast (h1.trans h2 : c + 1 ≤ c)
    omega
  · have hn' : p ∣ (g n : ℕ) ^ (h n : ℕ) := by simpa [PNat.pow_coe] using hn
    exact hp.dvd_of_dvd_pow hn'

/-- If `g` is rigid, then `g ∘ s` is rigid for every non-constant natural function `s`. -/
theorem IsRigid.comp {g s : ℕ+ → ℕ+} (hg : IsRigid g) (hs : IsNatural s)
    (hsc : ¬ ∃ c, ∀ n, s n = c) : IsRigid (g ∘ s) := by
  have hinj := (hs.strictMono_of_not_const hsc).injective
  refine ⟨hg.1.comp hs, ?_, fun p hp => ?_⟩
  swap
  · exact ((hg.2.2 p hp).preimage (f := s) hinj.injOn).subset fun n hn => hn
  rintro ⟨c, hc⟩
  have h1 := hs.le_apply hsc (c + 1)
  have h2 := hg.1.le_apply hg.2.1 (s (c + 1))
  have h3 := hc (c + 1)
  simp only [Function.comp_apply] at h3
  rw [h3] at h2
  have : (c : ℕ) + 1 ≤ c := by exact_mod_cast (h1.trans h2 : c + 1 ≤ c)
  omega

/-- `n ↦ F_n^n` is rigid. -/
theorem fermat_pow_self_isRigid : IsRigid (fun n => fermatFn n ^ (n : ℕ)) :=
  fermatFn_isRigid.elev IsNatural.id

end SPrimes
