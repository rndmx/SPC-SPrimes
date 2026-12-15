import SEANAT.Spectrum

/-!
# Points in some spectrum, points in no spectrum: the part without Schanuel's conjecture

* `exists_mem_Sp_iff`: `r > 0` lies in some spectrum iff evaluation at `r` is not injective.
* `exists_mem_Sp_of_isAlgebraic`: every real algebraic `a > 0` lies in some spectrum.
* `sqrt_two_mem_Sp`, `cbrt_three_mem_Sp`: the two examples after that proposition.
* `not_mem_Sp_of_algebraicIndependent`: if the `tau l r` are algebraically independent over `ℚ`,
  then `r` lies in no spectrum.
-/

namespace SEANAT

noncomputable section

/-- A real `r > 0` lies in some spectrum iff evaluation at `r` is not injective. -/
theorem exists_mem_Sp_iff {r : ℝ} (hr : 0 < r) :
    (∃ f : NatFun, r ∈ Sp f) ↔ ¬ Function.Injective (fun f : NatFun ↦ value f r) := by
  constructor
  · rintro ⟨f, -, g, hgf, hv⟩ hinj
    exact hgf (hinj hv)
  · intro h
    simp only [Function.Injective, not_forall] at h
    obtain ⟨g, f, hv, hne⟩ := h
    exact ⟨f, hr, g, hne, hv⟩

/-- The monomial `x ^ n` is a natural function. -/
theorem exists_natFun_pow (n : ℕ) : ∃ f : NatFun, ∀ r : ℝ, 0 < r → value f r = r ^ n := by
  induction n with
  | zero => exact ⟨1, fun r hr ↦ by rw [value_one' hr, pow_zero]⟩
  | succ n ih =>
    obtain ⟨f, hf⟩ := ih
    exact ⟨f * input, fun r hr ↦ by rw [value_mul _ _ hr, hf r hr, value_input hr, pow_succ]⟩

/-- The monomial `(a + 1) x ^ n` is a natural function. -/
theorem exists_natFun_monomial (n a : ℕ) :
    ∃ f : NatFun, ∀ r : ℝ, 0 < r → value f r = ((a + 1 : ℕ) : ℝ) * r ^ n := by
  obtain ⟨g, hg⟩ := exists_natFun_pow n
  induction a with
  | zero => exact ⟨g, fun r hr ↦ by rw [hg r hr]; simp⟩
  | succ a ih =>
    obtain ⟨f, hf⟩ := ih
    exact ⟨f + g, fun r hr ↦ by rw [value_add _ _ hr, hf r hr, hg r hr]; push_cast; ring⟩

/-- Every non-zero polynomial in `ℕ[x]` is a natural function. -/
theorem exists_natFun_polynomial (p : Polynomial ℕ) :
    p ≠ 0 → ∃ f : NatFun, ∀ r : ℝ, 0 < r → value f r = Polynomial.aeval r p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    intro h
    by_cases hp0 : p = 0
    · subst hp0
      rw [zero_add] at h ⊢
      exact hq h
    by_cases hq0 : q = 0
    · subst hq0
      rw [add_zero]
      exact hp hp0
    obtain ⟨f, hf⟩ := hp hp0
    obtain ⟨g, hg⟩ := hq hq0
    exact ⟨f + g, fun r hr ↦ by rw [value_add _ _ hr, hf r hr, hg r hr, map_add]⟩
  | monomial n a =>
    intro h
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 :=
      Nat.exists_eq_succ_of_ne_zero (fun h0 ↦ h (by rw [h0, Polynomial.monomial_zero_right]))
    obtain ⟨f, hf⟩ := exists_natFun_monomial n b
    exact ⟨f, fun r hr ↦ by rw [hf r hr, Polynomial.aeval_monomial]; simp⟩

/-- Every integer polynomial is a difference `m₊ - m₋` of polynomials with coefficients in `ℕ`. -/
theorem exists_sub_nat (p : Polynomial ℤ) : ∃ u v : Polynomial ℕ,
    ∀ r : ℝ, Polynomial.aeval r p = Polynomial.aeval r u - Polynomial.aeval r v := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨u, v, h⟩ := hp
    obtain ⟨u', v', h'⟩ := hq
    exact ⟨u + u', v + v', fun r ↦ by simp only [map_add, h r, h' r]; ring⟩
  | monomial n a =>
    refine ⟨Polynomial.monomial n a.toNat, Polynomial.monomial n (-a).toNat, fun r ↦ ?_⟩
    have h : (a : ℝ) = (a.toNat : ℝ) - ((-a).toNat : ℝ) := by
      exact_mod_cast (Int.toNat_sub_toNat_neg a).symm
    simp only [Polynomial.aeval_monomial, eq_intCast, eq_natCast, h]
    ring

/-- **Proposition** (`sp:prop:alg`). Every real algebraic number `a > 0` lies in some spectrum. -/
theorem exists_mem_Sp_of_isAlgebraic {a : ℝ} (ha : 0 < a) (halg : IsAlgebraic ℚ a) :
    ∃ f : NatFun, a ∈ Sp f := by
  obtain ⟨p, hp0, hpa⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).2 halg
  obtain ⟨u, v, huv⟩ := exists_sub_nat p
  have heq : Polynomial.aeval a u = Polynomial.aeval a v := by
    rw [← sub_eq_zero, ← huv, hpa]
  -- a polynomial vanishing at all `r > 0` is zero
  have hne : ¬ ∀ r : ℝ, 0 < r → Polynomial.aeval r u = Polynomial.aeval r v := by
    intro h
    apply hp0
    apply Polynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective
    rw [Polynomial.map_zero]
    refine Polynomial.eq_zero_of_infinite_isRoot _ ((Set.Ioi_infinite (0 : ℝ)).mono fun r hr ↦ ?_)
    have h1 : Polynomial.aeval r p = 0 := by rw [huv, h r hr, sub_self]
    rwa [Polynomial.aeval_def, algebraMap_int_real, ← Polynomial.eval_map] at h1
  -- both parts are non-zero since `a > 0`
  have hu : u ≠ 0 := by
    rintro rfl
    have hv : v ≠ 0 := by rintro rfl; exact hne fun _ _ ↦ rfl
    obtain ⟨g, hg⟩ := exists_natFun_polynomial v hv
    have := value_pos g ha
    rw [hg a ha, ← heq, map_zero] at this
    exact lt_irrefl _ this
  obtain ⟨f, hf⟩ := exists_natFun_polynomial u hu
  have hv : v ≠ 0 := by
    rintro rfl
    have := value_pos f ha
    rw [hf a ha, heq, map_zero] at this
    exact lt_irrefl _ this
  obtain ⟨g, hg⟩ := exists_natFun_polynomial v hv
  refine ⟨f, ha, g, ?_, by rw [hf a ha, hg a ha, heq]⟩
  rintro rfl
  exact hne fun r hr ↦ by rw [← hf r hr, ← hg r hr]

/-- `√2 ∈ Sp(2)`, since `x ^ 2 = 2` at `√2`. -/
theorem sqrt_two_mem_Sp : √2 ∈ Sp (1 + 1) := by
  have h2 : (0 : ℝ) < √2 := by positivity
  refine ⟨h2, input * input, fun h ↦ ?_, ?_⟩
  · have := congrArg (fun f ↦ value f 1) h
    simp only [value_mul _ _ one_pos, value_add _ _ one_pos, value_input one_pos,
      value_one' one_pos] at this
    norm_num at this
  · rw [value_mul _ _ h2, value_add _ _ h2, value_input h2, value_one' h2,
      Real.mul_self_sqrt (by norm_num)]
    norm_num

/-- `3 ^ (1/3) ∈ Sp(3)`, since `x ^ 3 = 3` at `3 ^ (1/3)`. -/
theorem cbrt_three_mem_Sp : (3 : ℝ) ^ (1 / 3 : ℝ) ∈ Sp (1 + 1 + 1) := by
  have h3 : (0 : ℝ) < (3 : ℝ) ^ (1 / 3 : ℝ) := by positivity
  have hc : ((3 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  refine ⟨h3, input * input * input, fun h ↦ ?_, ?_⟩
  · have := congrArg (fun f ↦ value f 1) h
    simp only [value_mul _ _ one_pos, value_add _ _ one_pos, value_input one_pos,
      value_one' one_pos] at this
    norm_num at this
  · simp only [value_mul _ _ h3, value_add _ _ h3, value_input h3, value_one' h3]
    linear_combination hc

/-- If the `tau l r` are algebraically independent over `ℚ`, evaluation at `r` is injective. -/
theorem value_injective_of_algebraicIndependent {r : ℝ} (hr : 0 < r)
    (h : AlgebraicIndependent ℚ (fun l ↦ tau l r)) :
    Function.Injective (fun f : NatFun ↦ value f r) := by
  intro f g hfg
  have key : ∀ p : MvPolynomial ℕ ℕ,
      MvPolynomial.aeval (fun l ↦ tau l r) (MvPolynomial.map (algebraMap ℕ ℚ) p) = evalAt p r :=
    fun p ↦ MvPolynomial.aeval_map_algebraMap ℚ _ p
  apply P_injective
  apply MvPolynomial.map_injective (algebraMap ℕ ℚ) Nat.cast_injective
  apply h
  rw [key, key, ← value_eq_evalAt f hr, ← value_eq_evalAt g hr]
  exact hfg

/-- **Lemma** (`sp:lem:indep-inj`). If the `tau l r`, `l ≥ 0`, are algebraically independent over
`ℚ`, then `r` lies in no spectrum. -/
theorem not_mem_Sp_of_algebraicIndependent {r : ℝ} (hr : 0 < r)
    (h : AlgebraicIndependent ℚ (fun l ↦ tau l r)) (f : NatFun) : r ∉ Sp f := fun hf ↦
  (exists_mem_Sp_iff hr).1 ⟨f, hf⟩ (value_injective_of_algebraicIndependent hr h)

end

end SEANAT
