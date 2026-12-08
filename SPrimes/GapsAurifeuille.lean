import SPrimes.Aurifeuille

/-!
# Remark 6.4 (rem:aur) for every prime `ℓ ≡ 1 (mod 4)`

For a prime `ℓ ≡ 1 (mod 4)` and `y ≥ 1`, `Φ_ℓ(ℓ y^2) = N_+ N_-` with
`N_± = ∏_{a=1}^{ℓ-1} (yG ± (a/ℓ) ζ^a)`, where `ζ` is a primitive `ℓ`-th root of unity and
`G = ∑ (a/ℓ) ζ^a` the quadratic Gauss sum (`G^2 = ℓ`). `N_±` are rational integers of absolute
value `> 1`; hence every value `Φ_ℓ(ℓ^{ℓ^n})` is composite.

The integrality of `N_±` is proved as follows (instead of the Galois action used in the paper):
`N_±` is the value at `ζ^c` of one integer polynomial `Q` for every `c = 1, …, ℓ-1` (this is the
computation of the paper: `ζ ↦ ζ^c` maps `G` to `(c/ℓ) G` and permutes the factors up to the
signs `(c/ℓ)`, whose product is `1`). Summing over `c = 0, …, ℓ-1` gives
`(ℓ - 1) N_± ∈ ℤ`, so `N_±` is rational; it is an algebraic integer, hence an integer.

Main results: `aurifeuille_gauss`, `aurifeuille_general`, `rem_6_4`, `rem_6_4_not_prime`.
-/

namespace SPrimes

namespace AurGen

open Polynomial Finset

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

local instance neZeroOfFact : NeZero ℓ := ⟨hℓ.out.ne_zero⟩

/-- A primitive `ℓ`-th root of unity in `ℂ`. -/
noncomputable def ζ (ℓ : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / ℓ)

lemma hζ : IsPrimitiveRoot (ζ ℓ) ℓ := Complex.isPrimitiveRoot_exp ℓ hℓ.out.ne_zero

/-- `ψ(a) = ζ^a`. -/
noncomputable def ψ (ℓ : ℕ) [Fact ℓ.Prime] : AddChar (ZMod ℓ) ℂ :=
  AddChar.zmodChar ℓ (hζ (ℓ := ℓ)).pow_eq_one

lemma ψ_apply (a : ZMod ℓ) : ψ ℓ a = ζ ℓ ^ a.val := rfl

lemma ψ_natCast (n : ℕ) : ψ ℓ (n : ZMod ℓ) = ζ ℓ ^ n :=
  AddChar.zmodChar_apply' _ n

lemma ψ_prim : (ψ ℓ).IsPrimitive := AddChar.zmodChar_primitive_of_primitive_root ℓ hζ

lemma ψ_injective : Function.Injective (ψ ℓ) := by
  intro a b h
  rw [ψ_apply, ψ_apply] at h
  exact ZMod.val_injective ℓ (hζ.pow_inj (ZMod.val_lt a) (ZMod.val_lt b) h)

lemma norm_ψ (a : ZMod ℓ) : ‖ψ ℓ a‖ = 1 := by
  rw [ψ_apply, norm_pow, hζ.norm'_eq_one hℓ.out.ne_zero, one_pow]

/-- The quadratic character with values in `ℂ`. -/
noncomputable def χ (ℓ : ℕ) [Fact ℓ.Prime] : MulChar (ZMod ℓ) ℂ :=
  (quadraticChar (ZMod ℓ)).ringHomComp (Int.castRingHom ℂ)

lemma χ_apply (a : ZMod ℓ) : χ ℓ a = ((quadraticChar (ZMod ℓ) a : ℤ) : ℂ) := rfl

lemma χ_sq {a : ZMod ℓ} (ha : a ≠ 0) : χ ℓ a ^ 2 = 1 := by
  rw [χ_apply, ← Int.cast_pow, quadraticChar_sq_one ha, Int.cast_one]

lemma norm_χ {a : ZMod ℓ} (ha : a ≠ 0) : ‖χ ℓ a‖ = 1 := by
  have h := congrArg norm (χ_sq (ℓ := ℓ) ha)
  rw [norm_pow, norm_one] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h

lemma χ_quadratic : (χ ℓ).IsQuadratic := (quadraticChar_isQuadratic _).comp _

lemma χ_ne_one (hℓ2 : ℓ ≠ 2) : χ ℓ ≠ 1 := by
  rw [χ, MulChar.ringHomComp_ne_one_iff Int.cast_injective]
  exact quadraticChar_ne_one (by rw [ZMod.ringChar_zmod_n]; exact hℓ2)

lemma χ_neg_one (h4 : ℓ % 4 = 1) : χ ℓ (-1) = 1 := by
  have hℓ2 : ℓ ≠ 2 := by omega
  rw [χ_apply, quadraticChar_neg_one (by rw [ZMod.ringChar_zmod_n]; exact hℓ2), ZMod.card,
    ZMod.χ₄_nat_one_mod_four h4, Int.cast_one]

/-- The quadratic Gauss sum. -/
noncomputable def G (ℓ : ℕ) [Fact ℓ.Prime] : ℂ := gaussSum (χ ℓ) (ψ ℓ)

lemma G_sq (h4 : ℓ % 4 = 1) : G ℓ ^ 2 = ℓ := by
  have h := gaussSum_sq (χ_ne_one (ℓ := ℓ) (by omega)) (χ_quadratic (ℓ := ℓ)) (ψ_prim (ℓ := ℓ))
  rw [G, h, χ_neg_one h4, one_mul, ZMod.card]

lemma two_lt_norm_G (h4 : ℓ % 4 = 1) : 2 < ‖G ℓ‖ := by
  have h := congrArg norm (G_sq (ℓ := ℓ) h4)
  rw [norm_pow, Complex.norm_natCast] at h
  have h5 : (5 : ℝ) ≤ ℓ := by
    have := hℓ.out.two_le
    exact_mod_cast (show 5 ≤ ℓ by omega)
  nlinarith [norm_nonneg (G ℓ)]

/-- The nonzero residues. -/
def S (ℓ : ℕ) [Fact ℓ.Prime] : Finset (ZMod ℓ) := (univ : Finset (ZMod ℓ)).erase 0

lemma mem_S {a : ZMod ℓ} : a ∈ S ℓ ↔ a ≠ 0 := by simp [S]

lemma card_S : (S ℓ).card = ℓ - 1 := by
  rw [S, card_erase_of_mem (mem_univ _), card_univ, ZMod.card]

lemma prod_S_mul {M : Type*} [CommMonoid M] {u : ZMod ℓ} (hu : u ≠ 0) (f : ZMod ℓ → M) :
    ∏ a ∈ S ℓ, f (u * a) = ∏ a ∈ S ℓ, f a := by
  refine prod_nbij' (fun a => u * a) (fun a => u⁻¹ * a) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro a ha; rw [mem_S] at ha ⊢; exact mul_ne_zero hu ha
  · intro a ha; rw [mem_S] at ha ⊢; exact mul_ne_zero (inv_ne_zero hu) ha
  · intro a _; simp [← mul_assoc, inv_mul_cancel₀ hu]
  · intro a _; simp [← mul_assoc, mul_inv_cancel₀ hu]

/-- `∏_{a ≠ 0} (x - ζ^a) = 1 + x + ⋯ + x^{ℓ-1}` for `x ≠ 1`. -/
lemma prod_S_sub {x : ℂ} (hx : x ≠ 1) : ∏ a ∈ S ℓ, (x - ψ ℓ a) = ∑ i ∈ range ℓ, x ^ i := by
  have hpos := hℓ.out.pos
  have hroots : nthRootsFinset ℓ (1 : ℂ) = univ.image (ψ ℓ) := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨a, -, rfl⟩ := mem_image.mp hz
      rw [Polynomial.mem_nthRootsFinset hpos]
      rw [ψ_apply, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    · rw [hζ.card_nthRootsFinset, card_image_of_injective _ ψ_injective, card_univ, ZMod.card]
  have h1 := congrArg (Polynomial.eval x) (X_pow_sub_one_eq_prod hpos (hζ (ℓ := ℓ)))
  rw [hroots, prod_image (fun a _ b _ h => ψ_injective h)] at h1
  simp only [eval_sub, eval_pow, eval_X, eval_one, eval_prod, eval_C] at h1
  rw [← mul_prod_erase univ (fun a => x - ψ ℓ a) (mem_univ 0), AddChar.map_zero_eq_one] at h1
  have h2 := geom_sum_mul x ℓ
  have hx1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  apply mul_left_cancel₀ hx1
  rw [mul_comm (x - 1) (∑ i ∈ range ℓ, x ^ i), h2, h1]
  rfl

/-- `N_s = ∏_{a ≠ 0} (yG + s (a/ℓ) ζ^a)`. -/
noncomputable def N (ℓ : ℕ) [Fact ℓ.Prime] (s y : ℂ) : ℂ :=
  ∏ a ∈ S ℓ, (y * G ℓ + s * (χ ℓ a * ψ ℓ a))

/-- `N_+ N_- = Φ_ℓ(ℓ y^2)`. -/
lemma N_mul (h4 : ℓ % 4 = 1) (y : ℂ) (hy : (ℓ : ℂ) * y ^ 2 ≠ 1) :
    N ℓ 1 y * N ℓ (-1) y = ∑ i ∈ range ℓ, ((ℓ : ℂ) * y ^ 2) ^ i := by
  have h2 : (2 : ZMod ℓ) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod ℓ) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := (Nat.prime_dvd_prime_iff_eq hℓ.out Nat.prime_two).mp this
    omega
  rw [N, N, ← prod_mul_distrib, ← prod_S_sub hy, ← prod_S_mul h2 (fun a => (ℓ : ℂ) * y ^ 2 - ψ ℓ a)]
  refine prod_congr rfl fun a ha => ?_
  have ha' : a ≠ 0 := mem_S.mp ha
  have hψ2 : ψ ℓ (2 * a) = ψ ℓ a ^ 2 := by rw [two_mul, AddChar.map_add_eq_mul, sq]
  rw [hψ2]
  have hG := G_sq (ℓ := ℓ) h4
  have hχ := χ_sq (ℓ := ℓ) ha'
  linear_combination y ^ 2 * hG - ψ ℓ a ^ 2 * hχ

/-! ### Integrality of `N_s` -/

/-- `Γ = ∑_b (b/ℓ) X^b ∈ ℤ[X]`. -/
noncomputable def Γ (ℓ : ℕ) [Fact ℓ.Prime] : ℤ[X] :=
  ∑ b : ZMod ℓ, C (quadraticChar (ZMod ℓ) b) * X ^ b.val

/-- `Q_{s,y} = ∏_{a ≠ 0} (y Γ + s (a/ℓ) X^a) ∈ ℤ[X]`. -/
noncomputable def Q (ℓ : ℕ) [Fact ℓ.Prime] (s y : ℤ) : ℤ[X] :=
  ∏ a ∈ S ℓ, (C y * Γ ℓ + C (s * quadraticChar (ZMod ℓ) a) * X ^ a.val)

lemma aeval_Γ (z : ℂ) : aeval z (Γ ℓ) = ∑ b : ZMod ℓ, χ ℓ b * z ^ b.val := by
  simp only [Γ, map_sum, map_mul, aeval_C, map_pow, aeval_X, χ_apply]
  simp only [algebraMap_int_eq, Int.coe_castRingHom]

lemma aeval_Q (s y : ℤ) (z : ℂ) :
    aeval z (Q ℓ s y) = ∏ a ∈ S ℓ, ((y : ℂ) * (∑ b : ZMod ℓ, χ ℓ b * z ^ b.val) +
      (s : ℂ) * (χ ℓ a * z ^ a.val)) := by
  simp only [Q, map_prod, map_add, map_mul, aeval_Γ, map_pow, aeval_X]
  refine prod_congr rfl fun a _ => ?_
  rw [χ_apply a]
  simp only [aeval_C, algebraMap_int_eq, Int.coe_castRingHom]
  ring

lemma pow_val_eq (c : ℕ) (b : ZMod ℓ) : (ζ ℓ ^ c) ^ b.val = ψ ℓ ((c : ZMod ℓ) * b) := by
  rw [← pow_mul, ← ψ_natCast]
  congr 1
  push_cast
  rw [ZMod.natCast_zmod_val]

lemma aeval_Q_pow (h4 : ℓ % 4 = 1) (s y : ℤ) {c : ℕ} (hc : (c : ZMod ℓ) ≠ 0) :
    aeval (ζ ℓ ^ c) (Q ℓ s y) = N ℓ s y := by
  set u : ZMod ℓ := (c : ZMod ℓ) with hu
  have hΓ : ∑ b : ZMod ℓ, χ ℓ b * (ζ ℓ ^ c) ^ b.val = χ ℓ u * G ℓ := by
    simp only [pow_val_eq]
    have := gaussSum_mulShift_eq (χ ℓ) (ψ ℓ) (Units.mk0 u hc)
    rw [χ_quadratic.inv, Units.val_mk0] at this
    rw [G, ← this, gaussSum]
    rfl
  rw [aeval_Q, hΓ, N]
  have hχu := χ_sq (ℓ := ℓ) hc
  have key : ∀ a ∈ S ℓ, (y : ℂ) * (χ ℓ u * G ℓ) + (s : ℂ) * (χ ℓ a * (ζ ℓ ^ c) ^ a.val) =
      χ ℓ u * ((y : ℂ) * G ℓ + (s : ℂ) * (χ ℓ (u * a) * ψ ℓ (u * a))) := by
    intro a _
    rw [pow_val_eq, ← hu, map_mul (χ ℓ) u a]
    linear_combination (-(s : ℂ) * χ ℓ a * ψ ℓ (u * a)) * hχu
  rw [prod_congr rfl key, prod_mul_distrib, prod_const, card_S,
    prod_S_mul (f := fun a => (y : ℂ) * G ℓ + (s : ℂ) * (χ ℓ a * ψ ℓ a)) hc]
  have hodd : ℓ - 1 = 2 * ((ℓ - 1) / 2) := by omega
  rw [hodd, pow_mul, hχu, one_pow, one_mul]

lemma sum_pow_pow (i : ℕ) :
    ∑ c ∈ range ℓ, (ζ ℓ ^ c) ^ i = ((if ℓ ∣ i then (ℓ : ℤ) else 0 : ℤ) : ℂ) := by
  simp_rw [← pow_mul, mul_comm _ i, pow_mul]
  split_ifs with h
  · obtain ⟨t, rfl⟩ := h
    rw [pow_mul, hζ.pow_eq_one, one_pow]
    simp
  · have hp : IsPrimitiveRoot (ζ ℓ ^ i) ℓ :=
      hζ.pow_of_coprime i ((Nat.coprime_comm).mp ((Nat.Prime.coprime_iff_not_dvd hℓ.out).mpr h))
    rw [hp.geom_sum_eq_zero hℓ.out.one_lt]
    simp

lemma sum_aeval_int (P : ℤ[X]) : ∃ T : ℤ, ∑ c ∈ range ℓ, aeval (ζ ℓ ^ c) P = (T : ℂ) := by
  refine ⟨∑ i ∈ range (P.natDegree + 1), P.coeff i * (if ℓ ∣ i then (ℓ : ℤ) else 0), ?_⟩
  simp only [aeval_eq_sum_range]
  rw [sum_comm]
  push_cast
  refine sum_congr rfl fun i _ => ?_
  simp only [zsmul_eq_mul]
  rw [← mul_sum, sum_pow_pow]
  push_cast
  rfl

lemma aeval_one_int (P : ℤ[X]) : aeval (1 : ℂ) P = ((P.eval 1 : ℤ) : ℂ) := by
  rw [aeval_def, eval₂_at_one, algebraMap_int_eq, eq_intCast]

/-- `(ℓ - 1) N_s` is an integer. -/
lemma exists_int_mul (h4 : ℓ % 4 = 1) (s y : ℤ) : ∃ K : ℤ, ((ℓ : ℂ) - 1) * N ℓ s y = (K : ℂ) := by
  obtain ⟨T, hT⟩ := sum_aeval_int (ℓ := ℓ) (Q ℓ s y)
  refine ⟨T - (Q ℓ s y).eval 1, ?_⟩
  have hℓ1 : range ℓ = range ((ℓ - 1) + 1) := by congr 1; have := hℓ.out.pos; omega
  rw [hℓ1, sum_range_succ', pow_zero, aeval_one_int] at hT
  have hsum : ∑ c ∈ range (ℓ - 1), aeval (ζ ℓ ^ (c + 1)) (Q ℓ s y) = ((ℓ - 1 : ℕ) : ℂ) * N ℓ s y := by
    rw [sum_congr rfl fun c hc => aeval_Q_pow (ℓ := ℓ) h4 s y (c := c + 1) ?_, sum_const, card_range,
      nsmul_eq_mul]
    intro h
    rw [ZMod.natCast_eq_zero_iff] at h
    have := Nat.le_of_dvd (by omega) h
    have := mem_range.mp hc
    omega
  rw [hsum] at hT
  have hc : ((ℓ - 1 : ℕ) : ℂ) = (ℓ : ℂ) - 1 := by
    rw [Nat.cast_sub hℓ.out.one_le, Nat.cast_one]
  rw [hc] at hT
  push_cast
  linear_combination hT

lemma isIntegral_N (s y : ℤ) : IsIntegral ℤ (N ℓ s y) := by
  have hz : IsIntegral ℤ (ζ ℓ) := hζ.isIntegral hℓ.out.pos
  have hint : ∀ k : ℤ, IsIntegral ℤ (k : ℂ) := fun k => by
    rw [← eq_intCast (algebraMap ℤ ℂ)]; exact isIntegral_algebraMap
  have hχi : ∀ a, IsIntegral ℤ (χ ℓ a) := fun a => by rw [χ_apply]; exact hint _
  have hψi : ∀ a, IsIntegral ℤ (ψ ℓ a) := fun a => by rw [ψ_apply]; exact hz.pow _
  have hG : IsIntegral ℤ (G ℓ) := by
    rw [G, gaussSum]
    exact IsIntegral.sum _ fun a _ => (hχi a).mul (hψi a)
  exact IsIntegral.prod _ fun a _ =>
    ((hint y).mul hG).add ((hint s).mul ((hχi a).mul (hψi a)))

/-- `N_s` is a rational integer. -/
lemma exists_int_eq (h4 : ℓ % 4 = 1) (s y : ℤ) : ∃ M : ℤ, N ℓ s y = (M : ℂ) := by
  obtain ⟨K, hK⟩ := exists_int_mul (ℓ := ℓ) h4 s y
  have hℓ1 : ((ℓ : ℂ) - 1) ≠ 0 := by
    have : ((ℓ : ℕ) : ℂ) ≠ ((1 : ℕ) : ℂ) := by exact_mod_cast hℓ.out.one_lt.ne'
    rw [Nat.cast_one] at this
    exact sub_ne_zero.mpr this
  have hN : N ℓ s y = (K : ℂ) / ((ℓ : ℂ) - 1) := by
    rw [eq_div_iff hℓ1, mul_comm]; exact hK
  set q : ℚ := (K : ℚ) / ((ℓ : ℚ) - 1)
  have hq : algebraMap ℚ ℂ q = N ℓ s y := by
    rw [hN]
    simp only [q, map_div₀, map_sub, map_intCast, map_natCast, map_one]
  have hi : IsIntegral ℤ q := by
    rw [← isIntegral_algebraMap_iff (A := ℚ) (B := ℂ) (algebraMap ℚ ℂ).injective, hq]
    exact isIntegral_N s y
  obtain ⟨M, hM⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  refine ⟨M, ?_⟩
  rw [← hq, ← hM, algebraMap_int_eq, eq_intCast, map_intCast]

/-- `‖N_s‖ > 1` for `s = ±1`, `y ≥ 1`. -/
lemma one_lt_norm_N (h4 : ℓ % 4 = 1) {s : ℂ} (hs : ‖s‖ = 1) {y : ℝ} (hy : 1 ≤ y) :
    1 < ‖N ℓ s y‖ := by
  have hG := two_lt_norm_G (ℓ := ℓ) h4
  set t : ℝ := y * ‖G ℓ‖ - 1
  have ht : 1 < t := by nlinarith
  have hfac : ∀ a ∈ S ℓ, t ≤ ‖(y : ℂ) * G ℓ + s * (χ ℓ a * ψ ℓ a)‖ := by
    intro a ha
    have h1 : ‖s * (χ ℓ a * ψ ℓ a)‖ = 1 := by
      rw [norm_mul, norm_mul, hs, norm_χ (mem_S.mp ha), norm_ψ]; ring
    have h2 : ‖(y : ℂ) * G ℓ‖ = y * ‖G ℓ‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have h3 := norm_sub_le ((y : ℂ) * G ℓ + s * (χ ℓ a * ψ ℓ a)) (s * (χ ℓ a * ψ ℓ a))
    rw [add_sub_cancel_right, h2, h1] at h3
    simp only [t]; linarith
  rw [N, norm_prod]
  have hcard : (S ℓ).card ≠ 0 := by rw [card_S]; have := hℓ.out.two_le; omega
  calc (1 : ℝ) < t ^ (S ℓ).card := one_lt_pow₀ ht hcard
    _ = ∏ a ∈ S ℓ, t := (prod_const t).symm
    _ ≤ ∏ a ∈ S ℓ, ‖(y : ℂ) * G ℓ + s * (χ ℓ a * ψ ℓ a)‖ :=
        prod_le_prod (fun _ _ => by linarith) hfac

end AurGen

open AurGen

lemma Phi_one_cast (r x : ℕ) : ((Phi r x 1 : ℕ) : ℂ) = ∑ i ∈ Finset.range r, (x : ℂ) ^ i := by
  rw [Phi_cast]; simp

/-- **Remark 6.4, Gauss-sum form.** For a prime `ℓ ≡ 1 (mod 4)` and `y ≥ 1`, the numbers
`N_± = ∏_{a ≠ 0} (yG ± (a/ℓ) ζ^a)` are rational integers of absolute value `> 1`, and
`Φ_ℓ(ℓ y^2) = N_+ N_-`. -/
theorem aurifeuille_gauss {ℓ : ℕ} [Fact ℓ.Prime] (h4 : ℓ % 4 = 1) {y : ℕ} (hy : 1 ≤ y) :
    G ℓ ^ 2 = ℓ ∧ ∃ Mp Mm : ℤ, N ℓ 1 y = Mp ∧ N ℓ (-1) y = Mm ∧ 1 < |Mp| ∧ 1 < |Mm| ∧
      (Phi ℓ (ℓ * y ^ 2) 1 : ℤ) = Mp * Mm := by
  refine ⟨G_sq h4, ?_⟩
  obtain ⟨Mp, hMp⟩ := exists_int_eq (ℓ := ℓ) h4 1 y
  obtain ⟨Mm, hMm⟩ := exists_int_eq (ℓ := ℓ) h4 (-1) y
  push_cast at hMp hMm
  have hy' : (1 : ℝ) ≤ y := by exact_mod_cast hy
  have hnp := one_lt_norm_N (ℓ := ℓ) h4 (s := 1) (by simp) hy'
  have hnm := one_lt_norm_N (ℓ := ℓ) h4 (s := -1) (by simp) hy'
  simp only [Complex.ofReal_natCast] at hnp hnm
  rw [hMp, Complex.norm_intCast] at hnp
  rw [hMm, Complex.norm_intCast] at hnm
  refine ⟨Mp, Mm, hMp, hMm, by exact_mod_cast hnp, by exact_mod_cast hnm, ?_⟩
  have hne : (ℓ : ℂ) * (y : ℂ) ^ 2 ≠ 1 := by
    have : (1 : ℕ) < ℓ * y ^ 2 := by
      have := (Fact.out : ℓ.Prime).two_le
      have : 1 ≤ y ^ 2 := Nat.one_le_pow _ _ hy
      nlinarith
    exact_mod_cast this.ne'
  have hmul := N_mul (ℓ := ℓ) h4 (y : ℂ) hne
  rw [hMp, hMm] at hmul
  have e1 : ((Phi ℓ (ℓ * y ^ 2) 1 : ℤ) : ℂ) = ((Phi ℓ (ℓ * y ^ 2) 1 : ℕ) : ℂ) := by
    rw [Int.cast_natCast]
  have : ((Phi ℓ (ℓ * y ^ 2) 1 : ℤ) : ℂ) = ((Mp * Mm : ℤ) : ℂ) := by
    rw [e1, Phi_one_cast, Int.cast_mul, hmul]
    push_cast
    rfl
  exact_mod_cast this

/-- **Remark 6.4.** For a prime `ℓ ≡ 1 (mod 4)` and `y ≥ 1`, `Φ_ℓ(ℓ y^2)` is the product of two
integers `> 1`. -/
theorem aurifeuille_general {ℓ : ℕ} (hℓ : ℓ.Prime) (h4 : ℓ % 4 = 1) {y : ℕ} (hy : 1 ≤ y) :
    ∃ a b : ℕ, 1 < a ∧ 1 < b ∧ Phi ℓ (ℓ * y ^ 2) 1 = a * b := by
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  obtain ⟨-, Mp, Mm, -, -, hp, hm, he⟩ := aurifeuille_gauss (ℓ := ℓ) h4 hy
  have e1 := Int.natCast_natAbs Mp
  have e2 := Int.natCast_natAbs Mm
  refine ⟨Mp.natAbs, Mm.natAbs, by omega, by omega, ?_⟩
  have : ((Phi ℓ (ℓ * y ^ 2) 1 : ℕ) : ℤ) = ((Mp.natAbs * Mm.natAbs : ℕ) : ℤ) := by
    rw [he, Nat.cast_mul, Int.natCast_natAbs, Int.natCast_natAbs, ← abs_mul, ← he, abs_of_nonneg
      (by positivity)]
  exact_mod_cast this

/-- **Remark 6.4.** For a prime `ℓ ≡ 1 (mod 4)`, every value `Φ_ℓ(ℓ^{ℓ^n})` is the product of two
integers `> 1`. -/
theorem rem_6_4 {ℓ : ℕ} (hℓ : ℓ.Prime) (h4 : ℓ % 4 = 1) (n : ℕ) :
    ∃ a b : ℕ, 1 < a ∧ 1 < b ∧ Phi ℓ (ℓ ^ ℓ ^ n) 1 = a * b := by
  obtain ⟨k, hk⟩ : Odd (ℓ ^ n) := Odd.pow (hℓ.odd_of_ne_two (by omega))
  have hx : ℓ ^ ℓ ^ n = ℓ * (ℓ ^ k) ^ 2 := by rw [hk]; ring
  rw [hx]
  exact aurifeuille_general hℓ h4 (Nat.one_le_pow _ _ hℓ.pos)

theorem rem_6_4_not_prime {ℓ : ℕ} (hℓ : ℓ.Prime) (h4 : ℓ % 4 = 1) (n : ℕ) :
    ¬ (Phi ℓ (ℓ ^ ℓ ^ n) 1).Prime := by
  obtain ⟨a, b, ha, hb, he⟩ := rem_6_4 hℓ h4 n
  rw [he]; exact Nat.not_prime_mul (by omega) (by omega)

#print axioms aurifeuille_gauss
#print axioms aurifeuille_general
#print axioms rem_6_4
#print axioms rem_6_4_not_prime

end SPrimes
