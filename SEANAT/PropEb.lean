import SEANAT.TheoremE

/-!
# Prop E (b): the case `j_0 + 2 ≤ a < k` is impossible (Proposition 14.16 (b) of the paper)

Notation of 3.3: `P = P_(U_(a-1))` (on which `ev` is injective, `U_(a-1)` being free), `θ = u_(a-1) =
Y_(a-1) Λ_0` (the formal exponent of the level `Y_a`), `c'(u)` (the coefficient of `θ`), the AD elements
`u_i`, the radical monomials and the relations (R_i), Lemma R (3) with its cases [A]/[B], the top step.
-/

namespace SEANAT

open MvPolynomial

noncomputable section

-- Route of the proof (same notions as the paper, shorter route).
-- * "Proportional in Frac(P_0)[Λ]" is `Prop'` (`α u = β w` with `α, β` non-zero and `Λ`-free), and
--   Lemma R (3) is proved with the `Λ`-degree-1 prime factors (`lemmaR3`, `lemmaR3_A`, `lemmaR3_B`).
-- * `c'(u)` is read off as `∂/∂Y_(a-1)` of the `Λ_0`-coefficient (`cY_decomp`); "free of `Y_(a-1)`"
--   in the contradiction is applied through the vanishing `2 × 2` minors of proportional forms.
-- * Case [B] does not use Lemma R (1) (unique factorization over the list of primes of `P_0`): the
--   radical-monomial identity `w^N F_1 = F_2` is split as `Y_(a-1)^e · (free of Y_(a-1))`
--   (`closure_split`), and primality of the variable `Y_(a-1)` gives `w = Y_(a-1)` (`s_eq_zero`).
-- * Only the relations (R_(k-1)) and (R_(k-2)) are formed (no induction over `i`).
namespace PropEb

/-! ### The `Λ`-linear algebra of Lemma R (2), (3) -/

/-- `Λ`-free polynomials: `ℚ[X_0, T]`. -/
abbrev LF : Subalgebra ℚ (MvPolynomial GVar ℚ) := supported ℚ (Set.range Sum.inl)

/-- `Λ_0`. -/
abbrev L0 : MvPolynomial GVar ℚ := X (Sum.inr (X 0))

/-- `Λ`-homogeneous of degree 1. -/
def H1 (u : MvPolynomial GVar ℚ) : Prop := lamGrade u = Polynomial.C u * Polynomial.X

/-- Two linear forms are proportional over `Frac ℚ[X_0, T]`. -/
def Prop' (u w : MvPolynomial GVar ℚ) : Prop :=
  ∃ α β : MvPolynomial GVar ℚ, α ∈ LF ∧ β ∈ LF ∧ α ≠ 0 ∧ β ≠ 0 ∧ α * u = β * w

theorem H1_L0 : H1 L0 := lamGrade_X_inr _

theorem prime_L0 : Prime L0 := X_prime

theorem L0_ne_zero : L0 ≠ 0 := X_ne_zero _

/-- A degree-1 homogeneous element divided by a degree-1 homogeneous element leaves a `Λ`-free
quotient. -/
theorem lf_of_eq_mul {π Z t : MvPolynomial GVar ℚ} (hπ0 : π ≠ 0) (hπ : H1 π) (hZ : H1 Z)
    (he : Z = π * t) : t ∈ LF := by
  apply mem_of_lamGrade_eq_C (q := t)
  have h1 : lamGrade Z = Polynomial.C π * Polynomial.X * lamGrade t := by
    rw [he, map_mul, hπ]
  have h2 : lamGrade Z = Polynomial.C π * Polynomial.X * Polynomial.C t := by
    rw [hZ, he, Polynomial.C_mul]; ring
  have hne : Polynomial.C π * Polynomial.X ≠ 0 :=
    mul_ne_zero (Polynomial.C_ne_zero.mpr hπ0) Polynomial.X_ne_zero
  exact mul_left_cancel₀ hne (h1.symm.trans h2)

theorem prop_of_factor {X' Y' g π : MvPolynomial GVar ℚ} (hg : g ∈ LF) (hg0 : g ≠ 0)
    (hπ0 : π ≠ 0) (hπ : H1 π) (hX : X' = g * π) (hY : H1 Y') (hY0 : Y' ≠ 0) (hd : π ∣ Y') :
    Prop' X' Y' := by
  obtain ⟨t, rfl⟩ := hd
  have ht := lf_of_eq_mul hπ0 hπ hY rfl
  have ht0 : t ≠ 0 := right_ne_zero_of_mul hY0
  exact ⟨t, g, ht, hg, ht0, hg0, by rw [hX]; ring⟩

theorem not_dvd_lf {π F : MvPolynomial GVar ℚ} (hπ0 : π ≠ 0) (hπ : H1 π) (hF : F ∈ LF)
    (hF0 : F ≠ 0) : ¬ π ∣ F := not_dvd_lamFree hπ0 hπ hF hF0

/-- Divisibility of `Z^q G Λ_0^m` by a degree-1 prime. -/
theorem prime_dvd_cases {π Z G : MvPolynomial GVar ℚ} (hπ : Irreducible π) (hπh : H1 π)
    (hG : G ∈ LF) (hG0 : G ≠ 0) {q m : ℕ} (hd : π ∣ Z ^ q * G * L0 ^ m) :
    (q ≠ 0 ∧ π ∣ Z) ∨ π ∣ L0 := by
  have hp : Prime π := hπ.prime
  rcases hp.dvd_or_dvd hd with h | h
  · rcases hp.dvd_or_dvd h with h | h
    · by_cases hq : q = 0
      · subst hq
        rw [pow_zero] at h
        exact absurd (isUnit_of_dvd_one h) hπ.not_isUnit
      · exact Or.inl ⟨hq, hp.dvd_of_dvd_pow h⟩
    · exact absurd h (not_dvd_lf hp.ne_zero hπh hG hG0)
  · exact Or.inr (hp.dvd_of_dvd_pow h)

/-- Factor a non-zero degree-1 element as `g π`. -/
theorem factor {u : MvPolynomial GVar ℚ} (hu0 : u ≠ 0) (hu : H1 u) :
    ∃ g π : MvPolynomial GVar ℚ, g ∈ LF ∧ g ≠ 0 ∧ Irreducible π ∧ H1 π ∧ u = g * π := by
  obtain ⟨g, π, hg, hπ, hπh, he⟩ := exists_irreducible_lamFactor _ u rfl hu0 hu
  exact ⟨g, π, hg, left_ne_zero_of_mul (he ▸ hu0), hπ, hπh, he⟩

theorem prop_L0_of_dvd {X' : MvPolynomial GVar ℚ} (hX0 : X' ≠ 0) (hX : H1 X') (hd : L0 ∣ X') :
    Prop' X' L0 := by
  obtain ⟨t, ht⟩ := hd
  have htl := lf_of_eq_mul L0_ne_zero H1_L0 hX ht
  have ht0 : t ≠ 0 := by rintro rfl; rw [mul_zero] at ht; exact hX0 ht
  exact ⟨1, t, Subalgebra.one_mem _, htl, one_ne_zero, ht0, by rw [ht]; ring⟩

/-- Lemma R (3): from the relation (R_i) (`X = u_(i+1)`, `Z = u_a`), `X` is proportional to `Λ_0`
or to `Z`, and in the latter case `p > 0`. -/
theorem lemmaR3 {X' Z F1 F2 : MvPolynomial GVar ℚ} (hX0 : X' ≠ 0) (hX : H1 X') (hZ0 : Z ≠ 0)
    (hZ : H1 Z) (hF1 : F1 ∈ LF) (hF2 : F2 ∈ LF) (hF10 : F1 ≠ 0) (hF20 : F2 ≠ 0) {N : ℕ}
    (hN : 0 < N) {p : ℤ}
    (hpos : 0 ≤ p → X' ^ N * F1 * L0 ^ p.toNat = Z ^ p.toNat * F2 * L0 ^ N)
    (hneg : p < 0 → X' ^ N * Z ^ (-p).toNat * F1 = F2 * L0 ^ (N + (-p).toNat)) :
    Prop' X' L0 ∨ (Prop' X' Z ∧ 0 < p) := by
  obtain ⟨g, π, hg, hg0, hπ, hπh, he⟩ := factor hX0 hX
  have hπ0 : π ≠ 0 := hπ.ne_zero
  have hπX : π ∣ X' ^ N := by
    rw [he]; exact dvd_pow (dvd_mul_left _ _) hN.ne'
  rcases le_or_gt 0 p with hp | hp
  · have hd : π ∣ Z ^ p.toNat * F2 * L0 ^ N := by
      rw [← hpos hp]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hπX _) _
    rcases prime_dvd_cases hπ hπh hF2 hF20 hd with ⟨hq, hdz⟩ | hdl
    · exact Or.inr ⟨prop_of_factor hg hg0 hπ0 hπh he hZ hZ0 hdz, by omega⟩
    · exact Or.inl (prop_of_factor hg hg0 hπ0 hπh he H1_L0 L0_ne_zero hdl)
  · have hd : π ∣ Z ^ 0 * F2 * L0 ^ (N + (-p).toNat) := by
      rw [pow_zero, one_mul, ← hneg hp]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hπX _) _
    rcases prime_dvd_cases hπ hπh hF2 hF20 hd with ⟨hq, -⟩ | hdl
    · exact absurd rfl hq
    · exact Or.inl (prop_of_factor hg hg0 hπ0 hπh he H1_L0 L0_ne_zero hdl)

/-- Lemma R (3), case [A]: comparing the exponents of `Λ_0` gives `p = N` (that is, `c' = 1`). -/
theorem lemmaR3_A {X' Z F1 F2 : MvPolynomial GVar ℚ} (hX0 : X' ≠ 0) (hX : H1 X') (hZ0 : Z ≠ 0)
    (hZ : H1 Z) (hF1 : F1 ∈ LF) (hF2 : F2 ∈ LF) (hF10 : F1 ≠ 0) (hF20 : F2 ≠ 0) {N : ℕ}
    (hN : 0 < N) {p : ℤ}
    (hpos : 0 ≤ p → X' ^ N * F1 * L0 ^ p.toNat = Z ^ p.toNat * F2 * L0 ^ N)
    (hneg : p < 0 → X' ^ N * Z ^ (-p).toNat * F1 = F2 * L0 ^ (N + (-p).toNat))
    (hXZ : Prop' X' Z) (hXL : ¬ Prop' X' L0) : p = N := by
  have hLX : ¬ L0 ∣ X' := fun h ↦ hXL (prop_L0_of_dvd hX0 hX h)
  have hLZ : ¬ L0 ∣ Z := by
    rintro ⟨t, ht⟩
    obtain ⟨α, β, hα, hβ, hα0, hβ0, he⟩ := hXZ
    have htl : t ∈ LF := lf_of_eq_mul L0_ne_zero H1_L0 hZ ht
    have ht0 : t ≠ 0 := by rintro rfl; rw [mul_zero] at ht; exact hZ0 ht
    exact hXL ⟨α, β * t, hα, Subalgebra.mul_mem _ hβ htl, hα0, mul_ne_zero hβ0 ht0,
      by rw [he, ht]; ring⟩
  have hLF : ∀ F, F ∈ LF → F ≠ 0 → ¬ L0 ∣ F := fun F hF hF0 ↦ not_dvd_lf L0_ne_zero H1_L0 hF hF0
  have hXF : ¬ L0 ∣ X' ^ N * F1 := by
    intro h
    rcases prime_L0.dvd_or_dvd h with h | h
    · exact hLX (prime_L0.dvd_of_dvd_pow h)
    · exact hLF F1 hF1 hF10 h
  have hZF : ∀ q : ℕ, 0 < q → ¬ L0 ∣ Z ^ q * F2 := by
    intro q hq h
    rcases prime_L0.dvd_or_dvd h with h | h
    · exact hLZ (prime_L0.dvd_of_dvd_pow h)
    · exact hLF F2 hF2 hF20 h
  have hL0p : ∀ n : ℕ, L0 ^ n ≠ 0 := fun n ↦ pow_ne_zero _ L0_ne_zero
  rcases le_or_gt 0 p with hp | hp
  · have h := hpos hp
    set P := p.toNat with hP
    rcases lt_trichotomy P N with hlt | heq | hgt
    · exfalso
      apply hXF
      have h' : L0 ^ P * (X' ^ N * F1) = L0 ^ P * (Z ^ P * F2 * L0 ^ (N - P)) := by
        have e : L0 ^ N = L0 ^ P * L0 ^ (N - P) := by rw [← pow_add, Nat.add_sub_cancel' hlt.le]
        rw [e] at h; linear_combination h
      rw [mul_left_cancel₀ (hL0p P) h']
      exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
    · omega
    · exfalso
      apply hZF P (by omega)
      have h' : L0 ^ N * (Z ^ P * F2) = L0 ^ N * (X' ^ N * F1 * L0 ^ (P - N)) := by
        have e : L0 ^ P = L0 ^ N * L0 ^ (P - N) := by rw [← pow_add, Nat.add_sub_cancel' hgt.le]
        rw [e] at h; linear_combination -h
      rw [mul_left_cancel₀ (hL0p N) h']
      exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
  · exfalso
    have h := hneg hp
    have hd : L0 ∣ X' ^ N * Z ^ (-p).toNat * F1 := by
      rw [h]; exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
    rcases prime_L0.dvd_or_dvd hd with h1 | h1
    · rcases prime_L0.dvd_or_dvd h1 with h2 | h2
      · exact hLX (prime_L0.dvd_of_dvd_pow h2)
      · exact hLZ (prime_L0.dvd_of_dvd_pow h2)
    · exact hLF F1 hF1 hF10 h1

/-- Lemma R (3), case [B]: if `X` is proportional to `Λ_0` and `Z` is not, then `p = 0`. -/
theorem lemmaR3_B {X' Z F1 F2 : MvPolynomial GVar ℚ} (hZ0 : Z ≠ 0)
    (hZ : H1 Z) (hF1 : F1 ∈ LF) (hF2 : F2 ∈ LF) (hF10 : F1 ≠ 0) (hF20 : F2 ≠ 0) {N : ℕ}
    (hN : 0 < N) {p : ℤ}
    (hpos : 0 ≤ p → X' ^ N * F1 * L0 ^ p.toNat = Z ^ p.toNat * F2 * L0 ^ N)
    (hneg : p < 0 → X' ^ N * Z ^ (-p).toNat * F1 = F2 * L0 ^ (N + (-p).toNat))
    (hXL : Prop' X' L0) (hZL : ¬ Prop' Z L0) : p = 0 := by
  obtain ⟨g, π, hg, hg0, hπ, hπh, he⟩ := factor hZ0 hZ
  have hp : Prime π := hπ.prime
  have hπZ : π ∣ Z := ⟨g, by rw [he, mul_comm]⟩
  have hπL : ¬ π ∣ L0 := fun h ↦ hZL (prop_of_factor hg hg0 hp.ne_zero hπh he H1_L0 L0_ne_zero h)
  have hπF : ∀ F, F ∈ LF → F ≠ 0 → ¬ π ∣ F := fun F hF hF0 ↦ not_dvd_lf hp.ne_zero hπh hF hF0
  rcases lt_trichotomy p 0 with hlt | heq | hgt
  · exfalso
    have hd : π ∣ F2 * L0 ^ (N + (-p).toNat) := by
      rw [← hneg hlt]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow hπZ (by omega)) _) _
    rcases hp.dvd_or_dvd hd with h | h
    · exact hπF F2 hF2 hF20 h
    · exact hπL (hp.dvd_of_dvd_pow h)
  · exact heq
  · exfalso
    have hd : π ∣ X' ^ N * F1 * L0 ^ p.toNat := by
      rw [hpos hgt.le]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow hπZ (by omega)) _) _
    obtain ⟨α, β, hα, hβ, hα0, hβ0, hab⟩ := hXL
    rcases hp.dvd_or_dvd hd with h | h
    · rcases hp.dvd_or_dvd h with h | h
      · have h1 : π ∣ β * L0 := by
          rw [← hab]; exact dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow h) _
        rcases hp.dvd_or_dvd h1 with h2 | h2
        · exact hπF β hβ hβ0 h2
        · exact hπL h2
      · exact hπF F1 hF1 hF10 h
    · exact hπL (hp.dvd_of_dvd_pow h)

/-! ### Coefficients of proportional forms -/

theorem pderiv_inr_LF {α : MvPolynomial GVar ℚ} (hα : α ∈ LF) (σ : MvPolynomial ℕ ℤ) :
    pderiv (Sum.inr σ) α = 0 :=
  pderiv_inr_eq_zero_of_mem (S := Set.univ) (by rwa [Set.image_univ]) σ

theorem lamCoeff_mul_LF {α : MvPolynomial GVar ℚ} (hα : α ∈ LF) (u : MvPolynomial GVar ℚ)
    (σ : MvPolynomial ℕ ℤ) : lamCoeff (α * u) σ = α * lamCoeff u σ := by
  rw [lamCoeff, Derivation.leibniz, pderiv_inr_LF hα, smul_zero, add_zero, smul_eq_mul]; rfl

theorem lamCoeff_L0_self : lamCoeff L0 (X 0) = 1 := pderiv_X_self _

theorem lamCoeff_L0_ne {σ : MvPolynomial ℕ ℤ} (hσ : σ ≠ X 0) : lamCoeff L0 σ = 0 :=
  pderiv_X_of_ne (fun h ↦ hσ (Sum.inr_injective h).symm)

theorem prop_lamCoeff {u w α β : MvPolynomial GVar ℚ} (hα : α ∈ LF) (hβ : β ∈ LF)
    (he : α * u = β * w) (σ : MvPolynomial ℕ ℤ) : α * lamCoeff u σ = β * lamCoeff w σ := by
  rw [← lamCoeff_mul_LF hα, ← lamCoeff_mul_LF hβ, he]

/-- The `2 × 2` minors of two proportional forms vanish. -/
theorem prop_cross {u w : MvPolynomial GVar ℚ} (h : Prop' u w) (σ τ : MvPolynomial ℕ ℤ) :
    lamCoeff u σ * lamCoeff w τ = lamCoeff u τ * lamCoeff w σ := by
  obtain ⟨α, β, hα, hβ, hα0, -, he⟩ := h
  have h1 := prop_lamCoeff hα hβ he σ
  have h2 := prop_lamCoeff hα hβ he τ
  apply mul_left_cancel₀ hα0
  linear_combination (lamCoeff w τ) * h1 - (lamCoeff w σ) * h2

theorem prop_trans {u w z : MvPolynomial GVar ℚ} (h1 : Prop' u w) (h2 : Prop' w z) : Prop' u z := by
  obtain ⟨α, β, hα, hβ, hα0, hβ0, he⟩ := h1
  obtain ⟨α', β', hα', hβ', hα0', hβ0', he'⟩ := h2
  refine ⟨α' * α, β * β', Subalgebra.mul_mem _ hα' hα, Subalgebra.mul_mem _ hβ hβ',
    mul_ne_zero hα0' hα0, mul_ne_zero hβ0 hβ0', ?_⟩
  linear_combination α' * he + β * he'

/-- Case [B]: a form proportional to `Λ_0` is `w Λ_0` with `w` its `Λ_0`-coefficient. -/
theorem eq_of_prop_L0 {u : MvPolynomial GVar ℚ} (h : Prop' u L0) : u = lamCoeff u (X 0) * L0 := by
  obtain ⟨α, β, hα, hβ, hα0, -, he⟩ := h
  have h1 := prop_lamCoeff hα hβ he (X 0)
  rw [lamCoeff_L0_self, mul_one] at h1
  apply mul_left_cancel₀ hα0
  rw [he, ← h1]; ring

/-! ### The fresh variable `Y_(a-1)` (here `a = b + 1`) and the coefficient `c'(u)` -/

theorem Y_fresh {W₀ : World} {b : ℕ} (hb : W₀.j0 + 1 ≤ b) : Y b ∉ W₀.L := by
  intro h
  have := W₀.j0_spec.1 b h
  omega

theorem Y_ne_zero {b : ℕ} (hb : 1 ≤ b) : Y b ≠ 0 := by
  have := Y_pos hb; omega

/-- No `q_l` (`l ∈ L_(U_(a-1))`) involves `Y_(a-1)`. -/
theorem Y_notMem_expo {W₀ : World} {b : ℕ} (hb : W₀.j0 + 1 ≤ b) :
    ∀ l ∈ (levelWorld W₀ b).L, Y b ∉ (expo l).vars := by
  intro l hl hv
  have hb1 : 1 ≤ b := by omega
  rcases Finset.mem_union.1 hl with hl | hl
  · exact Y_fresh hb (W₀.closed l hl (Y b) (Finset.mem_union_right _ hv) (Y_ne_zero hb1))
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hl
    have h1 := vars_expo_lt (Y_pos (Finset.mem_Icc.1 hi).1) hv
    have h2 := Y_strictMono.monotone (Finset.mem_Icc.1 hi).2
    omega

/-- No base `ρ ∈ R_0` involves `Y_(a-1)`. -/
theorem Y_notMem_base {W₀ : World} {b : ℕ} (hb : W₀.j0 + 1 ≤ b) :
    ∀ ρ ∈ W₀.R, Y b ∉ ρ.vars := by
  intro ρ hρ hv
  exact Y_fresh hb (W₀.R_vars ρ hρ (Y b) hv (Y_ne_zero (by omega)))

/-- Elements of `S_σ(W)` are free of `T_i` when no `q_l` involves it. -/
theorem notMem_vars_Sspan' {W : World} {i : ℕ} (hT : ∀ l ∈ W.L, i ∉ (expo l).vars)
    {σ : MvPolynomial ℕ ℤ} {p : MvPolynomial GVar ℚ} (hp : p ∈ W.Sspan σ) :
    Sum.inl i ∉ p.vars := by
  classical
  intro hv
  obtain ⟨d, hd, hdv⟩ := (mem_vars_iff_mem_support (Sum.inl i)).1 hv
  have hc : coeff d p = 0 := by
    refine coeff_eq_zero_of_mem_span ?_ hp
    rintro g (rfl | ⟨l, ⟨hlL, -⟩, rfl⟩)
    · rw [coeff_one, if_neg]
      rintro rfl; simp at hdv
    · rw [expoQ_eq, coeff_monomial, if_neg]
      rintro rfl
      apply hT l hlL
      rw [expo_eq_M, vars_monomial one_ne_zero]
      rw [Finsupp.mem_support_iff] at hdv ⊢
      rwa [Finsupp.mapDomain_apply Sum.inl_injective] at hdv
  exact (mem_support_iff.1 hd) hc

/-- The formal exponent of the level `Y_(b+1)` is `θ = Y_b Λ_0`. -/
theorem formalExp_Y_succ (b : ℕ) :
    formalExp (Sum.inl (Y (b + 1))) = X (Sum.inl (Y b)) * L0 := by
  obtain ⟨-, hb, he⟩ := Y_succ_spec b
  simp [formalExp, hb, he]

theorem pderiv_mul_free {v : GVar} {f g : MvPolynomial GVar ℚ} (hf : v ∉ f.vars) :
    pderiv v (f * g) = f * pderiv v g := by
  rw [Derivation.leibniz, pderiv_eq_zero_of_notMem_vars hf, smul_zero, add_zero, smul_eq_mul]

/-- The decomposition `u = c'(u) θ + u°` of an element of the span `U` of the formal exponents of
`U_a`. -/
theorem decomp {W₀ : World} {b : ℕ} {u : MvPolynomial GVar ℚ}
    (hu : u ∈ Submodule.span ℚ (formalExp '' (levelWorld W₀ (b + 1)).expIdx)) :
    ∃ c : ℚ, ∃ u₀ ∈ Submodule.span ℚ (formalExp '' (levelWorld W₀ b).expIdx),
      u = c • (X (Sum.inl (Y b)) * L0) + u₀ := by
  rw [expIdx_levelWorld_succ, Set.image_insert_eq, formalExp_Y_succ, Submodule.mem_span_insert] at hu
  exact hu

theorem lamCoeff_theta_self (b : ℕ) : lamCoeff (X (Sum.inl (Y b)) * L0) (X 0) = X (Sum.inl (Y b)) := by
  rw [lamCoeff, Derivation.leibniz, pderiv_X_self, pderiv_X_of_ne (by simp)]
  simp

theorem lamCoeff_theta_ne (b : ℕ) {σ : MvPolynomial ℕ ℤ} (hσ : σ ≠ X 0) :
    lamCoeff (X (Sum.inl (Y b)) * L0) σ = 0 := by
  rw [lamCoeff, Derivation.leibniz, pderiv_X_of_ne (fun h ↦ hσ (Sum.inr_injective h).symm),
    pderiv_X_of_ne (i := Sum.inr σ) (j := Sum.inl (Y b)) (by simp)]
  simp

/-- `lamCoeff_(Λ_0)(u) = c Y_(a-1) + s` with `s` free of `Y_(a-1)`. -/
theorem lamCoeff_decomp_self {W₀ : World} {b : ℕ} (hb : W₀.j0 + 1 ≤ b) {c : ℚ}
    {u₀ : MvPolynomial GVar ℚ}
    (hu₀ : u₀ ∈ Submodule.span ℚ (formalExp '' (levelWorld W₀ b).expIdx)) :
    lamCoeff (c • (X (Sum.inl (Y b)) * L0) + u₀) (X 0) =
        c • X (Sum.inl (Y b)) + lamCoeff u₀ (X 0) ∧
      Sum.inl (Y b) ∉ (lamCoeff u₀ (X 0)).vars := by
  refine ⟨?_, notMem_vars_Sspan' (Y_notMem_expo hb)
    (pderiv_span_mem (V := levelWorld W₀ b) subset_rfl hu₀ (X 0))⟩
  rw [lamCoeff, map_add, Derivation.map_smul]
  rw [← lamCoeff, lamCoeff_theta_self]; rfl

/-- `pderiv_(Y_(a-1)) lamCoeff_(Λ_0)(u) = c'(u)`. -/
theorem cY_decomp {W₀ : World} {b : ℕ} (hb : W₀.j0 + 1 ≤ b) {c : ℚ} {u₀ : MvPolynomial GVar ℚ}
    (hu₀ : u₀ ∈ Submodule.span ℚ (formalExp '' (levelWorld W₀ b).expIdx)) :
    pderiv (Sum.inl (Y b)) (lamCoeff (c • (X (Sum.inl (Y b)) * L0) + u₀) (X 0)) = C c := by
  obtain ⟨h1, h2⟩ := lamCoeff_decomp_self hb hu₀ (c := c)
  rw [h1, map_add, Derivation.map_smul, pderiv_X_self, pderiv_eq_zero_of_notMem_vars h2, add_zero,
    smul_eq_C_mul, mul_one]

/-- For `σ ≠ X_0`, `lamCoeff_σ(u)` is free of `Y_(a-1)`. -/
theorem lamCoeff_decomp_ne {W₀ : World} {b : ℕ} (hb : W₀.j0 + 1 ≤ b) {c : ℚ}
    {u₀ : MvPolynomial GVar ℚ}
    (hu₀ : u₀ ∈ Submodule.span ℚ (formalExp '' (levelWorld W₀ b).expIdx))
    {σ : MvPolynomial ℕ ℤ} (hσ : σ ≠ X 0) :
    Sum.inl (Y b) ∉ (lamCoeff (c • (X (Sum.inl (Y b)) * L0) + u₀) σ).vars := by
  have h : lamCoeff (c • (X (Sum.inl (Y b)) * L0) + u₀) σ = lamCoeff u₀ σ := by
    rw [lamCoeff, map_add, Derivation.map_smul, ← lamCoeff, lamCoeff_theta_ne b hσ, smul_zero, zero_add]; rfl
  rw [h]
  exact notMem_vars_Sspan' (Y_notMem_expo hb)
    (pderiv_span_mem (V := levelWorld W₀ b) subset_rfl hu₀ σ)

/-! ### Case [B]: the radical monomial `w` is `Y_(a-1)` -/

/-- Products of the `expPolyG v` (`v` an exponent index of `U_(a-1)`) are `Y_(a-1)^e` times a
polynomial free of `Y_(a-1)`. -/
theorem closure_split {W₀ : World} {b : ℕ} (hb : W₀.j0 + 1 ≤ b) {F : MvPolynomial GVar ℚ}
    (hF : F ∈ Submonoid.closure (expPolyG '' (levelWorld W₀ b).expIdx)) :
    ∃ e : ℕ, ∃ F' : MvPolynomial GVar ℚ, F = X (Sum.inl (Y b)) ^ e * F' ∧
      Sum.inl (Y b) ∉ F'.vars := by
  classical
  induction hF using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨v, hv, rfl⟩ := hx
    rcases hv with ⟨l, hl, rfl⟩ | ⟨ρ, hρ, rfl⟩
    · by_cases hlY : l = Y b
      · subst hlY
        exact ⟨1, 1, by simp [expPolyG], by simp⟩
      · refine ⟨0, X (Sum.inl l), by simp [expPolyG], ?_⟩
        rw [vars_X, Finset.mem_singleton]
        intro h; exact hlY (Sum.inl_injective h).symm
    · refine ⟨0, expPolyG (Sum.inr ρ), by simp, ?_⟩
      intro hv
      obtain ⟨j, hj, hjv⟩ := Finset.mem_image.1 (vars_rename _ _ hv)
      cases hjv
      exact Y_notMem_base hb ρ hρ (vars_map _ _ hj)
  | one => exact ⟨0, 1, by simp, by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨e1, F1, rfl, h1⟩ := hx
    obtain ⟨e2, F2, rfl, h2⟩ := hy
    refine ⟨e1 + e2, F1 * F2, by ring, fun h ↦ ?_⟩
    rcases Finset.mem_union.1 (vars_mul F1 F2 h) with h | h
    · exact h1 h
    · exact h2 h

theorem not_X_dvd {v : GVar} {g : MvPolynomial GVar ℚ} (hg : v ∉ g.vars) (hg0 : g ≠ 0) :
    ¬ (X v : MvPolynomial GVar ℚ) ∣ g := by
  intro h
  apply notMem_vars_of_dvd hg0 hg h
  rw [vars_X]; exact Finset.mem_singleton_self _

/-- If `(Y + s)^N Y^(e_1) F_1 = Y^(e_2) F_2` with `s`, `F_1`, `F_2` free of `Y` and `F_i ≠ 0`, then
`s = 0`. -/
theorem s_eq_zero {v : GVar} {s F1 F2 : MvPolynomial GVar ℚ} (hs : v ∉ s.vars) (h1 : v ∉ F1.vars)
    (h2 : v ∉ F2.vars) (hF1 : F1 ≠ 0) (hF2 : F2 ≠ 0) {N e1 e2 : ℕ} (hN : 0 < N)
    (he : (X v + s) ^ N * (X v ^ e1 * F1) = X v ^ e2 * F2) : s = 0 := by
  have hXp : Prime (X v : MvPolynomial GVar ℚ) := X_prime
  have hdw : pderiv v (X v + s) = 1 := by
    rw [map_add, pderiv_X_self, pderiv_eq_zero_of_notMem_vars hs, add_zero]
  have hw0 : X v + s ≠ 0 := by
    intro h; rw [h, map_zero] at hdw; exact zero_ne_one hdw
  have hXe : ∀ n : ℕ, (X v : MvPolynomial GVar ℚ) ^ n ≠ 0 := fun n ↦ pow_ne_zero _ (X_ne_zero _)
  rcases le_or_gt e2 e1 with hle | hgt
  · obtain ⟨d, rfl⟩ : ∃ d, e1 = e2 + d := ⟨e1 - e2, by omega⟩
    have he' : X v ^ e2 * ((X v + s) ^ N * X v ^ d * F1) = X v ^ e2 * F2 := by
      rw [← he, pow_add]; ring
    have he2 := mul_left_cancel₀ (hXe e2) he'
    exfalso
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · have h3 := congrArg (pderiv v) he2
      rw [pow_zero, mul_one, mul_comm, pderiv_mul_free h1, pderiv_eq_zero_of_notMem_vars h2,
        Derivation.leibniz_pow, hdw, smul_eq_mul, mul_one, nsmul_eq_mul] at h3
      rcases mul_eq_zero.1 h3 with h | h
      · exact hF1 h
      · rcases mul_eq_zero.1 h with h | h
        · have : (N : MvPolynomial GVar ℚ) = C (N : ℚ) := by simp
          rw [this, C_eq_zero] at h
          exact absurd (by exact_mod_cast h : N = 0) hN.ne'
        · exact hw0 (pow_eq_zero_iff'.1 h).1
    · apply not_X_dvd h2 hF2
      rw [← he2]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self _ hd.ne') _) _
  · obtain ⟨d, rfl⟩ : ∃ d, e2 = e1 + d := ⟨e2 - e1, by omega⟩
    have he' : X v ^ e1 * ((X v + s) ^ N * F1) = X v ^ e1 * (X v ^ d * F2) := by
      rw [pow_add] at he; linear_combination he
    have he2 := mul_left_cancel₀ (hXe e1) he'
    have hd : (X v : MvPolynomial GVar ℚ) ∣ (X v + s) ^ N * F1 := by
      rw [he2]; exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
    by_contra hs0
    rcases hXp.dvd_or_dvd hd with h | h
    · have h' := hXp.dvd_of_dvd_pow h
      rw [dvd_add_right (dvd_refl _)] at h'
      exact not_X_dvd hs hs0 h'
    · exact not_X_dvd h1 hF1 h

/-! ### Radical monomials and the relations (R_i) as polynomial identities in `P` -/

theorem ev_L0 {r : ℝ} (hr0 : 0 < r) : ev r L0 = Real.log r := by
  simp [ev_X, genVal, evalAt, tau_zero hr0]

theorem closure_le_PW (U : World) :
    Submonoid.closure (expPolyG '' U.expIdx) ≤ U.PW.toSubmonoid := by
  rw [Submonoid.closure_le]
  rintro _ ⟨v, hv, rfl⟩
  rcases hv with ⟨l, hl, rfl⟩ | ⟨ρ, hρ, rfl⟩
  · exact X_mem_supported.mpr (Or.inl (Or.inr ⟨l, hl, rfl⟩))
  · show expPolyG (Sum.inr ρ) ∈ supported ℚ U.genVars
    rw [mem_supported]
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (vars_rename _ _ hx)
    by_cases h0 : j = 0
    · subst h0; exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr ⟨j, U.R_vars ρ hρ j (vars_map _ _ hj) h0, rfl⟩)

theorem closure_le_LF (U : World) :
    Submonoid.closure (expPolyG '' U.expIdx) ≤ LF.toSubmonoid := by
  rw [Submonoid.closure_le]
  rintro _ ⟨v, -, rfl⟩
  rcases v with l | ρ
  · exact X_mem_supported.mpr ⟨l, rfl⟩
  · show expPolyG (Sum.inr ρ) ∈ supported ℚ (Set.range Sum.inl)
    rw [mem_supported]
    intro x hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (vars_rename _ _ hx)
    exact ⟨j, rfl⟩

theorem closure_pos (U : World) {r : ℝ} (hr0 : 0 < r) {F : MvPolynomial GVar ℚ}
    (hF : F ∈ Submonoid.closure (expPolyG '' U.expIdx)) : 0 < ev r F := by
  induction hF using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨v, hv, rfl⟩ := hx
    rw [← exp_expVal_eq_ev_expPolyG hr0 hv]; exact Real.exp_pos _
  | one => rw [map_one]; exact one_pos
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_pos hx hy

/-- (R_i) in `P`: from `y_1 = exp(c ev θ + ev u°)` with `exp(ev θ) = y_a`, `ev X = y_1 λ_0`,
`ev Z = y_a λ_0`, injectivity of `ev` on `P` gives `X^N F_1 Λ_0^p = Z^p F_2 Λ_0^N` (`p ≥ 0`), resp.
`X^N Z^(-p) F_1 = F_2 Λ_0^(N-p)` (`p < 0`), with `N c = p` and `F_i` products of radical monomials. -/
theorem relPoly {U : World} {r : ℝ} (hr : 1 < r) (hF : U.Free r)
    {θ X' Z u₀ : MvPolynomial GVar ℚ} {c : ℚ} {y1 ya : ℝ}
    (hXP : X' ∈ U.PW) (hZP : Z ∈ U.PW)
    (hXev : ev r X' = y1 * Real.log r) (hZev : ev r Z = ya * Real.log r) (hya : 0 < ya)
    (hθ : Real.exp (ev r θ) = ya)
    (hu₀ : u₀ ∈ Submodule.span ℚ (formalExp '' U.expIdx))
    (hy1 : y1 = Real.exp (c * ev r θ + ev r u₀)) :
    ∃ N : ℕ, ∃ p : ℤ, ∃ F1 F2 : MvPolynomial GVar ℚ, 0 < N ∧ (N : ℚ) * c = p ∧
      F1 ∈ Submonoid.closure (expPolyG '' U.expIdx) ∧
      F2 ∈ Submonoid.closure (expPolyG '' U.expIdx) ∧
      (0 ≤ p → X' ^ N * F1 * L0 ^ p.toNat = Z ^ p.toNat * F2 * L0 ^ N) ∧
      (p < 0 → X' ^ N * Z ^ (-p).toNat * F1 = F2 * L0 ^ (N + (-p).toNat)) := by
  have hr0 : (0 : ℝ) < r := by linarith
  have hs : ∀ v ∈ U.expIdx, Real.exp (expVal r v) = ev r (expPolyG v) :=
    fun v hv ↦ exp_expVal_eq_ev_expPolyG hr0 hv
  obtain ⟨n, hn, A, hA, B, hB, hAB⟩ := exp_ev_span_radical hs hu₀
  have hrel : y1 = ya ^ (c : ℝ) * Real.exp (ev r u₀) := by
    rw [hy1, Real.rpow_def_of_pos hya, ← hθ, Real.log_exp, ← Real.exp_add]
    congr 1; ring
  have hab : Real.exp (ev r u₀) ^ n * ev r A = ev r B := by
    rw [← Real.exp_nat_mul]; exact hAB
  obtain ⟨hN, hNc, hpos, hneg⟩ := rel_real (lam := Real.log r) hya hrel hn hab
  have hAP := closure_le_PW U hA
  have hBP := closure_le_PW U hB
  have hLP : L0 ∈ U.PW := X_mem_supported.mpr (Or.inr ⟨X 0, U.X0_mem, rfl⟩)
  refine ⟨n * c.den, n * c.num, A ^ c.den, B ^ c.den, hN, hNc, Submonoid.pow_mem _ hA _,
    Submonoid.pow_mem _ hB _, fun hp ↦ ?_, fun hp ↦ ?_⟩
  · apply sub_eq_zero.1
    apply World.ev_eq_zero_of_free hF
    · exact Subalgebra.sub_mem _
        (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hXP _)
          (Subalgebra.pow_mem _ hAP _)) (Subalgebra.pow_mem _ hLP _))
        (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hZP _)
          (Subalgebra.pow_mem _ hBP _)) (Subalgebra.pow_mem _ hLP _))
    · simp only [map_sub, map_mul, map_pow, hXev, hZev, ev_L0 hr0]
      rw [hpos hp, sub_self]
  · apply sub_eq_zero.1
    apply World.ev_eq_zero_of_free hF
    · exact Subalgebra.sub_mem _
        (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hXP _)
          (Subalgebra.pow_mem _ hZP _)) (Subalgebra.pow_mem _ hAP _))
        (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hBP _) (Subalgebra.pow_mem _ hLP _))
    · simp only [map_sub, map_mul, map_pow, hXev, hZev, ev_L0 hr0]
      rw [hneg hp, sub_self]

/-! ### Membership facts -/

theorem linForm_PW {W₀ : World} {b : ℕ} {p : MvPolynomial GVar ℚ} (h : LinForm W₀ p) :
    p ∈ (levelWorld W₀ b).PW := by
  obtain ⟨c, hc, rfl⟩ := h
  refine Subalgebra.sum_mem _ fun σ hσ ↦ Subalgebra.mul_mem _ ?_ ?_
  · refine supported_mono ?_ (hc σ)
    rintro _ ⟨l, hl, rfl⟩
    rcases hl with rfl | hl
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr ⟨l, Finset.mem_union_left _ hl, rfl⟩)
  · exact X_mem_supported.mpr (Or.inr ⟨σ, hσ, rfl⟩)

theorem H1_linForm {W : World} {p : MvPolynomial GVar ℚ} (h : LinForm W p) : H1 p := by
  obtain ⟨c, hc, rfl⟩ := h
  unfold H1
  rw [map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [map_mul, lamGrade_of_mem (S := insert 0 W.L) (hc σ), lamGrade_X_inr, Polynomial.C_mul]
  ring

theorem span_succ_PW {W₀ : World} {b : ℕ} (hb1 : 1 ≤ b) {u : MvPolynomial GVar ℚ}
    (hu : u ∈ Submodule.span ℚ (formalExp '' (levelWorld W₀ (b + 1)).expIdx)) :
    u ∈ (levelWorld W₀ b).PW := by
  obtain ⟨c, u₀, hu₀, rfl⟩ := decomp hu
  refine Subalgebra.add_mem _ (Subalgebra.smul_mem _ (Subalgebra.mul_mem _ ?_ ?_) c)
    (World.span_formalExp_le _ hu₀)
  · exact X_mem_supported.mpr (Or.inl (Or.inr ⟨Y b, Y_mem_levelWorld W₀ hb1, rfl⟩))
  · exact X_mem_supported.mpr (Or.inr ⟨X 0, W₀.X0_mem, rfl⟩)

theorem value_V_strictMono {r : ℝ} (hr : 1 < r) : StrictMono (fun i ↦ value (V i) r) := by
  have hr0 : (0 : ℝ) < r := by linarith
  apply strictMono_nat_of_lt_succ
  intro n
  induction n with
  | zero =>
    show value (V 0) r < value (V (0 + 1)) r
    rw [value_V_succ hr0, value_V_eq_tau hr0 0, Y_zero, tau_zero hr0]
    calc r = r ^ (1 : ℝ) := (Real.rpow_one r).symm
      _ < r ^ r := Real.rpow_lt_rpow_of_exponent_lt hr hr
  | succ n ih =>
    have := Real.rpow_lt_rpow_of_exponent_lt hr ih
    rwa [← value_V_succ hr0, ← value_V_succ hr0] at this

theorem ev_decomp {r : ℝ} (c : ℚ) (θ u₀ : MvPolynomial GVar ℚ) :
    ev r (c • θ + u₀) = c * ev r θ + ev r u₀ := by
  rw [map_add, map_smul, Rat.smul_def]

/-! ### The top step and the contradiction -/

/-- Prop E (b) (Proposition 14.16 (b)): the case `j_0 + 2 ≤ a < k` of Lemma TS is impossible. The
hypotheses are those available at the crossing (`hcross`), with the output of `towerSkeleton`:
`U_(a-1)` free (`hfree`) and the level steps `Y_(a+1), ..., Y_k` D (`hAD`). -/
theorem propE_b_lt {f' : NatFun} (hf' : 2 ≤ value f' 1) {W₀ : World} (hW₀ : IsWorldOf f' W₀)
    {k : ℕ} {r : ℝ} (hr : 1 < r) (hcross : value (input ^ V k) r = value f' r) {a : ℕ}
    (ha : W₀.j0 + 2 ≤ a) (hak : a < k) (hfree : (levelWorld W₀ (a - 1)).Free r)
    (hAD : ∀ i, a < i → i ≤ k →
      value (V (i - 1)) r * Real.log r ∈ (levelWorld W₀ (i - 1)).expSpan r) : False := by
  classical
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hfree
  have hb : W₀.j0 + 1 ≤ b := by omega
  have hb1 : 1 ≤ b := by omega
  have hr0 : (0 : ℝ) < r := by linarith
  have hlog : 0 < Real.log r := Real.log_pos hr
  have hypos : ∀ i, 0 < value (V i) r := fun i ↦ value_pos _ hr0
  -- `exp(ev θ) = y_a`
  have hθev : Real.exp (ev r (X (Sum.inl (Y b)) * L0)) = value (V (b + 1)) r := by
    rw [← formalExp_Y_succ]
    show Real.exp (expVal r _) = _
    rw [exp_expVal_inl (Y_pos (by omega)) hr0, ← value_V_eq_tau hr0]
  -- `y_(i+1) = exp(ev u_i)`
  have hstep : ∀ i (u : MvPolynomial GVar ℚ), ev r u = value (V i) r * Real.log r →
      value (V (i + 1)) r = Real.exp (ev r u) := by
    intro i u hu
    rw [value_V_succ hr0, Real.rpow_def_of_pos hr0, hu, mul_comm]
  have hE : ∀ u ∈ Submodule.span ℚ (formalExp '' (levelWorld W₀ (b + 1)).expIdx),
      ∀ i, ev r u = value (V i) r * Real.log r →
      u ∈ (levelWorld W₀ b).PW ∧ H1 u ∧ u ≠ 0 := by
    intro u hu i hev
    refine ⟨span_succ_PW hb1 hu, lamGrade_span hu, fun h0 ↦ ?_⟩
    rw [h0, map_zero] at hev
    exact (mul_pos (hypos i) hlog).ne' hev.symm
  have hFne : ∀ F ∈ Submonoid.closure (expPolyG '' (levelWorld W₀ b).expIdx), F ∈ LF ∧ F ≠ 0 := by
    intro F hF
    refine ⟨closure_le_LF _ hF, fun h0 ↦ ?_⟩
    have := closure_pos _ hr0 hF
    rw [h0, map_zero] at this
    exact lt_irrefl _ this
  -- the AD elements `u_a`, `u_(k-1)` and `u_k = L'`
  obtain ⟨ua, huaE, huaev⟩ := exists_AD_element W₀ hr0 hAD (le_refl (b + 1)) hak
  obtain ⟨uk1, huk1E, huk1ev⟩ := exists_AD_element W₀ hr0 hAD (i := k - 1) (by omega) (by omega)
  obtain ⟨huaP, huaH, hua0⟩ := hE ua huaE _ huaev
  obtain ⟨huk1P, huk1H, huk10⟩ := hE uk1 huk1E _ huk1ev
  obtain ⟨ca, ua₀, hua₀, hua_eq⟩ := decomp huaE
  obtain ⟨ck1, uk1₀, huk1₀, huk1_eq⟩ := decomp huk1E
  have hlin := linForm_Lf hW₀
  have hL'ev : ev r (Lf f') = value (V k) r * Real.log r := by
    rw [ev_Lf _ hr0, ← hcross, value_pow _ _ hr0, value_input hr0, Real.log_rpow hr0]
  have hL'P : Lf f' ∈ (levelWorld W₀ b).PW := linForm_PW hlin
  have hL'H : H1 (Lf f') := H1_linForm hlin
  have hL'0 : Lf f' ≠ 0 := by
    intro h0; rw [h0, map_zero] at hL'ev; exact (mul_pos (hypos k) hlog).ne' hL'ev.symm
  obtain ⟨σ1, -, hσ1, hL'σ1⟩ := exists_lamCoeff_Lf_ne hW₀ hf'
  have hL'free : ∀ σ, Sum.inl (Y b) ∉ (lamCoeff (Lf f') σ).vars := fun σ ↦
    notMem_vars_of_coordRing (lamCoeff_mem_of_linForm hlin σ) (Y_ne_zero hb1) (Y_fresh hb)
  have hL'L0 : ¬ Prop' (Lf f') L0 := by
    rintro ⟨α, β, hα, hβ, hα0, -, he⟩
    have h1 := prop_lamCoeff hα hβ he σ1
    rw [lamCoeff_L0_ne hσ1, mul_zero] at h1
    rcases mul_eq_zero.1 h1 with h | h
    · exact hα0 h
    · exact hL'σ1 h
  -- (R_(k-1)): `L'` is proportional to `u_a`, and `c'_(k-1) = 1`
  have hyk : value (V k) r = Real.exp (ck1 * ev r (X (Sum.inl (Y b)) * L0) + ev r uk1₀) := by
    have := hstep (k - 1) uk1 huk1ev
    rw [Nat.sub_add_cancel (by omega)] at this
    rw [this, huk1_eq, ev_decomp]
  obtain ⟨N, p, F1, F2, hN, hNc, hF1, hF2, hpos, hneg⟩ :=
    relPoly hr hfree hL'P huaP hL'ev huaev (hypos _) hθev huk1₀ hyk
  obtain ⟨hF1L, hF10⟩ := hFne F1 hF1
  obtain ⟨hF2L, hF20⟩ := hFne F2 hF2
  obtain ⟨hprop, -⟩ := (lemmaR3 hL'0 hL'H hua0 huaH hF1L hF2L hF10 hF20 hN hpos hneg).resolve_left
    hL'L0
  have hpN := lemmaR3_A hL'0 hL'H hua0 huaH hF1L hF2L hF10 hF20 hN hpos hneg hprop hL'L0
  have hck1 : ck1 = 1 := by
    rw [hpN] at hNc
    have hN' : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
    have : (N : ℚ) * ck1 = N * 1 := by rw [mul_one]; exact_mod_cast hNc
    exact mul_left_cancel₀ hN' this
  -- `c'(u_a) = 0`
  have hca : ca = 0 := by
    have h1 := congrArg (pderiv (Sum.inl (Y b))) (prop_cross hprop σ1 (X 0))
    rw [pderiv_mul_free (hL'free σ1), pderiv_mul_free (hL'free (X 0)), hua_eq,
      cY_decomp hb hua₀, pderiv_eq_zero_of_notMem_vars (lamCoeff_decomp_ne hb hua₀ hσ1),
      mul_zero] at h1
    rcases mul_eq_zero.1 h1 with h | h
    · exact absurd h hL'σ1
    · exact C_eq_zero.1 h
  have huaσ1 : lamCoeff ua σ1 ≠ 0 := by
    intro h0
    obtain ⟨α, β, hα, hβ, hα0, -, he⟩ := hprop
    have h1 := prop_lamCoeff hα hβ he σ1
    rw [h0, mul_zero] at h1
    rcases mul_eq_zero.1 h1 with h | h
    · exact hα0 h
    · exact hL'σ1 h
  -- `k - 1 > a`
  have hka : b + 1 < k - 1 := by
    by_contra hle
    have hkb : k - 1 = b + 1 := by omega
    have heq : uk1 = ua := by
      apply sub_eq_zero.1
      apply World.ev_eq_zero_of_free hfree (Subalgebra.sub_mem _ huk1P huaP)
      rw [map_sub, huk1ev, huaev, hkb, sub_self]
    have h1 := cY_decomp hb huk1₀ (c := ck1)
    rw [← huk1_eq, heq, hua_eq, cY_decomp hb hua₀, hck1, hca] at h1
    simp at h1
  -- (R_(k-2)) and Lemma R (3) at `i = k - 2`
  obtain ⟨uk2, huk2E, huk2ev⟩ := exists_AD_element W₀ hr0 hAD (i := k - 2) (by omega) (by omega)
  obtain ⟨ck2, uk2₀, huk2₀, huk2_eq⟩ := decomp huk2E
  have hyk1 : value (V (k - 1)) r =
      Real.exp (ck2 * ev r (X (Sum.inl (Y b)) * L0) + ev r uk2₀) := by
    have := hstep (k - 2) uk2 huk2ev
    rw [show k - 2 + 1 = k - 1 by omega] at this
    rw [this, huk2_eq, ev_decomp]
  obtain ⟨N2, p2, G1, G2, hN2, -, hG1, hG2, hpos2, hneg2⟩ :=
    relPoly hr hfree huk1P huaP huk1ev huaev (hypos _) hθev huk2₀ hyk1
  obtain ⟨hG1L, hG10⟩ := hFne G1 hG1
  obtain ⟨hG2L, hG20⟩ := hFne G2 hG2
  rcases lemmaR3 huk10 huk1H hua0 huaH hG1L hG2L hG10 hG20 hN2 hpos2 hneg2 with hB | ⟨hA, -⟩
  · -- case [B]: `u_(k-1) = w Λ_0` and `w = Y_(a-1)`, so `y_(k-1) = y_(a-1)`
    have hZL : ¬ Prop' ua L0 := fun h ↦ hL'L0 (prop_trans hprop h)
    have hp2 := lemmaR3_B hua0 huaH hG1L hG2L hG10 hG20 hN2 hpos2 hneg2 hB hZL
    have hrel := hpos2 hp2.ge
    rw [hp2] at hrel
    simp only [Int.toNat_zero, pow_zero, mul_one, one_mul] at hrel
    have hw := eq_of_prop_L0 hB
    rw [hw, mul_pow] at hrel
    have hrel' : L0 ^ N2 * (lamCoeff uk1 (X 0) ^ N2 * G1) = L0 ^ N2 * G2 := by
      linear_combination hrel
    have hrel2 := mul_left_cancel₀ (pow_ne_zero _ L0_ne_zero) hrel'
    obtain ⟨hs1, hs2⟩ := lamCoeff_decomp_self hb huk1₀ (c := ck1)
    rw [huk1_eq, hs1, hck1, one_smul] at hrel2
    obtain ⟨e1, G1', rfl, hG1'⟩ := closure_split hb hG1
    obtain ⟨e2, G2', rfl, hG2'⟩ := closure_split hb hG2
    have hs0 := s_eq_zero hs2 hG1' hG2' (right_ne_zero_of_mul hG10) (right_ne_zero_of_mul hG20)
      hN2 hrel2
    have hw2 : uk1 = X (Sum.inl (Y b)) * L0 := by
      rw [hw, huk1_eq, hs1, hck1, one_smul, hs0, add_zero]
    have h1 := huk1ev
    rw [hw2, map_mul, ev_L0 hr0, ev_X] at h1
    have h2 : value (V (k - 1)) r = value (V b) r := by
      have := mul_right_cancel₀ hlog.ne' h1
      rw [← this, value_V_eq_tau hr0]; rfl
    have h3 := value_V_strictMono hr (show b < k - 1 by omega)
    simp only at h3
    linarith
  · -- case [A]: `u_(k-1)` proportional to `u_a` forces `c'(u_(k-1)) = c'(u_a)`
    have hfa : Sum.inl (Y b) ∉ (lamCoeff ua σ1).vars := by
      rw [hua_eq]; exact lamCoeff_decomp_ne hb hua₀ hσ1
    have hfk : Sum.inl (Y b) ∉ (lamCoeff uk1 σ1).vars := by
      rw [huk1_eq]; exact lamCoeff_decomp_ne hb huk1₀ hσ1
    have hca' : pderiv (Sum.inl (Y b)) (lamCoeff ua (X 0)) = 0 := by
      rw [hua_eq, cY_decomp hb hua₀, hca, map_zero]
    have hck' : pderiv (Sum.inl (Y b)) (lamCoeff uk1 (X 0)) = 1 := by
      rw [huk1_eq, cY_decomp hb huk1₀, hck1, map_one]
    have h1 := congrArg (pderiv (Sum.inl (Y b))) (prop_cross hA (X 0) σ1)
    rw [mul_comm (lamCoeff uk1 (X 0)), pderiv_mul_free hfa, pderiv_mul_free hfk, hck', hca',
      mul_one, mul_zero] at h1
    exact huaσ1 h1

end PropEb

end

end SEANAT
