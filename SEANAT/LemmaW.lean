import SEANAT.Steps

/-!
# Lemma W, the extension induction (Lemma 14.11 of the paper)

Data (D): a world `W⁻`, a polynomial `M` in its coordinates with a distinguished monomial `m*`, and
`L' = Σ_σ L'_σ Λ_σ`; `D* = M Λ_0 - L'`. Proved once; Prop E (c), Prop F and Prop H3 are instances. Part (ii) does not use the height-one argument (A1)+(A2): after the SC count,
all generators but one are free, and a leading-coefficient elimination in the remaining variable
shows that the prime `D*` generates `J_W`.
-/

namespace SEANAT

/-! ## Helpers: polynomials in one variable over a domain (used for Step B.3-4) -/

section PolyAux

open Polynomial

theorem lw_natDegree_pos_of_ker {R : Type*} [CommRing R] [IsDomain R] (φ : R[X] →+* ℝ)
    (hφ : Function.Injective (φ.comp C)) {G : R[X]} (hG : G ≠ 0) (h : φ G = 0) :
    1 ≤ G.natDegree := by
  by_contra hc
  have h0 : G.natDegree = 0 := by omega
  rw [eq_C_of_natDegree_eq_zero h0] at h hG
  apply hG
  have : (φ.comp C) (G.coeff 0) = (φ.comp C) 0 := by simpa using h
  rw [hφ this, map_zero]

theorem lw_red_of_min {R : Type*} [CommRing R] [IsDomain R] (φ : R[X] →+* ℝ)
    {G : R[X]} (hG : G ≠ 0) (hG0 : φ G = 0)
    (hmin : ∀ H : R[X], H ≠ 0 → φ H = 0 → G.natDegree ≤ H.natDegree) :
    ∀ n, ∀ H : R[X], H.natDegree = n → φ H = 0 → ∃ N : ℕ, G ∣ C (G.leadingCoeff) ^ N * H := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro H hn hH
  by_cases H0 : H = 0
  · exact ⟨0, by rw [H0, mul_zero]; exact dvd_zero _⟩
  have hk := hmin H H0 hH
  set H' := C G.leadingCoeff * H - C H.leadingCoeff * X ^ (H.natDegree - G.natDegree) * G with hH'
  have hφ' : φ H' = 0 := by simp [hH', hH, hG0]
  have hdvd : ∀ N, G ∣ C G.leadingCoeff ^ N * H' → G ∣ C G.leadingCoeff ^ (N + 1) * H := by
    intro N hN
    have : C G.leadingCoeff ^ (N + 1) * H = C G.leadingCoeff ^ N * H' +
        G * (C G.leadingCoeff ^ N * C H.leadingCoeff * X ^ (H.natDegree - G.natDegree)) := by
      rw [hH']; ring
    rw [this]; exact dvd_add hN (dvd_mul_right _ _)
  by_cases H'0 : H' = 0
  · exact ⟨1, hdvd 0 (by rw [H'0, mul_zero]; exact dvd_zero _)⟩
  have hlcG : G.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hG
  have hlcH : H.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr H0
  have hdeg1 : (C G.leadingCoeff * H).degree = H.degree := by
    rw [degree_C_mul hlcG]
  have hdeg2 : (C H.leadingCoeff * X ^ (H.natDegree - G.natDegree) * G).degree = H.degree := by
    rw [degree_mul, degree_C_mul_X_pow _ hlcH, degree_eq_natDegree hG, degree_eq_natDegree H0]
    norm_cast; omega
  have hlt : H'.degree < H.degree := by
    have := degree_sub_lt (p := C G.leadingCoeff * H)
      (q := C H.leadingCoeff * X ^ (H.natDegree - G.natDegree) * G) (hdeg1.trans hdeg2.symm)
      (mul_ne_zero (C_ne_zero.mpr hlcG) H0) (by
        rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_C,
          leadingCoeff_X_pow, mul_one, mul_comm])
    rwa [hdeg1] at this
  have hlt' : H'.natDegree < n := by
    rw [← hn]; exact natDegree_lt_natDegree H'0 hlt
  obtain ⟨N, hN⟩ := ih _ hlt' H' rfl hφ'
  exact ⟨N + 1, hdvd N hN⟩

/-- If `φ : R[x] → ℝ` is injective on `R` and kills a prime `D`, then `ker φ = (D)`. -/
theorem lw_dvd_of_ker {R : Type*} [CommRing R] [IsDomain R] (φ : R[X] →+* ℝ)
    (hφ : Function.Injective (φ.comp C)) {D : R[X]} (hD : Prime D) (hD0 : φ D = 0)
    {F : R[X]} (hF : φ F = 0) : D ∣ F := by
  classical
  have hex : ∃ k, ∃ G : R[X], G ≠ 0 ∧ φ G = 0 ∧ G.natDegree = k := ⟨_, D, hD.ne_zero, hD0, rfl⟩
  obtain ⟨G, hG, hG0, hGk⟩ := Nat.find_spec hex
  have hmin : ∀ H : R[X], H ≠ 0 → φ H = 0 → G.natDegree ≤ H.natDegree := by
    intro H hH hH0
    rw [hGk]; exact Nat.find_min' hex ⟨H, hH, hH0, rfl⟩
  have hGpos := lw_natDegree_pos_of_ker φ hφ hG hG0
  have hlc : G.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hG
  have hDc : ∀ N, ¬ D ∣ C G.leadingCoeff ^ N := by
    intro N h
    rw [← C_pow] at h
    have hc0 : G.leadingCoeff ^ N ≠ 0 := pow_ne_zero _ hlc
    have h1 := natDegree_le_of_dvd h (by rwa [Ne, C_eq_zero])
    rw [natDegree_C] at h1
    have := lw_natDegree_pos_of_ker φ hφ hD.ne_zero hD0
    omega
  obtain ⟨N, Q, hQ⟩ := lw_red_of_min φ hG hG0 hmin _ D rfl hD0
  have hDG : D ∣ G := by
    have : D ∣ G * Q := ⟨C G.leadingCoeff ^ N, by rw [← hQ, mul_comm]⟩
    rcases hD.dvd_or_dvd this with h | ⟨Q', rfl⟩
    · exact h
    · exfalso
      have h2 : C G.leadingCoeff ^ N = G * Q' := by
        apply mul_left_cancel₀ hD.ne_zero
        rw [mul_comm D, hQ]; ring
      have hQ'0 : Q' ≠ 0 := by
        rintro rfl; rw [mul_zero] at h2; exact pow_ne_zero N (C_ne_zero.mpr hlc) h2
      have := congrArg natDegree h2
      rw [← C_pow, natDegree_C, natDegree_mul hG hQ'0] at this
      omega
  obtain ⟨M, hM⟩ := lw_red_of_min φ hG hG0 hmin _ F rfl hF
  rcases hD.dvd_or_dvd (hDG.trans hM) with h | h
  · exact absurd h (hDc M)
  · exact h

end PolyAux

open MvPolynomial

noncomputable section

/-- The data (D) and hypotheses (W1)-(W3) of Lemma W. -/
structure WData where
  Wm : World
  M : MvPolynomial GVar ℚ
  mstar : GVar →₀ ℕ
  L' : MvPolynomial GVar ℚ
  /-- `M` lies in `ℚ[X_0, T]_(W⁻)`, `m*` is a non-constant coefficient-one monomial of `M`. -/
  M_mem : M ∈ MvPolynomial.supported ℚ (Sum.inl '' (insert 0 Wm.L : Set ℕ))
  mstar_mem : mstar ∈ M.support
  mstar_coeff : M.coeff mstar = 1
  mstar_ne : mstar ≠ 0

/-- `ℚ[X_0, T]_W`: polynomials in `X_0` and the `T_l`, `l ∈ L_W`. -/
def World.coordRing (W : World) : Subalgebra ℚ (MvPolynomial GVar ℚ) :=
  MvPolynomial.supported ℚ (Sum.inl '' (insert 0 W.L : Set ℕ))

/-- The coefficient `F_σ` of `Λ_σ` in an element of Λ-degree 1. -/
def lamCoeff (F : MvPolynomial GVar ℚ) (σ : MvPolynomial ℕ ℤ) : MvPolynomial GVar ℚ :=
  pderiv (Sum.inr σ) F

/-- `q_l(T)` as an element of `ℚ[GVar]`. -/
def expoQ (l : ℕ) : MvPolynomial GVar ℚ := rename Sum.inl (map (Int.castRingHom ℚ) (expo l))

/-- `S_σ(W)`: the `ℚ`-span of `1` and the `q_l` with `l ∈ L_W`, `p_l = σ`. -/
def World.Sspan (W : World) (σ : MvPolynomial ℕ ℤ) : Submodule ℚ (MvPolynomial GVar ℚ) :=
  Submodule.span ℚ (insert 1 (expoQ '' {l | l ∈ W.L ∧ base l = σ}))

/-! ## Helpers for the admissibility criteria (Lemma 14.10) -/

/-- `q_l` is the coefficient-one monomial `T^(expoM l)`. -/
theorem expoQ_eq (l : ℕ) :
    expoQ l = monomial (Finsupp.mapDomain Sum.inl (expoM l)) 1 := by
  simp [expoQ, expo_eq_M, map_monomial, rename_monomial]

theorem coeff_eq_zero_of_mem_span {S : Set (MvPolynomial GVar ℚ)} {m : GVar →₀ ℕ}
    (hS : ∀ g ∈ S, coeff m g = 0) {p : MvPolynomial GVar ℚ} (hp : p ∈ Submodule.span ℚ S) :
    coeff m p = 0 := by
  have : Submodule.span ℚ S ≤ LinearMap.ker (lcoeff ℚ m) := by
    rw [Submodule.span_le]
    intro g hg
    simp [hS g hg]
  exact this hp

/-- The coefficient of a non-constant monomial `X^m` in an element of `S_σ(W)` vanishes when no
`q_l` (`l ∈ L_W`, `p_l = σ`) equals `X^m` (`S_σ(W)` is spanned by distinct monomials). -/
theorem coeff_Sspan_eq_zero {W : World} {σ : MvPolynomial ℕ ℤ} {m : GVar →₀ ℕ} (hm : m ≠ 0)
    (hl : ∀ l ∈ W.L, base l = σ → expoQ l ≠ monomial m 1) {p : MvPolynomial GVar ℚ}
    (hp : p ∈ W.Sspan σ) : coeff m p = 0 := by
  refine coeff_eq_zero_of_mem_span ?_ hp
  rintro g (rfl | ⟨l, ⟨hlL, hlb⟩, rfl⟩)
  · rw [coeff_one, if_neg hm.symm]
  · rw [expoQ_eq, coeff_monomial, if_neg]
    intro he
    exact hl l hlL hlb (by rw [expoQ_eq, he])

theorem pderiv_inr_eq_zero_of_mem {M : MvPolynomial GVar ℚ} {S : Set ℕ}
    (hM : M ∈ MvPolynomial.supported ℚ (Sum.inl '' S)) (σ : MvPolynomial ℕ ℤ) :
    pderiv (Sum.inr σ) M = 0 := by
  apply pderiv_eq_zero_of_notMem_vars
  intro h
  obtain ⟨x, -, hx⟩ := (mem_supported.mp hM) h
  exact Sum.inl_ne_inr hx

/-! ## Helpers: freeness from `J_W = (D*)` -/

theorem degreeOf_eq_zero_of_notMem {σ R : Type*} [CommSemiring R] {p : MvPolynomial σ R} {n : σ}
    (h : n ∉ p.vars) : degreeOf n p = 0 := by
  classical
  refine Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr fun m hm ↦ ?_)
  by_contra hne
  exact h ((mem_vars_iff_mem_support n).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr (by omega)⟩)

theorem degreeOf_pos_of_mem {σ R : Type*} [CommSemiring R] {p : MvPolynomial σ R} {n : σ}
    (h : n ∈ p.vars) : 0 < degreeOf n p := by
  classical
  obtain ⟨m, hm, hn⟩ := (mem_vars_iff_mem_support n).mp h
  exact lt_of_lt_of_le (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hn))
    (monomial_le_degreeOf n hm)

/-- If every element of `J_W` is a multiple of `D`, and `D` really involves the variable `x`, then
the generators indexed by any set of generator variables avoiding `x` are algebraically
independent (a relation among them would be a multiple of `D` free of `x`). -/
theorem indep_of_dvd {W : World} {r : ℝ} {P : GVar → Prop} (hP : ∀ v, P v → v ∈ W.genVars)
    {D : MvPolynomial GVar ℚ} (hJ : ∀ p ∈ W.J r, D ∣ p) {x : GVar} (hx : ∀ v, P v → v ≠ x)
    (hD : pderiv x D ≠ 0) : AlgebraicIndependent ℚ (fun v : {v // P v} ↦ genVal r v.1) := by
  classical
  rw [algebraicIndependent_iff]
  intro p hp
  by_contra hp0
  set p' : MvPolynomial GVar ℚ := rename Subtype.val p with hp'
  have hev : ev r p' = 0 := by
    rw [hp', ev, aeval_rename]; exact hp
  have hvars : ∀ v ∈ p'.vars, P v := by
    intro v hv
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp (vars_rename _ _ hv)
    exact w.2
  have hPW : p' ∈ W.PW := by
    rw [World.PW, mem_supported]
    intro v hv; exact hP v (hvars v hv)
  obtain ⟨q, hq⟩ := hJ p' ⟨hPW, hev⟩
  have hp'0 : p' ≠ 0 := by
    rw [hp']; intro h0
    exact hp0 (rename_injective _ Subtype.val_injective (by rw [h0, map_zero]))
  have hq0 : q ≠ 0 := by rintro rfl; rw [mul_zero] at hq; exact hp'0 hq
  have hD0 : D ≠ 0 := by rintro rfl; exact hD (map_zero _)
  have h1 : degreeOf x p' = 0 :=
    degreeOf_eq_zero_of_notMem fun hv ↦ hx _ (hvars _ hv) rfl
  have h2 : 0 < degreeOf x D := by
    apply degreeOf_pos_of_mem
    by_contra hc
    exact hD (pderiv_eq_zero_of_notMem_vars hc)
  rw [hq, degreeOf_mul_eq hD0 hq0] at h1
  omega

/-! ## Helpers: a prime relation generates the kernel

Instead of the height-one argument (A1)+(A2), we use: if all generators but one (`x`) are
algebraically independent, view polynomials as polynomials in `x` over the other generators; then
any prime element of the kernel of `ev` divides every element of the kernel (leading-coefficient
elimination, `lw_dvd_of_ker`). -/

theorem lw_optionEquivLeft_symm_C (Γ : Type*) (p : MvPolynomial Γ ℚ) :
    (optionEquivLeft ℚ Γ).symm (Polynomial.C p) = rename some p := by
  rw [optionEquivLeft_symm_apply, Polynomial.aevalTower_C]

theorem lw_prime_of_rename {σ τ : Type*} {f : σ → τ} (hf : Function.Injective f)
    {q : MvPolynomial σ ℚ} (h : Prime (rename f q)) : Prime q := by
  refine ⟨fun h0 ↦ h.ne_zero (by rw [h0, map_zero]), fun hu ↦ h.not_unit (hu.map _), ?_⟩
  intro a b hab
  have h2 := map_dvd (rename f) hab
  rw [map_mul] at h2
  rcases h.dvd_or_dvd h2 with h1 | h1
  · left; have := map_dvd (killCompl hf) h1; rwa [killCompl_rename_app, killCompl_rename_app] at this
  · right; have := map_dvd (killCompl hf) h1; rwa [killCompl_rename_app, killCompl_rename_app] at this

/-- If the values of the variables of `S` other than `x` are algebraically independent, then every
polynomial supported on `S` killed by `ev` is a multiple of any prime `D` supported on `S` killed by
`ev`. -/
theorem dvd_of_indep_compl {r : ℝ} {S : Set GVar} {x : GVar}
    (hind : AlgebraicIndependent ℚ (fun v : ↥(S \ {x}) ↦ genVal r v.1))
    {D : MvPolynomial GVar ℚ} (hD : Prime D) (hDS : D ∈ supported ℚ S) (hD0 : ev r D = 0)
    {F : MvPolynomial GVar ℚ} (hFS : F ∈ supported ℚ S) (hF0 : ev r F = 0) : D ∣ F := by
  classical
  set ι : Option ↥(S \ {x}) → GVar := fun o ↦ o.elim x Subtype.val with hι
  have hιi : Function.Injective ι := by
    rintro (_ | a) (_ | b) h
    · rfl
    · exact absurd h.symm b.2.2
    · exact absurd h a.2.2
    · exact congrArg some (Subtype.ext h)
  have hrange : ∀ p ∈ supported ℚ S, (p.vars : Set GVar) ⊆ Set.range ι := by
    intro p hp v hv
    have hvS := (mem_supported.mp hp) hv
    by_cases hvx : v = x
    · exact ⟨none, hvx.symm⟩
    · exact ⟨some ⟨v, hvS, hvx⟩, rfl⟩
  obtain ⟨qD, rfl⟩ := exists_rename_eq_of_vars_subset_range D ι hιi (hrange D hDS)
  obtain ⟨qF, rfl⟩ := exists_rename_eq_of_vars_subset_range F ι hιi (hrange F hFS)
  let φ : Polynomial (MvPolynomial ↥(S \ {x}) ℚ) →+* ℝ :=
    ((ev r).toRingHom.comp (rename ι).toRingHom).comp
      (optionEquivLeft ℚ ↥(S \ {x})).symm.toAlgHom.toRingHom
  have hφ : ∀ q, φ (optionEquivLeft ℚ ↥(S \ {x}) q) = ev r (rename ι q) := by
    intro q; simp [φ]
  have hφC : Function.Injective (φ.comp Polynomial.C) := by
    have : φ.comp Polynomial.C = (aeval (fun v : ↥(S \ {x}) ↦ genVal r v.1)).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [φ]
      · intro v; simp [φ, ev, ι]
    rw [this]; exact hind
  have hP : Prime (optionEquivLeft ℚ ↥(S \ {x}) qD) :=
    (MulEquiv.prime_iff (optionEquivLeft ℚ ↥(S \ {x})).toMulEquiv).mpr (lw_prime_of_rename hιi hD)
  have h1 := lw_dvd_of_ker φ hφC hP (by rw [hφ]; exact hD0)
    (F := optionEquivLeft ℚ ↥(S \ {x}) qF) (by rw [hφ]; exact hF0)
  have := map_dvd (rename ι) (map_dvd (optionEquivLeft ℚ ↥(S \ {x})).symm h1)
  simpa using this

/-! ## Helpers: all generators but one are free (from the SC count) -/

open Algebra in
theorem lw_trdeg_insert_alg (S : Set ℝ) {g : ℝ} (hg : IsAlgebraic (IntermediateField.adjoin ℚ S) g) :
    trdeg ℚ (IntermediateField.adjoin ℚ (insert g S)) = trdeg ℚ (IntermediateField.adjoin ℚ S) := by
  set E := IntermediateField.adjoin ℚ S
  haveI : FaithfulSMul E (IntermediateField.adjoin E {g}) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap E _).injective
  have h := IntermediateField.adjoin_adjoin_left ℚ S {g}
  rw [Set.union_singleton] at h
  have h2 : trdeg ℚ (IntermediateField.adjoin ℚ (insert g S)) =
      trdeg ℚ E + trdeg E (IntermediateField.adjoin E {g}) := by
    rw [trdeg_add_eq ℚ E, ← h]; rfl
  rw [h2]
  have h3 : trdeg E (IntermediateField.adjoin E {g}) = 0 := by
    rw [trdeg_eq_zero_iff]
    exact IntermediateField.isAlgebraic_adjoin_simple hg.isIntegral
  rw [h3, add_zero]

theorem lw_isAlgebraic_of_subalgebra_le {A : Subalgebra ℚ ℝ} {B : IntermediateField ℚ ℝ}
    (h : ∀ a ∈ A, a ∈ B) {ξ : ℝ} (hA : IsAlgebraic A ξ) : IsAlgebraic B ξ := by
  obtain ⟨p, hp0, hp⟩ := hA
  let g : A →+* B :=
    { toFun := fun a ↦ ⟨a.1, h a.1 a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hg : Function.Injective g := by
    intro a b hab; apply Subtype.ext; have := congrArg Subtype.val hab; exact this
  refine ⟨p.map g, (Polynomial.map_ne_zero_iff hg).mpr hp0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  rw [Polynomial.aeval_def] at hp
  exact hp

theorem lw_indep_insert_of_option {r : ℝ} {Γ : Finset GVar} {x : GVar}
    (h : AlgebraicIndependent ℚ (fun o : Option (Γ : Set GVar) ↦
      o.elim (genVal r x) (fun v ↦ genVal r v.1))) :
    AlgebraicIndependent ℚ (fun v : ((insert x Γ : Finset GVar) : Set GVar) ↦ genVal r v.1) := by
  classical
  let j : ((insert x Γ : Finset GVar) : Set GVar) → Option (Γ : Set GVar) := fun v ↦
    if hv : v.1 = x then none else some ⟨v.1, by
      have := v.2; simp only [Finset.coe_insert, Set.mem_insert_iff] at this
      exact this.resolve_left hv⟩
  have hj : Function.Injective j := by
    intro a b hab
    simp only [j] at hab
    split_ifs at hab with h1 h2 h2
    · exact Subtype.ext (h1.trans h2.symm)
    · have h3 := Option.some.inj hab
      have := congrArg Subtype.val h3
      exact Subtype.ext this
  convert h.comp j hj using 1
  funext v
  simp only [Function.comp, j]
  split_ifs with h1
  · simp [h1]
  · rfl

/-- If `W` is not free and `trdeg K_W ≥ #(exponents)`, then all generators but one are free. -/
theorem exists_indep_compl {r : ℝ} {W : World} (hnf : ¬ W.Free r)
    (htr : Cardinal.mk W.expIdx ≤ Algebra.trdeg ℚ (W.K r)) :
    ∃ x ∈ W.genVars, AlgebraicIndependent ℚ (fun v : ↥(W.genVars \ {x}) ↦ genVal r v.1) := by
  classical
  have hfin := W.genVars_finite
  set P : Finset GVar → Prop := fun s ↦ AlgebraicIndependent ℚ (fun v : (s : Set GVar) ↦ genVal r v.1)
  set T := hfin.toFinset.powerset.filter P
  have hT : (∅ : Finset GVar) ∈ T := by
    simp only [T, Finset.mem_filter, Finset.empty_mem_powerset, true_and, P]
    haveI : IsEmpty ((∅ : Finset GVar) : Set GVar) := ⟨fun v ↦ by simpa using v.2⟩
    exact algebraicIndependent_empty_type
  obtain ⟨Γ, hΓT, hΓmax⟩ := Finset.exists_max_image T Finset.card ⟨_, hT⟩
  simp only [T, Finset.mem_filter, Finset.mem_powerset] at hΓT
  obtain ⟨hΓsub, hΓind⟩ := hΓT
  have hΓsub' : (Γ : Set GVar) ⊆ W.genVars := by
    intro v hv; exact (Set.Finite.mem_toFinset hfin).mp (hΓsub hv)
  obtain ⟨x, hxW, hxΓ⟩ : ∃ x ∈ W.genVars, x ∉ Γ := by
    by_contra hc
    push Not at hc
    apply hnf
    have hsub : W.genVars ⊆ (Γ : Set GVar) := fun v hv ↦ hc v hv
    exact hΓind.comp (Set.inclusion hsub) (Set.inclusion_injective hsub)
  have hdep : ¬ P (insert x Γ) := by
    intro hP
    have := hΓmax (insert x Γ) (by
      simp only [T, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.insert_subset ((Set.Finite.mem_toFinset hfin).mpr hxW) hΓsub, hP⟩)
    rw [Finset.card_insert_of_notMem hxΓ] at this
    omega
  set S := genVal r '' (W.genVars \ {x}) with hS
  have halg : IsAlgebraic (IntermediateField.adjoin ℚ S) (genVal r x) := by
    have h1 : ¬ Transcendental (Algebra.adjoin ℚ (Set.range (fun v : (Γ : Set GVar) ↦ genVal r v.1)))
        (genVal r x) := by
      intro ht
      exact hdep (lw_indep_insert_of_option (AlgebraicIndependent.option_iff.mpr ⟨hΓind, ht⟩))
    rw [Transcendental, not_not] at h1
    refine lw_isAlgebraic_of_subalgebra_le (fun a ha ↦ ?_) h1
    refine IntermediateField.algebra_adjoin_le_adjoin ℚ _ (Algebra.adjoin_mono ?_ ha)
    rintro _ ⟨v, rfl⟩
    refine ⟨v.1, ⟨hΓsub' v.2, fun h ↦ hxΓ ?_⟩, rfl⟩
    have h' : v.1 = x := Set.mem_singleton_iff.mp h
    have := v.2
    rw [h'] at this
    exact this
  have hK : W.K r = IntermediateField.adjoin ℚ (insert (genVal r x) S) := by
    rw [World.K, hS, ← Set.image_insert_eq, Set.insert_sdiff_singleton, Set.insert_eq_of_mem hxW]
  have htr' : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S) = Algebra.trdeg ℚ (W.K r) := by
    rw [hK, lw_trdeg_insert_alg S halg]
  have hgen : W.genVars = insert (Sum.inl 0) W.expIdx := by
    ext v; simp only [World.genVars, World.expIdx, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff]; tauto
  have h0 : (Sum.inl 0 : GVar) ∉ W.expIdx := by
    rintro (⟨l, hl, h⟩ | ⟨ρ, -, h⟩)
    · have := W.L_pos l hl; cases h; omega
    · cases h
  have hexf : W.expIdx.Finite := W.expIdx_finite
  have hcard : (W.genVars \ {x}).ncard = W.expIdx.ncard := by
    rw [Set.ncard_sdiff_singleton_of_mem hxW, hgen, Set.ncard_insert_of_notMem h0 hexf]
    simp
  haveI : Finite ↥(W.genVars \ {x}) := (hfin.sdiff).to_subtype
  refine ⟨x, hxW, ?_⟩
  apply indep_of_card_le
  rw [← Set.image_eq_range, ← hS, htr', ← Set.cast_ncard hfin.sdiff, hcard, Set.cast_ncard hexf]
  exact htr

/-! ## Helpers: the Λ-grading -/

/-- The Λ-grading as a polynomial in an extra variable `Y`: `T_l ↦ T_l`, `Λ_ρ ↦ Λ_ρ Y`. -/
def lamGrade : MvPolynomial GVar ℚ →ₐ[ℚ] Polynomial (MvPolynomial GVar ℚ) :=
  aeval (fun v ↦ Sum.elim (fun i ↦ Polynomial.C (X (Sum.inl i)))
    (fun ρ ↦ Polynomial.C (X (Sum.inr ρ)) * Polynomial.X) v)

theorem lamGrade_X_inl (i : ℕ) : lamGrade (X (Sum.inl i)) = Polynomial.C (X (Sum.inl i)) := by
  simp [lamGrade]

theorem lamGrade_X_inr (ρ : MvPolynomial ℕ ℤ) :
    lamGrade (X (Sum.inr ρ)) = Polynomial.C (X (Sum.inr ρ)) * Polynomial.X := by
  simp [lamGrade]

theorem eval_one_lamGrade (p : MvPolynomial GVar ℚ) : (lamGrade p).eval 1 = p := by
  have : (Polynomial.evalRingHom 1).comp lamGrade.toRingHom = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [lamGrade]
    · rintro (i | ρ) <;> simp [lamGrade]
  exact congrArg (fun f : MvPolynomial GVar ℚ →+* MvPolynomial GVar ℚ ↦ f p) this

theorem eval_zero_lamGrade_mem (p : MvPolynomial GVar ℚ) :
    (lamGrade p).eval 0 ∈ supported ℚ (Set.range Sum.inl) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have : (lamGrade (C c)).eval 0 = C c := by simp [lamGrade]
    rw [this]; exact Subalgebra.algebraMap_mem _ c
  | add p q hp hq => rw [map_add, Polynomial.eval_add]; exact Subalgebra.add_mem _ hp hq
  | mul_X p v hp =>
    rw [map_mul, Polynomial.eval_mul]
    refine Subalgebra.mul_mem _ hp ?_
    rcases v with i | ρ
    · rw [lamGrade_X_inl, Polynomial.eval_C]; exact X_mem_supported.mpr ⟨i, rfl⟩
    · rw [lamGrade_X_inr]; simp

theorem mem_of_lamGrade_eq_C {p q : MvPolynomial GVar ℚ} (h : lamGrade p = Polynomial.C q) :
    p ∈ supported ℚ (Set.range Sum.inl) := by
  have h1 := eval_one_lamGrade p
  have h0 := eval_zero_lamGrade_mem p
  rw [h, Polynomial.eval_C] at h1 h0
  rw [← h1]; exact h0

theorem lamGrade_of_mem {S : Set ℕ} {c : MvPolynomial GVar ℚ}
    (hc : c ∈ supported ℚ (Sum.inl '' S)) : lamGrade c = Polynomial.C c := by
  rw [supported_eq_range_rename] at hc
  obtain ⟨q, rfl⟩ := hc
  have : lamGrade.toRingHom.comp (rename (Subtype.val : (Sum.inl '' S : Set GVar) → GVar)).toRingHom =
      Polynomial.C.comp (rename (Subtype.val : (Sum.inl '' S : Set GVar) → GVar)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [lamGrade]
    · rintro ⟨v, i, -, rfl⟩; simp [lamGrade]
  exact congrArg (fun f : MvPolynomial _ ℚ →+* _ ↦ f q) this

/-- (G1) for a product equal to a homogeneous element of degree 1: one factor is Λ-free. -/
theorem factor_lamFree {a b F : MvPolynomial GVar ℚ} (hF : F ≠ 0)
    (h : lamGrade (a * b) = Polynomial.C F * Polynomial.X) :
    a ∈ supported ℚ (Set.range Sum.inl) ∨ b ∈ supported ℚ (Set.range Sum.inl) := by
  have hne : lamGrade (a * b) ≠ 0 := by
    rw [h]; exact mul_ne_zero (Polynomial.C_ne_zero.mpr hF) Polynomial.X_ne_zero
  rw [map_mul] at h hne
  have ha := left_ne_zero_of_mul hne
  have hb := right_ne_zero_of_mul hne
  have hdeg := congrArg Polynomial.natDegree h
  rw [Polynomial.natDegree_mul ha hb, Polynomial.natDegree_C_mul_X _ hF] at hdeg
  by_cases h0 : (lamGrade a).natDegree = 0
  · left; exact mem_of_lamGrade_eq_C (Polynomial.eq_C_of_natDegree_eq_zero h0)
  · right; exact mem_of_lamGrade_eq_C (Polynomial.eq_C_of_natDegree_eq_zero (by omega))

theorem lamGrade_formalExp (v : GVar) :
    lamGrade (formalExp v) = Polynomial.C (formalExp v) * Polynomial.X := by
  rcases v with l | ρ
  · simp only [formalExp, map_mul, lamGrade_X_inr]
    rw [lamGrade_of_mem (S := Set.univ)]
    · ring
    · rw [Set.image_univ, mem_supported]
      intro v hv
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (vars_rename _ _ hv)
      exact ⟨i, rfl⟩
  · simp only [formalExp, lamGrade_X_inr]

theorem lamGrade_span {s : Set GVar} {p : MvPolynomial GVar ℚ}
    (hp : p ∈ Submodule.span ℚ (formalExp '' s)) :
    lamGrade p = Polynomial.C p * Polynomial.X := by
  induction hp using Submodule.span_induction with
  | mem x hx => obtain ⟨v, -, rfl⟩ := hx; exact lamGrade_formalExp v
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, map_add, add_mul]
  | smul c x _ hx => rw [map_smul, hx, ← smul_mul_assoc, Polynomial.smul_C]

/-! ## Helpers: coefficients of the edge relation lie in the spans `S_σ` -/

theorem pderiv_formalExp_mem {W : World} {v : GVar} (hv : v ∈ W.expIdx) (σ : MvPolynomial ℕ ℤ) :
    pderiv (Sum.inr σ) (formalExp v) ∈ W.Sspan σ := by
  rcases hv with ⟨l, hl, rfl⟩ | ⟨ρ, -, rfl⟩
  · simp only [formalExp]
    have h0 : pderiv (Sum.inr σ)
        (rename Sum.inl (map (Int.castRingHom ℚ) (expo l)) : MvPolynomial GVar ℚ) = 0 := by
      apply pderiv_eq_zero_of_notMem_vars
      intro hm
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (vars_rename _ _ hm)
      exact Sum.inl_ne_inr hi
    rw [Derivation.leibniz, h0, smul_zero, add_zero, smul_eq_mul]
    by_cases hb : base l = σ
    · rw [hb, pderiv_X_self, mul_one]
      exact Submodule.subset_span (Set.mem_insert_of_mem _ ⟨l, ⟨hl, hb⟩, rfl⟩)
    · rw [pderiv_X_of_ne (fun h' ↦ hb (Sum.inr_injective h')), mul_zero]
      exact Submodule.zero_mem _
  · simp only [formalExp]
    by_cases hb : ρ = σ
    · rw [hb, pderiv_X_self]; exact Submodule.subset_span (Set.mem_insert _ _)
    · rw [pderiv_X_of_ne (fun h' ↦ hb (Sum.inr_injective h'))]; exact Submodule.zero_mem _

theorem pderiv_span_mem {V W : World} (hVW : V.expIdx ⊆ W.expIdx) {p : MvPolynomial GVar ℚ}
    (hp : p ∈ Submodule.span ℚ (formalExp '' V.expIdx)) (σ : MvPolynomial ℕ ℤ) :
    pderiv (Sum.inr σ) p ∈ W.Sspan σ := by
  have : Submodule.span ℚ (formalExp '' V.expIdx) ≤ (W.Sspan σ).comap
      (pderiv (Sum.inr σ) : Derivation ℚ (MvPolynomial GVar ℚ) (MvPolynomial GVar ℚ)).toLinearMap := by
    rw [Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    exact pderiv_formalExp_mem (hVW hv) σ
  exact this hp

namespace WData

variable (d : WData)

/-- `D* = M Λ_0 - L'`. -/
def Dstar : MvPolynomial GVar ℚ := d.M * X (Sum.inr (X 0)) - d.L'

/-- (W1) `ev(D*) = 0`; (W2) independent exponents of `W⁻`; (W3) no non-constant element of
`ℚ[X_0, T]_(W⁻)` divides all the coefficients `D*_σ`; and `L'` has Λ-degree 1 with coefficients in
`ℚ[X_0, T]_(W⁻)`. -/
structure Hyp (r : ℝ) : Prop where
  L'_form : ∃ c : MvPolynomial ℕ ℤ → MvPolynomial GVar ℚ, (∀ σ, c σ ∈ d.Wm.coordRing) ∧
    d.L' = ∑ σ ∈ d.Wm.R, c σ * X (Sum.inr σ)
  W1 : ev r d.Dstar = 0
  W2 : LinearIndependent ℚ (fun v : d.Wm.expIdx ↦ expVal r v.1)
  W3 : ∀ a ∈ d.Wm.coordRing, (∀ σ ∈ d.Wm.R, a ∣ lamCoeff d.Dstar σ) → a.totalDegree = 0

/-- (ADM): `W ⊇ W⁻` and no non-zero `s ∈ ℚ[X_0, T]_W` has `s D*_σ ∈ S_σ(W)` for every `σ ∈ R_W`. -/
def Admissible (W : World) : Prop :=
  W.Sub d.Wm ∧ ∀ s ∈ W.coordRing, s ≠ 0 → ∃ σ ∈ W.R, s * lamCoeff d.Dstar σ ∉ W.Sspan σ

/-- The coefficients of `D*`: `D*_0 = M - L'_0`, `D*_σ = -L'_σ` for `σ ≠ X_0`. -/
theorem lamCoeff_Dstar (σ : MvPolynomial ℕ ℤ) :
    lamCoeff d.Dstar σ = (if σ = X 0 then d.M else 0) - lamCoeff d.L' σ := by
  simp only [lamCoeff, Dstar, map_sub, Derivation.leibniz, pderiv_inr_eq_zero_of_mem d.M_mem,
    smul_eq_mul]
  congr 1
  split_ifs with h
  · subst h; simp
  · rw [pderiv_X_of_ne (by intro h'; exact h (Sum.inr_injective h').symm)]; simp

/-- Step A.1: `D*` has a non-zero coefficient `D*_σ` (otherwise `X_0` would contradict (W3)). -/
theorem exists_lamCoeff_ne {r : ℝ} (h : d.Hyp r) : ∃ σ, lamCoeff d.Dstar σ ≠ 0 := by
  by_contra hc
  simp only [ne_eq, not_exists, not_not] at hc
  have := h.W3 (X (Sum.inl 0)) (by
    show X (Sum.inl 0) ∈ MvPolynomial.supported ℚ _
    exact X_mem_supported.mpr ⟨0, by simp, rfl⟩) (fun σ _ ↦ by rw [hc σ]; exact dvd_zero _)
  simp at this

/-- Step B.5: (ii) implies (iii). -/
theorem noPure_of_dvd {r : ℝ} (h : d.Hyp r) {W : World} (hii : ∀ p ∈ W.J r, d.Dstar ∣ p) :
    World.NoPureRelation W r := by
  obtain ⟨σ, hσ⟩ := d.exists_lamCoeff_ne h
  exact indep_of_dvd (fun v hv ↦ hv.1) hii (x := Sum.inr σ)
    (fun v hv he ↦ by subst he; simp at hv) hσ

/-! ### Step A: `D*` is prime -/

theorem lamCoeff_L'_mem {r : ℝ} (h : d.Hyp r) (σ : MvPolynomial ℕ ℤ) :
    lamCoeff d.L' σ ∈ d.Wm.coordRing := by
  obtain ⟨c, hc, hL⟩ := h.L'_form
  rw [lamCoeff, hL, map_sum]
  refine Subalgebra.sum_mem _ fun σ' _ ↦ ?_
  rw [Derivation.leibniz, pderiv_inr_eq_zero_of_mem (hc σ'), smul_zero, add_zero, smul_eq_mul]
  refine Subalgebra.mul_mem _ (hc σ') ?_
  by_cases he : σ' = σ
  · subst he; rw [pderiv_X_self]; exact Subalgebra.one_mem _
  · rw [pderiv_X_of_ne (fun h' ↦ he (Sum.inr_injective h'))]; exact Subalgebra.zero_mem _

theorem lamCoeff_Dstar_mem {r : ℝ} (h : d.Hyp r) (σ : MvPolynomial ℕ ℤ) :
    lamCoeff d.Dstar σ ∈ d.Wm.coordRing := by
  rw [lamCoeff_Dstar]
  refine Subalgebra.sub_mem _ ?_ (d.lamCoeff_L'_mem h σ)
  split_ifs
  · exact d.M_mem
  · exact Subalgebra.zero_mem _

theorem Dstar_ne_zero {r : ℝ} (h : d.Hyp r) : d.Dstar ≠ 0 := by
  obtain ⟨σ, hσ⟩ := d.exists_lamCoeff_ne h
  intro h0; apply hσ; rw [lamCoeff, h0, map_zero]

theorem Dstar_not_lamFree {r : ℝ} (h : d.Hyp r) :
    d.Dstar ∉ supported ℚ (Set.range Sum.inl) := by
  obtain ⟨σ, hσ⟩ := d.exists_lamCoeff_ne h
  intro hm
  rw [← Set.image_univ] at hm
  exact hσ (pderiv_inr_eq_zero_of_mem hm σ)

theorem lamGrade_Dstar {r : ℝ} (h : d.Hyp r) :
    lamGrade d.Dstar = Polynomial.C d.Dstar * Polynomial.X := by
  obtain ⟨c, hc, hL⟩ := h.L'_form
  have hcg : ∀ σ, lamGrade (c σ) = Polynomial.C (c σ) := fun σ ↦ lamGrade_of_mem (hc σ)
  rw [Dstar, hL]
  simp only [map_sub, map_mul, map_sum, lamGrade_X_inr, lamGrade_of_mem d.M_mem, hcg, sub_mul,
    Finset.sum_mul, mul_assoc]

theorem isUnit_of_lamFree_factor {r : ℝ} (h : d.Hyp r) {a b : MvPolynomial GVar ℚ}
    (hab : d.Dstar = a * b) (ha : a ∈ supported ℚ (Set.range Sum.inl)) : IsUnit a := by
  have ha' : a ∈ supported ℚ (Sum.inl '' (Set.univ : Set ℕ)) := by rwa [Set.image_univ]
  have hdvd : ∀ σ, a ∣ lamCoeff d.Dstar σ := by
    intro σ
    refine ⟨pderiv (Sum.inr σ) b, ?_⟩
    rw [lamCoeff, hab, Derivation.leibniz, pderiv_inr_eq_zero_of_mem ha' σ, smul_zero, add_zero,
      smul_eq_mul]
  have hD0 := d.Dstar_ne_zero h
  have ha0 : a ≠ 0 := by rintro rfl; rw [zero_mul] at hab; exact hD0 hab
  have hmem : a ∈ d.Wm.coordRing := by
    show a ∈ supported ℚ _
    rw [mem_supported]
    intro v hv
    obtain ⟨σ, hσ⟩ := d.exists_lamCoeff_ne h
    obtain ⟨q, hq⟩ := hdvd σ
    have hq0 : q ≠ 0 := by rintro rfl; rw [mul_zero] at hq; exact hσ hq
    have hpos : 0 < degreeOf v (lamCoeff d.Dstar σ) := by
      rw [hq, degreeOf_mul_eq ha0 hq0]
      have := degreeOf_pos_of_mem hv; omega
    have hv' : v ∈ (lamCoeff d.Dstar σ).vars := by
      by_contra hc; rw [degreeOf_eq_zero_of_notMem hc] at hpos; omega
    exact (mem_supported.mp (d.lamCoeff_Dstar_mem h σ)) hv'
  have h0 := h.W3 a hmem (fun σ _ ↦ hdvd σ)
  rw [totalDegree_eq_zero_iff_eq_C] at h0
  have hc : coeff 0 a ≠ 0 := by
    intro hc; apply ha0; rw [h0, hc, map_zero]
  rw [h0]
  exact (IsUnit.mk0 _ hc).map C

/-- Step A: `D*` is irreducible, hence prime. -/
theorem Dstar_prime {r : ℝ} (h : d.Hyp r) : Prime d.Dstar := by
  refine UniqueFactorizationMonoid.irreducible_iff_prime.mp ?_
  rw [irreducible_iff]
  refine ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
  · obtain ⟨c, -, hc⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
    apply d.Dstar_not_lamFree h
    rw [hc]; exact Subalgebra.algebraMap_mem _ c
  · have hg : lamGrade (a * b) = Polynomial.C d.Dstar * Polynomial.X := by
      rw [← hab]; exact d.lamGrade_Dstar h
    rcases factor_lamFree (d.Dstar_ne_zero h) hg with ha | hb
    · left; exact d.isUnit_of_lamFree_factor h hab ha
    · right; exact d.isUnit_of_lamFree_factor h (by rw [hab, mul_comm]) hb

/-! ### Step B: (i) implies (ii) -/

theorem coordRing_le_PW {V : World} (hV : V.Sub d.Wm) {p : MvPolynomial GVar ℚ}
    (hp : p ∈ d.Wm.coordRing) : p ∈ V.PW := by
  refine supported_mono ?_ hp
  rintro _ ⟨i, hi, rfl⟩
  rcases hi with rfl | hi
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inr ⟨i, hV.1 hi, rfl⟩)

theorem Dstar_mem_PW {r : ℝ} (h : d.Hyp r) {V : World} (hV : V.Sub d.Wm) : d.Dstar ∈ V.PW := by
  obtain ⟨c, hc, hL⟩ := h.L'_form
  have hX : ∀ σ ∈ V.R, (X (Sum.inr σ) : MvPolynomial GVar ℚ) ∈ V.PW := fun σ hσ ↦
    X_mem_supported.mpr (Or.inr ⟨σ, hσ, rfl⟩)
  rw [Dstar, hL]
  exact Subalgebra.sub_mem _ (Subalgebra.mul_mem _ (d.coordRing_le_PW hV d.M_mem) (hX _ V.X0_mem))
    (Subalgebra.sum_mem _ fun σ hσ ↦
      Subalgebra.mul_mem _ (d.coordRing_le_PW hV (hc σ)) (hX σ (hV.2 hσ)))

/-- Step B (with the SC count): if `V ⊇ W⁻` has independent exponents, then `J_V = (D*)`. -/
theorem dvd_of_linIndep (hSC : SchanuelConjecture) {r : ℝ} (hr : 1 < r) (h : d.Hyp r)
    {V : World} (hV : V.Sub d.Wm) (hi : LinearIndependent ℚ (fun v : V.expIdx ↦ expVal r v.1)) :
    ∀ p ∈ V.J r, d.Dstar ∣ p := by
  intro p hp
  have hrank : Module.rank ℚ (V.expSpan r) = Cardinal.mk V.expIdx := by
    rw [World.expSpan, Set.image_eq_range, rank_span hi, Cardinal.mk_range_eq _ hi.injective]
  have htr : Cardinal.mk V.expIdx ≤ Algebra.trdeg ℚ (V.K r) := hrank ▸ V.sc_count hSC hr
  have hnf : ¬ V.Free r := fun hF ↦
    d.Dstar_ne_zero h (World.ev_eq_zero_of_free hF (d.Dstar_mem_PW h hV) h.W1)
  obtain ⟨x, -, hind⟩ := exists_indep_compl hnf htr
  exact dvd_of_indep_compl hind (d.Dstar_prime h) (d.Dstar_mem_PW h hV) h.W1 hp.1 hp.2

/-! ### Step C: the induction along a construction -/

/-- Step C.5: a dependent index step from `V` (inside an admissible `W`) contradicts (ADM). -/
theorem index_step_indep {r : ℝ} (h : d.Hyp r) {W V V' : World} (hW : d.Admissible W)
    (hWV' : W.Sub V') {l : ℕ} (hstep : World.IndexStep V V' l)
    (hdvd : ∀ p ∈ V.J r, d.Dstar ∣ p) : expVal r (Sum.inl l) ∉ V.expSpan r := by
  intro hdep
  obtain ⟨hlV, hWL, hWR⟩ := hstep
  have hlW' : l ∈ V'.L := by rw [hWL]; exact Finset.mem_insert_self _ _
  have hl1 : 1 ≤ l := V'.L_pos l hlW'
  rw [World.expSpan_eq_map] at hdep
  obtain ⟨p, hp, hpe⟩ := hdep
  have hmemV : formalExp (Sum.inl l) ∈ V.PW := by
    refine World.formalExp_inl_mem (fun j hj j0 ↦ ?_) (hWR ▸ V'.base_mem l hlW')
    have hjW := V'.closed l hlW' j (Finset.mem_union_right _ hj) j0
    rw [hWL, Finset.mem_insert] at hjW
    rcases hjW with rfl | h
    · exact absurd (vars_expo_lt hl1 hj) (lt_irrefl _)
    · exact h
  have hne : ∀ v ∈ V.expIdx, mexp v ≠ mexp (Sum.inl l) := by
    intro v hv he
    have := mexp_inj (World.expIdx_pos hv) (fun l' h ↦ by cases h; exact hl1) he
    subst this
    rcases hv with ⟨l', hl', h⟩ | ⟨ρ, -, h⟩
    · cases h; exact hlV hl'
    · cases h
  have hF0 : formalExp (Sum.inl l) - p ≠ 0 := by
    intro h0
    have hc := congrArg (coeff (mexp (Sum.inl l))) h0
    rw [coeff_sub, coeff_span_formalExp hne hp, formalExp_eq, coeff_monomial, if_pos rfl] at hc
    simp at hc
  set F := formalExp (Sum.inl l) - p with hFdef
  have hFJ : F ∈ V.J r := by
    refine ⟨Subalgebra.sub_mem _ hmemV (World.span_formalExp_le V hp), ?_⟩
    rw [hFdef, map_sub]
    change expVal r (Sum.inl l) - (ev r).toLinearMap p = 0
    rw [hpe, sub_self]
  obtain ⟨s, hs⟩ := hdvd F hFJ
  have hD0 := d.Dstar_ne_zero h
  have hs0 : s ≠ 0 := by rintro rfl; rw [mul_zero] at hs; exact hF0 hs
  have hgF : lamGrade F = Polynomial.C F * Polynomial.X := by
    rw [hFdef, map_sub, lamGrade_formalExp, lamGrade_span hp, map_sub, sub_mul]
  have hlam : s ∈ supported ℚ (Set.range Sum.inl) := by
    have : lamGrade (d.Dstar * s) = Polynomial.C F * Polynomial.X := by rw [← hs]; exact hgF
    rcases factor_lamFree hF0 this with h1 | h1
    · exact absurd h1 (d.Dstar_not_lamFree h)
    · exact h1
  have hsW : s ∈ W.coordRing := by
    show s ∈ supported ℚ _
    rw [mem_supported]
    intro v hv
    obtain ⟨i, rfl⟩ := (mem_supported.mp hlam) hv
    have hvF : Sum.inl i ∈ F.vars := by
      by_contra hc
      have h1 := degreeOf_eq_zero_of_notMem hc
      rw [hs, degreeOf_mul_eq hD0 hs0] at h1
      have := degreeOf_pos_of_mem hv; omega
    have hgen := (mem_supported.mp hFJ.1) hvF
    refine ⟨i, ?_, rfl⟩
    rcases hgen with (h1 | ⟨j, hj, hji⟩) | ⟨ρ, -, h1⟩
    · left; exact Sum.inl_injective h1
    · right; rw [← Sum.inl_injective hji]
      exact hWV'.1 (by rw [hWL]; exact Finset.mem_insert_of_mem hj)
    · exact absurd h1 Sum.inr_ne_inl
  obtain ⟨σ, -, hσ⟩ := hW.2 s hsW hs0
  apply hσ
  have hs' : s ∈ supported ℚ (Sum.inl '' (Set.univ : Set ℕ)) := by rwa [Set.image_univ]
  have : s * lamCoeff d.Dstar σ = pderiv (Sum.inr σ) F := by
    rw [hs, Derivation.leibniz, pderiv_inr_eq_zero_of_mem hs' σ, smul_zero, zero_add,
      smul_eq_mul, lamCoeff]
  rw [this, hFdef, map_sub]
  refine Submodule.sub_mem _ (pderiv_formalExp_mem (Or.inl ⟨l, hWV'.1 hlW', rfl⟩) σ)
    (pderiv_span_mem ?_ hp σ)
  rintro _ (⟨j, hj, rfl⟩ | ⟨ρ, hρ, rfl⟩)
  · exact Or.inl ⟨j, hWV'.1 (by rw [hWL]; exact Finset.mem_insert_of_mem hj), rfl⟩
  · exact Or.inr ⟨ρ, hWV'.2 (by rw [hWR]; exact hρ), rfl⟩

/-- Step C: the exponents of an admissible world are independent. -/
theorem linIndep_of_admissible (hSC : SchanuelConjecture) {r : ℝ} (hr : 1 < r) (h : d.Hyp r)
    {W : World} (hW : d.Admissible W) :
    LinearIndependent ℚ (fun v : W.expIdx ↦ expVal r v.1) := by
  suffices H : ∀ k, ∀ V : World, V.Sub d.Wm → W.Sub V →
      (W.L \ V.L).card + (W.R \ V.R).card = k →
      LinearIndependent ℚ (fun v : V.expIdx ↦ expVal r v.1) →
      LinearIndependent ℚ (fun v : W.expIdx ↦ expVal r v.1) from
    H _ d.Wm (World.sub_refl _) hW.1 rfl h.W2
  intro k
  induction k with
  | zero =>
    intro V _ hWV hk hV
    have hL : W.L \ V.L = ∅ := Finset.card_eq_zero.mp (by omega)
    have hR : W.R \ V.R = ∅ := Finset.card_eq_zero.mp (by omega)
    have hVW : V = W :=
      World.ext' (Finset.Subset.antisymm hWV.1 (Finset.sdiff_eq_empty_iff_subset.mp hL))
        (Finset.Subset.antisymm hWV.2 (Finset.sdiff_eq_empty_iff_subset.mp hR))
    subst hVW; exact hV
  | succ k ih =>
    intro V hVm hWV hk hV
    have hne : (W.L \ V.L).Nonempty ∨ (W.R \ V.R).Nonempty := by
      by_contra hc
      simp only [not_or, Finset.not_nonempty_iff_eq_empty] at hc
      rw [hc.1, hc.2] at hk; simp at hk
    obtain ⟨V', hWV', hV'V, hstep, hcard⟩ := World.exists_next hWV hne
    refine ih V' (World.sub_trans hV'V hVm) hWV' (by omega) ?_
    have hdvd := d.dvd_of_linIndep hSC hr h hVm hV
    have hnp := d.noPure_of_dvd h hdvd
    rcases hstep with ⟨l, hs⟩ | ⟨ρ, hs⟩
    · show LinearIndepOn ℚ (expVal r) V'.expIdx
      rw [World.expIdx_index hs, linearIndepOn_insert]
      · exact ⟨hV, d.index_step_indep h hW hWV' hs hdvd⟩
      · rintro (⟨j, hj, hjl⟩ | ⟨ρ, -, h1⟩)
        · cases hjl; exact hs.1 hj
        · cases h1
    · show LinearIndepOn ℚ (expVal r) V'.expIdx
      rw [World.expIdx_base hs, linearIndepOn_insert]
      · exact ⟨hV, World.edge_base hs hr hnp⟩
      · rintro (⟨j, -, h1⟩ | ⟨ρ', hρ', h1⟩)
        · cases h1
        · cases h1; exact hs.1 hρ'

/-- Lemma W (i)-(iii). Assume SC, (D), (W1)-(W3). For every admissible `W`: (i) the exponents are
independent; (ii) `J_W = (D*)`; (iii) `r` and the `t_l` are algebraically independent. -/
theorem lemmaW (hSC : SchanuelConjecture) {r : ℝ} (hr : 1 < r) (h : d.Hyp r) {W : World}
    (hW : d.Admissible W) :
    LinearIndependent ℚ (fun v : W.expIdx ↦ expVal r v.1) ∧
      (∀ p ∈ W.J r, d.Dstar ∣ p) ∧
      World.NoPureRelation W r := by
  -- (i) Step C (induction along a construction from `W⁻`, edge lemma, (ADM));
  -- (ii) Step B: SC count, all generators but one are free, and `D*` (prime by Step A) generates
  -- the kernel; (iii) Step B.5.
  have hi : LinearIndependent ℚ (fun v : W.expIdx ↦ expVal r v.1) :=
    d.linIndep_of_admissible hSC hr h hW
  have hii : ∀ p ∈ W.J r, d.Dstar ∣ p := d.dvd_of_linIndep hSC hr h hW.1 hi
  exact ⟨hi, hii, d.noPure_of_dvd h hii⟩

/-- Lemma W (iv): for `σ₁ ≠ X_0` with `L'_(σ₁) ≠ 0`, the generators other than `λ_(σ₁)` are free. -/
theorem lemmaW_iv (hSC : SchanuelConjecture) {r : ℝ} (hr : 1 < r) (h : d.Hyp r) {W : World}
    (hW : d.Admissible W) {σ₁ : MvPolynomial ℕ ℤ} (hσ : σ₁ ∈ d.Wm.R) (hσ0 : σ₁ ≠ X 0)
    (hL : lamCoeff d.L' σ₁ ≠ 0) :
    AlgebraicIndependent ℚ
      (fun v : {v : GVar // v ∈ W.genVars ∧ v ≠ Sum.inr σ₁} ↦ genVal r v.1) := by
  have hD : pderiv (Sum.inr σ₁) d.Dstar ≠ 0 := by
    change lamCoeff d.Dstar σ₁ ≠ 0
    rw [lamCoeff_Dstar, if_neg hσ0, zero_sub, neg_ne_zero]
    exact hL
  exact indep_of_dvd (fun v hv ↦ hv.1) (d.lemmaW hSC hr h hW).2.1 (fun v hv ↦ hv.2) hD

/-- Criterion (C1) (Lemma 14.10): a monomial order with `m*` largest in `D*_0`, and no index of `m*`-type. -/
theorem admissible_of_C1 {W : World} (hsub : W.Sub d.Wm) (ord : MonomialOrder GVar)
    (hocc : d.mstar ∈ (lamCoeff d.Dstar (X 0)).support)
    (horder : ∀ n ∈ (lamCoeff d.Dstar (X 0)).support, n ≠ d.mstar →
      ord.toSyn n < ord.toSyn d.mstar)
    (hfree : ∀ l ∈ W.L, base l = X 0 → ¬ ∃ q, expoQ l = monomial d.mstar 1 * q) :
    d.Admissible W := by
  refine ⟨hsub, fun s _ hs ↦ ⟨X 0, W.X0_mem, fun hmem ↦ ?_⟩⟩
  set D0 := lamCoeff d.Dstar (X 0)
  have hD0 : D0 ≠ 0 := by rintro h; rw [h] at hocc; simp at hocc
  have hdeg : ord.toSyn (ord.degree D0) ≤ ord.toSyn d.mstar := by
    by_cases he : ord.degree D0 = d.mstar
    · rw [he]
    · exact (horder _ (ord.degree_mem_support hD0) he).le
  have hc : coeff (ord.degree s + d.mstar) (s * D0) = ord.leadingCoeff s * coeff d.mstar D0 :=
    ord.coeff_mul_of_add_of_degree_le le_rfl hdeg
  have hne : coeff (ord.degree s + d.mstar) (s * D0) ≠ 0 := by
    rw [hc]
    exact mul_ne_zero (ord.leadingCoeff_ne_zero_iff.mpr hs) (mem_support_iff.mp hocc)
  apply hne
  refine coeff_Sspan_eq_zero ?_ ?_ hmem
  · intro h0
    exact d.mstar_ne (add_eq_zero.mp h0).2
  · intro l hl hb he
    exact hfree l hl hb ⟨monomial (ord.degree s) 1, by rw [he, monomial_mul, add_comm, one_mul]⟩

/-- Criterion (C2) (Lemma 14.10). -/
theorem admissible_of_C2 {W : World} (hsub : W.Sub d.Wm) {σ₁ : MvPolynomial ℕ ℤ} (hσ : σ₁ ∈ d.Wm.R)
    (hσ0 : σ₁ ≠ X 0) (hconst : ∃ c : ℚ, c ≠ 0 ∧ lamCoeff d.L' σ₁ = C c)
    (hnoidx : ∀ l ∈ W.L, base l ≠ σ₁)
    (hocc : d.mstar ∈ (lamCoeff d.Dstar (X 0)).support)
    (hnot : ∀ l ∈ W.L, base l = X 0 → expoQ l ≠ monomial d.mstar 1) :
    d.Admissible W := by
  obtain ⟨c, hc0, hc⟩ := hconst
  refine ⟨hsub, fun s _ hs ↦ ?_⟩
  by_cases h1 : s * lamCoeff d.Dstar σ₁ ∈ W.Sspan σ₁
  · refine ⟨X 0, W.X0_mem, fun hmem ↦ ?_⟩
    have hspan : W.Sspan σ₁ = Submodule.span ℚ {1} := by
      unfold World.Sspan
      congr 1
      ext x
      simp only [Set.mem_insert_iff, Set.mem_image, Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · rintro (h | ⟨l, ⟨hl, hb⟩, -⟩)
        · exact h
        · exact absurd hb (hnoidx l hl)
      · exact Or.inl
    rw [hspan, Submodule.mem_span_singleton, lamCoeff_Dstar, if_neg hσ0, hc] at h1
    obtain ⟨a, ha⟩ := h1
    rw [Algebra.smul_def, mul_one] at ha
    simp only [zero_sub, mul_neg] at ha
    rw [MvPolynomial.algebraMap_eq] at ha
    have hsc : s * C c = C (-a) := by rw [map_neg, ha, neg_neg]
    have hs' : s = C (-a / c) :=
      calc s = s * C c * C c⁻¹ := by rw [mul_assoc, ← C_mul, mul_inv_cancel₀ hc0, C_1, mul_one]
        _ = C (-a / c) := by rw [hsc, ← C_mul, div_eq_mul_inv]
    have ha0 : -a / c ≠ 0 := by
      intro h; apply hs; rw [hs', h, map_zero]
    apply mul_ne_zero ha0 (mem_support_iff.mp hocc)
    rw [← coeff_C_mul, ← hs']
    exact coeff_Sspan_eq_zero d.mstar_ne hnot hmem
  · exact ⟨σ₁, hsub.2 hσ, h1⟩

end WData

end

end SEANAT
