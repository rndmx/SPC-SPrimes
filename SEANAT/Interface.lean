import Natfunbasis.MainTheorems

/-!
# Interface to the [MS] normal form (Natfunbasis)

Section 14.1.3 of the paper in SEANAT's own terms: the normal form `P`, the coordinates `tau`, real values, the bases and exponents
`base l`, `expo l` of the variables `X l` (`l ≥ 1`), and the explicit power formula `Pow` ([MS] Def. 3.6, Thm 3.7).
-/

namespace SEANAT

open Natfunbasis MvPolynomial

noncomputable section

/-- Natural functions (Natfunbasis: functions on positive integers given by an expression). -/
abbrev NatFun := Natfunbasis.NaturalFunction

/-- The identity function `x`. -/
abbrev input : NatFun := Natfunbasis.NaturalFunction.input

/-- The [MS] normal form `P : natural functions → ℕ[X_0, X_1, ...]`. -/
def P : NatFun → MvPolynomial ℕ ℕ := Main.faithfulNormalFormPackage.nf

theorem P_injective : Function.Injective P := Main.faithfulNormalFormPackage.faithful

theorem P_add (f g : NatFun) : P (f + g) = P f + P g := Main.faithfulNormalFormPackage.nf_add f g

theorem P_mul (f g : NatFun) : P (f * g) = P f * P g := Main.faithfulNormalFormPackage.nf_mul f g

theorem P_one : P 1 = 1 := Main.faithfulNormalFormPackage.nf_one

theorem P_eq_raw (f : NatFun) : P f = NormalForm.canonicalRaw (NormalForm.representative f) := rfl

theorem P_ofExpr (e : UnaryExpr) : P (NaturalFunction.ofExpr e) = NormalForm.canonicalRaw e :=
  NormalForm.FixedFamilyCertificate.semanticNF_ofExpr
    (NormalForm.canonicalCertificate Wilkie.originalTermIntegerToReal Wilkie.canonicalWilkieIndependence) e

theorem P_ne_zero (f : NatFun) : P f ≠ 0 := Main.faithfulNormalFormPackage.nf_nonzero f

theorem P_input : P input = X 0 := P_ofExpr _

/-- The real coordinates: `tau 0 r = r`, `tau l r = τ_l(r)` for `l ≥ 1` (0 outside `r > 0`). -/
def tau (l : ℕ) (r : ℝ) : ℝ :=
  if h : 0 < r then Wilkie.canonicalRealCoordinates l ⟨r, h⟩ else 0

/-- Evaluation of a polynomial at the point `τ(r)`. -/
def evalAt {R : Type*} [CommSemiring R] [Algebra R ℝ] (p : MvPolynomial ℕ R) (r : ℝ) : ℝ :=
  aeval (fun l ↦ tau l r) p

/-- The real value `f(r)` of a natural function (0 outside `r > 0`). Well defined by
`Wilkie.originalTermIntegerToReal`. -/
def value (f : NatFun) (r : ℝ) : ℝ :=
  if h : 0 < r then Wilkie.UnaryExpr.evalReal (Classical.choose f.2) ⟨r, h⟩ else 0

theorem evaluateReal_eq (p : MvPolynomial ℕ ℕ) {r : ℝ} (hr : 0 < r) :
    NormalForm.ExpressionNormalizerAssembly.evaluateReal p ⟨r, hr⟩ = evalAt p r := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [evalAt, NormalForm.ExpressionNormalizerAssembly.evaluateReal,
      AlgebraicIndependence.natAeval, AlgebraicIndependence.mappedAeval]
  | add p q hp hq => simp [hp, hq, evalAt]
  | mul_X p i hp => simp [hp, evalAt, tau, hr]

/-- `h(r) = P(h)(τ(r))` ([MS] Thm 3.8, Thm 3.12). -/
theorem value_eq_evalAt (f : NatFun) {r : ℝ} (hr : 0 < r) : value f r = evalAt (P f) r := by
  rw [value, dif_pos hr, P_eq_raw, ← evaluateReal_eq _ hr, NormalForm.canonicalRaw_represents_real]
  rfl

theorem value_pos (f : NatFun) {r : ℝ} (hr : 0 < r) : 0 < value f r := by
  rw [value, dif_pos hr]; exact Wilkie.UnaryExpr.evalReal_pos _ _

theorem value_of_ofExpr {f : NatFun} {e : UnaryExpr} (h : NaturalFunction.ofExpr e = f) {r : ℝ}
    (hr : 0 < r) : value f r = Wilkie.UnaryExpr.evalReal e ⟨r, hr⟩ := by
  rw [value, dif_pos hr]
  exact congrFun (Wilkie.originalTermIntegerToReal (NormalForm.representative_semEq_of_eq h)) _

theorem value_rep (f : NatFun) {r : ℝ} (hr : 0 < r) :
    value f r = Wilkie.UnaryExpr.evalReal (NormalForm.representative f) ⟨r, hr⟩ :=
  value_of_ofExpr (NormalForm.ofExpr_representative f) hr

theorem value_add (f g : NatFun) {r : ℝ} (hr : 0 < r) : value (f + g) r = value f r + value g r := by
  rw [value_of_ofExpr (e := .add (NormalForm.representative f) (NormalForm.representative g)) (by
    rw [NaturalFunction.ofExpr_add, NormalForm.ofExpr_representative,
      NormalForm.ofExpr_representative]) hr, value_rep f hr, value_rep g hr]
  rfl

theorem value_mul (f g : NatFun) {r : ℝ} (hr : 0 < r) : value (f * g) r = value f r * value g r := by
  rw [value_of_ofExpr (e := .mul (NormalForm.representative f) (NormalForm.representative g)) (by
    rw [NaturalFunction.ofExpr_mul, NormalForm.ofExpr_representative,
      NormalForm.ofExpr_representative]) hr, value_rep f hr, value_rep g hr]
  rfl

theorem value_pow (f g : NatFun) {r : ℝ} (hr : 0 < r) : value (f ^ g) r = value f r ^ value g r := by
  rw [value_of_ofExpr (e := .pow (NormalForm.representative f) (NormalForm.representative g)) (by
    rw [NaturalFunction.ofExpr_pow, NormalForm.ofExpr_representative,
      NormalForm.ofExpr_representative]) hr, value_rep f hr, value_rep g hr]
  rfl

theorem value_input {r : ℝ} (hr : 0 < r) : value input r = r :=
  (value_of_ofExpr (e := .var ()) rfl hr).trans rfl

/-- Uniqueness of the polynomial representation (from `Wilkie.canonicalWilkieIndependence`). -/
theorem eq_of_evalAt_eq {p q : MvPolynomial ℕ ℕ} (h : ∀ r : ℝ, 0 < r → evalAt p r = evalAt q r) : p = q := by
  apply AlgebraicIndependence.natAeval_injective (K := ℝ) _ Wilkie.canonicalWilkieIndependence
  funext y
  have := h y.1 y.2
  rw [← evaluateReal_eq _ y.2, ← evaluateReal_eq _ y.2] at this
  exact this

/-! ## Bases, exponents, the enumeration -/

/-- Global variables of Natfunbasis, renumbered: `original ↦ 0`, `auxiliary k ↦ k + 1`. -/
def toNatVar : Wilkie.GlobalVar → ℕ
  | .original => 0
  | .auxiliary k => k + 1

/-- The base `p_l` of the variable `X l`, `l ≥ 1`. -/
def base (l : ℕ) : MvPolynomial ℕ ℤ :=
  rename toNatVar (Wilkie.canonicalGeneratorSequence.pair (l - 1)).base.toGlobal

/-- The exponent `q_l` of the variable `X l`, `l ≥ 1`. -/
def expo (l : ℕ) : MvPolynomial ℕ ℤ :=
  rename toNatVar (Wilkie.canonicalGeneratorSequence.pair (l - 1)).exponent.toGlobal

/-- Positive on the open orthant. -/
def PositiveOnOrthant (p : MvPolynomial ℕ ℤ) : Prop :=
  ∀ a : ℕ → ℝ, (∀ i, 0 < a i) → 0 < aeval a p

/-- `A`: positive irreducible elements of `ℤ[X]` other than `1` and the variables ([MS] Def. 3.1). -/
def InA (ρ : MvPolynomial ℕ ℤ) : Prop :=
  PositiveOnOrthant ρ ∧ Irreducible ρ ∧ ρ ≠ 1 ∧ ∀ i, ρ ≠ X i

/-- Bases: `X_0` and the elements of `A`. -/
def IsBase (ρ : MvPolynomial ℕ ℤ) : Prop := ρ = X 0 ∨ InA ρ

/-- Non-constant coefficient-one monomials. -/
def IsExpMonomial (μ : MvPolynomial ℕ ℤ) : Prop := ∃ m : ℕ →₀ ℕ, m ≠ 0 ∧ μ = monomial m 1

theorem toNatVar_comp (k : ℕ) :
    toNatVar ∘ Wilkie.stageVarEmbedding k = (Fin.val : Fin (k + 1) → ℕ) := by
  funext i; cases i using Fin.cases <;> rfl

theorem toNatVar_injective : Function.Injective toNatVar := by
  intro a b h; cases a <;> cases b <;> simp_all [toNatVar]

theorem rename_toGlobal {k : ℕ} (p : Wilkie.StagePolynomial k) :
    rename toNatVar p.toGlobal = rename Fin.val p := by
  rw [Wilkie.StagePolynomial.toGlobal, rename_rename, toNatVar_comp]

theorem base_eq (l : ℕ) : base l =
    rename Fin.val (Wilkie.canonicalGeneratorSequence.pair (l - 1)).base.polynomial :=
  rename_toGlobal _

theorem expo_eq (l : ℕ) : expo l =
    monomial (Finsupp.mapDomain Fin.val
      (Wilkie.canonicalGeneratorSequence.pair (l - 1)).exponent.exponents) 1 := by
  rw [expo, Wilkie.NonconstantMonomial.toGlobal, rename_toGlobal, Wilkie.NonconstantMonomial.polynomial,
    rename_monomial]

theorem prime_rename_iff_of_injective {J L : Type*} (f : J → L) (hf : Function.Injective f)
    (p : MvPolynomial J ℤ) : Prime (rename f p) ↔ Prime p := by
  let e : J ≃ Set.range f := Equiv.ofInjective f hf
  have h1 : rename f p = rename ((↑) : Set.range f → L) (rename e p) := by
    rw [rename_rename]; rfl
  rw [h1, MvPolynomial.prime_rename_iff]
  exact MulEquiv.prime_iff (renameEquiv ℤ e)

theorem algebraMap_int_real : algebraMap ℤ ℝ = Int.castRingHom ℝ := RingHom.ext_int _ _

theorem isBase_base (l : ℕ) : IsBase (base l) := by
  rw [base_eq]
  cases hb : (Wilkie.canonicalGeneratorSequence.pair (l - 1)).base with
  | original => left; simp [Wilkie.Base.polynomial, rename_X]
  | irreducible p hp =>
    right
    simp only [Wilkie.Base.polynomial]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a ha
      rw [aeval_rename, aeval_def, algebraMap_int_real]
      exact hp.positive _ (fun i ↦ ha _)
    · exact ((prime_rename_iff_of_injective _ Fin.val_injective p).2 hp.irreducible.prime).irreducible
    · intro h
      apply hp.ne_one
      apply rename_injective _ Fin.val_injective
      rw [h, map_one]
    · intro i h
      have hi : i ∈ (rename Fin.val p).vars := by rw [h, vars_X]; simp
      obtain ⟨i', -, rfl⟩ := Finset.mem_image.mp (vars_rename _ _ hi)
      apply hp.ne_variable i'
      apply rename_injective _ Fin.val_injective
      rw [h, rename_X]

theorem isExpMonomial_expo (l : ℕ) : IsExpMonomial (expo l) := by
  refine ⟨_, ?_, expo_eq l⟩
  intro h
  apply (Wilkie.canonicalGeneratorSequence.pair (l - 1)).exponent.nonzero
  apply Finsupp.mapDomain_injective Fin.val_injective
  rw [h, Finsupp.mapDomain_zero]

/-- (E1): `p_l` and `q_l` involve only variables of index `< l`. -/
theorem vars_base_lt {l : ℕ} (hl : 1 ≤ l) {j : ℕ} (hj : j ∈ (base l).vars) : j < l := by
  rw [base_eq] at hj
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (vars_rename _ _ hj)
  have := (Wilkie.canonicalGeneratorSequence.pair (l - 1)).baseStage_le
  have := i.2
  omega

theorem vars_expo_lt {l : ℕ} (hl : 1 ≤ l) {j : ℕ} (hj : j ∈ (expo l).vars) : j < l := by
  rw [expo, Wilkie.NonconstantMonomial.toGlobal, rename_toGlobal] at hj
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (vars_rename _ _ hj)
  have := (Wilkie.canonicalGeneratorSequence.pair (l - 1)).exponentStage_le
  have := i.2
  omega

theorem subset_range_fin (S : Finset ℕ) :
    (↑S : Set ℕ) ⊆ Set.range (Fin.val : Fin (S.sup id + 1) → ℕ) := by
  intro x hx
  exact ⟨⟨x, Nat.lt_succ_of_le (Finset.le_sup (f := id) hx)⟩, rfl⟩

theorem index_eq {l l' : ℕ} (hl : 1 ≤ l) (hl' : 1 ≤ l') (hb : base l = base l')
    (he : expo l = expo l') : l = l' := by
  have h := Wilkie.canonicalGeneratorSequence.index_unique_of_joint_derivation (i := l - 1)
    (j := l' - 1)
    (p := (Wilkie.canonicalGeneratorSequence.pair (l - 1)).base.toGlobal)
    (q := (Wilkie.canonicalGeneratorSequence.pair (l - 1)).exponent.toGlobal) rfl rfl
    (rename_injective _ toNatVar_injective hb).symm (rename_injective _ toNatVar_injective he).symm
  omega

/-- The enumeration is a bijection onto pairs (base, non-constant coefficient-one monomial). -/
theorem existsUnique_index {β μ : MvPolynomial ℕ ℤ} (hβ : IsBase β) (hμ : IsExpMonomial μ) :
    ∃! l, 1 ≤ l ∧ base l = β ∧ expo l = μ := by
  suffices h : ∃ l, 1 ≤ l ∧ base l = β ∧ expo l = μ by
    obtain ⟨l, hl⟩ := h
    exact ⟨l, hl, fun l' hl' ↦
      index_eq hl'.1 hl.1 (hl'.2.1.trans hl.2.1.symm) (hl'.2.2.trans hl.2.2.symm)⟩
  obtain ⟨m, hm0, rfl⟩ := hμ
  set km := m.support.sup id
  let m' : Fin (km + 1) →₀ ℕ := Finsupp.comapDomain Fin.val m Fin.val_injective.injOn
  have hm' : Finsupp.mapDomain Fin.val m' = m :=
    Finsupp.mapDomain_comapDomain _ Fin.val_injective m (subset_range_fin _)
  have hm'0 : m' ≠ 0 := by
    intro h; apply hm0; rw [← hm', h, Finsupp.mapDomain_zero]
  let mm : Wilkie.NonconstantMonomial km := ⟨m', hm'0⟩
  have hexp : ∀ index,
      (Wilkie.canonicalGeneratorSequence.pair index).exponent.toGlobal = mm.toGlobal →
      expo (index + 1) = monomial m 1 := by
    intro index h
    rw [expo, Nat.add_sub_cancel, h, Wilkie.NonconstantMonomial.toGlobal, rename_toGlobal,
      Wilkie.NonconstantMonomial.polynomial, rename_monomial, hm']
  rcases hβ with rfl | ⟨hpos, hirr, hne1, hneX⟩
  · obtain ⟨index, hb, he⟩ := Wilkie.canonicalGeneratorSequence.w2_original km mm
    refine ⟨index + 1, by omega, ?_, hexp index he⟩
    rw [base, Nat.add_sub_cancel]
    rw [show (Wilkie.canonicalGeneratorSequence.pair index).base.toGlobal =
      Wilkie.originalPolynomial from hb]
    simp [Wilkie.originalPolynomial, toNatVar]
  · set kb := β.vars.sup id
    obtain ⟨q, hq⟩ := exists_rename_eq_of_vars_subset_range β (Fin.val : Fin (kb + 1) → ℕ)
      Fin.val_injective (subset_range_fin _)
    have hadm : Wilkie.IsAdmissibleIrreducible q := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro a ha
        let a' : ℕ → ℝ := fun i ↦ if h : i < kb + 1 then a ⟨i, h⟩ else 1
        have h1 := hpos a' (fun i ↦ by
          simp only [a']; split_ifs
          · exact ha _
          · exact one_pos)
        rw [← hq, aeval_rename, aeval_def, algebraMap_int_real] at h1
        have h2 : a' ∘ Fin.val = a := by
          funext i; simp only [Function.comp, a', dif_pos i.2]
        rw [h2] at h1
        exact h1
      · rw [← hq] at hirr
        exact ((prime_rename_iff_of_injective _ Fin.val_injective q).1 hirr.prime).irreducible
      · rintro rfl; apply hne1; rw [← hq, map_one]
      · intro i hi; apply hneX i.1; rw [← hq, hi, rename_X]
    obtain ⟨index, hb, he⟩ := Wilkie.canonicalGeneratorSequence.w2_irreducible kb km q hadm mm
    refine ⟨index + 1, by omega, ?_, hexp index he⟩
    rw [base, Nat.add_sub_cancel]
    rw [show (Wilkie.canonicalGeneratorSequence.pair index).base.toGlobal =
        Wilkie.StagePolynomial.toGlobal (k := kb) q from hb, rename_toGlobal, hq]

open Classical in
/-- The index `l(β, μ)`. -/
def idx (β μ : MvPolynomial ℕ ℤ) : ℕ :=
  if h : IsBase β ∧ IsExpMonomial μ then Classical.choose (existsUnique_index h.1 h.2).exists else 0

theorem tau_zero {r : ℝ} (hr : 0 < r) : tau 0 r = r := by rw [tau, dif_pos hr]; rfl

theorem evalAt_rename_val {s : ℕ} (p : MvPolynomial (Fin (s + 1)) ℤ) {r : ℝ} (hr : 0 < r) :
    evalAt (rename Fin.val p) r = Wilkie.StagePolynomial.evalReal p
      (Wilkie.recursiveAssignment Wilkie.canonicalGeneratorSequence.realTau s ⟨r, hr⟩) := by
  rw [evalAt, aeval_rename, aeval_def, algebraMap_int_real, Wilkie.StagePolynomial.evalReal]
  congr 1
  funext i
  cases i using Fin.cases with
  | zero => exact tau_zero hr
  | succ j => simp only [Function.comp, Fin.val_succ, tau, dif_pos hr]; rfl

/-- `τ_l = p_l(τ)^(q_l(τ))` ([MS] (3.2)). -/
theorem tau_rec {l : ℕ} (hl : 1 ≤ l) {r : ℝ} (hr : 0 < r) :
    tau l r = evalAt (base l) r ^ evalAt (expo l) r := by
  obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
  rw [base_eq, expo, Wilkie.NonconstantMonomial.toGlobal, rename_toGlobal, evalAt_rename_val _ hr,
    evalAt_rename_val _ hr]
  rw [tau, dif_pos hr]
  exact Wilkie.canonicalGeneratorSequence.realTau_eq k ⟨r, hr⟩

theorem tau_pos (l : ℕ) {r : ℝ} (hr : 0 < r) : 0 < tau l r := by
  rw [tau, dif_pos hr]; exact Wilkie.canonicalRealCoordinates_pos _ _

/-- X_0, the variables and the elements of `A` are pairwise non-associate primes of `ℤ[X]`. -/
theorem prime_of_inA {ρ : MvPolynomial ℕ ℤ} (h : InA ρ) : Prime ρ := h.2.1.prime

/-! ## The explicit power formula ([MS] Def. 3.6, Thm 3.7) -/

open Classical in
/-- Sign normalisation of an irreducible factor: the associate which is positive on the orthant. -/
def normSign (π : MvPolynomial ℕ ℤ) : MvPolynomial ℕ ℤ := if PositiveOnOrthant π then π else -π

theorem aeval_nat_pos {A : MvPolynomial ℕ ℕ} (hA : A ≠ 0) {a : ℕ → ℝ} (ha : ∀ i, 0 < a i) :
    0 < aeval a A := by
  rw [aeval_def, eval₂_eq]
  apply Finset.sum_pos
  · intro d hd
    apply mul_pos
    · have := mem_support_iff.mp hd
      simpa [Nat.pos_iff_ne_zero] using this
    · exact Finset.prod_pos fun i _ ↦ pow_pos (ha i) _
  · exact support_nonempty.mpr hA

theorem positive_normSign {π : MvPolynomial ℕ ℤ}
    (h : ∀ a : ℕ → ℝ, (∀ i, 0 < a i) → aeval a π ≠ 0) :
    PositiveOnOrthant (normSign π) := by
  unfold normSign
  split_ifs with hpos
  · exact hpos
  · intro a ha
    unfold PositiveOnOrthant at hpos
    push Not at hpos
    obtain ⟨b, hb, hb0⟩ := hpos
    have hbneg : aeval b π < 0 := lt_of_le_of_ne hb0 (h b hb)
    rw [map_neg, neg_pos]
    by_contra hge
    push Not at hge
    have hapos : 0 < aeval a π := lt_of_le_of_ne hge (h a ha).symm
    let S : Set (ℕ → ℝ) := {a | ∀ i, 0 < a i}
    have hS : IsPreconnected S := by
      have : S = Set.pi Set.univ (fun _ => Set.Ioi 0) := by ext a; simp [S]
      rw [this]; exact (convex_pi (fun _ _ => convex_Ioi 0)).isPreconnected
    have hcont : ContinuousOn (fun x : ℕ → ℝ ↦ aeval x π) S := by
      apply Continuous.continuousOn
      have : (fun x : ℕ → ℝ ↦ aeval x π) = fun x ↦ eval x (map (algebraMap ℤ ℝ) π) := by
        funext x; rw [eval_map, aeval_def]
      rw [this]; exact continuous_eval _
    obtain ⟨c, hc, hc0⟩ := hS.intermediate_value (show b ∈ S from hb) (show a ∈ S from ha) hcont
      ⟨hbneg.le, hapos.le⟩
    exact h c hc hc0

theorem abs_aeval_unit {u : MvPolynomial ℕ ℤ} (hu : IsUnit u) (a : ℕ → ℝ) : |aeval a u| = 1 := by
  obtain ⟨c, hc, rfl⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hu
  rcases Int.isUnit_iff.mp hc with rfl | rfl <;> simp

theorem abs_multiset_prod {α : Type*} (F : Multiset α) (f g : α → ℝ) (h : ∀ x ∈ F, |f x| = g x) :
    |(F.map f).prod| = (F.map g).prod := by
  induction F using Multiset.induction_on with
  | empty => simp
  | cons x F ih =>
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons, abs_mul,
      h x (Multiset.mem_cons_self x F), ih (fun y hy ↦ h y (Multiset.mem_cons_of_mem hy))]

theorem multiset_prod_rpow {α : Type*} (F : Multiset α) (f : α → ℝ) (hf : ∀ x ∈ F, 0 ≤ f x) (t : ℝ) :
    (F.map f).prod ^ t = (F.map (fun x ↦ f x ^ t)).prod := by
  induction F using Multiset.induction_on with
  | empty => simp
  | cons x F ih =>
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons,
      Real.mul_rpow (hf x (Multiset.mem_cons_self x F)) (Multiset.prod_nonneg ?_),
      ih (fun y hy ↦ hf y (Multiset.mem_cons_of_mem hy))]
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hy
    exact hf z (Multiset.mem_cons_of_mem hz)

theorem factor_props {A : MvPolynomial ℕ ℕ} (hA : A ≠ 0) {π : MvPolynomial ℕ ℤ}
    (hπ : π ∈ UniqueFactorizationMonoid.factors (map (algebraMap ℕ ℤ) A)) :
    Irreducible (normSign π) ∧ PositiveOnOrthant (normSign π) := by
  have hirr := UniqueFactorizationMonoid.irreducible_of_factor π hπ
  refine ⟨?_, ?_⟩
  · unfold normSign
    split_ifs
    · exact hirr
    · have : Associated π (-π) := ⟨-1, by simp⟩
      exact this.irreducible hirr
  · apply positive_normSign
    intro a ha h0
    obtain ⟨q, hq⟩ := UniqueFactorizationMonoid.dvd_of_mem_factors hπ
    have := aeval_nat_pos hA ha
    rw [← aeval_map_algebraMap ℤ, hq, map_mul, h0, zero_mul] at this
    exact lt_irrefl _ this

open Classical in
/-- The index `λ(π, μ_d)` of [MS] Def. 3.6, for `μ_d = X^d`. -/
def lam (π : MvPolynomial ℕ ℤ) (d : ℕ →₀ ℕ) : ℕ :=
  if h : ∃ m, 1 ≤ m ∧ normSign π = X m then
    idx (base (Classical.choose h)) (expo (Classical.choose h) * monomial d 1)
  else idx (normSign π) (monomial d 1)

open Classical in
/-- `Pow(A, B) = A^(c(B)) ∏ X_(λ(π_i, μ_j))`, where `c(B)` is the constant term of `B`, the `π_i` run over the
factors of `A` (variables and elements of `A`, with multiplicity), the `μ_j` over the non-constant monomials of `B`
(with coefficient multiplicity), `λ(π, μ) = l(π, μ)` for `π ∈ {X_0} ∪ A` and `λ(X_m, μ) = l(p_m, q_m μ)`. -/
def Pow (A B : MvPolynomial ℕ ℕ) : MvPolynomial ℕ ℕ :=
  A ^ constantCoeff B *
    ((UniqueFactorizationMonoid.factors (map (algebraMap ℕ ℤ) A)).map
      (fun π ↦ ∏ d ∈ B.support.erase 0, X (lam π d) ^ coeff d B)).prod

theorem evalAt_base_pos {β : MvPolynomial ℕ ℤ} (hβ : IsBase β) {r : ℝ} (hr : 0 < r) :
    0 < evalAt β r := by
  rcases hβ with rfl | h
  · simp only [evalAt, aeval_X]; exact tau_pos 0 hr
  · exact h.1 _ (fun l ↦ tau_pos l hr)

theorem tau_idx {β μ : MvPolynomial ℕ ℤ} (hβ : IsBase β) (hμ : IsExpMonomial μ) {r : ℝ} (hr : 0 < r) :
    tau (idx β μ) r = evalAt β r ^ evalAt μ r := by
  have h : IsBase β ∧ IsExpMonomial μ := ⟨hβ, hμ⟩
  have hs := Classical.choose_spec (existsUnique_index hβ hμ).exists
  rw [idx, dif_pos h, tau_rec hs.1 hr, hs.2.1, hs.2.2]

theorem isExpMonomial_expo_mul (m : ℕ) (d : ℕ →₀ ℕ) : IsExpMonomial (expo m * monomial d 1) := by
  obtain ⟨m0, hm0, he⟩ := isExpMonomial_expo m
  refine ⟨m0 + d, ?_, by rw [he, monomial_mul, one_mul]⟩
  intro h
  apply hm0
  ext i
  have := congrArg (fun f ↦ f i) h
  simp only [Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply] at this
  simp only [Finsupp.coe_zero, Pi.zero_apply]
  omega

theorem tau_lam {A : MvPolynomial ℕ ℕ} (hA : A ≠ 0) {π : MvPolynomial ℕ ℤ}
    (hπ : π ∈ UniqueFactorizationMonoid.factors (map (algebraMap ℕ ℤ) A)) {d : ℕ →₀ ℕ} (hd : d ≠ 0)
    {r : ℝ} (hr : 0 < r) :
    tau (lam π d) r = evalAt (normSign π) r ^ evalAt (monomial d (1 : ℤ)) r := by
  obtain ⟨hirr, hpos⟩ := factor_props hA hπ
  unfold lam
  split_ifs with h
  · have hm := Classical.choose_spec h
    generalize Classical.choose h = m at hm ⊢
    rw [tau_idx (isBase_base _) (isExpMonomial_expo_mul _ _) hr]
    have hX : evalAt (normSign π) r = tau m r := by
      rw [hm.2]; simp [evalAt]
    rw [hX]
    have hb := evalAt_base_pos (isBase_base m) hr
    have hmul : evalAt (expo m * monomial d 1) r =
        evalAt (expo m) r * evalAt (monomial d (1 : ℤ)) r := by
      simp [evalAt]
    rw [hmul, Real.rpow_mul hb.le, ← tau_rec hm.1 hr]
  · have hμ : IsExpMonomial (monomial d (1 : ℤ)) := ⟨d, hd, rfl⟩
    refine tau_idx ?_ hμ hr
    by_cases h0 : normSign π = X 0
    · exact Or.inl h0
    · refine Or.inr ⟨hpos, hirr, fun h1 ↦ hirr.not_isUnit (h1 ▸ isUnit_one), fun i hi ↦ ?_⟩
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · exact h0 hi
      · exact h ⟨i, hi0, hi⟩

theorem evalAt_normSign {A : MvPolynomial ℕ ℕ} (hA : A ≠ 0) {π : MvPolynomial ℕ ℤ}
    (hπ : π ∈ UniqueFactorizationMonoid.factors (map (algebraMap ℕ ℤ) A)) {r : ℝ} (hr : 0 < r) :
    evalAt (normSign π) r = |evalAt π r| := by
  have hpos := (factor_props hA hπ).2 (fun l ↦ tau l r) (fun l ↦ tau_pos l hr)
  change 0 < evalAt (normSign π) r at hpos
  unfold normSign at hpos ⊢
  split_ifs at hpos ⊢
  · exact (abs_of_pos hpos).symm
  · simp only [evalAt, map_neg] at hpos ⊢
    exact (abs_of_neg (neg_pos.mp hpos)).symm

theorem evalAt_Pow {A : MvPolynomial ℕ ℕ} (hA : A ≠ 0) (B : MvPolynomial ℕ ℕ) {r : ℝ} (hr : 0 < r) :
    evalAt (Pow A B) r = evalAt A r ^ evalAt B r := by
  classical
  set F := UniqueFactorizationMonoid.factors (map (algebraMap ℕ ℤ) A) with hF
  set S := B.support.erase 0 with hS
  set E : ℝ := ∑ d ∈ S, ((coeff d B : ℕ) : ℝ) * evalAt (monomial d (1 : ℤ)) r with hE
  have hApos : 0 < evalAt A r := aeval_nat_pos hA (fun l ↦ tau_pos l hr)
  have hB : evalAt B r = ((constantCoeff B : ℕ) : ℝ) + E := by
    conv_lhs => rw [B.as_sum]
    rw [evalAt, map_sum]
    have hterm : ∀ d, aeval (fun l ↦ tau l r) (monomial d (coeff d B)) =
        ((coeff d B : ℕ) : ℝ) * evalAt (monomial d (1 : ℤ)) r := by
      intro d; simp [evalAt, aeval_monomial]
    simp only [hterm]
    by_cases h0 : (0 : ℕ →₀ ℕ) ∈ B.support
    · rw [← Finset.add_sum_erase _ _ h0]
      refine congrArg₂ (· + ·) ?_ rfl
      simp [constantCoeff_eq, evalAt]
    · rw [hE, hS, Finset.erase_eq_of_notMem h0]
      have : coeff 0 B = 0 := notMem_support_iff.mp h0
      simp [constantCoeff_eq, this]
  have hfac : ∀ π ∈ F, aeval (fun l ↦ tau l r)
      (∏ d ∈ S, X (lam π d) ^ coeff d B : MvPolynomial ℕ ℕ) = evalAt (normSign π) r ^ E := by
    intro π hπ
    have hnpos : 0 < evalAt (normSign π) r := (factor_props hA hπ).2 _ (fun l ↦ tau_pos l hr)
    rw [map_prod, hE, Real.rpow_sum_of_pos hnpos]
    apply Finset.prod_congr rfl
    intro d hd
    rw [map_pow, aeval_X, tau_lam hA hπ (Finset.ne_of_mem_erase hd) hr, ← Real.rpow_natCast,
      ← Real.rpow_mul hnpos.le, mul_comm]
  have hA' : map (algebraMap ℕ ℤ) A ≠ 0 := by
    intro h; apply hA; apply map_injective (algebraMap ℕ ℤ) (by intro a b h; simpa using h)
    rw [h, map_zero]
  have hprod : (F.map (fun π ↦ evalAt (normSign π) r)).prod = evalAt A r := by
    obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hA'
    rw [← abs_multiset_prod F (fun π ↦ evalAt π r) _ (fun π hπ ↦ (evalAt_normSign hA hπ hr).symm)]
    have h2 : (F.map (fun π ↦ evalAt π r)).prod = evalAt F.prod r := by
      simp [evalAt, map_multiset_prod]
    have h3 := congrArg (fun p ↦ |evalAt p r|) hu
    simp only [evalAt, map_mul, abs_mul, abs_aeval_unit u.isUnit, mul_one, aeval_map_algebraMap] at h3
    rw [h2, evalAt, h3]
    exact abs_of_pos hApos
  have hmain : evalAt (Pow A B) r =
      evalAt A r ^ constantCoeff B * (F.map (fun π ↦ evalAt (normSign π) r ^ E)).prod := by
    rw [Pow, evalAt, map_mul, map_pow, map_multiset_prod, Multiset.map_map]
    congr 1
    exact congrArg Multiset.prod (Multiset.map_congr rfl (fun π hπ ↦ hfac π hπ))
  rw [hmain, ← multiset_prod_rpow F (fun π ↦ evalAt (normSign π) r)
      (fun π hπ ↦ ((factor_props hA hπ).2 _ (fun l ↦ tau_pos l hr)).le) E,
    hprod, hB, Real.rpow_add hApos, Real.rpow_natCast]

/-- `P(U^V) = Pow(P U, P V)` ([MS] Thm 3.8). Proof: both sides have the same real values (`eq_of_evalAt_eq`). -/
theorem P_pow (U V : NatFun) : P (U ^ V) = Pow (P U) (P V) := by
  apply eq_of_evalAt_eq
  intro r hr
  rw [← value_eq_evalAt _ hr, value_pow _ _ hr, value_eq_evalAt _ hr, value_eq_evalAt _ hr,
    evalAt_Pow (P_ne_zero U) _ hr]

end

end SEANAT
