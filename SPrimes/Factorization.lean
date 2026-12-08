import Natfunbasis.MainTheorems

/-!
# Section 9: factorization of natural functions

Formalization of Section 9 of the paper (paper-v82.tex, lines 973--1075), stated on
`Natfunbasis.NaturalFunction` and the faithful normal form
`Natfunbasis.Main.faithfulNormalFormPackage.nf` of [MS].

The normal form of `Natfunbasis` plays the role of the map `P` of the paper.  Its
variables are `X_0` (the input) and `X_(i+1)`, whose real evaluation is the
`i`-th generator `tau_i = beta_i ^ mu_i` of the fixed W1--W3 sequence
(`Wilkie.canonicalGeneratorSequence`); the pair `(beta_i, mu_i)` plays the role of
`nu^(-1)(i)`.  The power rule of the paper, `P(f^g) = Pow(P(f), P(g))`, is replaced by
two facts: the real evaluation of `nf (f ^ g)` is `rpow` of the evaluations
(`eval_nf_pow`), and evaluation is injective on `ℕ[X]` by Wilkie's algebraic
independence (`evaluateReal_injective`); together with the W2 coverage of the
sequence (`exists_index`) this computes every normal form needed below.

Main results:
* `lem_var`            : Lemma 9.1;
* `prop_nonunique`     : Proposition 9.2;
* `nf_fermatComp_irreducible`, `thm_Fprime` : Theorem 9.3;
* `rem_fact_a`, `rem_fact_b`, `fermat_dvd_fB`, `nf_fermat`, `rem_fact_c`, `rem_fact_d`,
  `rem_fact_d_values` : Remark 9.4 (a)--(d).
-/

open Natfunbasis MvPolynomial
open Natfunbasis.NormalForm.ExpressionNormalizerAssembly (evaluateReal evaluateReal_X evaluateReal_mul
  evaluateReal_add evaluateReal_pow evaluateReal_one)

namespace SPrimes.Factorization

noncomputable section

/-! ## The normal form and its real evaluation -/

/-- The faithful normal form of [MS] (the `nf` of `Natfunbasis`). -/
noncomputable abbrev nf (f : NaturalFunction) : MvPolynomial ℕ ℕ :=
  Natfunbasis.Main.faithfulNormalFormPackage.nf f

/-- The recursive expression normalizer behind `nf`. -/
noncomputable abbrev PS :=
  Natfunbasis.NormalForm.ExpressionNormalizerAssembly.canonicalNonconstantPowerStep

/-- Its real auxiliary functions `tau_i`. -/
local notation "tau" => Wilkie.canonicalGeneratorSequence.canonicalRealization.tau

theorem nf_ofExpr (e : UnaryExpr) : nf (NaturalFunction.ofExpr e) = PS.raw e := by
  show NormalForm.semanticNF (NormalForm.canonicalCertificate Wilkie.originalTermIntegerToReal
    Wilkie.canonicalWilkieIndependence) _ = _
  rw [NormalForm.FixedFamilyCertificate.semanticNF_ofExpr]
  rfl

theorem nf_one : nf 1 = 1 := Natfunbasis.Main.faithfulNormalFormPackage.nf_one
theorem nf_add (f g : NaturalFunction) : nf (f + g) = nf f + nf g :=
  Natfunbasis.Main.faithfulNormalFormPackage.nf_add f g
theorem nf_mul (f g : NaturalFunction) : nf (f * g) = nf f * nf g :=
  Natfunbasis.Main.faithfulNormalFormPackage.nf_mul f g
theorem nf_injective : Function.Injective nf :=
  Natfunbasis.Main.faithfulNormalFormPackage.faithful
theorem nf_ne_zero (f : NaturalFunction) : nf f ≠ 0 :=
  Natfunbasis.Main.faithfulNormalFormPackage.nf_nonzero f

theorem nf_input : nf NaturalFunction.input = X 0 := nf_ofExpr (.var ())

/-- Wilkie's algebraic independence, in the form used here. -/
theorem evaluateReal_injective {p q : MvPolynomial ℕ ℕ}
    (h : ∀ y, evaluateReal p y = evaluateReal q y) : p = q :=
  AlgebraicIndependence.natAeval_injective Wilkie.canonicalRealCoordinates
    Wilkie.canonicalWilkieIndependence (funext h)

theorem evaluateReal_X_succ (i : ℕ) (y : Wilkie.PositiveReal) :
    evaluateReal (X (i + 1)) y = tau i y := by
  simp [evaluateReal_X]

theorem evaluateReal_X_zero (y : Wilkie.PositiveReal) :
    evaluateReal (X 0) y = y.1 := by
  simp [evaluateReal_X]

theorem eval_nf (f : NaturalFunction) (y : Wilkie.PositiveReal) :
    evaluateReal (nf f) y =
      Wilkie.UnaryExpr.evalReal (NormalForm.representative f) y := by
  conv_lhs => rw [← NormalForm.ofExpr_representative f]
  rw [nf_ofExpr]
  exact PS.raw_represents_real _ y

theorem eval_nf_pow (u t : NaturalFunction) (y : Wilkie.PositiveReal) :
    evaluateReal (nf (u ^ t)) y =
      Real.rpow (evaluateReal (nf u) y) (evaluateReal (nf t) y) := by
  have h : u ^ t = NaturalFunction.ofExpr
      (.pow (NormalForm.representative u) (NormalForm.representative t)) := by
    rw [NaturalFunction.ofExpr_pow, NormalForm.ofExpr_representative,
      NormalForm.ofExpr_representative]
  rw [h, nf_ofExpr, PS.raw_represents_real, eval_nf, eval_nf]
  rfl

/-! ## Elementary facts on polynomials with natural coefficients -/

/-- The sum of the coefficients. -/
def wt (p : MvPolynomial ℕ ℕ) : ℕ := MvPolynomial.eval (fun _ ↦ 1) p

theorem wt_eq_sum (p : MvPolynomial ℕ ℕ) : wt p = ∑ d ∈ p.support, coeff d p := by
  simp [wt, eval_eq]

theorem wt_mul (p q : MvPolynomial ℕ ℕ) : wt (p * q) = wt p * wt q := by
  simp [wt]

theorem wt_add (p q : MvPolynomial ℕ ℕ) : wt (p + q) = wt p + wt q := by
  simp [wt]

theorem wt_monomial (m : ℕ →₀ ℕ) : wt (monomial m 1) = 1 := by
  simp [wt, eval_monomial]

theorem coeff_le_wt (p : MvPolynomial ℕ ℕ) (d : ℕ →₀ ℕ) : coeff d p ≤ wt p := by
  rw [wt_eq_sum]
  by_cases hd : d ∈ p.support
  · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hd
  · rw [notMem_support_iff.mp hd]
    exact Nat.zero_le _

theorem one_le_wt {p : MvPolynomial ℕ ℕ} (hp : p ≠ 0) : 1 ≤ wt p := by
  obtain ⟨d, hd⟩ := exists_coeff_ne_zero hp
  have := coeff_le_wt p d
  omega

theorem eq_monomial_of_wt_one {p : MvPolynomial ℕ ℕ} (h : wt p = 1) :
    ∃ m, p = monomial m 1 := by
  have hp : p ≠ 0 := by
    rintro rfl
    simp [wt] at h
  obtain ⟨d, hd⟩ := exists_coeff_ne_zero hp
  refine ⟨d, ?_⟩
  have hsum : wt p = coeff d p + ∑ e ∈ p.support.erase d, coeff e p := by
    rw [wt_eq_sum, Finset.add_sum_erase p.support (fun e ↦ coeff e p) (mem_support_iff.mpr hd)]
  have hcd : coeff d p = 1 := by omega
  have hrest : ∑ e ∈ p.support.erase d, coeff e p = 0 := by omega
  ext e
  rw [coeff_monomial]
  split_ifs with hde
  · subst hde
    exact hcd
  · by_contra hne
    have hmem : e ∈ p.support.erase d :=
      Finset.mem_erase.mpr ⟨fun h ↦ hde h.symm, mem_support_iff.mpr hne⟩
    exact hne (Finset.sum_eq_zero_iff.mp hrest e hmem)

theorem mul_eq_monomial {p q : MvPolynomial ℕ ℕ} {m : ℕ →₀ ℕ}
    (h : p * q = monomial m 1) :
    ∃ m₁ m₂, p = monomial m₁ 1 ∧ q = monomial m₂ 1 ∧ m₁ + m₂ = m := by
  have hw : wt p * wt q = 1 := by rw [← wt_mul, h, wt_monomial]
  obtain ⟨m₁, rfl⟩ := eq_monomial_of_wt_one (mul_eq_one.mp hw).1
  obtain ⟨m₂, rfl⟩ := eq_monomial_of_wt_one (mul_eq_one.mp hw).2
  refine ⟨m₁, m₂, rfl, rfl, ?_⟩
  rw [monomial_mul] at h
  rcases (monomial_eq_monomial_iff _ _ _ _).mp h with h' | h'
  · exact h'.1
  · simp at h'

theorem add_eq_single {m₁ m₂ : ℕ →₀ ℕ} {a : ℕ} (h : m₁ + m₂ = Finsupp.single a 1) :
    m₁ = 0 ∨ m₂ = 0 := by
  have ha := congrArg (fun f : ℕ →₀ ℕ ↦ f a) h
  have hb : ∀ b, b ≠ a → m₁ b = 0 ∧ m₂ b = 0 := by
    intro b hb
    have := congrArg (fun f : ℕ →₀ ℕ ↦ f b) h
    simp [Ne.symm hb] at this
    exact this
  simp at ha
  rcases Nat.eq_zero_or_pos (m₁ a) with h0 | h0
  · left
    ext b
    by_cases hba : b = a
    · subst hba
      simpa using h0
    · simpa using (hb b hba).1
  · right
    ext b
    by_cases hba : b = a
    · subst hba
      simp
      omega
    · simpa using (hb b hba).2

theorem X_eq_monomial (i : ℕ) :
    (X i : MvPolynomial ℕ ℕ) = monomial (Finsupp.single i 1) 1 := rfl

theorem X_ne_one (i : ℕ) : (X i : MvPolynomial ℕ ℕ) ≠ 1 := by
  intro h
  have := congrArg constantCoeff h
  simp at this

/-- A product of two polynomials with natural coefficients equal to a single
variable has a factor equal to `1`. -/
theorem mul_eq_X {p q : MvPolynomial ℕ ℕ} {i : ℕ} (h : p * q = X i) :
    (p = 1 ∧ q = X i) ∨ (p = X i ∧ q = 1) := by
  rw [X_eq_monomial] at h
  obtain ⟨m₁, m₂, rfl, rfl, h12⟩ := mul_eq_monomial h
  rcases add_eq_single h12 with h1 | h2
  · subst h1
    left
    simp at h12
    subst h12
    exact ⟨by simp, rfl⟩
  · subst h2
    right
    simp at h12
    subst h12
    exact ⟨rfl, by simp⟩

/-- If `p * q = r` with natural coefficients, the constant term of `r` is
nonzero and its coefficient sum is prime, then `p = 1` or `q = 1`. -/
theorem trivial_of_prime_wt {p q r : MvPolynomial ℕ ℕ} (h : p * q = r)
    (hc : constantCoeff r ≠ 0) (hr : (wt r).Prime) : p = 1 ∨ q = 1 := by
  have hw : wt p * wt q = wt r := by rw [← wt_mul, h]
  rw [← hw] at hr
  rcases Nat.prime_mul_iff.mp hr with ⟨-, hq⟩ | ⟨-, hp⟩
  · right
    obtain ⟨m, rfl⟩ := eq_monomial_of_wt_one hq
    rw [← h, map_mul, constantCoeff_monomial] at hc
    split_ifs at hc with hm
    · subst hm
      simp
    · simp at hc
  · left
    obtain ⟨m, rfl⟩ := eq_monomial_of_wt_one hp
    rw [← h, map_mul, constantCoeff_monomial] at hc
    split_ifs at hc with hm
    · subst hm
      simp
    · simp at hc

/-! ## Generators of the fixed sequence -/

/-- Equal real evaluation at the generators forces equality of variables. -/
theorem X_eq_of_tau {P : MvPolynomial ℕ ℕ} {i : ℕ}
    (h : ∀ y, evaluateReal P y = tau i y) : P = X (i + 1) :=
  evaluateReal_injective fun y ↦ by rw [h, evaluateReal_X_succ]

theorem tau_injective {i j : ℕ} (h : ∀ y, tau i y = tau j y) : i = j := by
  have : (X (i + 1) : MvPolynomial ℕ ℕ) = X (j + 1) :=
    X_eq_of_tau fun y ↦ by rw [evaluateReal_X_succ, h]
  have := X_injective this
  omega

/-- W2 and W3 for the fixed sequence: every base/exponent pair has a
generator, whose base is literally the given base. -/
theorem exists_index {k l : ℕ} (b : Wilkie.Base k) (m : Wilkie.NonconstantMonomial l) :
    ∃ i, (Wilkie.canonicalGeneratorSequence.pair i).base.toGlobal = b.toGlobal ∧
      ∀ y, tau i y = Real.rpow
        (b.polynomial.evalReal (Wilkie.recursiveAssignment tau k y))
        (m.polynomial.evalReal (Wilkie.recursiveAssignment tau l y)) := by
  obtain ⟨i, ⟨h1, h2⟩, -⟩ := b.existsUnique_w2 Wilkie.canonicalGeneratorSequence m
  refine ⟨i, h1, fun y ↦ (Wilkie.canonicalGeneratorSequence.canonicalRealization.w3 i y).trans ?_⟩
  congr 1
  · exact Wilkie.evalReal_eq_of_toGlobal_eq _ y h1
  · exact Wilkie.evalReal_eq_of_toGlobal_eq _ y h2

theorem rpow_mul' {x : ℝ} (hx : 0 ≤ x) (y z : ℝ) :
    Real.rpow x (y * z) = Real.rpow (Real.rpow x y) z :=
  Real.rpow_mul hx y z

/-- The nonnegativity property of Lemma 9.1: the base of the `j`-th generator
has natural coefficients. -/
def NonnegBase (j : ℕ) : Prop :=
  ∀ d, 0 ≤ coeff d (Wilkie.canonicalGeneratorSequence.pair j).base.toGlobal

theorem toGlobal_map_nonneg {k : ℕ} (B : MvPolynomial (Wilkie.StageVar k) ℕ)
    (d : Wilkie.GlobalVar →₀ ℕ) :
    0 ≤ coeff d (Wilkie.StagePolynomial.toGlobal (map (Nat.castRingHom ℤ) B)) := by
  rw [Wilkie.StagePolynomial.toGlobal, ← map_rename, coeff_map]
  simp

theorem powerGridIndices_eq_singleton {k l : ℕ}
    {factors : List (Wilkie.ClassifiedFactor k)}
    {monos : List (Wilkie.NonconstantMonomial l)}
    {index : Wilkie.ClassifiedFactor k → Wilkie.NonconstantMonomial l → ℕ} {j : ℕ}
    (h : Wilkie.powerGridIndices factors monos index = [j]) :
    ∃ q m, factors = [q] ∧ monos = [m] ∧ index q m = j := by
  cases factors with
  | nil => simp [Wilkie.powerGridIndices] at h
  | cons q fs =>
    cases monos with
    | nil =>
      have hnil : ∀ l : List (Wilkie.ClassifiedFactor k),
          l.flatMap (fun _ ↦ ([] : List ℕ)) = [] := by
        intro l
        induction l <;> simp_all
      simp [Wilkie.powerGridIndices, hnil] at h
    | cons m ms =>
      simp [Wilkie.powerGridIndices] at h
      obtain ⟨h1, h2, h3⟩ := h
      subst h2
      refine ⟨q, m, ?_, rfl, h1⟩
      cases fs with
      | nil => rfl
      | cons f fs => exact (h3 f.1 f.2 (by simp)).elim

theorem prod_X_eq_X {indices : List ℕ} {j : ℕ}
    (h : (indices.map fun i ↦ (X (i + 1) : MvPolynomial ℕ ℕ)).prod = X (j + 1)) :
    indices = [j] := by
  have h2 := congrArg (MvPolynomial.eval (fun _ ↦ (2 : ℕ))) h
  simp [map_list_prod, Function.comp_def] at h2
  have hlen : indices.length = 1 :=
    Nat.pow_right_injective (le_refl 2) (by simpa using h2)
  obtain ⟨i, rfl⟩ := List.length_eq_one_iff.mp hlen
  simp at h
  rw [h]

/-- **Lemma 9.1** (counterpart for the normal form of `Natfunbasis`), at the
level of expressions. -/
theorem raw_var_nonneg (e : UnaryExpr) :
    ∀ j, PS.raw e = X (j + 1) → NonnegBase j := by
  induction e with
  | one =>
    intro j h
    exact absurd h.symm (X_ne_one _)
  | var x =>
    intro j h
    have h' : (X 0 : MvPolynomial ℕ ℕ) = X (j + 1) := h
    have := X_injective h'
    omega
  | add a b iha ihb =>
    intro j h
    have h' : PS.raw a + PS.raw b = X (j + 1) := h
    have hw := congrArg wt h'
    rw [wt_add, X_eq_monomial, wt_monomial] at hw
    have := one_le_wt (PS.raw_nonzero a)
    have := one_le_wt (PS.raw_nonzero b)
    omega
  | mul a b iha ihb =>
    intro j h
    have h' : PS.raw a * PS.raw b = X (j + 1) := h
    rcases mul_eq_X h' with ⟨-, h2⟩ | ⟨h1, -⟩
    · exact ihb j h2
    · exact iha j h1
  | pow a b iha ihb =>
    intro j h
    by_cases hc : NormalizerCore.IsConstant (PS.raw b)
    · rw [PS.raw_pow_of_constant a b hc] at h
      obtain ⟨c, hc'⟩ : ∃ c, constantCoeff (PS.raw b) = c := ⟨_, rfl⟩
      rw [hc'] at h
      cases c with
      | zero => exact absurd h.symm (by simpa using X_ne_one (j + 1))
      | succ c =>
        rw [pow_succ] at h
        rcases mul_eq_X h with ⟨-, h2⟩ | ⟨h1, h2⟩
        · exact iha j h2
        · rw [h2, one_pow] at h1
          exact absurd h1.symm (X_ne_one _)
    · have hX : PS.normalize (PS.raw a) (PS.raw b) hc = X (j + 1) := by
        rw [← PS.raw_pow_of_nonconstant a b hc]
        exact h
      set B := PS.raw a with hBdef
      set E := PS.raw b with hEdef
      have hev : ∀ y, tau j y = Real.rpow (evaluateReal B y) (evaluateReal E y) := by
        intro y
        rw [← PS.evalReal_normalize B E hc y, hX, evaluateReal_X_succ]
      have hB0 : B ≠ 0 := PS.raw_nonzero a
      have hE0 : E ≠ 0 := PS.raw_nonzero b
      have hB1 : B ≠ 1 := by
        intro hB
        have : (X (j + 1) : MvPolynomial ℕ ℕ) = 1 := evaluateReal_injective fun y ↦ by
          rw [evaluateReal_X_succ, hev y, hB, evaluateReal_one]
          exact Real.one_rpow _
        exact X_ne_one _ this
      obtain ⟨factors, index, hfne, hprod, -, hcell, hid⟩ :=
        Wilkie.exists_arbitraryPolynomial_powerBranch_identity Wilkie.canonicalGeneratorSequence
          (Wilkie.toNatStage B) (Wilkie.toNatStage E)
          (Wilkie.toNatStage_ne_zero hB0) (Wilkie.toNatStage_ne_one hB1)
          (Wilkie.toNatStage_ne_zero hE0)
      have hmonos : (Wilkie.toNatStage E).nonconstantMonomials ≠ [] := by
        intro hnil
        apply hc
        have h1 := (Wilkie.StageNatPolynomial.nonconstantMonomials_eq_nil_iff _).mp hnil
        have h2 := (Wilkie.toNatStage E).eq_C_constantCoeff_add_monomialSum
        rw [h1] at h2
        simp [NormalPolynomial.monomialSum] at h2
        have h3 : E = C (constantCoeff (Wilkie.toNatStage E)) := by
          conv_lhs => rw [← Wilkie.rename_toNatStage E, h2]
          simp
        unfold NormalizerCore.IsConstant
        rw [h3]
        simp
      have hpoly : (X (j + 1) : MvPolynomial ℕ ℕ) =
          B ^ constantCoeff (Wilkie.toNatStage E) *
            Wilkie.powerGridPolynomial factors
              (Wilkie.toNatStage E).nonconstantMonomials index := by
        apply evaluateReal_injective
        intro y
        rw [evaluateReal_X_succ, hev y, evaluateReal_mul, evaluateReal_pow,
          Wilkie.evaluateReal_powerGridPolynomial, ← Wilkie.toNatStage_evalReal B y,
          ← Wilkie.toNatStage_evalReal E y]
        exact hid Wilkie.canonicalGeneratorSequence.canonicalRealization y
      have hind := Wilkie.powerGridIndices_ne_nil index hfne hmonos
      rw [Wilkie.powerGridPolynomial, Wilkie.product_auxiliaryVariables_eq_monomial,
        X_eq_monomial] at hpoly
      obtain ⟨m₁, m₂, h1, h2, h12⟩ := mul_eq_monomial hpoly.symm
      have hm₂ := Wilkie.sum_single_auxiliary_ne_zero hind
      rw [monomial_eq_monomial_iff] at h2
      have h2' : (List.map (fun i ↦ Finsupp.single (i + 1) 1) (Wilkie.powerGridIndices
          factors (Wilkie.toNatStage E).nonconstantMonomials index)).sum = m₂ := by
        rcases h2 with h2 | h2
        · exact h2.1
        · simp at h2
      rcases add_eq_single h12 with hm | hm
      · subst hm
        rw [zero_add] at h12
        rw [h12] at h2'
        have hG : ((Wilkie.powerGridIndices factors
            (Wilkie.toNatStage E).nonconstantMonomials index).map
              fun i ↦ (X (i + 1) : MvPolynomial ℕ ℕ)).prod = X (j + 1) := by
          rw [Wilkie.product_auxiliaryVariables_eq_monomial, h2', X_eq_monomial]
        obtain ⟨q, m, rfl, hmq, hqm⟩ := powerGridIndices_eq_singleton (prod_X_eq_X hG)
        simp at hprod
        -- `hprod : q.1 = map (Nat.castRingHom ℤ) (toNatStage B)`
        have hcell' : ∀ y, Real.rpow
            ((q : Wilkie.StagePolynomial _).evalReal
              (Wilkie.recursiveAssignment tau (Wilkie.natStageBound B) y))
            (m.polynomial.evalReal
              (Wilkie.recursiveAssignment tau (Wilkie.natStageBound E) y)) = tau j y := by
          intro y
          rw [← hqm]
          exact hcell q m Wilkie.canonicalGeneratorSequence.canonicalRealization y
        -- a base whose polynomial is `q` gives the generator `j`
        have key : ∀ bb : Wilkie.Base (Wilkie.natStageBound B),
            bb.polynomial = (q : Wilkie.StagePolynomial _) → NonnegBase j := by
          intro bb hbb
          obtain ⟨i, hi1, hi2⟩ := exists_index bb m
          have hij : i = j := tau_injective fun y ↦ by rw [hi2 y, hbb, hcell' y]
          subst hij
          unfold NonnegBase
          intro d
          rw [hi1, Wilkie.Base.toGlobal, hbb, hprod]
          exact toGlobal_map_nonneg _ d
        rcases q.2 with hq | ⟨k, hq⟩ | hq
        · exact key .original (by rw [hq]; rfl)
        · -- flattening: the base is an earlier generator
          have hBX : Wilkie.toNatStage B = X k.succ := by
            apply map_injective (Nat.castRingHom ℤ) Nat.cast_injective
            rw [← hprod, hq, map_X]
          have hBk : PS.raw a = X (k.1 + 1) := by
            have h0 := Wilkie.rename_toNatStage B
            rw [hBX, rename_X] at h0
            exact h0.symm
          have ihk := iha k.1 hBk
          set combined := (Wilkie.canonicalGeneratorSequence.pair k.1).exponent.product m
          obtain ⟨i, hi1, hi2⟩ := exists_index (Wilkie.canonicalGeneratorSequence.pair k.1).base combined
          have hij : i = j := by
            apply tau_injective
            intro y
            have hpos : 0 < (Wilkie.canonicalGeneratorSequence.pair k.1).base.polynomial.evalReal
                (Wilkie.recursiveAssignment tau (Wilkie.canonicalGeneratorSequence.pair k.1).baseStage y) :=
              (Wilkie.canonicalGeneratorSequence.pair k.1).base.positiveOnOrthant _
                (Wilkie.canonicalGeneratorSequence.canonicalRealization.recursiveAssignment_pos _ y)
            have e5 : (q : Wilkie.StagePolynomial _).evalReal
                (Wilkie.recursiveAssignment tau (Wilkie.natStageBound B) y) = tau k.1 y := by
              rw [hq]
              simp [Wilkie.StagePolynomial.evalReal]
            rw [hi2 y, Wilkie.NonconstantMonomial.evalReal_product Wilkie.canonicalGeneratorSequence.canonicalRealization y,
              rpow_mul' hpos.le, ← Wilkie.canonicalGeneratorSequence.canonicalRealization.w3, ← hcell' y, e5]
          subst hij
          unfold NonnegBase
          intro d
          rw [hi1]
          exact ihk d
        · exact key (.irreducible _ hq) rfl
      · exact absurd (h2'.trans hm) hm₂

/-- **Lemma 9.1.** If the normal form of a natural function is the variable
`X_(j+1)` of the `j`-th generator, then the base of that generator has natural
coefficients. -/
theorem lem_var (f : NaturalFunction) (j : ℕ) (h : nf f = X (j + 1)) : NonnegBase j := by
  apply raw_var_nonneg (NormalForm.representative f) j
  rw [← nf_ofExpr, NormalForm.ofExpr_representative]
  exact h

/-! ## Generators with a base in the original variable only -/

/-- The exponent `X_0` (the input `n`). -/
def m0 : Wilkie.NonconstantMonomial 0 where
  exponents := Finsupp.single 0 1
  nonzero := by simp

theorem recursiveAssignment_zero (y : Wilkie.PositiveReal) :
    Wilkie.recursiveAssignment tau 0 y = fun _ ↦ y.1 := by
  funext i
  fin_cases i
  rfl

/-- A generator `p(n)^n` for every admissible `p` in the original variable. -/
theorem exists_index0 (p : Wilkie.StagePolynomial 0) (hp : Wilkie.IsAdmissibleIrreducible p) :
    ∃ i, (Wilkie.canonicalGeneratorSequence.pair i).base.toGlobal = p.toGlobal ∧
      ∀ y, tau i y = Real.rpow (eval₂ (Int.castRingHom ℝ) (fun _ ↦ y.1) p) y.1 := by
  obtain ⟨i, h1, h2⟩ := exists_index (Wilkie.Base.irreducible p hp) m0
  refine ⟨i, h1, fun y ↦ ?_⟩
  rw [h2 y, recursiveAssignment_zero]
  simp [Wilkie.Base.polynomial, Wilkie.StagePolynomial.evalReal,
    Wilkie.NonconstantMonomial.polynomial, m0, eval₂_monomial]

/-- Admissibility in the original variable, from irreducibility over `ℤ[X]`,
positivity and a nonzero constant term. -/
theorem admissible0 (p : Wilkie.StagePolynomial 0)
    (hirr : Irreducible (MvPolynomial.uniqueAlgEquiv ℤ (Fin 1) p))
    (hpos : ∀ x : ℝ, 0 < x → 0 < eval₂ (Int.castRingHom ℝ) (fun _ ↦ x) p)
    (hcc : constantCoeff p ≠ 0) : Wilkie.IsAdmissibleIrreducible p where
  positive := by
    intro a ha
    have : a = fun _ ↦ a 0 := by
      funext i
      fin_cases i
      rfl
    rw [Wilkie.StagePolynomial.evalReal, this]
    exact hpos _ (ha 0)
  irreducible := (MulEquiv.irreducible_iff (MvPolynomial.uniqueAlgEquiv ℤ (Fin 1))).mp hirr
  ne_one := Wilkie.ne_one_of_irreducible
    ((MulEquiv.irreducible_iff (MvPolynomial.uniqueAlgEquiv ℤ (Fin 1))).mp hirr)
  ne_variable := by
    intro i h
    rw [h] at hcc
    simp at hcc

theorem irreducible_quadratic_mod_two (P : Polynomial ℤ) (hP : P.Monic)
    (hdeg : (P.map (Int.castRingHom (ZMod 2))).natDegree = 2)
    (hroot : ∀ x : ZMod 2, ¬ (P.map (Int.castRingHom (ZMod 2))).IsRoot x) :
    Irreducible P := by
  apply Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) P hP
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [hdeg]
    decide
  · exact hroot

/-- `X_0 + 1`. -/
def pA : Wilkie.StagePolynomial 0 := X 0 + 1
/-- `X_0^2 - X_0 + 1`. -/
def pM : Wilkie.StagePolynomial 0 := X 0 ^ 2 - X 0 + 1
/-- `X_0^2 + X_0 + 1`. -/
def pB : Wilkie.StagePolynomial 0 := X 0 ^ 2 + X 0 + 1

theorem pA_adm : Wilkie.IsAdmissibleIrreducible pA := by
  apply admissible0
  · have : MvPolynomial.uniqueAlgEquiv ℤ (Fin 1) pA = Polynomial.X - Polynomial.C (-1) := by
      simp [pA]
    rw [this]
    exact Polynomial.irreducible_X_sub_C _
  · intro x hx
    simp [pA]
    linarith
  · simp [pA]

theorem pM_adm : Wilkie.IsAdmissibleIrreducible pM := by
  apply admissible0
  · have : MvPolynomial.uniqueAlgEquiv ℤ (Fin 1) pM =
        Polynomial.X ^ 2 - Polynomial.X + 1 := by
      simp [pM]
    rw [this]
    apply irreducible_quadratic_mod_two
    · monicity!
    · simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_one]
      compute_degree!
    · intro x
      simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_one, Polynomial.IsRoot, Polynomial.eval_add,
        Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
      revert x
      decide
  · intro x hx
    simp [pM]
    nlinarith [sq_nonneg (x - 1)]
  · simp [pM]

theorem pB_adm : Wilkie.IsAdmissibleIrreducible pB := by
  apply admissible0
  · have : MvPolynomial.uniqueAlgEquiv ℤ (Fin 1) pB =
        Polynomial.X ^ 2 + Polynomial.X + 1 := by
      simp [pB]
    rw [this]
    apply irreducible_quadratic_mod_two
    · monicity!
    · simp only [Polynomial.map_add, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_one]
      compute_degree!
    · intro x
      simp only [Polynomial.map_add, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_one, Polynomial.IsRoot, Polynomial.eval_add,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
      revert x
      decide
  · intro x hx
    simp [pB]
    positivity
  · simp [pB]

/-- The base `X_0^2 - X_0 + 1` does not have natural coefficients. -/
theorem not_nonneg_pM {j : ℕ}
    (hj : (Wilkie.canonicalGeneratorSequence.pair j).base.toGlobal = pM.toGlobal) :
    ¬ NonnegBase j := by
  intro h
  have h1 := h (Finsupp.single .original 1)
  rw [hj] at h1
  have e1 : Finsupp.single Wilkie.GlobalVar.original 2 ≠ Finsupp.single .original 1 := by
    intro h
    have := congrArg (fun f : Wilkie.GlobalVar →₀ ℕ ↦ f .original) h
    simp at this
  have e2 : (0 : Wilkie.GlobalVar →₀ ℕ) ≠ Finsupp.single .original 1 := by
    intro h
    have := congrArg (fun f : Wilkie.GlobalVar →₀ ℕ ↦ f .original) h
    simp at this
  simp [pM, Wilkie.StagePolynomial.toGlobal, coeff_X, coeff_X_pow, coeff_one, e1, e2] at h1

/-! ## Proposition 9.2 -/

/-- A natural function is not a product of two natural functions different
from `1`. -/
def MulIrreducible (g : NaturalFunction) : Prop :=
  ∀ g₁ g₂ : NaturalFunction, g = g₁ * g₂ → g₁ = 1 ∨ g₂ = 1

theorem nf_eq_one_iff {g : NaturalFunction} : nf g = 1 ↔ g = 1 := by
  constructor
  · intro h
    exact nf_injective (h.trans nf_one.symm)
  · rintro rfl
    exact nf_one

theorem mulIrreducible_of_nf_eq_X {g : NaturalFunction} {i : ℕ} (h : nf g = X i) :
    MulIrreducible g := by
  intro g₁ g₂ hg
  rw [hg, nf_mul] at h
  rcases mul_eq_X h with ⟨h1, -⟩ | ⟨-, h2⟩
  · exact Or.inl (nf_eq_one_iff.mp h1)
  · exact Or.inr (nf_eq_one_iff.mp h2)

theorem eq_single_of {m : ℕ →₀ ℕ} {b : ℕ} (h : ∀ c, m c = if c = b then 1 else 0) :
    m = Finsupp.single b 1 := by
  ext c
  rw [h c, Finsupp.single_apply]
  by_cases hc : c = b
  · subst hc
    simp
  · simp [hc, Ne.symm hc]

/-- If `p q = X_a X_b` with `a ≠ b` and `p, q ≠ 1`, then `p` or `q` is `X_b`. -/
theorem mul_eq_XX {p q : MvPolynomial ℕ ℕ} {a b : ℕ} (hab : a ≠ b)
    (h : p * q = X a * X b) (hp : p ≠ 1) (hq : q ≠ 1) : p = X b ∨ q = X b := by
  rw [X_eq_monomial, X_eq_monomial, monomial_mul, one_mul] at h
  obtain ⟨m₁, m₂, rfl, rfl, h12⟩ := mul_eq_monomial h
  have hm₁ : m₁ ≠ 0 := by rintro rfl; exact hp (by simp)
  have hm₂ : m₂ ≠ 0 := by rintro rfl; exact hq (by simp)
  have hpt : ∀ c, m₁ c + m₂ c =
      (if a = c then 1 else 0) + (if b = c then 1 else 0) := by
    intro c
    have := congrArg (fun f : ℕ →₀ ℕ ↦ f c) h12
    simpa only [Finsupp.add_apply, Finsupp.single_apply] using this
  have hzero : ∀ m : ℕ →₀ ℕ, m a = 0 → m b = 0 → (∀ c, c ≠ a → c ≠ b → m c = 0) → m = 0 := by
    intro m h1 h2 h3
    ext c
    by_cases hca : c = a
    · subst hca; simpa using h1
    · by_cases hcb : c = b
      · subst hcb; simpa using h2
      · simpa using h3 c hca hcb
  have hrest : ∀ c, c ≠ a → c ≠ b → m₁ c = 0 ∧ m₂ c = 0 := by
    intro c hca hcb
    have := hpt c
    simp [Ne.symm hca, Ne.symm hcb] at this
    exact this
  have ha := hpt a
  have hb := hpt b
  simp [hab, Ne.symm hab] at ha hb
  by_cases h1b : m₁ b = 1
  · left
    have h2b : m₂ b = 0 := by omega
    have h2a : m₂ a ≠ 0 := fun h2a ↦ hm₂ (hzero m₂ h2a h2b fun c hca hcb ↦ (hrest c hca hcb).2)
    have h1a : m₁ a = 0 := by omega
    rw [X_eq_monomial, eq_single_of (m := m₁) (b := b) fun c ↦ ?_]
    by_cases hca : c = a
    · subst hca; simp [hab, h1a]
    · by_cases hcb : c = b
      · subst hcb; simp [h1b]
      · simp [hcb, (hrest c hca hcb).1]
  · right
    have h1b' : m₁ b = 0 := by omega
    have h2b : m₂ b = 1 := by omega
    have h1a : m₁ a ≠ 0 := fun h1a ↦ hm₁ (hzero m₁ h1a h1b' fun c hca hcb ↦ (hrest c hca hcb).1)
    have h2a : m₂ a = 0 := by omega
    rw [X_eq_monomial, eq_single_of (m := m₂) (b := b) fun c ↦ ?_]
    by_cases hca : c = a
    · subst hca; simp [hab, h2a]
    · by_cases hcb : c = b
      · subst hcb; simp [h2b]
      · simp [hcb, (hrest c hca hcb).2]

/-- `(n+1)^n`. -/
def nA : NaturalFunction := (NaturalFunction.input + 1) ^ NaturalFunction.input
/-- `(n^2+n+1)^n`. -/
def nB : NaturalFunction :=
  (NaturalFunction.input * NaturalFunction.input + NaturalFunction.input + 1) ^
    NaturalFunction.input
/-- `(n^3+1)^n`. -/
def nC : NaturalFunction :=
  (NaturalFunction.input * NaturalFunction.input * NaturalFunction.input + 1) ^
    NaturalFunction.input
/-- `(n^4+n^2+1)^n`. -/
def nD : NaturalFunction :=
  (NaturalFunction.input * NaturalFunction.input * NaturalFunction.input *
      NaturalFunction.input + NaturalFunction.input * NaturalFunction.input + 1) ^
    NaturalFunction.input

theorem nA_mul_nD : nA * nD = nC * nB := by
  ext n
  simp only [nA, nB, nC, nD, NaturalFunction.mul_apply, NaturalFunction.pow_apply,
    NaturalFunction.add_apply, NaturalFunction.input_apply, NaturalFunction.one_apply]
  rw [← mul_pow, ← mul_pow]
  congr 1
  ring

theorem eval_input (y : Wilkie.PositiveReal) :
    evaluateReal (nf NaturalFunction.input) y = y.1 := by
  rw [nf_input, evaluateReal_X_zero]

theorem eval_one' (y : Wilkie.PositiveReal) : evaluateReal (nf 1) y = 1 := by
  rw [nf_one, evaluateReal_one]

theorem eval_nf_add (f g : NaturalFunction) (y : Wilkie.PositiveReal) :
    evaluateReal (nf (f + g)) y = evaluateReal (nf f) y + evaluateReal (nf g) y := by
  rw [nf_add, evaluateReal_add]

theorem eval_nf_mul (f g : NaturalFunction) (y : Wilkie.PositiveReal) :
    evaluateReal (nf (f * g)) y = evaluateReal (nf f) y * evaluateReal (nf g) y := by
  rw [nf_mul, evaluateReal_mul]

theorem mul_rpow' {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (z : ℝ) :
    Real.rpow (x * y) z = Real.rpow x z * Real.rpow y z :=
  Real.mul_rpow hx hy

theorem tau_ne_of_one {i j : ℕ} {a b : ℝ}
    (hi : tau i ⟨1, one_pos⟩ = a) (hj : tau j ⟨1, one_pos⟩ = b) (hab : a ≠ b) : i ≠ j := by
  rintro rfl
  exact hab (hi.symm.trans hj)

/-- **Proposition 9.2.** -/
theorem prop_nonunique :
    nA * nD = nC * nB ∧ MulIrreducible nA ∧ MulIrreducible nB ∧
      MulIrreducible nC ∧ MulIrreducible nD := by
  obtain ⟨iA, -, hA⟩ := exists_index0 pA pA_adm
  obtain ⟨iM, hM1, hM⟩ := exists_index0 pM pM_adm
  obtain ⟨iB, -, hB⟩ := exists_index0 pB pB_adm
  have hy : ∀ y : Wilkie.PositiveReal, 0 < y.1 := fun y ↦ y.2
  have nfA : nf nA = X (iA + 1) := X_eq_of_tau fun y ↦ by
    rw [hA y, nA, eval_nf_pow, eval_nf_add, eval_input, eval_one']
    simp [pA]
  have nfB : nf nB = X (iB + 1) := X_eq_of_tau fun y ↦ by
    rw [hB y, nB, eval_nf_pow, eval_nf_add, eval_nf_add, eval_nf_mul, eval_input, eval_one']
    simp [pB, sq]
  have nfC : nf nC = X (iA + 1) * X (iM + 1) := evaluateReal_injective fun y ↦ by
    rw [nC, eval_nf_pow]
    simp only [eval_nf_add, eval_nf_mul, eval_input, eval_one']
    rw [evaluateReal_mul, evaluateReal_X_succ, evaluateReal_X_succ, hA y, hM y]
    simp only [pA, pM, eval₂_add, eval₂_X, eval₂_one, eval₂_sub, eval₂_pow]
    rw [← mul_rpow' (by linarith [hy y]) (by nlinarith [sq_nonneg (y.1 - 1)])]
    congr 1
    ring
  have nfD : nf nD = X (iB + 1) * X (iM + 1) := evaluateReal_injective fun y ↦ by
    rw [nD, eval_nf_pow]
    simp only [eval_nf_add, eval_nf_mul, eval_input, eval_one']
    rw [evaluateReal_mul, evaluateReal_X_succ,
      evaluateReal_X_succ, hB y, hM y]
    simp only [pB, pM, eval₂_add, eval₂_X, eval₂_one, eval₂_sub, eval₂_pow]
    rw [← mul_rpow' (by nlinarith [hy y]) (by nlinarith [sq_nonneg (y.1 - 1)])]
    congr 1
    ring
  have hnot : ∀ g : NaturalFunction, nf g ≠ X (iM + 1) := fun g hg ↦
    not_nonneg_pM hM1 (lem_var g iM hg)
  have hAM : iA ≠ iM := tau_ne_of_one (a := 2) (b := 1) (by rw [hA]; simp [pA]; norm_num)
    (by rw [hM]; simp [pM]) (by norm_num)
  have hBM : iB ≠ iM := tau_ne_of_one (a := 3) (b := 1) (by rw [hB]; simp [pB]; norm_num)
    (by rw [hM]; simp [pM]) (by norm_num)
  refine ⟨nA_mul_nD, mulIrreducible_of_nf_eq_X nfA, mulIrreducible_of_nf_eq_X nfB, ?_, ?_⟩
  · intro g₁ g₂ hg
    by_contra hne
    push Not at hne
    have h := nfC
    rw [hg, nf_mul] at h
    have hab : iA + 1 ≠ iM + 1 := by omega
    rcases mul_eq_XX hab h (mt nf_eq_one_iff.mp hne.1) (mt nf_eq_one_iff.mp hne.2) with h1 | h1
    · exact hnot _ h1
    · exact hnot _ h1
  · intro g₁ g₂ hg
    by_contra hne
    push Not at hne
    have h := nfD
    rw [hg, nf_mul] at h
    have hab : iB + 1 ≠ iM + 1 := by omega
    rcases mul_eq_XX hab h (mt nf_eq_one_iff.mp hne.1) (mt nf_eq_one_iff.mp hne.2) with h1 | h1
    · exact hnot _ h1
    · exact hnot _ h1

/-! ## Theorem 9.3 -/

/-- The constant natural function `2`. -/
def two : NaturalFunction := 1 + 1

theorem nf_two : nf two = 1 + 1 := by rw [two, nf_add, nf_one]

theorem eval_two (y : Wilkie.PositiveReal) : evaluateReal (nf two) y = 2 := by
  rw [nf_two, evaluateReal_add, evaluateReal_one]
  norm_num

/-- The base `2`, in the original variable. -/
def pTwo : Wilkie.StagePolynomial 0 := C 2

theorem pTwo_adm : Wilkie.IsAdmissibleIrreducible pTwo := by
  apply admissible0
  · have : MvPolynomial.uniqueAlgEquiv ℤ (Fin 1) pTwo = Polynomial.C 2 := by
      simp [pTwo]
    rw [this]
    exact (Polynomial.prime_C_iff.mpr Int.prime_two).irreducible
  · intro x hx
    simp [pTwo]
  · rw [pTwo, constantCoeff_C]
    norm_num

theorem support_sub_range (μ : ℕ →₀ ℕ) :
    (μ.support : Set ℕ) ⊆ Set.range (Fin.val : Fin (μ.support.sup id + 1) → ℕ) := by
  intro i hi
  exact ⟨⟨i, Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)⟩, rfl⟩

/-- A coefficient-one monomial of `ℕ[X]`, presented at a finite stage. -/
def monoAt (μ : ℕ →₀ ℕ) (hμ : μ ≠ 0) : Wilkie.NonconstantMonomial (μ.support.sup id) where
  exponents := Finsupp.comapDomain Fin.val μ Fin.val_injective.injOn
  nonzero := by
    intro h
    apply hμ
    rw [← Finsupp.mapDomain_comapDomain Fin.val Fin.val_injective μ (support_sub_range μ), h]
    simp

theorem monoAt_eval (μ : ℕ →₀ ℕ) (hμ : μ ≠ 0) (y : Wilkie.PositiveReal) :
    (monoAt μ hμ).polynomial.evalReal
        (Wilkie.recursiveAssignment tau (μ.support.sup id) y) =
      evaluateReal (monomial μ 1) y := by
  have hm : rename Fin.val (monomial (Finsupp.comapDomain Fin.val μ Fin.val_injective.injOn) 1 :
      MvPolynomial (Fin (μ.support.sup id + 1)) ℕ) = monomial μ 1 := by
    rw [rename_monomial, Finsupp.mapDomain_comapDomain Fin.val Fin.val_injective μ
      (support_sub_range μ)]
  rw [← hm, Wilkie.evaluateReal_rename_stage]
  simp [Wilkie.NonconstantMonomial.polynomial, Wilkie.StagePolynomial.evalReal,
    Wilkie.StageNatPolynomial.evalReal, eval₂_monomial, monoAt]

/-- The generators `2^μ`. -/
theorem exists_index_two (μ : ℕ →₀ ℕ) (hμ : μ ≠ 0) :
    ∃ i, ∀ y, tau i y = Real.rpow 2 (evaluateReal (monomial μ 1) y) := by
  obtain ⟨i, -, h⟩ := exists_index (Wilkie.Base.irreducible pTwo pTwo_adm) (monoAt μ hμ)
  refine ⟨i, fun y ↦ ?_⟩
  rw [h y, monoAt_eval]
  congr 1
  simp [Wilkie.Base.polynomial, Wilkie.StagePolynomial.evalReal, pTwo]

theorem evaluateReal_C (a : ℕ) (y : Wilkie.PositiveReal) :
    evaluateReal (C a) y = a := by
  simp [evaluateReal]

theorem evaluateReal_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial ℕ ℕ)
    (y : Wilkie.PositiveReal) :
    evaluateReal (∑ i ∈ s, f i) y = ∑ i ∈ s, evaluateReal (f i) y := by
  show (AlgebraicIndependence.natAeval (K := ℝ) Wilkie.canonicalRealCoordinates
    (∑ i ∈ s, f i)) y = _
  rw [map_sum, Finset.sum_apply]
  rfl

theorem evaluateReal_prod {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial ℕ ℕ)
    (y : Wilkie.PositiveReal) :
    evaluateReal (∏ i ∈ s, f i) y = ∏ i ∈ s, evaluateReal (f i) y := by
  show (AlgebraicIndependence.natAeval (K := ℝ) Wilkie.canonicalRealCoordinates
    (∏ i ∈ s, f i)) y = _
  rw [map_prod, Finset.prod_apply]
  rfl

theorem evaluateReal_eq_sum (N : MvPolynomial ℕ ℕ) (y : Wilkie.PositiveReal) :
    evaluateReal N y =
      ((constantCoeff N : ℕ) : ℝ) + ∑ μ ∈ N.support.erase 0,
        ((coeff μ N : ℕ) : ℝ) * evaluateReal (monomial μ 1) y := by
  have hterm : ∀ μ, evaluateReal (monomial μ (coeff μ N)) y =
      ((coeff μ N : ℕ) : ℝ) * evaluateReal (monomial μ 1) y := by
    intro μ
    have : monomial μ (coeff μ N) = C (coeff μ N) * monomial μ 1 := by
      rw [C_mul_monomial, mul_one]
    rw [this, evaluateReal_mul, evaluateReal_C]
  conv_lhs => rw [as_sum N]
  rw [evaluateReal_sum]
  simp_rw [hterm]
  by_cases h0 : (0 : ℕ →₀ ℕ) ∈ N.support
  · rw [← Finset.add_sum_erase _ _ h0]
    congr 1
    simp [evaluateReal_one, constantCoeff]
  · rw [Finset.erase_eq_of_notMem h0]
    have : constantCoeff N = 0 := by
      simpa [constantCoeff_eq] using h0
    simp [this]

/-- The values of a natural function whose normal form is a constant. -/
theorem apply_of_nf_eq_C {t : NaturalFunction} {c : ℕ} (h : nf t = C c) (n : PosNat) :
    t n = c := by
  have h1 : nf t = PS.raw (NormalForm.representative t) := by
    rw [← nf_ofExpr, NormalForm.ofExpr_representative]
  have h2 := PS.raw_represents (NormalForm.representative t) n
  rw [← h1, h] at h2
  rw [NormalForm.representative_spec t n]
  have h3 : NormalForm.ExpressionNormalizerAssembly.evaluate (C c) n = c := by
    simp [NormalForm.ExpressionNormalizerAssembly.evaluate]
  rw [h3] at h2
  exact_mod_cast h2.symm

theorem exists_mem_support_ne_zero {t : NaturalFunction} (ht : NaturalFunction.Nonconstant t) :
    ∃ μ ∈ (nf t).support, μ ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hC : nf t = C (constantCoeff (nf t)) := by
    ext μ
    rw [coeff_C]
    split_ifs with h
    · subst h
      rfl
    · by_contra hne
      exact (Ne.symm h) (hcon μ (mem_support_iff.mpr hne))
  obtain ⟨m, n, hmn⟩ := ht
  exact hmn ((apply_of_nf_eq_C hC m).trans (apply_of_nf_eq_C hC n).symm)

/-- **The normal form of `2^t`** for a non-constant natural function `t`:
`2^c` times a non-constant coefficient-one monomial, where `c` is the constant
term of the normal form of `t`. -/
theorem nf_two_pow (t : NaturalFunction) (ht : NaturalFunction.Nonconstant t) :
    ∃ v : ℕ →₀ ℕ, v ≠ 0 ∧
      nf (two ^ t) = C (2 ^ constantCoeff (nf t)) * monomial v 1 := by
  have hex : ∀ μ : ℕ →₀ ℕ, μ ≠ 0 → ∃ i, ∀ y, tau i y =
      Real.rpow 2 (evaluateReal (monomial μ 1) y) := exists_index_two
  choose! idx hidx using hex
  set N := nf t with hN
  set c := constantCoeff N
  let s := N.support.erase 0
  let v : ℕ →₀ ℕ := ∑ μ ∈ s, Finsupp.single (idx μ + 1) (coeff μ N)
  refine ⟨v, ?_, ?_⟩
  · obtain ⟨μ, hμ, hμ0⟩ := exists_mem_support_ne_zero ht
    intro hv
    have h1 := congrArg (fun f : ℕ →₀ ℕ ↦ f (idx μ + 1)) hv
    simp only [v, Finsupp.finsetSum_apply, Finsupp.coe_zero, Pi.zero_apply] at h1
    have hmem : μ ∈ s := Finset.mem_erase.mpr ⟨hμ0, hμ⟩
    have h2 := Finset.single_le_sum (f := fun ν ↦ (Finsupp.single (idx ν + 1) (coeff ν N))
      (idx μ + 1)) (fun _ _ ↦ Nat.zero_le _) hmem
    simp only [Finsupp.single_eq_same] at h2
    rw [h1] at h2
    exact (mem_support_iff.mp hμ) (Nat.le_zero.mp h2)
  · have hmono : monomial v (1 : ℕ) = ∏ μ ∈ s, X (idx μ + 1) ^ coeff μ N := by
      rw [monomial_sum_one]
      apply Finset.prod_congr rfl
      intro μ _
      rw [X_pow_eq_monomial]
    rw [hmono]
    apply evaluateReal_injective
    intro y
    rw [eval_nf_pow, eval_two, ← hN, evaluateReal_eq_sum N y, evaluateReal_mul,
      evaluateReal_C, evaluateReal_prod]
    have h2 : (0 : ℝ) < 2 := by norm_num
    rw [Real.rpow_eq_pow, Real.rpow_add h2, Real.rpow_natCast, Real.rpow_sum_of_pos h2]
    push_cast
    congr 1
    apply Finset.prod_congr rfl
    intro μ hμ
    rw [evaluateReal_pow, evaluateReal_X_succ, hidx μ (Finset.ne_of_mem_erase hμ) y,
      mul_comm, Real.rpow_eq_pow, Real.rpow_mul h2.le, Real.rpow_natCast]

/-- The Fermat function composed with `s`: `n ↦ F_(s(n)) = 2^(2^(s(n))) + 1`. -/
def fermatComp (s : NaturalFunction) : NaturalFunction := two ^ (two ^ s) + 1

theorem fermatComp_apply (s : NaturalFunction) (n : PosNat) :
    fermatComp s n = 2 ^ 2 ^ s n + 1 := by
  simp [fermatComp, two]

/-- **Theorem 9.3**, first part: `nf(F ∘ s) = X_l^(2^c) + 1`. -/
theorem nf_fermatComp (s : NaturalFunction) (hs : NaturalFunction.Nonconstant s) :
    ∃ l, nf (fermatComp s) = X (l + 1) ^ (2 ^ constantCoeff (nf s)) + 1 := by
  obtain ⟨v, hv, hnf⟩ := nf_two_pow s hs
  obtain ⟨l, hl⟩ := exists_index_two v hv
  refine ⟨l, ?_⟩
  rw [fermatComp, nf_add, nf_one]
  congr 1
  apply evaluateReal_injective
  intro y
  rw [eval_nf_pow, eval_two, hnf, evaluateReal_mul, evaluateReal_C, evaluateReal_pow,
    evaluateReal_X_succ, hl y]
  have h2 : (0 : ℝ) < 2 := by norm_num
  rw [Real.rpow_eq_pow, Real.rpow_eq_pow, mul_comm, Real.rpow_mul h2.le, Real.rpow_natCast]

theorem wt_X_pow_add_one (i k : ℕ) : wt (X i ^ k + 1) = 2 := by
  simp [wt]

/-- **Theorem 9.3**, second part: `F ∘ s` is not a product of two natural
functions different from `1`. -/
theorem thm_Fprime (s : NaturalFunction) (hs : NaturalFunction.Nonconstant s) :
    MulIrreducible (fermatComp s) := by
  obtain ⟨l, hl⟩ := nf_fermatComp s hs
  intro g₁ g₂ hg
  have h : nf g₁ * nf g₂ = X (l + 1) ^ (2 ^ constantCoeff (nf s)) + 1 := by
    rw [← nf_mul, ← hg, hl]
  rcases trivial_of_prime_wt h (by simp) (by rw [wt_X_pow_add_one]; exact Nat.prime_two)
    with h1 | h1
  · exact Or.inl (nf_eq_one_iff.mp h1)
  · exact Or.inr (nf_eq_one_iff.mp h1)

/-! ## Remark 9.4 (d) -/

/-- **Remark 9.4 (d)**: there are no natural functions `s, t` with `t`
non-constant and `s + 1 = 2^t` (in particular no non-constant ones). -/
theorem rem_fact_d (s t : NaturalFunction) (ht : NaturalFunction.Nonconstant t) :
    s + 1 ≠ two ^ t := by
  intro h
  obtain ⟨v, hv, hnf⟩ := nf_two_pow t ht
  have h1 := congrArg (fun f ↦ constantCoeff (nf f)) h
  simp only [nf_add, nf_one, hnf, map_add, map_one, map_mul, constantCoeff_C,
    constantCoeff_monomial, if_neg hv, mul_zero] at h1
  omega

/-- Every value of `2^n` is a value of `n + 1`. -/
theorem rem_fact_d_values (n : PosNat) :
    ∃ m : PosNat, (two ^ NaturalFunction.input) n = (NaturalFunction.input + 1) m := by
  have h : 2 ≤ 2 ^ n.1 := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ n.1 := Nat.pow_le_pow_right (by norm_num) n.2
  refine ⟨⟨2 ^ n.1 - 1, by omega⟩, ?_⟩
  simp [two]
  omega

/-! ## Irreducibility in `ℤ[X_0, X_1, ...]` of univariate polynomials -/

/-- A polynomial in one variable, irreducible over `ℤ`, stays irreducible in
`ℤ[X_0, X_1, ...]` when its variable is sent to `X_i`. -/
theorem irreducible_rename_unit (Q : MvPolynomial Unit ℤ) (hQ : Irreducible Q) (i : ℕ) :
    Irreducible (rename (fun _ : Unit ↦ i) Q) := by
  set ι : Unit → ℕ := fun _ ↦ i with hιdef
  have hι : Function.Injective ι := fun a b _ ↦ Subsingleton.elim a b
  let ρ : MvPolynomial ℕ ℤ →ₐ[ℤ] MvPolynomial Unit ℤ := aeval fun _ ↦ X ()
  have hρ : ∀ q, ρ (rename ι q) = q := by
    intro q
    simp only [ρ, aeval_rename]
    have : ((fun _ : ℕ ↦ (X () : MvPolynomial Unit ℤ)) ∘ ι) = X := by
      funext u
      rfl
    rw [this, aeval_X_left_apply]
  refine ⟨?_, ?_⟩
  · intro hu
    apply hQ.not_isUnit
    have := hu.map ρ
    rwa [hρ] at this
  · intro a b hab
    have hQ0 : rename ι Q ≠ 0 := fun h ↦ hQ.ne_zero (by rw [← hρ Q, h, map_zero])
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [zero_mul] at hab
      exact hQ0 hab
    have hb0 : b ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hab
      exact hQ0 hab
    have hdeg : ∀ n, n ≠ i → degreeOf n a = 0 ∧ degreeOf n b = 0 := by
      intro n hn
      have h1 := degreeOf_mul_eq (n := n) ha0 hb0
      rw [← hab] at h1
      have h2 : degreeOf n (rename ι Q) = 0 := by
        by_contra h
        have hmem := (mem_vars_iff_degreeOf_ne_zero).mpr h
        have := vars_rename ι Q hmem
        simp only [Finset.mem_image] at this
        obtain ⟨u, -, hu⟩ := this
        exact hn hu.symm
      omega
    have hsub : ∀ c : MvPolynomial ℕ ℤ, (∀ n, n ≠ i → degreeOf n c = 0) →
        (c.vars : Set ℕ) ⊆ Set.range ι := by
      intro c hc n hn
      by_contra hni
      have hn' : n ≠ i := fun h ↦ hni ⟨(), h.symm⟩
      exact (mem_vars_iff_degreeOf_ne_zero.mp hn) (hc n hn')
    obtain ⟨a', rfl⟩ := exists_rename_eq_of_vars_subset_range a ι hι
      (hsub a fun n hn ↦ (hdeg n hn).1)
    obtain ⟨b', rfl⟩ := exists_rename_eq_of_vars_subset_range b ι hι
      (hsub b fun n hn ↦ (hdeg n hn).2)
    rw [← map_mul] at hab
    have := rename_injective ι hι hab
    rcases hQ.isUnit_or_isUnit this with h | h
    · exact Or.inl (h.map _)
    · exact Or.inr (h.map _)

theorem irreducible_X_pow_two_pow_add_one (i c : ℕ) :
    Irreducible ((X i : MvPolynomial ℕ ℤ) ^ (2 ^ c) + 1) := by
  have hcyc : (Polynomial.X ^ (2 ^ c) + 1 : Polynomial ℤ) = Polynomial.cyclotomic (2 ^ (c + 1)) ℤ := by
    rw [Polynomial.cyclotomic_prime_pow_eq_geom_sum Nat.prime_two]
    simp [Finset.sum_range_succ, add_comm]
  have hQ : Irreducible ((X () : MvPolynomial Unit ℤ) ^ (2 ^ c) + 1) := by
    rw [← MulEquiv.irreducible_iff (MvPolynomial.uniqueAlgEquiv ℤ Unit)]
    have : MvPolynomial.uniqueAlgEquiv ℤ Unit ((X () : MvPolynomial Unit ℤ) ^ (2 ^ c) + 1) =
        Polynomial.X ^ (2 ^ c) + 1 := by simp
    rw [this, hcyc]
    exact Polynomial.cyclotomic.irreducible (by positivity)
  have := irreducible_rename_unit _ hQ i
  simpa using this

/-- **Theorem 9.3**, irreducibility: `nf(F ∘ s)`, viewed in `ℤ[X]`, is
irreducible. -/
theorem nf_fermatComp_irreducible (s : NaturalFunction) (hs : NaturalFunction.Nonconstant s) :
    ∃ l, nf (fermatComp s) = X (l + 1) ^ (2 ^ constantCoeff (nf s)) + 1 ∧
      Irreducible (map (Nat.castRingHom ℤ) (nf (fermatComp s))) := by
  obtain ⟨l, hl⟩ := nf_fermatComp s hs
  refine ⟨l, hl, ?_⟩
  rw [hl]
  simpa using irreducible_X_pow_two_pow_add_one (l + 1) (constantCoeff (nf s))

/-! ## Remark 9.4 (b) -/

/-- The Fermat function `F(n) = 2^(2^n) + 1`. -/
def fermat : NaturalFunction := fermatComp NaturalFunction.input

/-- `f(n) = (2 F_n + 2)^(2^n) + 1`. -/
def fB : NaturalFunction := (two * fermat + two) ^ (two ^ NaturalFunction.input) + 1

theorem fermat_apply (n : PosNat) : fermat n = 2 ^ 2 ^ n.1 + 1 := by
  simp [fermat, fermatComp_apply]

theorem fB_apply (n : PosNat) : fB n = (2 * fermat n + 2) ^ 2 ^ n.1 + 1 := by
  simp [fB, two]

/-- `F_n` divides `f(n)` for every `n`. -/
theorem fermat_dvd_fB (n : PosNat) : fermat n ∣ fB n := by
  rw [fB_apply, Nat.dvd_iff_mod_eq_zero]
  have h1 : (2 * fermat n + 2) ≡ 2 [MOD fermat n] := by
    simp [Nat.ModEq, Nat.add_mod, Nat.mul_mod_left]
  have h2 := (h1.pow (2 ^ n.1)).add_right 1
  rw [← fermat_apply] at h2
  have h3 : fermat n ≡ 0 [MOD fermat n] := by simp [Nat.ModEq]
  exact (h2.trans h3)

/-- `nf(F) = X_l + 1`. -/
theorem nf_fermat : ∃ l, nf fermat = X (l + 1) + 1 := by
  obtain ⟨l, hl⟩ := nf_fermatComp NaturalFunction.input NaturalFunction.input_nonconstant
  refine ⟨l, ?_⟩
  rw [fermat, hl, nf_input]
  simp

theorem two_ne_one : two ≠ 1 := by
  intro h
  have := congrArg (fun f : NaturalFunction ↦ f ⟨1, one_pos⟩) h
  simp [two] at this

/-- **Remark 9.4 (b)**: `f` is not the product of `F` and a natural function. -/
theorem rem_fact_b (h : NaturalFunction) : fB ≠ fermat * h := by
  intro hfh
  obtain ⟨l, hl⟩ := nf_fermat
  have htower : IsTower ((two * fermat + two) ^ (two ^ NaturalFunction.input)) := by
    apply IsTower.pow
    · intro h1
      have := congrArg (fun f : NaturalFunction ↦ f ⟨1, one_pos⟩) h1
      simp [two] at this
    · exact IsTower.pow two_ne_one IsTower.input
  obtain ⟨v, hv, hnf⟩ := Natfunbasis.Main.faithfulNormalFormPackage.nf_tower htower
  have hfB : nf fB = monomial v 1 + 1 := by
    rw [fB, nf_add, nf_one]
    exact congrArg (· + 1) hnf
  have hprod : nf fermat * nf h = monomial v 1 + 1 := by
    rw [← nf_mul, ← hfh, hfB]
  have hwt : (wt (monomial v 1 + 1)).Prime := by
    rw [wt_add, wt_monomial, show wt 1 = 1 by simp [wt]]
    exact Nat.prime_two
  rcases trivial_of_prime_wt hprod (by simp [constantCoeff_monomial, hv]) hwt with h1 | h1
  · rw [hl] at h1
    have := congrArg wt h1
    rw [wt_add, X_eq_monomial, wt_monomial, show wt 1 = 1 by simp [wt]] at this
    omega
  · rw [nf_eq_one_iff.mp h1, mul_one] at hfh
    have := congrArg (fun f : NaturalFunction ↦ f ⟨1, one_pos⟩) hfh
    rw [fB_apply, fermat_apply] at this
    norm_num at this

/-! ## Remark 9.4 (c) -/

/-- The constant natural function `5`. -/
def five : NaturalFunction := 1 + 1 + 1 + 1 + 1

theorem eval_five (y : Wilkie.PositiveReal) : evaluateReal (nf five) y = 5 := by
  simp only [five, eval_nf_add, eval_one']
  norm_num

/-- The base `p` (a prime constant), in the original variable. -/
def pPrime (p : ℕ) : Wilkie.StagePolynomial 0 := C (p : ℤ)

theorem pPrime_adm {p : ℕ} (hp : p.Prime) : Wilkie.IsAdmissibleIrreducible (pPrime p) := by
  apply admissible0
  · have : MvPolynomial.uniqueAlgEquiv ℤ (Fin 1) (pPrime p) = Polynomial.C (p : ℤ) := by
      simp [pPrime]
    rw [this]
    exact (Polynomial.prime_C_iff.mpr (Nat.prime_iff_prime_int.mp hp)).irreducible
  · intro x hx
    simp [pPrime]
    exact_mod_cast hp.pos
  · rw [pPrime, constantCoeff_C]
    exact_mod_cast hp.ne_zero

/-- The generators `p^μ` for a prime `p`. -/
theorem exists_index_prime {p : ℕ} (hp : p.Prime) (μ : ℕ →₀ ℕ) (hμ : μ ≠ 0) :
    ∃ i, ∀ y, tau i y = Real.rpow p (evaluateReal (monomial μ 1) y) := by
  obtain ⟨i, -, h⟩ := exists_index (Wilkie.Base.irreducible (pPrime p) (pPrime_adm hp))
    (monoAt μ hμ)
  refine ⟨i, fun y ↦ ?_⟩
  rw [h y, monoAt_eval]
  congr 1
  simp [Wilkie.Base.polynomial, Wilkie.StagePolynomial.evalReal, pPrime]

/-- `x(n) = 5^(5^n)`. -/
def x5 : NaturalFunction := five ^ (five ^ NaturalFunction.input)

/-- `Φ_5(5^(5^n)) = x^4 + x^3 + x^2 + x + 1`. -/
def phi5 : NaturalFunction := x5 * x5 * x5 * x5 + x5 * x5 * x5 + x5 * x5 + x5 + 1

theorem phi5_apply (n : PosNat) :
    phi5 n = (5 ^ 5 ^ n.1) ^ 4 + (5 ^ 5 ^ n.1) ^ 3 + (5 ^ 5 ^ n.1) ^ 2 + 5 ^ 5 ^ n.1 + 1 := by
  simp [phi5, x5, five]
  ring

theorem nf_x5 : ∃ l, nf x5 = X (l + 1) := by
  have hs : Finsupp.single 0 1 ≠ (0 : ℕ →₀ ℕ) := by simp
  obtain ⟨j, hj⟩ := exists_index_prime Nat.prime_five (Finsupp.single 0 1) hs
  have hj' : nf (five ^ NaturalFunction.input) = X (j + 1) := X_eq_of_tau fun y ↦ by
    rw [hj y, eval_nf_pow, eval_five, eval_input, ← X_eq_monomial, evaluateReal_X_zero]
    norm_num
  have hs' : Finsupp.single (j + 1) 1 ≠ (0 : ℕ →₀ ℕ) := by simp
  obtain ⟨l, hl⟩ := exists_index_prime Nat.prime_five (Finsupp.single (j + 1) 1) hs'
  refine ⟨l, X_eq_of_tau fun y ↦ ?_⟩
  rw [hl y, x5, eval_nf_pow, eval_five, hj', ← X_eq_monomial]
  norm_num

theorem irreducible_phi5 (i : ℕ) :
    Irreducible ((X i : MvPolynomial ℕ ℤ) ^ 4 + X i ^ 3 + X i ^ 2 + X i + 1) := by
  have hcyc : (Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1 :
      Polynomial ℤ) = Polynomial.cyclotomic 5 ℤ := by
    haveI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    rw [Polynomial.cyclotomic_prime]
    simp [Finset.sum_range_succ]
    ring
  have hQ : Irreducible ((X () : MvPolynomial Unit ℤ) ^ 4 + X () ^ 3 + X () ^ 2 + X () + 1) := by
    rw [← MulEquiv.irreducible_iff (MvPolynomial.uniqueAlgEquiv ℤ Unit)]
    have : MvPolynomial.uniqueAlgEquiv ℤ Unit
        ((X () : MvPolynomial Unit ℤ) ^ 4 + X () ^ 3 + X () ^ 2 + X () + 1) =
        Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1 := by simp
    rw [this, hcyc]
    exact Polynomial.cyclotomic.irreducible (by norm_num)
  have := irreducible_rename_unit _ hQ i
  simpa using this

/-- **Remark 9.4 (c)**: `nf(Φ_5(5^(5^n))) = Φ_5(X_l)`, irreducible in `ℤ[X]`, and
`Φ_5(5^(5^n))` is not a product of two natural functions different from `1`. -/
theorem rem_fact_c :
    (∃ l, nf phi5 = X (l + 1) ^ 4 + X (l + 1) ^ 3 + X (l + 1) ^ 2 + X (l + 1) + 1 ∧
      Irreducible (map (Nat.castRingHom ℤ) (nf phi5))) ∧ MulIrreducible phi5 := by
  obtain ⟨l, hl⟩ := nf_x5
  have hnf : nf phi5 = X (l + 1) ^ 4 + X (l + 1) ^ 3 + X (l + 1) ^ 2 + X (l + 1) + 1 := by
    simp only [phi5, nf_add, nf_mul, nf_one, hl]
    ring
  refine ⟨⟨l, hnf, ?_⟩, ?_⟩
  · rw [hnf]
    simpa using irreducible_phi5 (l + 1)
  · intro g₁ g₂ hg
    have h : nf g₁ * nf g₂ = nf phi5 := by rw [← nf_mul, ← hg]
    have hwt : (wt (nf phi5)).Prime := by
      rw [hnf]
      simp [wt]
      norm_num
    rcases trivial_of_prime_wt h (by rw [hnf]; simp) hwt with h1 | h1
    · exact Or.inl (nf_eq_one_iff.mp h1)
    · exact Or.inr (nf_eq_one_iff.mp h1)

/-! ## Remark 9.4 (a) -/

/-- `s(n) = 4 n^3`. -/
def s4 : NaturalFunction :=
  (1 + 1 + 1 + 1) * (NaturalFunction.input * NaturalFunction.input * NaturalFunction.input)

/-- `m ∘ s`, where `m(n) = (2n)^(2^n) + 1`. -/
def mS : NaturalFunction := (two * s4) ^ (two ^ s4) + 1

theorem mS_apply (n : PosNat) :
    mS n = (2 * (4 * n.1 ^ 3)) ^ 2 ^ (4 * n.1 ^ 3) + 1 := by
  simp [mS, s4, two]
  ring_nf

theorem s4_nonconstant : NaturalFunction.Nonconstant s4 := by
  refine ⟨⟨1, one_pos⟩, ⟨2, two_pos⟩, ?_⟩
  intro h
  simp [s4] at h
  exact absurd h (by decide)

theorem nf_s4 : nf s4 = (1 + 1 + 1 + 1) * (X 0 * X 0 * X 0) := by
  simp only [s4, nf_mul, nf_add, nf_one, nf_input]

/-- The generators `n^μ`. -/
theorem exists_index_input (μ : ℕ →₀ ℕ) (hμ : μ ≠ 0) :
    ∃ i, ∀ y : Wilkie.PositiveReal, tau i y = Real.rpow y.1 (evaluateReal (monomial μ 1) y) := by
  obtain ⟨i, -, h⟩ := exists_index (Wilkie.Base.original : Wilkie.Base 0) (monoAt μ hμ)
  refine ⟨i, fun y ↦ ?_⟩
  rw [h y, monoAt_eval]
  congr 1
  simp [Wilkie.Base.polynomial, Wilkie.StagePolynomial.evalReal]

theorem pow_rpow_comm' {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (z : ℝ) :
    Real.rpow (x ^ n) z = Real.rpow x z ^ n := by
  rw [Real.rpow_eq_pow, Real.rpow_eq_pow, ← Real.rpow_natCast_mul hx, mul_comm,
    Real.rpow_mul_natCast hx]

/-- **Remark 9.4 (a)**: `nf(m ∘ s) = Z^3 + 1` with `Z` a product of two distinct
variables, so that in `ℤ[X]` it factors as `(Z + 1)(Z^2 - Z + 1)`. -/
theorem rem_fact_a :
    ∃ a b : ℕ, a ≠ b ∧ nf mS = (X (a + 1) * X (b + 1)) ^ 3 + 1 ∧
      map (Nat.castRingHom ℤ) (nf mS) =
        (X (a + 1) * X (b + 1) + 1) *
          ((X (a + 1) * X (b + 1)) ^ 2 - X (a + 1) * X (b + 1) + 1) := by
  obtain ⟨v, hv, hnf⟩ := nf_two_pow s4 s4_nonconstant
  have hc : constantCoeff (nf s4) = 0 := by
    rw [nf_s4]
    simp
  rw [hc, pow_zero, C_1, one_mul] at hnf
  obtain ⟨a, ha⟩ := exists_index_two v hv
  obtain ⟨b, hb⟩ := exists_index_input v hv
  have hpos : ∀ y, 0 < evaluateReal (monomial v 1) y := fun y ↦
    Wilkie.canonical_evaluateReal_pos _ (by simp) y
  have hab : a ≠ b := by
    intro h
    subst h
    have h1 := ha ⟨1, one_pos⟩
    rw [hb] at h1
    have h2 : (1 : ℝ) < Real.rpow 2 (evaluateReal (monomial v 1) ⟨1, one_pos⟩) :=
      Real.one_lt_rpow (by norm_num) (hpos _)
    rw [← h1] at h2
    simp at h2
  have hmain : nf mS = (X (a + 1) * X (b + 1)) ^ 3 + 1 := by
    rw [mS, nf_add, nf_one]
    congr 1
    apply evaluateReal_injective
    intro y
    rw [eval_nf_pow, hnf, eval_nf_mul, eval_two, nf_s4]
    simp only [evaluateReal_mul, evaluateReal_add, evaluateReal_one, evaluateReal_X_zero,
      evaluateReal_pow, evaluateReal_X_succ, ha y, hb y]
    have hy := y.2
    have h8 : (2 : ℝ) * ((1 + 1 + 1 + 1) * (y.1 * y.1 * y.1)) = 2 ^ 3 * y.1 ^ 3 := by ring
    rw [h8, mul_rpow' (by positivity) (by positivity), pow_rpow_comm' (by norm_num),
      pow_rpow_comm' hy.le, mul_pow]
  refine ⟨a, b, by omega, hmain, ?_⟩
  rw [hmain]
  simp
  ring

end

end SPrimes.Factorization
