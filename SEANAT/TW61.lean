import SEANAT.TheoremE

/-!
# Lemma X, Cor. X, and the `T`-freeness of powers (Lemma 14.3, Corollary 14.4; helpers for Lemma P)

`X0Based m`: `m = 0` (the variable `X_0`) or `p_m = X_0`.
* `lemmaX`: if an `X_0`-based variable `X_m` divides `P(u)`, then `u = x^b u₁` with `P(x^b) = X_m`
  (and `b = 1` if `m = 0`, `P(b) = q_m` otherwise).
* `corX`: `u = u''` or `u = x^β u''`, with no `X_0`-based variable dividing `P(u'')`.
* `tFree_pow`: `u^v` is `T`-free if `u, v` are and either no `X_0`-based variable divides `P(u)`
  or `Y_k` does not occur in `P(v)`.
-/

namespace SEANAT

open MvPolynomial

noncomputable section

/-! ### Divisibility by a variable -/

theorem X_dvd_iff_coeff {R : Type*} [CommSemiring R] {i : ℕ} {p : MvPolynomial ℕ R} :
    X i ∣ p ↔ ∀ s : ℕ →₀ ℕ, s i = 0 → coeff s p = 0 := by
  rw [X_dvd_iff_modMonomial_eq_zero]
  constructor
  · intro h s hs
    have := congrArg (coeff s) h
    rw [coeff_modMonomial_of_not_le] at this
    · simpa using this
    · intro hle
      have := hle i
      simp at this
      omega
  · intro h
    ext s
    by_cases hle : Finsupp.single i 1 ≤ s
    · rw [coeff_modMonomial_of_le _ hle]; simp
    · rw [coeff_modMonomial_of_not_le _ hle, h s]
      · simp
      · by_contra hs
        apply hle
        intro j
        by_cases hj : j = i
        · subst hj; simp; omega
        · simp [Ne.symm hj]

theorem X_dvd_add_left {i : ℕ} {p q : MvPolynomial ℕ ℕ} (h : X i ∣ p + q) : X i ∣ p := by
  rw [X_dvd_iff_coeff] at h ⊢
  intro s hs
  have := h s hs
  rw [coeff_add] at this
  omega

theorem X_dvd_map_iff {i : ℕ} {p : MvPolynomial ℕ ℕ} :
    (X i : MvPolynomial ℕ ℤ) ∣ map (algebraMap ℕ ℤ) p ↔ X i ∣ p := by
  rw [X_dvd_iff_coeff, X_dvd_iff_coeff]
  refine forall_congr' fun s => imp_congr_right fun _ => ?_
  rw [coeff_map]
  simp

theorem mem_vars_of_X_dvd61 {i : ℕ} {p : MvPolynomial ℕ ℕ} (hp : p ≠ 0) (h : X i ∣ p) : i ∈ p.vars := by
  obtain ⟨s, hs⟩ : p.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, support_eq_empty]; exact hp
  rw [X_dvd_iff_coeff] at h
  have hsi : s i ≠ 0 := fun h0 => (mem_support_iff.1 hs) (h s h0)
  exact (mem_vars_iff_mem_support i).2 ⟨s, hs, Finsupp.mem_support_iff.2 hsi⟩

theorem vars_subset_add_left (p q : MvPolynomial ℕ ℕ) : p.vars ⊆ (p + q).vars := by
  intro j hj
  obtain ⟨s, hs, hj⟩ := (mem_vars_iff_mem_support j).1 hj
  refine (mem_vars_iff_mem_support j).2 ⟨s, ?_, hj⟩
  rw [mem_support_iff] at hs ⊢
  rw [coeff_add]
  omega

theorem degreeOf_le_add_left (i : ℕ) (p q : MvPolynomial ℕ ℕ) :
    degreeOf i p ≤ degreeOf i (p + q) := by
  rw [degreeOf_le_iff]
  intro s hs
  apply monomial_le_degreeOf
  rw [mem_support_iff] at hs ⊢
  rw [coeff_add]
  omega

theorem vars_P_subset_of_dvd {f g : NatFun} (h : P g ∣ P f) : (P g).vars ⊆ (P f).vars := by
  rw [← vars_map_P g, ← vars_map_P f]
  exact vars_subset_of_dvd (map_P_ne_zero f) (map_dvd _ h)

theorem X_dvd_mul_nat {i : ℕ} {p q : MvPolynomial ℕ ℕ} (h : X i ∣ p * q) : X i ∣ p ∨ X i ∣ q := by
  rw [← X_dvd_map_iff, ← X_dvd_map_iff]
  have hp : Prime (X i : MvPolynomial ℕ ℤ) := X_prime
  apply hp.dvd_or_dvd
  rw [← map_mul]
  exact X_dvd_map_iff.2 h

theorem X_not_dvd_one (i : ℕ) : ¬ (X i : MvPolynomial ℕ ℕ) ∣ 1 := by
  intro h
  rw [X_dvd_iff_coeff] at h
  have := h 0 rfl
  simp at this

theorem mem_of_X_dvd_prod {m : ℕ} :
    ∀ s : Multiset ℕ, (X m : MvPolynomial ℕ ℕ) ∣ (s.map X).prod → m ∈ s := by
  intro s
  induction s using Multiset.induction_on with
  | empty => intro h; simp at h; exact absurd h (X_not_dvd_one m)
  | cons a s ih =>
    intro h
    rw [Multiset.map_cons, Multiset.prod_cons] at h
    rcases X_dvd_mul_nat h with h | h
    · rw [X_dvd_X] at h; rw [h]; exact Multiset.mem_cons_self _ _
    · exact Multiset.mem_cons_of_mem (ih h)

/-! ### The indices `λ(π, μ)` -/

theorem normSign_X61 (j : ℕ) : normSign (X j : MvPolynomial ℕ ℤ) = X j := by
  rw [normSign, if_pos]
  intro a ha
  simpa using ha j

theorem normSign_neg_X61 (j : ℕ) : normSign (-X j : MvPolynomial ℕ ℤ) = X j := by
  rw [normSign, if_neg, neg_neg]
  intro h
  have := h (fun _ => 1) (fun _ => one_pos)
  simp at this
  linarith

theorem lam_congr {π π' : MvPolynomial ℕ ℤ} (h : normSign π = normSign π') (d : ℕ →₀ ℕ) :
    lam π d = lam π' d := by
  unfold lam
  generalize normSign π = a at h ⊢
  subst h
  rfl

theorem normSign_dvd_of_mem {A : MvPolynomial ℕ ℕ} {π : MvPolynomial ℕ ℤ}
    (hπ : π ∈ UniqueFactorizationMonoid.factors (map (algebraMap ℕ ℤ) A)) :
    normSign π ∣ map (algebraMap ℕ ℤ) A := by
  have hd := UniqueFactorizationMonoid.dvd_of_mem_factors hπ
  rw [normSign]
  split_ifs
  · exact hd
  · exact (neg_dvd).2 hd

/-- The three kinds of indices `λ(π, μ_d)`: `π = X_0`, `π = X_j` (`j ≥ 1`), `π ∈ A`. -/
theorem lam_cases {A : MvPolynomial ℕ ℕ} (hA : A ≠ 0) {π : MvPolynomial ℕ ℤ}
    (hπ : π ∈ UniqueFactorizationMonoid.factors (map (algebraMap ℕ ℤ) A)) {d : ℕ →₀ ℕ} (hd : d ≠ 0) :
    1 ≤ lam π d ∧
    ((normSign π = X 0 ∧ base (lam π d) = X 0 ∧ expo (lam π d) = monomial d 1) ∨
     (∃ j, 1 ≤ j ∧ normSign π = X j ∧ base (lam π d) = base j ∧
        expo (lam π d) = expo j * monomial d 1) ∨
     (InA (normSign π) ∧ base (lam π d) = normSign π ∧ expo (lam π d) = monomial d 1)) := by
  obtain ⟨hirr, hpos⟩ := factor_props hA hπ
  unfold lam
  split_ifs with h
  · have hm := Classical.choose_spec h
    generalize Classical.choose h = m at hm ⊢
    obtain ⟨h1, h2, h3⟩ := idx_spec (isBase_base m) (isExpMonomial_expo_mul m d)
    exact ⟨h1, Or.inr (Or.inl ⟨m, hm.1, hm.2, h2, h3⟩)⟩
  · have hμ : IsExpMonomial (monomial d (1 : ℤ)) := ⟨d, hd, rfl⟩
    by_cases h0 : normSign π = X 0
    · obtain ⟨h1, h2, h3⟩ := idx_spec (Or.inl h0) hμ
      exact ⟨h1, Or.inl ⟨h0, h2.trans h0, h3⟩⟩
    · have hA' : InA (normSign π) := by
        refine ⟨hpos, hirr, fun h1 ↦ hirr.not_isUnit (h1 ▸ isUnit_one), fun i hi ↦ ?_⟩
        rcases Nat.eq_zero_or_pos i with rfl | hi0
        · exact h0 hi
        · exact h ⟨i, hi0, hi⟩
      obtain ⟨h1, h2, h3⟩ := idx_spec (Or.inr hA') hμ
      exact ⟨h1, Or.inr (Or.inr ⟨hA', h2, h3⟩)⟩

theorem Pow_monomial (A : MvPolynomial ℕ ℕ) {d : ℕ →₀ ℕ} (hd : d ≠ 0) :
    Pow A (monomial d 1) =
      ((UniqueFactorizationMonoid.factors (map (algebraMap ℕ ℤ) A)).map (fun π ↦ X (lam π d))).prod := by
  classical
  have hc : constantCoeff (monomial d (1 : ℕ)) = 0 := by
    rw [constantCoeff_monomial, if_neg hd]
  have hs : (monomial d (1 : ℕ)).support.erase 0 = {d} := by
    rw [support_monomial, if_neg one_ne_zero]
    exact Finset.erase_eq_of_notMem (by simpa [eq_comm] using hd)
  unfold Pow
  rw [hc, pow_zero, one_mul]
  congr 1
  refine Multiset.map_congr rfl fun π _ => ?_
  rw [hs, Finset.prod_singleton, coeff_monomial, if_pos rfl, pow_one]

theorem Pow_X (j : ℕ) {d : ℕ →₀ ℕ} (hd : d ≠ 0) :
    Pow (X j) (monomial d 1) = X (lam (X j) d) := by
  rw [Pow_monomial _ hd, map_X]
  have hirr : Irreducible (X j : MvPolynomial ℕ ℤ) := X_prime.irreducible
  obtain ⟨b, hab, hb⟩ := UniqueFactorizationMonoid.factors_eq_singleton_of_irreducible hirr
  rw [hb, Multiset.map_singleton, Multiset.prod_singleton]
  congr 1
  apply lam_congr
  rcases eq_or_eq_neg_of_associated hab with rfl | rfl
  · rfl
  · rw [normSign_neg_X61, normSign_X61]

/-! ### Lemma X -/

/-- `X_m` is `X_0`-based: `m = 0`, or `p_m = X_0`. -/
def X0Based (m : ℕ) : Prop := m = 0 ∨ (1 ≤ m ∧ base m = X 0)

theorem x0Based_Y (k : ℕ) : X0Based (Y k) := by
  rcases k with _ | j
  · exact Or.inl Y_zero
  · exact Or.inr ⟨(Y_succ_spec j).1, (Y_succ_spec j).2.1⟩

/-- The exponent `b` of `x^b = X_m`: `b = 1` if `m = 0`, `P(b) = q_m` otherwise. -/
def XData (m : ℕ) (b : NatFun) : Prop :=
  (m = 0 ∧ b = 1) ∨ (1 ≤ m ∧ base m = X 0 ∧ map (algebraMap ℕ ℤ) (P b) = expo m)

/-- Lemma X for `u`: every `X_0`-based variable dividing `P(u)` splits off as `x^b`. -/
def XSplit (u : NatFun) : Prop :=
  ∀ m, X0Based m → X m ∣ P u → ∃ b w : NatFun, P (input ^ b) = X m ∧ XData m b ∧ u = input ^ b * w

theorem mul_add_nf (a b c : NatFun) : a * (b + c) = a * b + a * c := by
  ext n
  exact Nat.mul_add _ _ _

theorem mul_pow_nf (a b c : NatFun) : (a * b) ^ c = a ^ c * b ^ c := by
  ext n
  exact Nat.mul_pow _ _ _

theorem xSplit_pow_basis {u : NatFun} (H : XSplit u) {t : NatFun} (ht : Natfunbasis.IsBasis t) :
    XSplit (u ^ t) := by
  classical
  intro m hm hdvd
  have hPt := Natfunbasis.NormalForm.nf_basisExponent
    Natfunbasis.Main.faithfulNormalFormPackage.toNormalFormPackage ⟨t, ht⟩
  change P t = _ at hPt
  generalize Natfunbasis.NormalForm.basisExponent
    Natfunbasis.Main.faithfulNormalFormPackage.toNormalFormPackage ⟨t, ht⟩ = d at hPt
  by_cases hd : d = 0
  · subst hd
    have : t = 1 := P_injective (by rw [hPt, P_one, monomial_zero', C_1])
    subst this
    rw [Natfunbasis.NaturalFunction.pow_one_function] at hdvd ⊢
    exact H m hm hdvd
  rw [P_pow, hPt, Pow_monomial _ hd] at hdvd
  set F := UniqueFactorizationMonoid.factors (map (algebraMap ℕ ℤ) (P u))
  have hmem : m ∈ F.map (fun π => lam π d) := by
    apply mem_of_X_dvd_prod
    rw [Multiset.map_map]
    exact hdvd
  obtain ⟨π, hπ, rfl⟩ := Multiset.mem_map.1 hmem
  obtain ⟨hl1, hcases⟩ := lam_cases (P_ne_zero u) hπ hd
  have hmbase : base (lam π d) = X 0 := by
    rcases hm with h0 | h0
    · omega
    · exact h0.2
  -- the variable `X_j = normSign π` dividing `P(u)`
  obtain ⟨j, hj, hπj, hexp⟩ : ∃ j, X0Based j ∧ normSign π = X j ∧
      ((j = 0 ∧ expo (lam π d) = monomial d 1) ∨
        (1 ≤ j ∧ expo (lam π d) = expo j * monomial d 1)) := by
    rcases hcases with ⟨h1, -, h3⟩ | ⟨j, hj1, h1, h2, h3⟩ | ⟨h1, h2, -⟩
    · exact ⟨0, Or.inl rfl, h1, Or.inl ⟨rfl, h3⟩⟩
    · exact ⟨j, Or.inr ⟨hj1, h2 ▸ hmbase⟩, h1, Or.inr ⟨hj1, h3⟩⟩
    · exact absurd (h2.symm.trans hmbase) (h1.2.2.2 0)
  have hXj : X j ∣ P u := by
    rw [← X_dvd_map_iff, ← hπj]
    exact normSign_dvd_of_mem hπ
  obtain ⟨b', w', hb'P, hb'D, hu⟩ := H j hj hXj
  refine ⟨b' * t, w' ^ t, ?_, Or.inr ⟨hl1, hmbase, ?_⟩, ?_⟩
  · rw [Natfunbasis.NaturalFunction.pow_mul_function, P_pow, hb'P, hPt, Pow_X j hd]
    congr 1
    apply lam_congr
    rw [hπj, normSign_X61]
  · rw [P_mul, map_mul, hPt, map_monomial]
    rcases hexp with ⟨rfl, he⟩ | ⟨hj1, he⟩
    · rcases hb'D with ⟨-, rfl⟩ | ⟨h, -⟩
      · rw [P_one, map_one, one_mul, he]; simp
      · omega
    · rcases hb'D with ⟨h, -⟩ | ⟨-, -, h⟩
      · omega
      · rw [h, he]; simp
  · rw [hu, mul_pow_nf, Natfunbasis.NaturalFunction.pow_mul_function]

theorem xSplit_pow_basisSum {u : NatFun} (H : XSplit u) :
    ∀ s : Natfunbasis.BasisSum, s.Valid → XSplit (u ^ s.value) := by
  intro s
  induction s with
  | single t => intro hs; exact xSplit_pow_basis H hs
  | cons t rest ih =>
    intro hs m hm hdvd
    change X m ∣ P (u ^ (t + rest.value)) at hdvd
    rw [Natfunbasis.NaturalFunction.pow_add_function, P_mul] at hdvd
    rcases X_dvd_mul_nat hdvd with h | h
    · obtain ⟨b, w, h1, h2, h3⟩ := xSplit_pow_basis H hs.1 m hm h
      exact ⟨b, w * u ^ rest.value, h1, h2, by
        rw [show (Natfunbasis.BasisSum.cons t rest).value = t + rest.value from rfl,
          Natfunbasis.NaturalFunction.pow_add_function, h3, mul_assoc]⟩
    · obtain ⟨b, w, h1, h2, h3⟩ := ih hs.2 m hm h
      exact ⟨b, u ^ t * w, h1, h2, by
        rw [show (Natfunbasis.BasisSum.cons t rest).value = t + rest.value from rfl,
          Natfunbasis.NaturalFunction.pow_add_function, h3, mul_left_comm]⟩

/-- Lemma X (Lemma 14.3), for every natural function. -/
theorem lemmaX (u : NatFun) : XSplit u := by
  rw [← Natfunbasis.NormalForm.ofExpr_representative u]
  generalize Natfunbasis.NormalForm.representative u = e
  induction e with
  | one =>
    intro m _ h
    rw [Natfunbasis.NaturalFunction.ofExpr_one, P_one] at h
    exact absurd h (X_not_dvd_one m)
  | var x =>
    intro m _ h
    have hx : Natfunbasis.NaturalFunction.ofExpr (.var x) = input := rfl
    rw [hx, P_input, X_dvd_X] at h
    subst h
    refine ⟨1, 1, by rw [Natfunbasis.NaturalFunction.pow_one_function, P_input],
      Or.inl ⟨rfl, rfl⟩, ?_⟩
    rw [hx, Natfunbasis.NaturalFunction.pow_one_function, mul_one]
  | add a b iha ihb =>
    intro m hm h
    rw [Natfunbasis.NaturalFunction.ofExpr_add, P_add] at h
    obtain ⟨b1, w1, h1, h2, h3⟩ := iha m hm (X_dvd_add_left h)
    obtain ⟨b2, w2, h1', -, h3'⟩ := ihb m hm (X_dvd_add_left (add_comm (P _) (P _) ▸ h))
    have he : input ^ b1 = input ^ b2 := P_injective (h1.trans h1'.symm)
    refine ⟨b1, w1 + w2, h1, h2, ?_⟩
    rw [Natfunbasis.NaturalFunction.ofExpr_add, h3, h3', ← he, mul_add_nf]
  | mul a b iha ihb =>
    intro m hm h
    rw [Natfunbasis.NaturalFunction.ofExpr_mul, P_mul] at h
    rw [Natfunbasis.NaturalFunction.ofExpr_mul]
    rcases X_dvd_mul_nat h with h | h
    · obtain ⟨b1, w1, h1, h2, h3⟩ := iha m hm h
      exact ⟨b1, w1 * Natfunbasis.NaturalFunction.ofExpr b, h1, h2, by rw [h3, mul_assoc]⟩
    · obtain ⟨b1, w1, h1, h2, h3⟩ := ihb m hm h
      exact ⟨b1, Natfunbasis.NaturalFunction.ofExpr a * w1, h1, h2, by rw [h3, mul_left_comm]⟩
  | pow a b iha _ =>
    rw [Natfunbasis.NaturalFunction.ofExpr_pow]
    obtain ⟨s, hs, hsv⟩ := Natfunbasis.exists_basisSum (Natfunbasis.NaturalFunction.ofExpr b)
    rw [← hsv]
    exact xSplit_pow_basisSum iha s hs

/-! ### Cor. X -/

/-- No `X_0`-based variable divides `Q`. -/
def NoX0 (Q : MvPolynomial ℕ ℕ) : Prop := ∀ m, X0Based m → ¬ X m ∣ Q

/-- The variables of `P(β)` come from the exponents `q_m` of the `X_0`-based variables of `P(u)`. -/
def BetaOK (β u : NatFun) : Prop :=
  ∀ i ∈ (P β).vars, ∃ m ∈ (P u).vars, 1 ≤ m ∧ base m = X 0 ∧ i ∈ (expo m).vars

theorem vars_map_nat (p : MvPolynomial ℕ ℕ) : (map (algebraMap ℕ ℤ) p).vars = p.vars :=
  vars_map_of_injective _ (f := algebraMap ℕ ℤ) (fun a b h => by simpa using h)

theorem corX_aux : ∀ n : ℕ, ∀ u : NatFun, (P u).totalDegree = n →
    ∃ u'', NoX0 (P u'') ∧ (P u'').vars ⊆ (P u).vars ∧
      (u = u'' ∨ ∃ β, u = input ^ β * u'' ∧ BetaOK β u) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro u hn
  by_cases hX : NoX0 (P u)
  · exact ⟨u, hX, subset_rfl, Or.inl rfl⟩
  simp only [NoX0, not_forall, not_not] at hX
  obtain ⟨m, hm, hdvd⟩ := hX
  obtain ⟨b, w, hbP, hbD, hu⟩ := lemmaX u m hm hdvd
  have hPu : P u = X m * P w := by
    have := congrArg P hu
    rw [P_mul, hbP] at this
    exact this
  have hdeg : (P w).totalDegree < n := by
    rw [← hn, hPu, totalDegree_mul_of_isDomain (X_ne_zero m) (P_ne_zero w), totalDegree_X]
    omega
  obtain ⟨u'', h1, h2, h3⟩ := ih _ hdeg w rfl
  have hwvars : (P w).vars ⊆ (P u).vars := vars_P_subset_of_dvd ⟨X m, by rw [hPu, mul_comm]⟩
  have hbvars : BetaOK b u := by
    intro i hi
    rcases hbD with ⟨-, rfl⟩ | ⟨hm1, hmb, hmap⟩
    · rw [P_one] at hi; simp at hi
    · refine ⟨m, mem_vars_of_X_dvd61 (P_ne_zero u) hdvd, hm1, hmb, ?_⟩
      rw [← hmap, vars_map_nat]
      exact hi
  refine ⟨u'', h1, h2.trans hwvars, Or.inr ?_⟩
  rcases h3 with rfl | ⟨β, hβ, hβok⟩
  · exact ⟨b, hu, hbvars⟩
  · refine ⟨b + β, ?_, ?_⟩
    · rw [hu, hβ, Natfunbasis.NaturalFunction.pow_add_function, mul_assoc]
    · intro i hi
      rw [P_add] at hi
      rcases Finset.mem_union.1 (vars_add_subset _ _ hi) with hi | hi
      · exact hbvars i hi
      · obtain ⟨m', hm', rest⟩ := hβok i hi
        exact ⟨m', hwvars hm', rest⟩

/-- Cor. X (Corollary 14.4): `u = u''` or `u = x^β u''`, with no `X_0`-based variable dividing `P(u'')`. -/
theorem corX (u : NatFun) :
    ∃ u'', NoX0 (P u'') ∧ (P u'').vars ⊆ (P u).vars ∧
      (u = u'' ∨ ∃ β, u = input ^ β * u'' ∧ BetaOK β u) :=
  corX_aux _ u rfl

/-! ### `T`-freeness of a power -/

theorem mem_vars_multiset_prod61 {s : Multiset (MvPolynomial ℕ ℕ)} {j : ℕ} (h : j ∈ s.prod.vars) :
    ∃ p ∈ s, j ∈ p.vars := by
  classical
  induction s using Multiset.induction_on with
  | empty => simp at h
  | cons a s ih =>
    rw [Multiset.prod_cons] at h
    rcases Finset.mem_union.1 (vars_mul _ _ h) with h | h
    · exact ⟨a, Multiset.mem_cons_self _ _, h⟩
    · obtain ⟨p, hp, hj⟩ := ih h
      exact ⟨p, Multiset.mem_cons_of_mem hp, hj⟩

theorem mem_vars_Pow {A B : MvPolynomial ℕ ℕ} {j : ℕ} (h : j ∈ (Pow A B).vars) :
    j ∈ A.vars ∨ ∃ π ∈ UniqueFactorizationMonoid.factors (map (algebraMap ℕ ℤ) A),
      ∃ d ∈ B.support, d ≠ 0 ∧ j = lam π d := by
  classical
  unfold Pow at h
  rcases Finset.mem_union.1 (vars_mul _ _ h) with h | h
  · exact Or.inl (vars_pow _ _ h)
  · right
    obtain ⟨p, hp, hj⟩ := mem_vars_multiset_prod61 h
    obtain ⟨π, hπ, rfl⟩ := Multiset.mem_map.1 hp
    have := vars_prod _ hj
    obtain ⟨d, hd, hj⟩ := Finset.mem_biUnion.1 this
    have hj' := vars_pow _ _ hj
    rw [vars_X, Finset.mem_singleton] at hj'
    exact ⟨π, hπ, d, Finset.mem_of_mem_erase hd, Finset.ne_of_mem_erase hd, hj'⟩

theorem X_dvd_P_of_normSign {u : NatFun} {π : MvPolynomial ℕ ℤ}
    (hπ : π ∈ UniqueFactorizationMonoid.factors (map (algebraMap ℕ ℤ) (P u))) {j : ℕ}
    (hj : normSign π = X j) : X j ∣ P u := by
  rw [← X_dvd_map_iff, ← hj]
  exact normSign_dvd_of_mem hπ

/-- `u^v` is `T`-free when `u, v` are, and no `X_0`-based variable divides `P(u)` or `Y_k ∉ P(v)`. -/
theorem tFree_pow {k : ℕ} {u v : NatFun} (hu : TFree k u) (hv : TFree k v)
    (h : NoX0 (P u) ∨ Y k ∉ (P v).vars) : TFree k (u ^ v) := by
  classical
  set F := UniqueFactorizationMonoid.factors (map (algebraMap ℕ ℤ) (P u)) with hF
  set N : Finset ℕ := (F.toFinset ×ˢ ((P v).support.erase 0)).image (fun x => lam x.1 x.2) with hNdef
  set L := cl (P u).vars ∪ cl (P v).vars ∪ N with hL
  have hN : ∀ l ∈ N, ∃ π ∈ F, ∃ d ∈ (P v).support, d ≠ 0 ∧ l = lam π d := by
    intro l hl
    obtain ⟨⟨π, d⟩, hx, rfl⟩ := Finset.mem_image.1 hl
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hx
    exact ⟨π, Multiset.mem_toFinset.1 h1, d, Finset.mem_of_mem_erase h2,
      Finset.ne_of_mem_erase h2, rfl⟩
  have hNmem : ∀ π ∈ F, ∀ d ∈ (P v).support, d ≠ 0 → lam π d ∈ L := by
    intro π hπ d hd hd0
    refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨(π, d), ?_, rfl⟩)
    exact Finset.mem_product.2 ⟨Multiset.mem_toFinset.2 hπ, Finset.mem_erase.2 ⟨hd0, hd⟩⟩
  have hLu : cl (P u).vars ⊆ L := fun x hx =>
    Finset.mem_union_left _ (Finset.mem_union_left _ hx)
  have hLv : cl (P v).vars ⊆ L := fun x hx =>
    Finset.mem_union_left _ (Finset.mem_union_right _ hx)
  have hvd : ∀ d ∈ (P v).support, ∀ j ∈ d.support, j ≠ 0 → j ∈ L := fun d hd j hj hj0 =>
    hLv (subset_cl _ j ((mem_vars_iff_mem_support j).2 ⟨d, hd, hj⟩) hj0)
  have hmon : ∀ d : ℕ →₀ ℕ, (monomial d (1 : ℤ)).vars = d.support := fun d =>
    vars_monomial one_ne_zero
  have hju : ∀ π ∈ F, ∀ j, normSign π = X j → 1 ≤ j → j ∈ cl (P u).vars := by
    intro π hπ j hj hj1
    exact subset_cl _ j (mem_vars_of_X_dvd61 (P_ne_zero u) (X_dvd_P_of_normSign hπ hj)) (by omega)
  have hpos : ∀ l ∈ L, 1 ≤ l := by
    intro l hl
    rcases Finset.mem_union.1 hl with hl | hl
    · rcases Finset.mem_union.1 hl with hl | hl
      · exact cl_pos _ l hl
      · exact cl_pos _ l hl
    · obtain ⟨π, hπ, d, hd, hd0, rfl⟩ := hN l hl
      exact (lam_cases (P_ne_zero u) hπ hd0).1
  have hcl : ∀ l ∈ L, ∀ j ∈ (base l).vars ∪ (expo l).vars, j ≠ 0 → j ∈ L := by
    intro l hl j hj hj0
    rcases Finset.mem_union.1 hl with hl | hl
    · rcases Finset.mem_union.1 hl with hl | hl
      · exact hLu (cl_closed _ l hl j hj hj0)
      · exact hLv (cl_closed _ l hl j hj hj0)
    · obtain ⟨π, hπ, d, hd, hd0, rfl⟩ := hN l hl
      rcases (lam_cases (P_ne_zero u) hπ hd0).2 with ⟨-, h2, h3⟩ | ⟨j', hj1, h1, h2, h3⟩ |
          ⟨h1, h2, h3⟩
      · rw [h2, h3, vars_X, hmon] at hj
        rcases Finset.mem_union.1 hj with hj | hj
        · exact absurd (Finset.mem_singleton.1 hj) hj0
        · exact hvd d hd j hj hj0
      · have hj' := hju π hπ j' h1 hj1
        rw [h2, h3] at hj
        rcases Finset.mem_union.1 hj with hj | hj
        · exact hLu (cl_closed _ j' hj' j (Finset.mem_union_left _ hj) hj0)
        · rcases Finset.mem_union.1 (vars_mul _ _ hj) with hj | hj
          · exact hLu (cl_closed _ j' hj' j (Finset.mem_union_right _ hj) hj0)
          · rw [hmon] at hj
            exact hvd d hd j hj hj0
      · rw [h2, h3, hmon] at hj
        rcases Finset.mem_union.1 hj with hj | hj
        · have hd' := vars_subset_of_dvd (map_P_ne_zero u) (normSign_dvd_of_mem hπ) hj
          rw [vars_map_P] at hd'
          exact hLu (subset_cl _ j hd' hj0)
        · exact hvd d hd j hj hj0
  have hS : cl (P (u ^ v)).vars ⊆ L := by
    refine cl_subset_of_world (mkWorld L hpos hcl) (fun j hj hj0 => ?_)
    rw [P_pow] at hj
    rcases mem_vars_Pow hj with hj | ⟨π, hπ, d, hd, hd0, rfl⟩
    · exact hLu (subset_cl _ j hj hj0)
    · exact hNmem π hπ d hd hd0
  rw [tFree_iff] at hu hv ⊢
  intro l hl hbase hY
  rcases Finset.mem_union.1 (hS hl) with hl' | hl'
  · rcases Finset.mem_union.1 hl' with hl' | hl'
    · exact hu l hl' hbase hY
    · exact hv l hl' hbase hY
  · obtain ⟨π, hπ, d, hd, hd0, rfl⟩ := hN _ hl'
    -- `Y_k` in `d` is excluded by the hypothesis once an `X_0`-based `X_j` divides `P(u)`
    have hdY : ∀ j, X0Based j → X j ∣ P u → d (Y k) = 0 := by
      intro j hj hXj
      by_contra hne
      rcases h with h | h
      · exact h j hj hXj
      · exact h ((mem_vars_iff_mem_support _).2 ⟨d, hd, Finsupp.mem_support_iff.2 hne⟩)
    rcases (lam_cases (P_ne_zero u) hπ hd0).2 with ⟨h1, -, h3⟩ | ⟨j', hj1, h1, h2, h3⟩ |
        ⟨h1, h2, -⟩
    · rw [h3, X_dvd_monomial] at hY
      rcases hY with hY | hY
      · exact one_ne_zero hY
      · exact hY (hdY 0 (Or.inl rfl) (X_dvd_P_of_normSign hπ h1))
    · have hb' : base j' = X 0 := h2 ▸ hbase
      obtain ⟨s, -, hs⟩ := isExpMonomial_expo j'
      rw [h3, hs, monomial_mul, one_mul, X_dvd_monomial] at hY
      rcases hY with hY | hY
      · exact one_ne_zero hY
      · rw [Finsupp.add_apply] at hY
        have hdz := hdY j' (Or.inr ⟨hj1, hb'⟩) (X_dvd_P_of_normSign hπ h1)
        have hsz : s (Y k) ≠ 0 := by omega
        apply hu j' (hju π hπ j' h1 hj1) hb'
        rw [hs, X_dvd_monomial]
        exact Or.inr hsz
    · exact h1.2.2.2 0 (h2.symm.trans hbase)

end

end SEANAT
