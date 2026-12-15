import SEANAT.TheoremG

/-!
# The pure case: `Sp(G) ≠ Sp(x^G)` for `G` pure and non-constant (Section 14.6 of the paper:
Lemma R, Lemma T, Proposition S, Theorem H, Corollary A, H3 = Lemma W instance, Lemma ADM, Theorem pure)
-/

namespace SEANAT

open MvPolynomial

noncomputable section

/-- The set `{v : P^v ∈ ℚ}` is closed under the group operations. -/
theorem prod_rpow_of_mem_closure {n : ℕ} (Pt : Fin (n + 1) → ℝ) (hP : ∀ i, 0 < Pt i)
    {v : Fin (n + 1) → ℤ}
    (hv : v ∈ AddSubgroup.closure {v : Fin (n + 1) → ℤ | ∃ q : ℚ, (∏ i, Pt i ^ (v i : ℝ)) = q}) :
    ∃ q : ℚ, (∏ i, Pt i ^ (v i : ℝ)) = q := by
  induction hv using AddSubgroup.closure_induction with
  | mem x hx => exact hx
  | zero => exact ⟨1, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx; obtain ⟨b, hb⟩ := hy
    refine ⟨a * b, ?_⟩
    simp only [Pi.add_apply, Int.cast_add]
    rw [Rat.cast_mul, ← ha, ← hb, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ Real.rpow_add (hP i) _ _
  | neg x _ hx =>
    obtain ⟨a, ha⟩ := hx
    refine ⟨a⁻¹, ?_⟩
    simp only [Pi.neg_apply, Int.cast_neg]
    rw [Rat.cast_inv, ← ha, ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ Real.rpow_neg (hP i).le _

/-- If `(P_i)_{i ∈ S}` is algebraically independent, no nonzero `v` supported on `S` has `P^v ∈ ℚ`. -/
theorem eq_zero_of_indep_of_rat {n : ℕ} (Pt : Fin (n + 1) → ℝ) (hP : ∀ i, 0 < Pt i)
    (S : Set (Fin (n + 1)))
    (hS : AlgebraicIndependent ℚ (fun i : S ↦ Pt i)) {v : Fin (n + 1) → ℤ} (hvS : ∀ i ∉ S, v i = 0)
    {q : ℚ} (hq : (∏ i, Pt i ^ (v i : ℝ)) = q) : v = 0 := by
  classical
  let a : S →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i ↦ (v i).toNat)
  let b : S →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i ↦ (-v i).toNat)
  have hprod : (∏ i : S, Pt i ^ (v i : ℝ)) = q := by
    rw [← hq]
    exact Fintype.prod_of_injective (Subtype.val) Subtype.val_injective _ _
      (fun i hi ↦ by
        have : i ∉ S := fun h ↦ hi ⟨⟨i, h⟩, rfl⟩
        simp [hvS i this]) (fun i ↦ rfl)
  have hab : ∀ i : S, Pt i ^ (v i : ℝ) * Pt i ^ (b i) = Pt i ^ (a i) := by
    intro i
    simp only [a, b, Finsupp.coe_equivFunOnFinite_symm]
    rw [Real.rpow_intCast, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hP i).ne']
    congr 1
    omega
  let p : MvPolynomial S ℚ := monomial a 1 - monomial b (q : ℚ)
  have hp : aeval (fun i : S ↦ Pt i) p = 0 := by
    simp only [p, map_sub, aeval_monomial]
    rw [Finsupp.prod_fintype _ _ (fun i ↦ pow_zero _), Finsupp.prod_fintype _ _ (fun i ↦ pow_zero _)]
    simp only [map_one, one_mul, eq_ratCast]
    rw [← hprod, ← Finset.prod_mul_distrib]
    simp only [hab, sub_self]
  have hp0 : p = 0 := (algebraicIndependent_iff.mp hS) p hp
  have hc := congrArg (coeff a) hp0
  simp only [p, coeff_sub, coeff_monomial, if_true, coeff_zero] at hc
  have hba : b = a := by
    by_contra h
    rw [if_neg h] at hc
    simp at hc
  funext i
  by_cases hi : i ∈ S
  · have := congrArg (fun f : S →₀ ℕ ↦ f ⟨i, hi⟩) hba
    simp only [a, b, Finsupp.coe_equivFunOnFinite_symm] at this
    simp only [Pi.zero_apply]
    omega
  · exact hvS i hi

/-- Lemma T (Lemma 14.29; no SC). For `P ∈ (ℝ_{>0})^(n+1)` and `Λ = {v : P^v ∈ ℚ}` of rank `λ`:
`trdeg ℚ(P) ≤ n + 1 - λ`. -/
theorem lemmaT'_bound {n : ℕ} (Pt : Fin (n + 1) → ℝ) (hP : ∀ i, 0 < Pt i) (lam : ℕ)
    (hlam : Module.rank ℤ (AddSubgroup.closure
      {v : Fin (n + 1) → ℤ | ∃ q : ℚ, (∏ i, Pt i ^ (v i : ℝ)) = q}) = lam) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range Pt)) ≤ (n + 1 - lam : ℕ) := by
  classical
  set Λ := AddSubgroup.closure {v : Fin (n + 1) → ℤ | ∃ q : ℚ, (∏ i, Pt i ^ (v i : ℝ)) = q} with hΛ
  set N : Submodule ℤ (Fin (n + 1) → ℤ) := Λ.toIntSubmodule with hN
  let f : N ≃+ Λ :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩, left_inv := fun _ ↦ rfl,
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  have hrankN : Module.rank ℤ N = lam := by
    rw [← hlam]; exact f.toIntLinearEquiv.rank_eq
  let bN := Module.Free.chooseBasis ℤ N
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ N) = lam := by
    have := Module.Free.rank_eq_card_chooseBasisIndex ℤ N
    rw [hrankN, Cardinal.mk_fintype] at this
    exact_mod_cast this.symm
  set K := IntermediateField.adjoin ℚ (Set.range Pt)
  obtain ⟨u, hu, hb⟩ := basis_self (Set.range Pt)
  have hex : ∀ w : u, ∃ i, Pt i = ((w : K) : ℝ) := fun w ↦ hu w.2
  let g : u → Fin (n + 1) := fun w ↦ Classical.choose (hex w)
  have hg : ∀ w, Pt (g w) = ((w : K) : ℝ) := fun w ↦ Classical.choose_spec (hex w)
  have hginj : Function.Injective g := by
    intro w w' h
    have := congrArg Pt h
    rw [hg, hg] at this
    exact Subtype.ext (Subtype.ext this)
  set S := Set.range g
  let e := Equiv.ofInjective g hginj
  have hindS : AlgebraicIndependent ℚ (fun i : S ↦ Pt i) := by
    have h1 : AlgebraicIndependent ℚ (K.val ∘ (Subtype.val : u → K)) := hb.1.map' K.val.injective
    have h2 := h1.comp e.symm e.symm.injective
    convert h2 using 1
    funext i
    change Pt i = (((e.symm i : u) : K) : ℝ)
    rw [← hg]
    congr 1
    exact (Equiv.apply_ofInjective_symm hginj i).symm
  have htr : Algebra.trdeg ℚ K = Fintype.card S := by
    rw [← hb.cardinalMk_eq_trdeg, Cardinal.mk_congr e, Cardinal.mk_fintype]
  have h1 : LinearIndependent ℤ (N.subtype ∘ bN) :=
    bN.linearIndependent.map' N.subtype (Submodule.ker_subtype _)
  have h2 : LinearIndependent ℤ
      (fun i : S ↦ (Pi.single (i : Fin (n + 1)) 1 : Fin (n + 1) → ℤ)) := by
    have := (Pi.basisFun ℤ (Fin (n + 1))).linearIndependent.comp ((↑) : S → Fin (n + 1))
      Subtype.val_injective
    convert this using 1 <;> first | exact Subsingleton.elim _ _ | (funext i; simp)
  have hdisj : Disjoint (Submodule.span ℤ (Set.range (N.subtype ∘ bN)))
      (Submodule.span ℤ (Set.range
        (fun i : S ↦ (Pi.single (i : Fin (n + 1)) 1 : Fin (n + 1) → ℤ)))) := by
    rw [Submodule.disjoint_def]
    intro x hx1 hx2
    have hxS : ∀ i ∉ S, x i = 0 := by
      clear hx1
      induction hx2 using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨j, rfl⟩ := hy
        intro i hi
        have : (j : Fin (n + 1)) ≠ i := fun h ↦ hi (h ▸ j.2)
        simp [this.symm]
      | zero => intro i _; rfl
      | add y z _ _ hy hz => intro i hi; simp [hy i hi, hz i hi]
      | smul c y _ hy => intro i hi; simp [hy i hi]
    have hxN : x ∈ N := by
      refine (Submodule.span_le.mpr ?_) hx1
      rintro _ ⟨j, rfl⟩
      exact (bN j).2
    have hxΛ : x ∈ Λ := hxN
    obtain ⟨q, hq⟩ := prod_rpow_of_mem_closure Pt hP hxΛ
    exact eq_zero_of_indep_of_rat Pt hP S hindS hxS hq
  have h3 := (h1.sum_type h2 hdisj).fintype_card_le_finrank
  rw [Module.finrank_fin_fun, Fintype.card_sum, hcard] at h3
  rw [htr]
  exact_mod_cast (by omega : Fintype.card S ≤ n + 1 - lam)

/-! ## Lemma R (radicals) and Lemma T (2) (Lemmas 14.28, 14.29) -/

/-- `P^u = ∏ P_i^(u_i)`. -/
def pw {n : ℕ} (Pt : Fin (n + 1) → ℝ) (u : Fin (n + 1) → ℤ) : ℝ := ∏ i, Pt i ^ (u i : ℝ)

theorem pw_add {n : ℕ} (Pt : Fin (n + 1) → ℝ) (hP : ∀ i, 0 < Pt i) (u v : Fin (n + 1) → ℤ) :
    pw Pt (u + v) = pw Pt u * pw Pt v := by
  unfold pw; rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [Pi.add_apply, Int.cast_add]; exact Real.rpow_add (hP i) _ _

theorem pw_zero {n : ℕ} (Pt : Fin (n + 1) → ℝ) : pw Pt 0 = 1 := by simp [pw]

theorem pw_pos {n : ℕ} (Pt : Fin (n + 1) → ℝ) (hP : ∀ i, 0 < Pt i) (u : Fin (n + 1) → ℤ) :
    0 < pw Pt u := Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hP i) _

theorem pw_zsmul {n : ℕ} (Pt : Fin (n + 1) → ℝ) (hP : ∀ i, 0 < Pt i) (k : ℤ) (u : Fin (n + 1) → ℤ) :
    pw Pt (k • u) = pw Pt u ^ k := by
  unfold pw
  rw [← Finset.prod_zpow]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul]
  rw [mul_comm, Real.rpow_mul (hP i).le, Real.rpow_intCast]

theorem pw_sum {n : ℕ} (Pt : Fin (n + 1) → ℝ) (hP : ∀ i, 0 < Pt i) {ι : Type*} (s : Finset ι)
    (f : ι → Fin (n + 1) → ℤ) : pw Pt (∑ k ∈ s, f k) = ∏ k ∈ s, pw Pt (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pw_zero]
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.prod_insert hx, pw_add Pt hP, ih]

theorem pw_single {n : ℕ} (Pt : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    pw Pt (Pi.single j 1) = Pt j := by
  unfold pw
  rw [Finset.prod_eq_single j (fun i _ hij ↦ by simp [hij])
    (fun h ↦ absurd (Finset.mem_univ j) h)]
  simp

/-- `n + 1` independent vectors of `ℤ^(n+1)` span a sublattice of finite index. -/
theorem exists_smul_mem_span {n : ℕ} {ι : Type*} [Fintype ι] (v : ι → (Fin (n + 1) → ℤ))
    (hv : LinearIndependent ℤ v) (hcard : Fintype.card ι = n + 1) (α : Fin (n + 1) → ℤ) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ c : ι → ℤ, d • α = ∑ k, c k • v k := by
  classical
  let w : Option ι → (Fin (n + 1) → ℤ) := fun o ↦ o.elim α v
  have hw : ¬ LinearIndependent ℤ w := by
    intro h
    have := h.fintype_card_le_finrank
    rw [Module.finrank_fin_fun, Fintype.card_option, hcard] at this
    omega
  rw [Fintype.not_linearIndependent_iff] at hw
  obtain ⟨g, hg, o, ho⟩ := hw
  rw [Fintype.sum_option] at hg
  by_cases h0 : g none = 0
  · exfalso
    rw [h0, zero_smul, zero_add] at hg
    have := (Fintype.linearIndependent_iff.mp hv) (fun k ↦ g (some k)) hg
    cases o with
    | none => exact ho h0
    | some k => exact ho (this k)
  · refine ⟨g none, h0, fun k ↦ -g (some k), ?_⟩
    simp only [neg_smul, Finset.sum_neg_distrib]
    exact eq_neg_of_add_eq_zero_left hg

theorem norm_prod_of_forall (γ : ℝ) (s : Multiset ℂ) (h : ∀ ρ ∈ s, ‖ρ‖ = γ) :
    ‖s.prod‖ = γ ^ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, norm_mul, h a (Multiset.mem_cons_self _ _),
      ih (fun ρ hρ ↦ h ρ (Multiset.mem_cons_of_mem hρ)), Multiset.card_cons, pow_succ, mul_comm]

/-- A positive real radical `γ` (`γ^N ∈ ℚ`) is integral, and `γ^(deg minpoly) ∈ ℚ` (all conjugates
have absolute value `γ`). -/
theorem radical_pow_natDegree (γ : ℝ) (hγ : 0 < γ) (N : ℕ) (hN : 0 < N) (c : ℚ) (hc : γ ^ N = c) :
    IsIntegral ℚ γ ∧ ∃ c' : ℚ, γ ^ (minpoly ℚ γ).natDegree = c' := by
  set f := minpoly ℚ γ with hf
  have hint : IsIntegral ℚ γ := by
    refine ⟨Polynomial.X ^ N - Polynomial.C c, Polynomial.monic_X_pow_sub_C _ hN.ne', ?_⟩
    simp [hc]
  refine ⟨hint, ?_⟩
  have hdvd : f ∣ Polynomial.X ^ N - Polynomial.C c := minpoly.dvd ℚ γ (by simp [hc])
  have hmon : f.Monic := minpoly.monic hint
  set g := f.map (algebraMap ℚ ℂ) with hg
  have hsplit : Polynomial.Splits g := IsAlgClosed.splits g
  have hprod := Polynomial.Splits.coeff_zero_eq_prod_roots_of_monic hsplit (hmon.map _)
  have hcard := Polynomial.Splits.natDegree_eq_card_roots hsplit
  have hroot : ∀ ρ ∈ g.roots, ‖ρ‖ = γ := by
    intro ρ hρ
    have h1 : (Polynomial.X ^ N - Polynomial.C (c : ℂ)).eval ρ = 0 := by
      have hd := Polynomial.map_dvd (algebraMap ℚ ℂ) hdvd
      obtain ⟨k, hk⟩ := hd
      have : (Polynomial.X ^ N - Polynomial.C c).map (algebraMap ℚ ℂ) =
          Polynomial.X ^ N - Polynomial.C (c : ℂ) := by simp
      rw [← this, hk, Polynomial.eval_mul,
        ((Polynomial.mem_roots (hmon.map _).ne_zero).mp hρ).eq_zero, zero_mul]
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      sub_eq_zero] at h1
    have hc0 : (0:ℝ) < c := by rw [← hc]; positivity
    have h2 : ‖ρ‖ ^ N = γ ^ N := by
      rw [← norm_pow, h1, hc, Complex.norm_ratCast, abs_of_pos (by exact_mod_cast hc0)]
    exact (pow_left_inj₀ (norm_nonneg _) hγ.le hN.ne').mp h2
  have hn := norm_prod_of_forall γ _ hroot
  rw [← hcard, Polynomial.natDegree_map] at hn
  refine ⟨|f.coeff 0|, ?_⟩
  rw [← hn]
  have : g.roots.prod = (-1) ^ g.natDegree * g.coeff 0 := by
    rw [hprod, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]; simp
  rw [this, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, hg, Polynomial.coeff_map]
  simp

/-- The minimal polynomial of an irrational positive radical is `X^n - c`; its trace coefficient is `0`. -/
theorem minpoly_nextCoeff_radical (γ : ℝ) (hγ : 0 < γ) (N : ℕ) (hN : 0 < N) (c : ℚ) (hc : γ ^ N = c)
    (hirr : ∀ a : ℚ, γ ≠ a) : (minpoly ℚ γ).nextCoeff = 0 := by
  obtain ⟨hint, c', hc'⟩ := radical_pow_natDegree γ hγ N hN c hc
  set n := (minpoly ℚ γ).natDegree with hn
  have hn0 : 0 < n := minpoly.natDegree_pos hint
  have hn1 : n ≠ 1 := by
    intro h1
    obtain ⟨a, ha⟩ := minpoly.natDegree_eq_one_iff.mp h1
    exact hirr a (by rw [← ha]; rfl)
  have hdvd : minpoly ℚ γ ∣ Polynomial.X ^ n - Polynomial.C c' := minpoly.dvd ℚ γ (by simp [hc'])
  have heq : Polynomial.X ^ n - Polynomial.C c' = minpoly ℚ γ :=
    Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint)
      (Polynomial.monic_X_pow_sub_C _ hn0.ne') hdvd (by rw [Polynomial.natDegree_X_pow_sub_C])
  rw [← heq, Polynomial.nextCoeff, Polynomial.natDegree_X_pow_sub_C, if_neg hn0.ne']
  simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
  rw [if_neg (by omega), if_neg (by omega), sub_zero]

/-- Lemma R (Lemma 14.28): positive real radicals with pairwise irrational ratios are `ℚ`-linearly
independent. (Proof by the trace: `Tr(η_i/η_j) = 0` for `i ≠ j`.) -/
theorem lemmaR {ι : Type*} [Fintype ι] [DecidableEq ι] (η : ι → ℝ) (hpos : ∀ i, 0 < η i)
    (hrad : ∀ i, ∃ N : ℕ, 0 < N ∧ ∃ c : ℚ, η i ^ N = c)
    (hirr : ∀ i j, i ≠ j → ∀ a : ℚ, η i / η j ≠ a) : LinearIndependent ℚ η := by
  set K := IntermediateField.adjoin ℚ (Set.range η) with hK
  have hintg : ∀ x ∈ Set.range η, IsIntegral ℚ x := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨N, hN, c, hc⟩ := hrad i
    exact (radical_pow_natDegree _ (hpos i) N hN c hc).1
  haveI : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin hintg
  let x : ι → K := fun i ↦ ⟨η i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
  have hx : ∀ i, ((x i : K) : ℝ) = η i := fun i ↦ rfl
  have hx0 : ∀ i, x i ≠ 0 := fun i h ↦ (hpos i).ne' (by rw [← hx, h]; rfl)
  have htr : ∀ i j, i ≠ j → Algebra.trace ℚ K (x i * (x j)⁻¹) = 0 := by
    intro i j hij
    rw [trace_eq_finrank_mul_minpoly_nextCoeff, ← minpoly.algebraMap_eq (algebraMap K ℝ).injective]
    have hval : algebraMap K ℝ (x i * (x j)⁻¹) = η i / η j := by
      simp [hx, div_eq_mul_inv]
    rw [hval]
    obtain ⟨Ni, hNi, ci, hci⟩ := hrad i
    obtain ⟨Nj, hNj, cj, hcj⟩ := hrad j
    have hq : (η i / η j) ^ (Ni * Nj) = ((ci ^ Nj / cj ^ Ni : ℚ) : ℝ) := by
      rw [div_pow, pow_mul, pow_mul', hci, hcj]; push_cast; ring
    rw [minpoly_nextCoeff_radical _ (div_pos (hpos i) (hpos j)) _ (Nat.mul_pos hNi hNj) _ hq
      (hirr i j hij)]
    simp
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have hgK : ∑ i, g i • x i = 0 := by
    apply Subtype.ext
    change ((∑ i, g i • x i : K) : ℝ) = 0
    rw [← hg]
    push_cast
    rfl
  have h2 : ∑ i, g i • (x i * (x j)⁻¹) = 0 := by
    simp_rw [← smul_mul_assoc]
    rw [← Finset.sum_mul, hgK, zero_mul]
  have h3 := congrArg (Algebra.trace ℚ K) h2
  rw [map_sum, map_zero] at h3
  simp only [map_smul] at h3
  rw [Finset.sum_eq_single j (fun i _ hij ↦ by rw [htr i j hij, smul_zero])
    (fun h ↦ absurd (Finset.mem_univ j) h)] at h3
  rw [mul_inv_cancel₀ (hx0 j), show (1 : K) = algebraMap ℚ K 1 from (map_one _).symm,
    Algebra.trace_algebraMap] at h3
  have hpos' : (Module.finrank ℚ K : ℚ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  simp only [smul_eq_mul, nsmul_eq_mul, mul_one] at h3
  rcases mul_eq_zero.mp h3 with h | h
  · exact h
  · exact absurd h hpos'

/-- Laurent monomials in algebraically independent positive reals are linearly independent. -/
theorem laurent_indep {κ : Type*} [Fintype κ] [DecidableEq κ] {K : Type*} [Field K] [Algebra K ℝ]
    (S : κ → ℝ) (hS : ∀ j, 0 < S j) (hind : AlgebraicIndependent K S) (Γ : Finset (κ → ℤ))
    (c : (κ → ℤ) → K) (h : ∑ g ∈ Γ, algebraMap K ℝ (c g) * ∏ j, S j ^ g j = 0) :
    ∀ g ∈ Γ, c g = 0 := by
  classical
  set e : κ → ℤ := fun j ↦ ∑ g ∈ Γ, |g j| with he
  have hge : ∀ g ∈ Γ, ∀ j, 0 ≤ g j + e j := by
    intro g hg j
    have : |g j| ≤ e j := Finset.single_le_sum (f := fun g : κ → ℤ ↦ |g j|)
      (fun _ _ ↦ abs_nonneg _) hg
    have := neg_abs_le (g j)
    linarith
  let m : (κ → ℤ) → (κ →₀ ℕ) := fun g ↦ Finsupp.equivFunOnFinite.symm (fun j ↦ (g j + e j).toNat)
  have hm : ∀ g ∈ Γ, ∀ g' ∈ Γ, m g = m g' → g = g' := by
    intro g hg g' hg' hmm
    funext j
    have := congrArg (fun f : κ →₀ ℕ ↦ f j) hmm
    simp only [m, Finsupp.coe_equivFunOnFinite_symm] at this
    have h1 := hge g hg j
    have h2 := hge g' hg' j
    omega
  let p : MvPolynomial κ K := ∑ g ∈ Γ, monomial (m g) (c g)
  have hmon : ∀ g ∈ Γ, (∏ j, S j ^ (m g j)) = (∏ j, S j ^ g j) * ∏ j, S j ^ e j := by
    intro g hg
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [m, Finsupp.coe_equivFunOnFinite_symm]
    rw [← zpow_natCast, Int.toNat_of_nonneg (hge g hg j), zpow_add₀ (hS j).ne']
  have hp : aeval S p = 0 := by
    simp only [p, map_sum, aeval_monomial]
    rw [show (∑ g ∈ Γ, algebraMap K ℝ (c g) * (m g).prod fun i k ↦ S i ^ k) =
        (∑ g ∈ Γ, algebraMap K ℝ (c g) * ∏ j, S j ^ g j) * ∏ j, S j ^ e j by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun g hg ↦ ?_
      rw [Finsupp.prod_fintype _ _ (fun i ↦ pow_zero _), hmon g hg, mul_assoc]]
    rw [h, zero_mul]
  have hp0 : p = 0 := (algebraicIndependent_iff.mp hind) p hp
  intro g hg
  have hc := congrArg (coeff (m g)) hp0
  simp only [p, coeff_sum, coeff_monomial, coeff_zero] at hc
  rw [Finset.sum_eq_single g (fun g' hg' hne ↦ if_neg (fun h ↦ hne (hm g' hg' g hg h)))
    (fun h ↦ absurd hg h), if_pos rfl] at hc
  exact hc

/-- `d`-th roots of algebraically independent reals are algebraically independent. -/
theorem algIndep_of_pow {κ : Type} [Finite κ] (S R : κ → ℝ) (d : ℕ) (hSd : ∀ j, S j ^ d = R j)
    (hind : AlgebraicIndependent ℚ R) : AlgebraicIndependent ℚ S := by
  apply indep_of_card_le
  have hmem : ∀ j, R j ∈ IntermediateField.adjoin ℚ (Set.range S) := fun j ↦ by
    rw [← hSd j]
    exact pow_mem (IntermediateField.subset_adjoin ℚ (Set.range S) (Set.mem_range_self j)) d
  let R' : κ → IntermediateField.adjoin ℚ (Set.range S) := fun j ↦ ⟨R j, hmem j⟩
  have hcomp : (IntermediateField.adjoin ℚ (Set.range S)).val ∘ R' = R := rfl
  have hR' : AlgebraicIndependent ℚ R' := by
    apply AlgebraicIndependent.of_comp (IntermediateField.adjoin ℚ (Set.range S)).val
    rw [hcomp]; exact hind
  exact hR'.cardinalMk_le_trdeg

/-- Lemma T (2), abstract form. -/
theorem exists_rat_ratio_of_rel {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (x : ι → ℝ) (hx : ∀ i, 0 < x i) (R : κ → ℝ) (hR : ∀ j, 0 < R j)
    (hind : AlgebraicIndependent ℚ R) (d : ℕ) (hd : 0 < d) (q : ι → ℚ) (γ : ι → κ → ℤ)
    (hdec : ∀ i, x i ^ d = q i * ∏ j, R j ^ γ i j) (a : ι → ℚ) (ha : ∀ i, a i ≠ 0)
    (hrel : ∑ i, a i * x i = 0) [Nonempty ι] :
    ∃ i j, i ≠ j ∧ ∃ c : ℚ, x i / x j = c := by
  classical
  obtain ⟨S, hS, hSd⟩ : ∃ S : κ → ℝ, (∀ j, 0 < S j) ∧ ∀ j, S j ^ d = R j := by
    refine ⟨fun j ↦ R j ^ (1 / d : ℝ), fun j ↦ Real.rpow_pos_of_pos (hR j) _, fun j ↦ ?_⟩
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hR j).le, one_div,
      inv_mul_cancel₀ (by exact_mod_cast hd.ne'), Real.rpow_one]
  have hSind : AlgebraicIndependent ℚ S := algIndep_of_pow S R d hSd hind
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ι → ℝ, ρ = fun i ↦ x i / ∏ j, S j ^ γ i j := ⟨_, rfl⟩
  have hprodpos : ∀ i, 0 < ∏ j, S j ^ γ i j := fun i ↦ Finset.prod_pos fun j _ ↦ zpow_pos (hS j) _
  have hρpos : ∀ i, 0 < ρ i := fun i ↦ by rw [hρdef]; exact div_pos (hx i) (hprodpos i)
  have hρd : ∀ i, ρ i ^ d = q i := by
    intro i
    rw [hρdef]
    simp only
    rw [div_pow, hdec i, ← Finset.prod_pow]
    have : ∏ j, (S j ^ γ i j) ^ d = ∏ j, R j ^ γ i j := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hSd j]
    rw [this, mul_div_assoc, div_self (Finset.prod_pos fun j _ ↦ zpow_pos (hR j) _).ne', mul_one]
  have hxρ : ∀ i, x i = ρ i * ∏ j, S j ^ γ i j := fun i ↦ by
    rw [hρdef]; simp only; rw [div_mul_cancel₀ _ (hprodpos i).ne']
  haveI : Algebra.IsAlgebraic ℚ (IntermediateField.adjoin ℚ (Set.range ρ)) :=
    IntermediateField.isAlgebraic_adjoin (by
      rintro _ ⟨i, rfl⟩
      exact (radical_pow_natDegree _ (hρpos i) d hd (q i) (hρd i)).1)
  have hSK : AlgebraicIndependent (IntermediateField.adjoin ℚ (Set.range ρ)) S :=
    hSind.extendScalars _
  let ρK : ι → IntermediateField.adjoin ℚ (Set.range ρ) :=
    fun i ↦ ⟨ρ i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
  have hρK : ∀ i, algebraMap (IntermediateField.adjoin ℚ (Set.range ρ)) ℝ (ρK i) = ρ i :=
    fun i ↦ rfl
  let c : (κ → ℤ) → IntermediateField.adjoin ℚ (Set.range ρ) :=
    fun g ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ γ i = g), (a i : _) * ρK i
  have hc : ∑ g ∈ Finset.univ.image γ,
      algebraMap (IntermediateField.adjoin ℚ (Set.range ρ)) ℝ (c g) * ∏ j, S j ^ g j = 0 := by
    rw [← hrel]
    simp only [c, map_sum, map_mul, Finset.sum_mul]
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun i ↦ {γ i})]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_singleton, hxρ i, hρK]
      simp [mul_assoc]
    · intro g i
      simp [eq_comm]
      exact fun h ↦ ⟨i, h⟩
  have hc0 := laurent_indep S hS hSK _ c hc
  obtain ⟨i0⟩ := ‹Nonempty ι›
  by_contra hcon
  push Not at hcon
  have hlin : LinearIndependent ℚ (fun i : {i // γ i = γ i0} ↦ ρ i.1) := by
    apply lemmaR
    · intro i; exact hρpos i.1
    · intro i; exact ⟨d, hd, q i.1, hρd i.1⟩
    · intro i j hij b hb
      apply hcon i.1 j.1 (fun h ↦ hij (Subtype.ext h)) b
      rw [hxρ i.1, hxρ j.1, i.2, j.2, mul_div_mul_right _ _ (hprodpos i0).ne', hb]
  have h2' : ∑ i ∈ Finset.univ.filter (fun i ↦ γ i = γ i0), (a i : ℝ) * ρ i = 0 := by
    have := hc0 (γ i0) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    have h2 := congrArg (algebraMap (IntermediateField.adjoin ℚ (Set.range ρ)) ℝ) this
    simp only [c, map_sum, map_mul, map_zero, hρK] at h2
    simpa using h2
  have hsum : ∑ i : {i // γ i = γ i0}, a i.1 • ρ i.1 = 0 := by
    rw [Finset.sum_subtype (p := fun i ↦ γ i = γ i0) (F := inferInstance)
      (Finset.univ.filter (fun i ↦ γ i = γ i0)) (fun x ↦ by simp) (fun i ↦ (a i : ℝ) * ρ i)] at h2'
    simpa [Rat.smul_def] using h2'
  have := (Fintype.linearIndependent_iff.mp hlin) (fun i ↦ a i.1) hsum ⟨i0, rfl⟩
  exact ha i0 this

/-- Lemma T with equality: the decomposition `(P^α)^d = q · R^γ`. -/
theorem lemmaT'_decomp {n : ℕ} (Pt : Fin (n + 1) → ℝ) (hP : ∀ i, 0 < Pt i) (lam : ℕ)
    (hlam : Module.rank ℤ (AddSubgroup.closure
      {v : Fin (n + 1) → ℤ | ∃ q : ℚ, (∏ i, Pt i ^ (v i : ℝ)) = q}) = lam)
    (htr : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range Pt)) = (n + 1 - lam : ℕ)) :
    ∃ (κ : Type) (_ : Fintype κ) (R : κ → ℝ), (∀ j, 0 < R j) ∧ AlgebraicIndependent ℚ R ∧
      ∀ α : Fin (n + 1) → ℤ, ∃ d : ℕ, 0 < d ∧ ∃ q : ℚ, ∃ γ : κ → ℤ,
        pw Pt α ^ d = q * ∏ j, R j ^ γ j := by
  classical
  set Λ := AddSubgroup.closure {v : Fin (n + 1) → ℤ | ∃ q : ℚ, (∏ i, Pt i ^ (v i : ℝ)) = q} with hΛ
  set N : Submodule ℤ (Fin (n + 1) → ℤ) := Λ.toIntSubmodule with hN
  let f : N ≃+ Λ :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩, left_inv := fun _ ↦ rfl,
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  have hrankN : Module.rank ℤ N = lam := by
    rw [← hlam]; exact f.toIntLinearEquiv.rank_eq
  let bN := Module.Free.chooseBasis ℤ N
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ N) = lam := by
    have := Module.Free.rank_eq_card_chooseBasisIndex ℤ N
    rw [hrankN, Cardinal.mk_fintype] at this
    exact_mod_cast this.symm
  set K := IntermediateField.adjoin ℚ (Set.range Pt)
  obtain ⟨u, hu, hb⟩ := basis_self (Set.range Pt)
  have hex : ∀ w : u, ∃ i, Pt i = ((w : K) : ℝ) := fun w ↦ hu w.2
  let g : u → Fin (n + 1) := fun w ↦ Classical.choose (hex w)
  have hg : ∀ w, Pt (g w) = ((w : K) : ℝ) := fun w ↦ Classical.choose_spec (hex w)
  have hginj : Function.Injective g := by
    intro w w' h
    have := congrArg Pt h
    rw [hg, hg] at this
    exact Subtype.ext (Subtype.ext this)
  set S := Set.range g
  let e := Equiv.ofInjective g hginj
  have hindS : AlgebraicIndependent ℚ (fun i : S ↦ Pt i) := by
    have h1 : AlgebraicIndependent ℚ (K.val ∘ (Subtype.val : u → K)) := hb.1.map' K.val.injective
    have h2 := h1.comp e.symm e.symm.injective
    convert h2 using 1
    funext i
    change Pt i = (((e.symm i : u) : K) : ℝ)
    rw [← hg]
    congr 1
    exact (Equiv.apply_ofInjective_symm hginj i).symm
  have htr' : Algebra.trdeg ℚ K = Fintype.card S := by
    rw [← hb.cardinalMk_eq_trdeg, Cardinal.mk_congr e, Cardinal.mk_fintype]
  have hcardS : Fintype.card S = n + 1 - lam := by
    have := htr'.symm.trans htr
    exact_mod_cast this
  have h1 : LinearIndependent ℤ (N.subtype ∘ bN) :=
    bN.linearIndependent.map' N.subtype (Submodule.ker_subtype _)
  have hlamle : lam ≤ n + 1 := by
    have := h1.fintype_card_le_finrank
    rw [Module.finrank_fin_fun, hcard] at this
    exact this
  have h2 : LinearIndependent ℤ
      (fun i : S ↦ (Pi.single (i : Fin (n + 1)) 1 : Fin (n + 1) → ℤ)) := by
    have := (Pi.basisFun ℤ (Fin (n + 1))).linearIndependent.comp ((↑) : S → Fin (n + 1))
      Subtype.val_injective
    convert this using 1 <;> first | exact Subsingleton.elim _ _ | (funext i; simp)
  have hdisj : Disjoint (Submodule.span ℤ (Set.range (N.subtype ∘ bN)))
      (Submodule.span ℤ (Set.range
        (fun i : S ↦ (Pi.single (i : Fin (n + 1)) 1 : Fin (n + 1) → ℤ)))) := by
    rw [Submodule.disjoint_def]
    intro x hx1 hx2
    have hxS : ∀ i ∉ S, x i = 0 := by
      clear hx1
      induction hx2 using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨j, rfl⟩ := hy
        intro i hi
        have : (j : Fin (n + 1)) ≠ i := fun h ↦ hi (h ▸ j.2)
        simp [this.symm]
      | zero => intro i _; rfl
      | add y z _ _ hy hz => intro i hi; simp [hy i hi, hz i hi]
      | smul c y _ hy => intro i hi; simp [hy i hi]
    have hxN : x ∈ N := by
      refine (Submodule.span_le.mpr ?_) hx1
      rintro _ ⟨j, rfl⟩
      exact (bN j).2
    have hxΛ : x ∈ Λ := hxN
    obtain ⟨q, hq⟩ := prod_rpow_of_mem_closure Pt hP hxΛ
    exact eq_zero_of_indep_of_rat Pt hP S hindS hxS hq
  have hli := h1.sum_type h2 hdisj
  have hcard2 : Fintype.card (Module.Free.ChooseBasisIndex ℤ N ⊕ S) = n + 1 := by
    rw [Fintype.card_sum, hcard, hcardS]; omega
  refine ⟨S, inferInstance, fun j ↦ Pt j, fun j ↦ hP j, hindS, fun α ↦ ?_⟩
  obtain ⟨d, hd0, c, hc⟩ := exists_smul_mem_span _ hli hcard2 α
  have hkey : ∀ (d : ℤ) (c : Module.Free.ChooseBasisIndex ℤ N ⊕ S → ℤ),
      d • α = ∑ k, c k • Sum.elim (N.subtype ∘ bN)
        (fun i : S ↦ (Pi.single (i : Fin (n + 1)) 1 : Fin (n + 1) → ℤ)) k →
      ∃ q : ℚ, pw Pt α ^ d = q * ∏ j : S, Pt j ^ c (Sum.inr j) := by
    intro d c hc
    rw [← pw_zsmul Pt hP, hc, Fintype.sum_sum_type, pw_add Pt hP]
    have hw : (∑ k, c (Sum.inl k) • Sum.elim (N.subtype ∘ bN)
        (fun i : S ↦ (Pi.single (i : Fin (n + 1)) 1 : Fin (n + 1) → ℤ)) (Sum.inl k)) ∈ Λ := by
      refine AddSubgroup.sum_mem _ fun k _ ↦ AddSubgroup.zsmul_mem _ ?_ _
      exact (bN k).2
    obtain ⟨q, hq⟩ := prod_rpow_of_mem_closure Pt hP hw
    refine ⟨q, ?_⟩
    rw [show pw Pt _ = _ from hq, pw_sum Pt hP]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [Sum.elim_inr]
    rw [pw_zsmul Pt hP, pw_single]
  rcases lt_or_gt_of_ne hd0 with hneg | hpos
  · obtain ⟨q, hq⟩ := hkey (-d) (fun k ↦ -c k) (by
      rw [neg_smul, hc, ← Finset.sum_neg_distrib]; simp [neg_smul])
    refine ⟨(-d).toNat, by omega, q, fun j ↦ -c (Sum.inr j), ?_⟩
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), hq]
  · obtain ⟨q, hq⟩ := hkey d c hc
    refine ⟨d.toNat, by omega, q, fun j ↦ c (Sum.inr j), ?_⟩
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), hq]

/-- Lemma T (2) (Lemma 14.29; no SC): if `trdeg ℚ(P) = n + 1 - λ`, a non-trivial
rational relation between values `P^(α_i)` forces two of them to have a rational ratio. -/
theorem lemmaT'_two {n : ℕ} (Pt : Fin (n + 1) → ℝ) (hP : ∀ i, 0 < Pt i) (lam : ℕ)
    (hlam : Module.rank ℤ (AddSubgroup.closure
      {v : Fin (n + 1) → ℤ | ∃ q : ℚ, (∏ i, Pt i ^ (v i : ℝ)) = q}) = lam)
    (htr : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range Pt)) = (n + 1 - lam : ℕ))
    {s : ℕ} (hs : 0 < s) (a : Fin s → ℚ) (ha : ∀ i, a i ≠ 0) (α : Fin s → Fin (n + 1) → ℤ)
    (hrel : ∑ i, a i * pw Pt (α i) = 0) :
    ∃ i j, i ≠ j ∧ ∃ c : ℚ, pw Pt (α i) / pw Pt (α j) = c := by
  classical
  obtain ⟨κ, hκ, R, hR, hind, hdec⟩ := lemmaT'_decomp Pt hP lam hlam htr
  choose d hd q γ hdq using fun i ↦ hdec (α i)
  have hD0 : 0 < ∏ i, d i := Finset.prod_pos fun i _ ↦ hd i
  have hDe : ∀ i, ∏ k, d k = d i * ∏ k ∈ Finset.univ.erase i, d k :=
    fun i ↦ (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  haveI : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  refine exists_rat_ratio_of_rel (fun i ↦ pw Pt (α i)) (fun i ↦ pw_pos Pt hP _) R hR hind _ hD0
    (fun i ↦ q i ^ (∏ k ∈ Finset.univ.erase i, d k))
    (fun i j ↦ ((∏ k ∈ Finset.univ.erase i, d k : ℕ) : ℤ) * γ i j) ?_ a ha hrel
  intro i
  show pw Pt (α i) ^ (∏ k, d k) = _
  rw [hDe i, pow_mul, hdq i, mul_pow, ← Finset.prod_pow]
  push_cast
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← zpow_natCast, ← zpow_mul, mul_comm]
  push_cast; ring_nf

/-! ## A counterexample to `corollaryA` as literally stated (constant `G`) -/

theorem vars_P_two : (P (1 + 1)).vars = ∅ := by
  rw [P_add, P_one]
  exact Finset.subset_empty.mp ((vars_add_subset _ _).trans (by simp))

theorem isWorldOf'_two_start : IsPure.IsWorldOf' (1 + 1) World.start := by
  refine ⟨fun j hj _ ↦ by simp [vars_P_two] at hj, fun W' _ ↦ ?_⟩
  intro l hl; simp [World.start] at hl

theorem isPure_two : IsPure (1 + 1) := by
  rintro l ⟨W, hW, hl⟩
  have := hW.2 World.start isWorldOf'_two_start.1 hl
  simp [World.start] at this

/-- With `G = 1 + 1` (pure, constant), `q = 3`, `r = √3 > θ`: `r^(G(r)) = 3`, but `r = t_0` is algebraic,
so the conclusion of `corollaryA` fails for the world `start` of `G`. -/
theorem corollaryA_counterexample : ∃ (G : NatFun) (q : ℕ) (r : ℝ), IsPure G ∧ q.Prime ∧
    Real.exp (Real.exp (-1)) < r ∧ r ^ value G r = q ∧
    ∃ W, IsPure.IsWorldOf' G W ∧ ¬ World.NoPureRelation W r := by
  have hr0 : (0:ℝ) < Real.sqrt 3 := by positivity
  refine ⟨1 + 1, 3, Real.sqrt 3, isPure_two, Nat.prime_three, ?_, ?_, World.start,
    isWorldOf'_two_start, ?_⟩
  · have h1 : Real.exp (-1) < 1/2 := by
      rw [Real.exp_neg]
      have := Real.exp_one_gt_d9
      rw [inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith
    have h2 : Real.exp (1/2) < Real.sqrt 3 := by
      rw [Real.lt_sqrt (Real.exp_pos _).le, ← Real.exp_nat_mul]
      have := Real.exp_one_lt_d9
      norm_num; linarith
    exact (Real.exp_lt_exp.mpr h1).trans h2
  · rw [value_add _ _ hr0, value_one' hr0]
    norm_num
  · intro h
    have hmem : (Sum.inl 0 : GVar) ∈ World.start.genVars ∧ (Sum.inl 0 : GVar).isLeft :=
      ⟨Or.inl (Or.inl rfl), rfl⟩
    have ht := h.transcendental ⟨Sum.inl 0, hmem⟩
    simp only [genVal, tau_zero hr0] at ht
    apply ht
    refine ⟨Polynomial.X ^ 2 - Polynomial.C 3, ?_, ?_⟩
    · intro h; have := congrArg (fun p => Polynomial.coeff p 0) h; simp at this
    · simp


/-! ## Helpers for Lemma ADM -/

/-- `θ = e^(1/e) > 1`, so every `r > θ` satisfies `r > 1`. -/
theorem one_lt_of_gt_theta {r : ℝ} (hrθ : Real.exp (Real.exp (-1)) < r) : 1 < r :=
  lt_trans (Real.one_lt_exp_iff.mpr (Real.exp_pos _)) hrθ

/-- `θ < 2`. -/
theorem theta_lt_two : Real.exp (Real.exp (-1)) < 2 := by
  have h1 : Real.exp (-1) < 1/2 := by
    rw [Real.exp_neg]
    have := Real.exp_one_gt_d9
    rw [inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith
  have h2 : Real.exp (1/2) < 2 := by
    have h3 : Real.exp (1/2) * Real.exp (1/2) = Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have := Real.exp_one_lt_d9
    nlinarith [Real.exp_pos (1/2)]
  exact (Real.exp_lt_exp.mpr h1).trans h2

/-- Lemma 14.26 (a): `m < r^m` for `r > θ`, `m > 0`. -/
theorem lemma0_a {r : ℝ} (hrθ : Real.exp (Real.exp (-1)) < r) {m : ℝ} (hm : 0 < m) : m < r ^ m := by
  have hr0 : 0 < r := lt_trans (Real.exp_pos _) hrθ
  have h1 : Real.log m ≤ m * Real.exp (-1) := by
    have := Real.log_le_sub_one_of_pos (show 0 < m * Real.exp (-1) by positivity)
    rw [Real.log_mul hm.ne' (Real.exp_pos _).ne', Real.log_exp] at this
    linarith
  have h2 : Real.exp (-1) < Real.log r := by
    rw [Real.lt_log_iff_exp_lt hr0]; exact hrθ
  rw [← Real.log_lt_log_iff hm (Real.rpow_pos_of_pos hr0 m), Real.log_rpow hr0]
  nlinarith

/-- Lemma 14.26 (a), prime bases: `m < p^m` for `p ≥ 2`. -/
theorem lemma0_a_prime {p : ℝ} (hp : 2 ≤ p) {m : ℝ} (hm : 0 < m) : m < p ^ m :=
  lemma0_a (lt_of_lt_of_le theta_lt_two hp) hm

/-- Lemma 14.26 (c): `G(r) < q`. -/
theorem lemma0_d {G : NatFun} {q : ℕ} {r : ℝ} (hrθ : Real.exp (Real.exp (-1)) < r)
    (hcross : r ^ value G r = q) : value G r < q := by
  have hr0 : 0 < r := lt_trans (Real.exp_pos _) hrθ
  rw [← hcross]; exact lemma0_a hrθ (value_pos G hr0)

theorem evalAt_expo_pos (l : ℕ) {r : ℝ} (hr : 0 < r) : 0 < evalAt (expo l) r := by
  obtain ⟨m, -, hm⟩ := isExpMonomial_expo l
  rw [hm, evalAt, aeval_monomial, map_one, one_mul]
  exact Finset.prod_pos fun i _ ↦ pow_pos (tau_pos i hr) _

/-- Lemma 14.26 (a): for a pure variable `X_l`, `q_l(t) < t_l`. -/
theorem lemma0_b {r : ℝ} (hrθ : Real.exp (Real.exp (-1)) < r) {l : ℕ} (hl : 1 ≤ l)
    (hpure : base l = X 0 ∨ ∃ p : ℕ, p.Prime ∧ base l = C (p : ℤ)) :
    evalAt (expo l) r < tau l r := by
  have hr0 : 0 < r := lt_trans (Real.exp_pos _) hrθ
  rw [tau_rec hl hr0]
  rcases hpure with hb | ⟨p, hp, hb⟩
  · rw [hb, show evalAt (X 0 : MvPolynomial ℕ ℤ) r = r by simp [evalAt, tau_zero hr0]]
    exact lemma0_a hrθ (evalAt_expo_pos l hr0)
  · rw [hb, show evalAt (C (p : ℤ) : MvPolynomial ℕ ℤ) r = p by simp [evalAt]]
    exact lemma0_a_prime (by exact_mod_cast hp.two_le) (evalAt_expo_pos l hr0)

/-- d.3.4: at a crossing `r^(G(r)) = q` with `r > θ`, any exponent `x ≤ G(r)` gives `r^x ≤ q`. -/
theorem rpow_le_prime_of_le {G : NatFun} {q : ℕ} {r : ℝ}
    (hrθ : Real.exp (Real.exp (-1)) < r) (hcross : r ^ value G r = q) {x : ℝ}
    (hx : x ≤ value G r) : r ^ x ≤ q := by
  rw [← hcross]
  exact Real.rpow_le_rpow_of_exponent_le (one_lt_of_gt_theta hrθ).le hx

/-- Reduction of the base-`q` case of Lemma ADM: it suffices to prove `q ≤ e(r)`, since `q* ≤ q`. -/
theorem lemmaADM_of_prime_le {G : NatFun} {q : ℕ} {r : ℝ}
    (hrθ : Real.exp (Real.exp (-1)) < r) (hcross : r ^ value G r = q)
    (mstar : MvPolynomial ℕ ℤ) (hmG : evalAt mstar r ≤ value G r) (e : NatFun)
    (he : (q : ℝ) ≤ value e r) : r ^ evalAt mstar r ≤ value e r :=
  (rpow_le_prime_of_le hrθ hcross hmG).trans he

/-- [MS] Thm 1.1 (atoms): every monomial of `P(f)` is `P(b)` for a natural function `b`. -/
theorem exists_atom_of_mem_support (f : NatFun) {m : ℕ →₀ ℕ} (hm : m ∈ (P f).support) :
    ∃ b : NatFun, P b = monomial m 1 := by
  classical
  obtain ⟨s, hs, hsf⟩ := Natfunbasis.exists_basisSum f
  have h := Natfunbasis.NormalForm.BasisSumFacts.nf_value_eq_monomialSums
    Natfunbasis.Main.faithfulNormalFormPackage.toNormalFormPackage s hs
  rw [hsf] at h
  change P f = _ at h
  rw [mem_support_iff, h, Natfunbasis.NormalPolynomial.coeff_monomialSum] at hm
  have hmem : m ∈ ((Natfunbasis.NormalForm.BasisSumFacts.basisTerms s hs).map
      (Natfunbasis.NormalForm.basisExponent
        Natfunbasis.Main.faithfulNormalFormPackage.toNormalFormPackage)) := by
    have := Multiset.count_pos.mp (Nat.pos_of_ne_zero hm)
    exact Multiset.mem_coe.mp this
  obtain ⟨b, -, rfl⟩ := List.mem_map.mp hmem
  exact ⟨b.1, Natfunbasis.NormalForm.nf_basisExponent _ b⟩

/-- Natural functions are `≥ 1` at `r > 1`. -/
theorem one_le_value_of_one_lt (f : NatFun) {r : ℝ} (hr : 1 < r) : 1 ≤ value f r := by
  by_cases h : f = 1
  · rw [h, value_one' (by linarith)]
  · exact (one_lt_value_of_ne_one h hr).le

/-- Atoms are `≥ 1` at `r > 1`: every monomial of `P(f)` has value `≥ 1`. -/
theorem one_le_evalAt_monomial_of_mem_support (f : NatFun) {m : ℕ →₀ ℕ} (hm : m ∈ (P f).support)
    {r : ℝ} (hr : 1 < r) : 1 ≤ evalAt (monomial m (1 : ℕ)) r := by
  obtain ⟨b, hb⟩ := exists_atom_of_mem_support f hm
  rw [← hb, ← value_eq_evalAt b (by linarith)]
  exact one_le_value_of_one_lt b hr

/-- One term of `P(e)(t)` is at most `e(r)`. -/
theorem coeff_mul_evalAt_le_value (e : NatFun) {m0 : ℕ →₀ ℕ} (hm0 : m0 ∈ (P e).support) {r : ℝ}
    (hr : 1 < r) :
    ((coeff m0 (P e) : ℕ) : ℝ) * evalAt (monomial m0 (1 : ℕ)) r ≤ value e r := by
  classical
  rw [value_eq_evalAt e (by linarith)]
  have hsum : evalAt (P e) r = ∑ m ∈ (P e).support,
      ((coeff m (P e) : ℕ) : ℝ) * evalAt (monomial m (1 : ℕ)) r := by
    conv_lhs => rw [(P e).as_sum]
    unfold evalAt
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [aeval_monomial, aeval_monomial]
    simp
  rw [hsum]
  have hterm : ∀ m ∈ (P e).support,
      0 ≤ ((coeff m (P e) : ℕ) : ℝ) * evalAt (monomial m (1 : ℕ)) r :=
    fun m hm ↦ mul_nonneg (Nat.cast_nonneg _)
      (le_trans zero_le_one (one_le_evalAt_monomial_of_mem_support e hm hr))
  exact Finset.single_le_sum hterm hm0

/-- d.1.3: `e(r) ≥ μ(t)` for every monomial `μ` of `P(e)`. -/
theorem evalAt_monomial_le_value (e : NatFun) {m0 : ℕ →₀ ℕ} (hm0 : m0 ∈ (P e).support) {r : ℝ}
    (hr : 1 < r) : evalAt (monomial m0 (1 : ℕ)) r ≤ value e r := by
  refine le_trans ?_ (coeff_mul_evalAt_le_value e hm0 hr)
  have h1 := one_le_evalAt_monomial_of_mem_support e hm0 hr
  have hc : (1 : ℝ) ≤ ((coeff m0 (P e) : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mem_support_iff.mp hm0)
  nlinarith

/-- d.3.2: if `q` divides every coefficient of `P(e)`, then `e(r) ≥ q` at `r > 1`. -/
theorem le_value_of_dvd_coeff (e : NatFun) {q : ℕ} (hdvd : ∀ m, q ∣ coeff m (P e)) {r : ℝ}
    (hr : 1 < r) : (q : ℝ) ≤ value e r := by
  have hne : (P e).support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (by rw [Ne, MvPolynomial.support_eq_empty]; exact P_ne_zero e)
  obtain ⟨m0, hm0⟩ := hne
  refine le_trans ?_ (coeff_mul_evalAt_le_value e hm0 hr)
  have hc : q ≤ coeff m0 (P e) :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero (mem_support_iff.mp hm0)) (hdvd m0)
  have h1 := one_le_evalAt_monomial_of_mem_support e hm0 hr
  have hc' : (q : ℝ) ≤ ((coeff m0 (P e) : ℕ) : ℝ) := by exact_mod_cast hc
  nlinarith

/-- A constant factor `q` of `P(e)` in `ℤ[X]` divides every coefficient. -/
theorem dvd_coeff_of_C_dvd (e : NatFun) {q : ℕ}
    (h : C (q : ℤ) ∣ map (Nat.castRingHom ℤ) (P e)) : ∀ m, q ∣ coeff m (P e) := by
  intro m
  have := (MvPolynomial.C_dvd_iff_dvd_coeff _ _).mp h m
  rw [coeff_map, eq_natCast] at this
  exact Int.natCast_dvd_natCast.mp this

/-- d.3.2: if `q` is a factor of `P(e)` in `ℤ[X]`, then `e(r) ≥ q`. -/
theorem le_value_of_C_dvd (e : NatFun) {q : ℕ} (h : C (q : ℤ) ∣ map (Nat.castRingHom ℤ) (P e))
    {r : ℝ} (hr : 1 < r) : (q : ℝ) ≤ value e r :=
  le_value_of_dvd_coeff e (dvd_coeff_of_C_dvd e h) hr

/-- d.3.3: for `b ≥ θ` and `s > 0`, `b^s ≥ s`. -/
theorem le_rpow_self_of_theta_le {b : ℝ} (hb : Real.exp (Real.exp (-1)) ≤ b) {s : ℝ} (hs : 0 < s) :
    s ≤ b ^ s := by
  have h1 : Real.log s ≤ s * Real.exp (-1) := by
    have := Real.log_le_sub_one_of_pos (show 0 < s * Real.exp (-1) by positivity)
    rw [Real.log_mul hs.ne' (Real.exp_pos _).ne', Real.log_exp] at this
    linarith
  have h2 : s ≤ Real.exp (Real.exp (-1)) ^ s := by
    rw [← Real.exp_mul]
    calc s = Real.exp (Real.log s) := (Real.exp_log hs).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  exact h2.trans (Real.rpow_le_rpow (Real.exp_pos _).le hb hs.le)

/-- d.1.1: a sum is at least each summand. -/
theorem value_le_value_add_left (f g : NatFun) {r : ℝ} (hr : 0 < r) : value f r ≤ value (f + g) r := by
  rw [value_add _ _ hr]; linarith [value_pos g hr]

theorem value_le_value_add_right (f g : NatFun) {r : ℝ} (hr : 0 < r) : value g r ≤ value (f + g) r := by
  rw [value_add _ _ hr]; linarith [value_pos f hr]

/-- d.1.1: at `r > 1` a product is at least each factor. -/
theorem value_le_value_mul_left (f g : NatFun) {r : ℝ} (hr : 1 < r) : value f r ≤ value (f * g) r := by
  rw [value_mul _ _ (by linarith)]
  have := one_le_value_of_one_lt g hr
  have := value_pos f (by linarith : (0:ℝ) < r)
  nlinarith

theorem value_le_value_mul_right (f g : NatFun) {r : ℝ} (hr : 1 < r) : value g r ≤ value (f * g) r := by
  rw [mul_comm]; exact value_le_value_mul_left g f hr

/-- d.3.1: at `r > 1`, `e₁^e₂ ≥ e₁`. -/
theorem value_le_value_pow_left (f g : NatFun) {r : ℝ} (hr : 1 < r) : value f r ≤ value (f ^ g) r := by
  rw [value_pow _ _ (by linarith)]
  have h1 := one_le_value_of_one_lt f hr
  have h2 := one_le_value_of_one_lt g hr
  calc value f r = value f r ^ (1:ℝ) := (Real.rpow_one _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h1 h2

/-- d.3.3: for `e₁ ≠ 1` and `r > θ`, `e₁^e₂ ≥ e₂`. -/
theorem value_le_value_pow_right {f : NatFun} (hf : f ≠ 1) (g : NatFun) {r : ℝ}
    (hrθ : Real.exp (Real.exp (-1)) < r) : value g r ≤ value (f ^ g) r := by
  have hr := one_lt_of_gt_theta hrθ
  rw [value_pow _ _ (by linarith)]
  have h1 := le_value_of_ne_one hf hr
  have hθ : Real.exp (Real.exp (-1)) ≤ value f r :=
    le_trans (le_min theta_lt_two.le hrθ.le) h1
  exact le_rpow_self_of_theta_le hθ (value_pos g (by linarith))

/-- d.1.3: from `e₁(r) ≥ r^a` and `e₂(r) ≥ b`, `(e₁^e₂)(r) ≥ r^(a b)`. -/
theorem rpow_mul_le_value_pow {e₁ e₂ : NatFun} {r a b : ℝ} (hr : 1 < r) (hb : 0 ≤ b)
    (h₁ : r ^ a ≤ value e₁ r) (h₂ : b ≤ value e₂ r) : r ^ (a * b) ≤ value (e₁ ^ e₂) r := by
  rw [value_pow _ _ (by linarith), Real.rpow_mul (by linarith)]
  have h1 := one_le_value_of_one_lt e₁ hr
  calc (r ^ a) ^ b ≤ value e₁ r ^ b :=
        Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) h₁ hb
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h1 h₂

/-- Lemma ADM, case `π = q` (d.3.2 + d.3.4): if `q` is a factor of `P(e₁)` then `(e₁^e₂)(r) ≥ q*`. -/
theorem lemmaADM_pow_of_C_dvd {G : NatFun} {q : ℕ} {r : ℝ}
    (hrθ : Real.exp (Real.exp (-1)) < r) (hcross : r ^ value G r = q)
    (mstar : MvPolynomial ℕ ℤ) (hmG : evalAt mstar r ≤ value G r) (e₁ e₂ : NatFun)
    (h : C (q : ℤ) ∣ map (Nat.castRingHom ℤ) (P e₁)) :
    r ^ evalAt mstar r ≤ value (e₁ ^ e₂) r := by
  have hr := one_lt_of_gt_theta hrθ
  exact lemmaADM_of_prime_le hrθ hcross mstar hmG _
    ((le_value_of_C_dvd e₁ h hr).trans (value_le_value_pow_left e₁ e₂ hr))

/-! ### Worlds of sums and products -/

theorem vars_add_nat {σ : Type*} [DecidableEq σ] (p q : MvPolynomial σ ℕ) :
    (p + q).vars = p.vars ∪ q.vars := by
  ext i
  simp only [mem_vars, Finset.mem_union, mem_support_iff, coeff_add, ne_eq, Nat.add_eq_zero_iff,
    not_and_or]
  constructor
  · rintro ⟨d, hd | hd, hi⟩
    · exact Or.inl ⟨d, hd, hi⟩
    · exact Or.inr ⟨d, hd, hi⟩
  · rintro (⟨d, hd, hi⟩ | ⟨d, hd, hi⟩)
    · exact ⟨d, Or.inl hd, hi⟩
    · exact ⟨d, Or.inr hd, hi⟩

/-- Positive coefficients: no cancellation in sums. -/
theorem vars_P_add (f g : NatFun) : (P (f + g)).vars = (P f).vars ∪ (P g).vars := by
  classical
  rw [P_add]; convert vars_add_nat (P f) (P g)

/-- No zero divisors in `ℕ[X]`: the variables of a product. -/
theorem vars_P_mul (f g : NatFun) : (P (f * g)).vars = (P f).vars ∪ (P g).vars := by
  classical
  rw [P_mul]
  simp only [vars_def]
  rw [degrees_mul_eq (P_ne_zero f) (P_ne_zero g), Multiset.toFinset_add]

/-- The world with a given closed set of indices and the minimal set of bases (as
`TheoremE.mkWorld`, which is not imported here). -/
def pcMkWorld (L : Finset ℕ) (hpos : ∀ l ∈ L, 1 ≤ l)
    (hcl : ∀ l ∈ L, ∀ j ∈ (base l).vars ∪ (expo l).vars, j ≠ 0 → j ∈ L) : World where
  L := L
  R := insert (X 0) (L.image base)
  L_pos := hpos
  closed := hcl
  X0_mem := Finset.mem_insert_self _ _
  base_mem := fun _ hl => Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hl)
  R_isBase := by
    intro ρ hρ
    rcases Finset.mem_insert.mp hρ with rfl | hρ
    · exact Or.inl rfl
    · obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hρ
      exact isBase_base l
  R_vars := by
    intro ρ hρ j hj hj0
    rcases Finset.mem_insert.mp hρ with rfl | hρ
    · rw [vars_X] at hj
      exact absurd (Finset.mem_singleton.mp hj) hj0
    · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hρ
      exact hcl l hl j (Finset.mem_union_left _ hj) hj0

open Classical in
/-- The closure of a finite set of indices (as `TheoremE.cl`). -/
def pcCl (S : Finset ℕ) : Finset ℕ :=
  (Finset.range (S.sup id + 1)).filter
    (fun l => 1 ≤ l ∧ ∀ W' : World, (∀ j ∈ S, j ≠ 0 → j ∈ W'.L) → l ∈ W'.L)

theorem mem_pcCl {S : Finset ℕ} {l : ℕ} :
    l ∈ pcCl S ↔ l < S.sup id + 1 ∧ 1 ≤ l ∧ ∀ W' : World, (∀ j ∈ S, j ≠ 0 → j ∈ W'.L) → l ∈ W'.L := by
  classical
  simp [pcCl]

theorem pcCl_closed (S : Finset ℕ) :
    ∀ l ∈ pcCl S, ∀ j ∈ (base l).vars ∪ (expo l).vars, j ≠ 0 → j ∈ pcCl S := by
  intro l hl j hj hj0
  obtain ⟨h1, h2, h3⟩ := mem_pcCl.1 hl
  have hjl : j < l := by
    rcases Finset.mem_union.1 hj with hj | hj
    · exact vars_base_lt h2 hj
    · exact vars_expo_lt h2 hj
  exact mem_pcCl.2 ⟨by omega, by omega, fun W' hW' => W'.closed l (h3 W' hW') j hj hj0⟩

theorem subset_pcCl (S : Finset ℕ) : ∀ j ∈ S, j ≠ 0 → j ∈ pcCl S := by
  intro j hj hj0
  refine mem_pcCl.2 ⟨?_, by omega, fun W' hW' => hW' j hj hj0⟩
  have := Finset.le_sup (f := id) hj
  simp at this; omega

/-- Every natural function has a world in the sense of `IsPure.IsWorldOf'`. -/
theorem exists_isWorldOf' (h : NatFun) : ∃ W, IsPure.IsWorldOf' h W :=
  ⟨pcMkWorld (pcCl (P h).vars) (fun _ hl => (mem_pcCl.1 hl).2.1) (pcCl_closed _),
    subset_pcCl _, fun W' hW' _ hl => (mem_pcCl.1 hl).2.2 W' hW'⟩

/-- The `L` of a world of `h` is determined by `h`. -/
theorem isWorldOf'_L_unique {h : NatFun} {W W' : World} (hW : IsPure.IsWorldOf' h W)
    (hW' : IsPure.IsWorldOf' h W') : W.L = W'.L :=
  Finset.Subset.antisymm (hW.2 W' hW'.1) (hW'.2 W hW.1)

/-- The union of two worlds. -/
def World.union (A B : World) : World where
  L := A.L ∪ B.L
  R := A.R ∪ B.R
  L_pos l hl := by
    rcases Finset.mem_union.mp hl with h | h
    · exact A.L_pos l h
    · exact B.L_pos l h
  closed l hl j hj hj0 := by
    rcases Finset.mem_union.mp hl with h | h
    · exact Finset.mem_union_left _ (A.closed l h j hj hj0)
    · exact Finset.mem_union_right _ (B.closed l h j hj hj0)
  X0_mem := Finset.mem_union_left _ A.X0_mem
  base_mem l hl := by
    rcases Finset.mem_union.mp hl with h | h
    · exact Finset.mem_union_left _ (A.base_mem l h)
    · exact Finset.mem_union_right _ (B.base_mem l h)
  R_isBase ρ hρ := by
    rcases Finset.mem_union.mp hρ with h | h
    · exact A.R_isBase ρ h
    · exact B.R_isBase ρ h
  R_vars ρ hρ j hj hj0 := by
    rcases Finset.mem_union.mp hρ with h | h
    · exact Finset.mem_union_left _ (A.R_vars ρ h j hj hj0)
    · exact Finset.mem_union_right _ (B.R_vars ρ h j hj hj0)

/-- c.1: the closure of a union is the union of the closures. -/
theorem isWorldOf'_L_of_vars_union {e f g : NatFun} (hv : (P e).vars = (P f).vars ∪ (P g).vars)
    {W Wf Wg : World} (hW : IsPure.IsWorldOf' e W) (hWf : IsPure.IsWorldOf' f Wf)
    (hWg : IsPure.IsWorldOf' g Wg) : W.L = Wf.L ∪ Wg.L := by
  apply Finset.Subset.antisymm
  · refine hW.2 (World.union Wf Wg) fun j hj hj0 ↦ ?_
    rw [hv] at hj
    rcases Finset.mem_union.mp hj with h | h
    · exact Finset.mem_union_left _ (hWf.1 j h hj0)
    · exact Finset.mem_union_right _ (hWg.1 j h hj0)
  · refine Finset.union_subset (hWf.2 W fun j hj hj0 ↦ hW.1 j ?_ hj0)
      (hWg.2 W fun j hj hj0 ↦ hW.1 j ?_ hj0)
    · rw [hv]; exact Finset.mem_union_left _ hj
    · rw [hv]; exact Finset.mem_union_right _ hj

theorem isWorldOf'_add_L {f g : NatFun} {W Wf Wg : World} (hW : IsPure.IsWorldOf' (f + g) W)
    (hWf : IsPure.IsWorldOf' f Wf) (hWg : IsPure.IsWorldOf' g Wg) : W.L = Wf.L ∪ Wg.L :=
  isWorldOf'_L_of_vars_union (vars_P_add f g) hW hWf hWg

theorem isWorldOf'_mul_L {f g : NatFun} {W Wf Wg : World} (hW : IsPure.IsWorldOf' (f * g) W)
    (hWf : IsPure.IsWorldOf' f Wf) (hWg : IsPure.IsWorldOf' g Wg) : W.L = Wf.L ∪ Wg.L :=
  isWorldOf'_L_of_vars_union (vars_P_mul f g) hW hWf hWg

/-! ### Worlds of powers -/

theorem pc_vars_subset_of_dvd {ρ q : MvPolynomial ℕ ℤ} (hq : q ≠ 0) (h : ρ ∣ q) :
    ρ.vars ⊆ q.vars := by
  obtain ⟨c, rfl⟩ := h
  have hρ : ρ ≠ 0 := left_ne_zero_of_mul hq
  have hc : c ≠ 0 := right_ne_zero_of_mul hq
  intro j hj
  by_contra hn
  have h1 := degreeOf_pos_of_mem hj
  have h2 := degreeOf_eq_zero_of_notMem hn
  rw [degreeOf_mul_eq hρ hc] at h2
  omega

theorem vars_normSign (π : MvPolynomial ℕ ℤ) : (normSign π).vars = π.vars := by
  unfold normSign; split_ifs
  · rfl
  · exact vars_neg π

theorem normSign_dvdP (π : MvPolynomial ℕ ℤ) : normSign π ∣ π := by
  unfold normSign; split_ifs
  · exact dvd_rfl
  · exact (neg_dvd).mpr dvd_rfl

theorem vars_map_natInt (A : MvPolynomial ℕ ℕ) : (map (algebraMap ℕ ℤ) A).vars = A.vars :=
  vars_map_of_injective _ (fun a b h ↦ by simpa using h)

theorem map_natInt_ne_zero {A : MvPolynomial ℕ ℕ} (hA : A ≠ 0) : map (algebraMap ℕ ℤ) A ≠ 0 := by
  intro h; apply hA; apply map_injective (algebraMap ℕ ℤ) (by intro a b h; simpa using h)
  rw [h, map_zero]

theorem vars_factor_subset {A : MvPolynomial ℕ ℕ} (hA : A ≠ 0) {π : MvPolynomial ℕ ℤ}
    (hπ : π ∈ UniqueFactorizationMonoid.factors (map (algebraMap ℕ ℤ) A)) : π.vars ⊆ A.vars := by
  rw [← vars_map_natInt A]
  exact pc_vars_subset_of_dvd (map_natInt_ne_zero hA) (UniqueFactorizationMonoid.dvd_of_mem_factors hπ)

theorem isBase_normSign_of_factor {A : MvPolynomial ℕ ℕ} (hA : A ≠ 0) {π : MvPolynomial ℕ ℤ}
    (hπ : π ∈ UniqueFactorizationMonoid.factors (map (algebraMap ℕ ℤ) A))
    (h : ¬ ∃ m, 1 ≤ m ∧ normSign π = X m) : IsBase (normSign π) := by
  obtain ⟨hirr, hpos⟩ := factor_props hA hπ
  by_cases h0 : normSign π = X 0
  · exact Or.inl h0
  · refine Or.inr ⟨hpos, hirr, fun h1 ↦ hirr.not_isUnit (h1 ▸ isUnit_one), fun i hi ↦ ?_⟩
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact h0 hi
    · exact h ⟨i, hi0, hi⟩

/-- d.1.2: the new index `λ(π, d)` of `Pow(A, B)` and the variables of its base and exponent. -/
theorem lam_spec {A : MvPolynomial ℕ ℕ} (hA : A ≠ 0) {π : MvPolynomial ℕ ℤ}
    (hπ : π ∈ UniqueFactorizationMonoid.factors (map (algebraMap ℕ ℤ) A)) {d : ℕ →₀ ℕ} (hd : d ≠ 0)
    (W₁ : World) (hW₁ : ∀ j ∈ A.vars, j ≠ 0 → j ∈ W₁.L) (L₂ : Finset ℕ)
    (hL₂ : ∀ j ∈ d.support, j ≠ 0 → j ∈ L₂) :
    1 ≤ lam π d ∧ ∀ j ∈ (base (lam π d)).vars ∪ (expo (lam π d)).vars, j ≠ 0 → j ∈ W₁.L ∪ L₂ := by
  classical
  have hvπ := vars_factor_subset hA hπ
  have hμ : IsExpMonomial (monomial d (1 : ℤ)) := ⟨d, hd, rfl⟩
  have hvd : (monomial d (1 : ℤ)).vars = d.support := vars_monomial one_ne_zero
  unfold lam
  split_ifs with h
  · have hm := Classical.choose_spec h
    generalize Classical.choose h = m at hm ⊢
    obtain ⟨h1, hb, he⟩ := idx_spec (isBase_base m) (isExpMonomial_expo_mul m d)
    refine ⟨h1, fun j hj hj0 ↦ ?_⟩
    rw [hb, he] at hj
    have hmA : m ∈ A.vars := by
      apply hvπ; rw [← vars_normSign, hm.2, vars_X]; exact Finset.mem_singleton_self _
    have hmL : m ∈ W₁.L := hW₁ m hmA (by omega)
    rcases Finset.mem_union.mp hj with hj | hj
    · exact Finset.mem_union_left _ (W₁.closed m hmL j (Finset.mem_union_left _ hj) hj0)
    · rcases Finset.mem_union.mp (vars_mul _ _ hj) with hj | hj
      · exact Finset.mem_union_left _ (W₁.closed m hmL j (Finset.mem_union_right _ hj) hj0)
      · rw [hvd] at hj; exact Finset.mem_union_right _ (hL₂ j hj hj0)
  · obtain ⟨h1, hb, he⟩ := idx_spec (isBase_normSign_of_factor hA hπ h) hμ
    refine ⟨h1, fun j hj hj0 ↦ ?_⟩
    rw [hb, he] at hj
    rcases Finset.mem_union.mp hj with hj | hj
    · rw [vars_normSign] at hj; exact Finset.mem_union_left _ (hW₁ j (hvπ hj) hj0)
    · rw [hvd] at hj; exact Finset.mem_union_right _ (hL₂ j hj hj0)

/-- The base of a new index: `p_m` (for `π = ±X_m`, `m ≥ 1`) or `π` itself (sign-normalised). -/
theorem lam_base_cases {A : MvPolynomial ℕ ℕ} (hA : A ≠ 0) {π : MvPolynomial ℕ ℤ}
    (hπ : π ∈ UniqueFactorizationMonoid.factors (map (algebraMap ℕ ℤ) A)) {d : ℕ →₀ ℕ} (hd : d ≠ 0) :
    (∃ m, 1 ≤ m ∧ normSign π = X m ∧ base (lam π d) = base m) ∨
      base (lam π d) = normSign π := by
  classical
  unfold lam
  split_ifs with h
  · left
    have hm := Classical.choose_spec h
    exact ⟨_, hm.1, hm.2, (idx_spec (isBase_base _) (isExpMonomial_expo_mul _ d)).2.1⟩
  · right
    exact (idx_spec (isBase_normSign_of_factor hA hπ h) ⟨d, hd, rfl⟩).2.1

/-- Base and exponent of a new index `λ(π, d)` ([MS] Def. 3.6). -/
theorem lam_cases_full {A : MvPolynomial ℕ ℕ} (hA : A ≠ 0) {π : MvPolynomial ℕ ℤ}
    (hπ : π ∈ UniqueFactorizationMonoid.factors (map (algebraMap ℕ ℤ) A)) {d : ℕ →₀ ℕ} (hd : d ≠ 0) :
    1 ≤ lam π d ∧
    ((∃ m, 1 ≤ m ∧ normSign π = X m ∧ base (lam π d) = base m ∧
        expo (lam π d) = expo m * monomial d 1) ∨
      (base (lam π d) = normSign π ∧ expo (lam π d) = monomial d 1)) := by
  classical
  unfold lam
  split_ifs with h
  · have hm := Classical.choose_spec h
    obtain ⟨h1, hb, he⟩ := idx_spec (isBase_base (Classical.choose h)) (isExpMonomial_expo_mul _ d)
    exact ⟨h1, Or.inl ⟨_, hm.1, hm.2, hb, he⟩⟩
  · obtain ⟨h1, hb, he⟩ := idx_spec (isBase_normSign_of_factor hA hπ h) ⟨d, hd, rfl⟩
    exact ⟨h1, Or.inr ⟨hb, he⟩⟩

theorem vars_multiset_prod_subset {α : Type*} (F : Multiset α) (g : α → MvPolynomial ℕ ℕ) {j : ℕ}
    (hj : j ∈ (F.map g).prod.vars) : ∃ a ∈ F, j ∈ (g a).vars := by
  classical
  induction F using Multiset.induction_on with
  | empty => simp at hj
  | cons x F ih =>
    rw [Multiset.map_cons, Multiset.prod_cons] at hj
    rcases Finset.mem_union.mp (vars_mul _ _ hj) with h | h
    · exact ⟨x, Multiset.mem_cons_self _ _, h⟩
    · obtain ⟨a, ha, h'⟩ := ih h
      exact ⟨a, Multiset.mem_cons_of_mem ha, h'⟩

open Classical in
/-- The new indices `λ(π, d)` of `Pow(A, B)`. -/
def newIdx (A B : MvPolynomial ℕ ℕ) : Finset ℕ :=
  ((UniqueFactorizationMonoid.factors (map (algebraMap ℕ ℤ) A)).toFinset ×ˢ (B.support.erase 0)).image
    (fun p ↦ lam p.1 p.2)

theorem vars_Pow_subset (A B : MvPolynomial ℕ ℕ) : (Pow A B).vars ⊆ A.vars ∪ newIdx A B := by
  classical
  intro j hj
  unfold Pow at hj
  rcases Finset.mem_union.mp (vars_mul _ _ hj) with h | h
  · exact Finset.mem_union_left _ (vars_pow _ _ h)
  · obtain ⟨π, hπ, h'⟩ := vars_multiset_prod_subset _ _ h
    obtain ⟨d, hd, h''⟩ := Finset.mem_biUnion.mp (vars_prod _ h')
    have h3 := vars_pow _ _ h''
    rw [vars_X] at h3
    rw [Finset.mem_singleton.mp h3]
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(π, d), ?_, rfl⟩)
    exact Finset.mem_product.mpr ⟨Multiset.mem_toFinset.mpr hπ, hd⟩

/-- d.1.2: the world of `e₁^e₂` lies in `L(e₁) ∪ L(e₂) ∪ {new indices λ(π, μ)}`. -/
theorem isWorldOf'_pow_subset {e₁ e₂ : NatFun} {W W₁ W₂ : World} (hW : IsPure.IsWorldOf' (e₁ ^ e₂) W)
    (hW₁ : IsPure.IsWorldOf' e₁ W₁) (hW₂ : IsPure.IsWorldOf' e₂ W₂) :
    W.L ⊆ W₁.L ∪ W₂.L ∪ newIdx (P e₁) (P e₂) := by
  classical
  have hA := P_ne_zero e₁
  have hN : ∀ l ∈ newIdx (P e₁) (P e₂), 1 ≤ l ∧
      ∀ j ∈ (base l).vars ∪ (expo l).vars, j ≠ 0 → j ∈ W₁.L ∪ W₂.L := by
    intro l hl
    obtain ⟨⟨π, d⟩, hp, rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨hπ, hd⟩ := Finset.mem_product.mp hp
    refine lam_spec hA (Multiset.mem_toFinset.mp hπ) (Finset.ne_of_mem_erase hd) W₁ hW₁.1 W₂.L ?_
    intro j hj hj0
    exact hW₂.1 j ((mem_vars j).mpr ⟨d, Finset.mem_of_mem_erase hd, hj⟩) hj0
  let L := W₁.L ∪ W₂.L ∪ newIdx (P e₁) (P e₂)
  have hpos : ∀ l ∈ L, 1 ≤ l := by
    intro l hl
    rcases Finset.mem_union.mp hl with h | h
    · rcases Finset.mem_union.mp h with h | h
      · exact W₁.L_pos l h
      · exact W₂.L_pos l h
    · exact (hN l h).1
  have hcl : ∀ l ∈ L, ∀ j ∈ (base l).vars ∪ (expo l).vars, j ≠ 0 → j ∈ L := by
    intro l hl j hj hj0
    rcases Finset.mem_union.mp hl with h | h
    · rcases Finset.mem_union.mp h with h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (W₁.closed l h j hj hj0))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (W₂.closed l h j hj hj0))
    · exact Finset.mem_union_left _ ((hN l h).2 j hj hj0)
  refine hW.2 (pcMkWorld L hpos hcl) fun j hj hj0 ↦ ?_
  rw [P_pow] at hj
  rcases Finset.mem_union.mp (vars_Pow_subset _ _ hj) with h | h
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hW₁.1 j h hj0))
  · exact Finset.mem_union_right _ h

/-! ### Lemma ADM: reduction to the power step -/

/-- The hypothesis of Lemma ADM on `e`. -/
def ADMHyp (q : ℕ) (mstar : MvPolynomial ℕ ℤ) (e : NatFun) : Prop :=
  ∃ W, IsPure.IsWorldOf' e W ∧ ((∃ l ∈ W.L, base l = C (q : ℤ)) ∨ idx (X 0) mstar ∈ W.L)

/-- d.1.1: the hypothesis of Lemma ADM passes to one of two parts covering the variables. -/
theorem admHyp_of_vars_union {q : ℕ} {mstar : MvPolynomial ℕ ℤ} {e f g : NatFun}
    (hv : (P e).vars = (P f).vars ∪ (P g).vars) (h : ADMHyp q mstar e) :
    ADMHyp q mstar f ∨ ADMHyp q mstar g := by
  obtain ⟨W, hW, hc⟩ := h
  obtain ⟨Wf, hWf⟩ := exists_isWorldOf' f
  obtain ⟨Wg, hWg⟩ := exists_isWorldOf' g
  have hL := isWorldOf'_L_of_vars_union hv hW hWf hWg
  rcases hc with ⟨l, hl, hb⟩ | hl
  · rw [hL] at hl
    rcases Finset.mem_union.mp hl with h | h
    · exact Or.inl ⟨Wf, hWf, Or.inl ⟨l, h, hb⟩⟩
    · exact Or.inr ⟨Wg, hWg, Or.inl ⟨l, h, hb⟩⟩
  · rw [hL] at hl
    rcases Finset.mem_union.mp hl with h | h
    · exact Or.inl ⟨Wf, hWf, Or.inr h⟩
    · exact Or.inr ⟨Wg, hWg, Or.inr h⟩

theorem isWorldOf'_L_empty {e : NatFun} (he : ∀ j ∈ (P e).vars, j = 0) {W : World}
    (hW : IsPure.IsWorldOf' e W) : W.L = ∅ := by
  have := hW.2 World.start (fun j hj hj0 ↦ absurd (he j hj) hj0)
  simpa [World.start] using this

theorem not_admHyp_of_vars {q : ℕ} {mstar : MvPolynomial ℕ ℤ} {e : NatFun}
    (he : ∀ j ∈ (P e).vars, j = 0) : ¬ ADMHyp q mstar e := by
  rintro ⟨W, hW, hc⟩
  rw [isWorldOf'_L_empty he hW] at hc
  simp at hc

theorem not_admHyp_one {q : ℕ} {mstar : MvPolynomial ℕ ℤ} : ¬ ADMHyp q mstar 1 :=
  not_admHyp_of_vars (by intro j hj; rw [P_one] at hj; simp at hj)

theorem not_admHyp_input {q : ℕ} {mstar : MvPolynomial ℕ ℤ} : ¬ ADMHyp q mstar input :=
  not_admHyp_of_vars (by intro j hj; rw [P_input, vars_X] at hj; simpa using hj)

/-- Induction on expressions for natural functions. -/
theorem induction_natFun (Q : NatFun → Prop) (h1 : Q 1) (hx : Q input)
    (hadd : ∀ f g, Q f → Q g → Q (f + g)) (hmul : ∀ f g, Q f → Q g → Q (f * g))
    (hpow : ∀ f g, Q f → Q g → Q (f ^ g)) (f : NatFun) : Q f := by
  have key : ∀ e : Natfunbasis.UnaryExpr, Q (Natfunbasis.NaturalFunction.ofExpr e) := by
    intro e
    induction e with
    | one => exact h1
    | var x => exact hx
    | add a b ha hb => rw [Natfunbasis.NaturalFunction.ofExpr_add]; exact hadd _ _ ha hb
    | mul a b ha hb => rw [Natfunbasis.NaturalFunction.ofExpr_mul]; exact hmul _ _ ha hb
    | pow a b ha hb => rw [Natfunbasis.NaturalFunction.ofExpr_pow]; exact hpow _ _ ha hb
  rw [← Natfunbasis.NormalForm.ofExpr_representative f]
  exact key _

/-- Lemma ADM reduces to its power step (d.1.1: sums, products, `1`, `x` handled). -/
theorem admBound_of_pow_step {q : ℕ} {mstar : MvPolynomial ℕ ℤ} {r B : ℝ} (hr : 1 < r)
    (hpow : ∀ e₁ e₂ : NatFun, (ADMHyp q mstar e₁ → B ≤ value e₁ r) →
      (ADMHyp q mstar e₂ → B ≤ value e₂ r) → ADMHyp q mstar (e₁ ^ e₂) → B ≤ value (e₁ ^ e₂) r)
    (e : NatFun) : ADMHyp q mstar e → B ≤ value e r := by
  have hr0 : 0 < r := by linarith
  refine induction_natFun (fun e ↦ ADMHyp q mstar e → B ≤ value e r)
    (fun h ↦ absurd h not_admHyp_one) (fun h ↦ absurd h not_admHyp_input) ?_ ?_ hpow e
  · intro f g hf hg h
    rcases admHyp_of_vars_union (vars_P_add f g) h with h' | h'
    · exact (hf h').trans (value_le_value_add_left f g hr0)
    · exact (hg h').trans (value_le_value_add_right f g hr0)
  · intro f g hf hg h
    rcases admHyp_of_vars_union (vars_P_mul f g) h with h' | h'
    · exact (hf h').trans (value_le_value_mul_left f g hr)
    · exact (hg h').trans (value_le_value_mul_right f g hr)

theorem one_pow_natFun (g : NatFun) : (1 : NatFun) ^ g = 1 :=
  eq_of_value_eq fun s hs ↦ by rw [value_pow _ _ hs, value_one' hs, Real.one_rpow]

/-- The power step of Lemma ADM (d.1.2, d.1.3, d.3.1–d.3.4), relative to the `l*` case of a new
index (`hX`). -/
theorem lemmaADM_pow_step {G : NatFun} {q : ℕ} {r : ℝ}
    (hrθ : Real.exp (Real.exp (-1)) < r) (hcross : r ^ value G r = q)
    (mstar : MvPolynomial ℕ ℤ) (hmG : evalAt mstar r ≤ value G r)
    (hX : ∀ e₁ e₂ : NatFun, ∀ π ∈ UniqueFactorizationMonoid.factors (map (algebraMap ℕ ℤ) (P e₁)),
      ∀ d ∈ (P e₂).support.erase 0, lam π d = idx (X 0) mstar →
        r ^ evalAt mstar r ≤ value (e₁ ^ e₂) r)
    (e₁ e₂ : NatFun) (h₁ : ADMHyp q mstar e₁ → r ^ evalAt mstar r ≤ value e₁ r)
    (h₂ : ADMHyp q mstar e₂ → r ^ evalAt mstar r ≤ value e₂ r) (h : ADMHyp q mstar (e₁ ^ e₂)) :
    r ^ evalAt mstar r ≤ value (e₁ ^ e₂) r := by
  have hr := one_lt_of_gt_theta hrθ
  obtain ⟨W, hW, hc⟩ := h
  by_cases he1 : e₁ = 1
  · subst he1
    rw [one_pow_natFun] at hW
    exact absurd ⟨W, hW, hc⟩ not_admHyp_one
  obtain ⟨W₁, hW₁⟩ := exists_isWorldOf' e₁
  obtain ⟨W₂, hW₂⟩ := exists_isWorldOf' e₂
  have hsub := isWorldOf'_pow_subset hW hW₁ hW₂
  have key : ∀ l ∈ W.L, (base l = C (q : ℤ) ∨ l = idx (X 0) mstar) →
      r ^ evalAt mstar r ≤ value (e₁ ^ e₂) r := by
    intro l hl hcase
    have hcond : ∀ V : World, l ∈ V.L → ((∃ l ∈ V.L, base l = C (q : ℤ)) ∨ idx (X 0) mstar ∈ V.L) := by
      intro V hV
      rcases hcase with hb | rfl
      · exact Or.inl ⟨l, hV, hb⟩
      · exact Or.inr hV
    rcases Finset.mem_union.mp (hsub hl) with h | h
    · rcases Finset.mem_union.mp h with h | h
      · exact (h₁ ⟨W₁, hW₁, hcond W₁ h⟩).trans (value_le_value_pow_left e₁ e₂ hr)
      · exact (h₂ ⟨W₂, hW₂, hcond W₂ h⟩).trans (value_le_value_pow_right he1 e₂ hrθ)
    · obtain ⟨⟨π, d⟩, hp, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hπ, hd⟩ := Finset.mem_product.mp hp
      have hπ' := Multiset.mem_toFinset.mp hπ
      rcases hcase with hb | hl'
      · rcases lam_base_cases (P_ne_zero e₁) hπ' (Finset.ne_of_mem_erase hd) with
          ⟨m, hm1, hmX, hbm⟩ | hbn
        · have hmA : m ∈ (P e₁).vars := by
            apply vars_factor_subset (P_ne_zero e₁) hπ'
            rw [← vars_normSign, hmX, vars_X]; exact Finset.mem_singleton_self _
          have hmL : m ∈ W₁.L := hW₁.1 m hmA (by omega)
          rw [hbm] at hb
          exact (h₁ ⟨W₁, hW₁, Or.inl ⟨m, hmL, hb⟩⟩).trans (value_le_value_pow_left e₁ e₂ hr)
        · rw [hbn] at hb
          have hdvd : C (q : ℤ) ∣ map (Nat.castRingHom ℤ) (P e₁) := by
            rw [← hb]
            exact (normSign_dvdP π).trans (UniqueFactorizationMonoid.dvd_of_mem_factors hπ')
          exact lemmaADM_pow_of_C_dvd hrθ hcross mstar hmG e₁ e₂ hdvd
      · exact hX e₁ e₂ π hπ' d hd hl'
  rcases hc with ⟨l, hl, hb⟩ | hl
  · exact key l hl (Or.inl hb)
  · exact key _ hl (Or.inr rfl)

/-- Lemma ADM, relative to the `l*` case of a new index `λ(π, d) = l(X_0, m*)`. -/
theorem lemmaADM_of_newIdx_case {G : NatFun} {q : ℕ} {r : ℝ}
    (hrθ : Real.exp (Real.exp (-1)) < r) (hcross : r ^ value G r = q)
    (mstar : MvPolynomial ℕ ℤ) (hmG : evalAt mstar r ≤ value G r)
    (hX : ∀ e₁ e₂ : NatFun, ∀ π ∈ UniqueFactorizationMonoid.factors (map (algebraMap ℕ ℤ) (P e₁)),
      ∀ d ∈ (P e₂).support.erase 0, lam π d = idx (X 0) mstar →
        r ^ evalAt mstar r ≤ value (e₁ ^ e₂) r)
    (e : NatFun) (he : ADMHyp q mstar e) : r ^ evalAt mstar r ≤ value e r :=
  admBound_of_pow_step (one_lt_of_gt_theta hrθ)
    (lemmaADM_pow_step hrθ hcross mstar hmG hX) e he

/-! ### Lemma X of [MS], value form (d.1.3) -/

/-- Every monomial of `p` contains `X_m`. -/
def Dv (p : MvPolynomial ℕ ℕ) (m : ℕ) : Prop := ∀ d ∈ p.support, m ∈ d.support

theorem dv_add_left {p q : MvPolynomial ℕ ℕ} {m : ℕ} (h : Dv (p + q) m) : Dv p m := by
  intro d hd
  apply h d
  rw [mem_support_iff] at hd ⊢
  rw [coeff_add]
  omega

theorem dv_mul {p q : MvPolynomial ℕ ℕ} {m : ℕ} (h : Dv (p * q) m) : Dv p m ∨ Dv q m := by
  classical
  by_contra hn
  push Not at hn
  obtain ⟨hp, hq⟩ := hn
  simp only [Dv, not_forall] at hp hq
  obtain ⟨a, ha, ham⟩ := hp
  obtain ⟨b, hb, hbm⟩ := hq
  have hab : a + b ∈ (p * q).support := by
    rw [mem_support_iff, coeff_mul]
    have hpos : 0 < coeff a p * coeff b q :=
      Nat.mul_pos (Nat.pos_of_ne_zero (mem_support_iff.mp ha)) (Nat.pos_of_ne_zero (mem_support_iff.mp hb))
    have hmem : (a, b) ∈ Finset.HasAntidiagonal.antidiagonal (a + b) :=
      Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
    have := Finset.single_le_sum (f := fun x : (ℕ →₀ ℕ) × (ℕ →₀ ℕ) ↦ coeff x.1 p * coeff x.2 q)
      (fun _ _ ↦ Nat.zero_le _) hmem
    simp only at this
    omega
  have := h _ hab
  rw [Finsupp.mem_support_iff, Finsupp.add_apply] at this
  rw [Finsupp.mem_support_iff, not_not] at ham hbm
  omega

theorem not_dv_one {m : ℕ} : ¬ Dv 1 m := by
  intro h
  have := h 0 (by simp)
  simp at this

theorem dv_pow {p : MvPolynomial ℕ ℕ} {m : ℕ} {k : ℕ} (h : Dv (p ^ k) m) : Dv p m ∧ k ≠ 0 := by
  induction k with
  | zero => exact absurd (by simpa using h) not_dv_one
  | succ k ih =>
    rw [pow_succ] at h
    rcases dv_mul h with h | h
    · exact ⟨(ih h).1, by omega⟩
    · exact ⟨h, by omega⟩

theorem dv_X {l m : ℕ} (h : Dv (X l) m) : l = m := by
  have := h (Finsupp.single l 1) (by rw [support_X]; exact Finset.mem_singleton_self _)
  rw [Finsupp.support_single_ne_zero _ one_ne_zero] at this
  exact (Finset.mem_singleton.mp this).symm

theorem dv_multiset_prod {α : Type*} (F : Multiset α) (g : α → MvPolynomial ℕ ℕ) {m : ℕ}
    (h : Dv (F.map g).prod m) : ∃ a ∈ F, Dv (g a) m := by
  induction F using Multiset.induction_on with
  | empty => exact absurd (by simpa using h) not_dv_one
  | cons x F ih =>
    rw [Multiset.map_cons, Multiset.prod_cons] at h
    rcases dv_mul h with h | h
    · exact ⟨x, Multiset.mem_cons_self _ _, h⟩
    · obtain ⟨a, ha, h'⟩ := ih h
      exact ⟨a, Multiset.mem_cons_of_mem ha, h'⟩

theorem dv_finset_prod {α : Type*} (s : Finset α) (g : α → MvPolynomial ℕ ℕ) {m : ℕ}
    (h : Dv (∏ a ∈ s, g a) m) : ∃ a ∈ s, Dv (g a) m := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd (by simpa using h) not_dv_one
  | insert x s hx ih =>
    rw [Finset.prod_insert hx] at h
    rcases dv_mul h with h | h
    · exact ⟨x, Finset.mem_insert_self _ _, h⟩
    · obtain ⟨a, ha, h'⟩ := ih h
      exact ⟨a, Finset.mem_insert_of_mem ha, h'⟩

/-- A variable dividing `Pow(A, B)` divides `A` or is a new index. -/
theorem dv_Pow {A B : MvPolynomial ℕ ℕ} {m : ℕ} (h : Dv (Pow A B) m) :
    (Dv A m ∧ constantCoeff B ≠ 0) ∨ ∃ π ∈ UniqueFactorizationMonoid.factors (map (algebraMap ℕ ℤ) A),
      ∃ d ∈ B.support.erase 0, lam π d = m := by
  unfold Pow at h
  rcases dv_mul h with h | h
  · exact Or.inl (dv_pow h)
  · right
    obtain ⟨π, hπ, h'⟩ := dv_multiset_prod _ _ h
    obtain ⟨d, hd, h''⟩ := dv_finset_prod _ _ h'
    exact ⟨π, hπ, d, hd, dv_X (dv_pow h'').1⟩

theorem dv_of_X_dvd {A : MvPolynomial ℕ ℕ} {m : ℕ}
    (h : (X m : MvPolynomial ℕ ℤ) ∣ map (algebraMap ℕ ℤ) A) : Dv A m := by
  classical
  obtain ⟨c, hc⟩ := h
  intro d hd
  have h1 : coeff d (map (algebraMap ℕ ℤ) A) ≠ 0 := by
    rw [coeff_map]; simpa using mem_support_iff.mp hd
  rw [hc, coeff_X_mul'] at h1
  by_contra hn
  exact h1 (if_neg hn)

theorem evalAt_X0 {r : ℝ} (hr : 0 < r) : evalAt (X 0 : MvPolynomial ℕ ℤ) r = r := by
  simp [evalAt, tau_zero hr]

theorem evalAt_monomial_int_nat (d : ℕ →₀ ℕ) (r : ℝ) :
    evalAt (monomial d (1 : ℤ)) r = evalAt (monomial d (1 : ℕ)) r := by
  simp [evalAt, aeval_monomial]

/-- The conclusion of Lemma X (value form) for `f`. -/
def LXProp (r : ℝ) (f : NatFun) : Prop :=
  ∀ k, (k = 0 ∨ (1 ≤ k ∧ base k = X 0)) → Dv (P f) k → tau k r ≤ value f r

/-- d.1.3: a new index `λ(π, d)` of `f^g` with base `X_0` has `t_λ ≤ (f^g)(r)`. -/
theorem tau_le_value_pow_of_lam {r : ℝ} (hr : 1 < r) {f g : NatFun} {π : MvPolynomial ℕ ℤ}
    (hπ : π ∈ UniqueFactorizationMonoid.factors (map (algebraMap ℕ ℤ) (P f)))
    {d : ℕ →₀ ℕ} (hd : d ∈ (P g).support.erase 0) (hbase : base (lam π d) = X 0)
    (IH : LXProp r f) : tau (lam π d) r ≤ value (f ^ g) r := by
  have hr0 : 0 < r := by linarith
  have hd0 := Finset.ne_of_mem_erase hd
  have hdg := Finset.mem_of_mem_erase hd
  set b := evalAt (monomial d (1 : ℤ)) r with hbdef
  have hb : b ≤ value g r := by
    rw [hbdef, evalAt_monomial_int_nat]; exact evalAt_monomial_le_value g hdg hr
  have hb0 : 0 ≤ b := by
    rw [hbdef, evalAt_monomial_int_nat]
    exact le_trans zero_le_one (one_le_evalAt_monomial_of_mem_support g hdg hr)
  obtain ⟨h1, hcase⟩ := lam_cases_full (P_ne_zero f) hπ hd0
  rw [tau_rec h1 hr0, hbase, evalAt_X0 hr0]
  have hπdvd := UniqueFactorizationMonoid.dvd_of_mem_factors hπ
  rcases hcase with ⟨m, hm1, hmX, hbm, hem⟩ | ⟨hbn, hen⟩
  · rw [hbase] at hbm
    have hDv : Dv (P f) m := dv_of_X_dvd (by rw [← hmX]; exact (normSign_dvdP π).trans hπdvd)
    have hIH := IH m (Or.inr ⟨hm1, hbm.symm⟩) hDv
    rw [tau_rec hm1 hr0, ← hbm, evalAt_X0 hr0] at hIH
    rw [hem]
    have : evalAt (expo m * monomial d 1) r = evalAt (expo m) r * b := by
      simp [evalAt, hbdef]
    rw [this]
    exact rpow_mul_le_value_pow hr hb0 hIH hb
  · rw [hbase] at hbn
    have hDv : Dv (P f) 0 := dv_of_X_dvd (by rw [hbn]; exact (normSign_dvdP π).trans hπdvd)
    have hIH := IH 0 (Or.inl rfl) hDv
    rw [tau_zero hr0] at hIH
    rw [hen, ← hbdef, ← one_mul b]
    exact rpow_mul_le_value_pow hr hb0 (by rwa [Real.rpow_one]) hb

/-- Lemma X of [MS], value form: if every monomial of `P(f)` contains `X_k` (`k = 0` or `p_k = X_0`),
then `f(r) ≥ t_k`. -/
theorem lemmaX_value {r : ℝ} (hr : 1 < r) (f : NatFun) : LXProp r f := by
  have hr0 : 0 < r := by linarith
  refine induction_natFun (LXProp r) ?_ ?_ ?_ ?_ ?_ f
  · intro k _ h; rw [P_one] at h; exact absurd h not_dv_one
  · intro k _ h
    rw [P_input] at h
    rw [← dv_X h, tau_zero hr0, value_input hr0]
  · intro f g hf _ k hk h
    rw [P_add] at h
    exact (hf k hk (dv_add_left h)).trans (value_le_value_add_left f g hr0)
  · intro f g hf hg k hk h
    rw [P_mul] at h
    rcases dv_mul h with h | h
    · exact (hf k hk h).trans (value_le_value_mul_left f g hr)
    · exact (hg k hk h).trans (value_le_value_mul_right f g hr)
  · intro f g hf _ k hk h
    rw [P_pow] at h
    rcases dv_Pow h with ⟨h, -⟩ | ⟨π, hπ, d, hd, rfl⟩
    · exact (hf k hk h).trans (value_le_value_pow_left f g hr)
    · have h1 := (lam_cases_full (P_ne_zero f) hπ (Finset.ne_of_mem_erase hd)).1
      have hbase : base (lam π d) = X 0 := by
        rcases hk with hk | hk
        · omega
        · exact hk.2
      exact tau_le_value_pow_of_lam hr hπ hd hbase hf

/-- Lemma ADM (Lemma 14.34). Let `m*` be the chosen monomial of `P(G)`
(`m*(r) ≤ G(r)`), `l*` the index of `X* = x^(m*)`, and `q* = r^(m*(r))`. If the world of `e` contains an
index on base `q` or the index `l*`, then `e(r) ≥ q*`. -/
theorem lemmaADM {G : NatFun} (hG : IsPure G) {q : ℕ} (hq : q.Prime) {r : ℝ}
    (hrθ : Real.exp (Real.exp (-1)) < r) (hcross : r ^ value G r = q)
    (mstar : MvPolynomial ℕ ℤ) (hmstar : IsExpMonomial mstar) (hmG : evalAt mstar r ≤ value G r)
    (e : NatFun)
    (he : ∃ W, IsPure.IsWorldOf' e W ∧
      ((∃ l ∈ W.L, base l = C (q : ℤ)) ∨ idx (X 0) mstar ∈ W.L)) :
    r ^ evalAt mstar r ≤ value e r := by
  have hr := one_lt_of_gt_theta hrθ
  have hr0 : 0 < r := by linarith
  refine lemmaADM_of_newIdx_case hrθ hcross mstar hmG ?_ e he
  intro e₁ e₂ π hπ d hd hl
  obtain ⟨-, hb, -⟩ := idx_spec (Or.inl rfl) hmstar
  have := tau_le_value_pow_of_lam hr hπ hd (by rw [hl, hb]) (lemmaX_value hr e₁)
  rwa [hl, tau_idx (Or.inl rfl) hmstar hr0, evalAt_X0 hr0] at this


end

end SEANAT

/-! ### Pure case development, part 1 -/

namespace SEANAT
open MvPolynomial
noncomputable section

theorem hs_common_den {ι : Type*} [Fintype ι] (g : ι → ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∀ i, ∃ n : ℤ, (D : ℚ) * g i = n := by
  classical
  refine ⟨∏ i, (g i).den, Finset.prod_pos fun i _ => (g i).den_pos, fun i => ?_⟩
  refine ⟨(∏ j ∈ Finset.univ.erase i, (g j).den : ℕ) * (g i).num, ?_⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  push_cast
  rw [← Rat.mul_den_eq_num]
  ring

theorem hs_log_primes {ι : Type*} [Fintype ι] (pr : ι → ℕ) (hinj : Function.Injective pr)
    (hpr : ∀ i, (pr i).Prime) (e : ι → ℤ)
    (h : ∑ i, (e i : ℝ) * Real.log (pr i) = 0) : e = 0 := by
  classical
  have hlog : ∀ f : ι → ℕ, Real.log ((∏ i, pr i ^ f i : ℕ) : ℝ) = ∑ i, (f i : ℝ) * Real.log (pr i) := by
    intro f
    push_cast
    rw [Real.log_prod (fun i _ => pow_ne_zero _ (by exact_mod_cast (hpr i).ne_zero))]
    simp [Real.log_pow]
  have hpos : ∀ f : ι → ℕ, 0 < (∏ i, pr i ^ f i : ℕ) :=
    fun f => Finset.prod_pos fun i _ => pow_pos (hpr i).pos _
  have hAB : (∏ i, pr i ^ (e i).toNat : ℕ) = ∏ i, pr i ^ (-e i).toNat := by
    have h1 : Real.log ((∏ i, pr i ^ (e i).toNat : ℕ) : ℝ) =
        Real.log ((∏ i, pr i ^ (-e i).toNat : ℕ) : ℝ) := by
      rw [hlog, hlog, ← sub_eq_zero, ← Finset.sum_sub_distrib, ← h]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : ((e i).toNat : ℝ) - ((-e i).toNat : ℝ) = (e i : ℝ) := by
        have := Int.toNat_sub_toNat_neg (e i); exact_mod_cast this
      rw [← sub_mul, this]
    have := Real.log_injOn_pos (Set.mem_Ioi.mpr (by exact_mod_cast hpos _))
      (Set.mem_Ioi.mpr (by exact_mod_cast hpos _)) h1
    exact_mod_cast this
  have hfac : ∀ (f : ι → ℕ) (i0 : ι), (∏ i, pr i ^ f i).factorization (pr i0) = f i0 := by
    intro f i0
    rw [Nat.factorization_prod (fun i _ => pow_ne_zero _ (hpr i).ne_zero), Finset.sum_apply',
      Finset.sum_eq_single i0]
    · rw [(hpr i0).factorization_pow]; simp
    · intro i _ hne
      rw [(hpr i).factorization_pow, Finsupp.single_apply, if_neg (fun h => hne (hinj h))]
    · intro h; exact absurd (Finset.mem_univ i0) h
  funext i
  have := congrArg (fun n : ℕ => n.factorization (pr i)) hAB
  simp only [hfac] at this
  simp only [Pi.zero_apply]
  omega

theorem hs_zpow_indep {κ : Type*} [Fintype κ] (x : κ → ℝ) (hx : ∀ k, 0 < x k)
    (hind : AlgebraicIndependent ℚ x) (v : κ → ℤ) (c : ℚ) (h : ∏ k, x k ^ v k = (c : ℝ)) :
    v = 0 := by
  classical
  let a : κ →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i ↦ (v i).toNat)
  let b : κ →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i ↦ (-v i).toNat)
  have hab : ∀ i, x i ^ v i * x i ^ (b i) = x i ^ (a i) := by
    intro i
    simp only [a, b, Finsupp.coe_equivFunOnFinite_symm]
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hx i).ne']
    congr 1; omega
  let p : MvPolynomial κ ℚ := monomial a 1 - monomial b c
  have hp : aeval x p = 0 := by
    simp only [p, map_sub, aeval_monomial]
    rw [Finsupp.prod_fintype _ _ (fun i ↦ pow_zero _), Finsupp.prod_fintype _ _ (fun i ↦ pow_zero _)]
    simp only [map_one, one_mul, eq_ratCast]
    rw [← h, ← Finset.prod_mul_distrib]
    simp only [hab, sub_self]
  have hp0 : p = 0 := (algebraicIndependent_iff.mp hind) p hp
  have hc := congrArg (coeff a) hp0
  simp only [p, coeff_sub, coeff_monomial, if_true, coeff_zero] at hc
  have hba : b = a := by
    by_contra hne
    rw [if_neg hne] at hc
    simp at hc
  funext i
  have := congrArg (fun f : κ →₀ ℕ ↦ f i) hba
  simp only [a, b, Finsupp.coe_equivFunOnFinite_symm] at this
  simp only [Pi.zero_apply]
  omega

/-- The logarithms of a multiplicatively free family and of distinct primes are `ℚ`-independent. -/
theorem hs_log_indep {κ ι : Type*} [Fintype κ] [Fintype ι] (x : κ → ℝ) (hx : ∀ k, 0 < x k)
    (hmult : ∀ v : κ → ℤ, ∀ c : ℚ, ∏ k, x k ^ v k = (c : ℝ) → v = 0)
    (pr : ι → ℕ) (hinj : Function.Injective pr) (hpr : ∀ i, (pr i).Prime) :
    LinearIndependent ℚ (Sum.elim (fun k => Real.log (x k)) (fun i => Real.log (pr i))) := by
  classical
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ, Fintype.linearIndependent_iff]
  intro g hg
  rw [Fintype.sum_sum_type] at hg
  simp only [Sum.elim_inl, Sum.elim_inr, zsmul_eq_mul] at hg
  have hprod : ∏ k, x k ^ g (Sum.inl k) =
      ((∏ i, ((pr i : ℕ) : ℚ) ^ (-g (Sum.inr i)) : ℚ) : ℝ) := by
    have h1 := congrArg Real.exp hg
    rw [Real.exp_add, Real.exp_sum, Real.exp_sum, Real.exp_zero] at h1
    have e1 : ∀ k, Real.exp ((g (Sum.inl k) : ℝ) * Real.log (x k)) = x k ^ g (Sum.inl k) := by
      intro k; rw [exp_int_mul', Real.exp_log (hx k)]
    have e2 : ∀ i, Real.exp ((g (Sum.inr i) : ℝ) * Real.log (pr i)) =
        ((pr i : ℕ) : ℝ) ^ g (Sum.inr i) := by
      intro i; rw [exp_int_mul', Real.exp_log (by exact_mod_cast (hpr i).pos)]
    simp only [e1, e2] at h1
    rw [eq_inv_of_mul_eq_one_left h1, ← Finset.prod_inv_distrib]
    push_cast
    simp [zpow_neg]
  have hv := hmult _ _ hprod
  have hv' : ∀ k, g (Sum.inl k) = 0 := fun k => congrFun hv k
  simp only [hv', Int.cast_zero, zero_mul, Finset.sum_const_zero, zero_add] at hg
  have he := hs_log_primes pr hinj hpr (fun i => g (Sum.inr i)) hg
  rintro (k | i)
  · exact hv' k
  · exact congrFun he i

/-- SC in the form used: a `ℚ`-independent finite family with `z_i, e^(z_i) ∈ E` has at most
`trdeg E` members. -/
theorem hs_sc_card_le (hSC : SchanuelConjecture) {ι : Type*} [Fintype ι] (z : ι → ℝ)
    (hz : LinearIndependent ℚ z) (E : IntermediateField ℚ ℝ) (h1 : ∀ i, z i ∈ E)
    (h2 : ∀ i, Real.exp (z i) ∈ E) : (Fintype.card ι : Cardinal) ≤ Algebra.trdeg ℚ E := by
  let e := Fintype.equivFin ι
  have := hSC.real _ (z ∘ e.symm) (hz.comp _ e.symm.injective)
  refine this.trans (trdeg_mono ?_)
  rw [IntermediateField.adjoin_le_iff]
  rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · exact h1 _
  · exact h2 _

theorem hs_trdeg_union_le (B : Set ℝ) (Y : Finset ℝ) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (B ∪ ↑Y)) ≤
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ B) + Y.card := by
  classical
  refine Finset.induction_on Y (by
    rw [show B ∪ ((∅ : Finset ℝ) : Set ℝ) = B from by ext; simp]
    simp) ?_
  intro y Y hy ih
  rw [Finset.coe_insert, Set.union_insert, Finset.card_insert_of_notMem hy]
  calc _ ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (B ∪ ↑Y)) + 1 := trdeg_insert_le _ _
    _ ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ B) + Y.card + 1 := by gcongr
    _ = _ := by push_cast; ring

end
end SEANAT

/-! ### Pure case development, part 2 -/

namespace SEANAT
open MvPolynomial
noncomputable section

/-- The setting of Theorem H (Theorem 14.31): `G` pure, `W = W_G`, `q` prime, `r > θ`, `r^(G(r)) = q`. -/
structure HCtx (G : NatFun) (W : World) (q : ℕ) (r : ℝ) : Prop where
  pure : IsPure G
  world : IsPure.IsWorldOf' G W
  prime : q.Prime
  theta : Real.exp (Real.exp (-1)) < r
  cross : r ^ value G r = q

theorem hs_evalAt_monomial {R : Type*} [CommSemiring R] [Algebra R ℝ] (m : ℕ →₀ ℕ) (a : R) (r : ℝ) :
    evalAt (monomial m a) r = algebraMap R ℝ a * m.prod (fun j k => tau j r ^ k) := by
  simp [evalAt, aeval_monomial]

theorem hs_one_le_mono {R : Type*} [CommSemiring R] [Algebra R ℝ] {m : ℕ →₀ ℕ} {r : ℝ}
    (h1 : ∀ j ∈ m.support, 1 ≤ tau j r) : 1 ≤ evalAt (monomial m (1 : R)) r := by
  rw [hs_evalAt_monomial, map_one, one_mul, Finsupp.prod]
  calc (1 : ℝ) = ∏ j ∈ m.support, (1 : ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod (fun _ _ => zero_le_one) (fun j hj => one_le_pow₀ (h1 j hj))

theorem hs_tau_le_mono {R : Type*} [CommSemiring R] [Algebra R ℝ] {m : ℕ →₀ ℕ} {r : ℝ}
    (h1 : ∀ j ∈ m.support, 1 ≤ tau j r) {j : ℕ} (hj : j ∈ m.support) :
    tau j r ≤ evalAt (monomial m (1 : R)) r := by
  rw [hs_evalAt_monomial, map_one, one_mul, Finsupp.prod, ← Finset.mul_prod_erase _ _ hj]
  have hA : tau j r ≤ tau j r ^ m j := le_self_pow₀ (h1 j hj) (Finsupp.mem_support_iff.mp hj)
  have hB : 1 ≤ ∏ x ∈ m.support.erase j, tau x r ^ m x := by
    calc (1 : ℝ) = ∏ j ∈ m.support.erase j, (1 : ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => zero_le_one)
          (fun i hi => one_le_pow₀ (h1 i (Finset.mem_of_mem_erase hi)))
  have h0 : 0 ≤ tau j r ^ m j := le_trans zero_le_one (le_trans (h1 j hj) hA)
  nlinarith

theorem hs_expoM_support (l : ℕ) : (expoM l).support = (expo l).vars := by
  rw [expo_eq_M, vars_monomial one_ne_zero]

namespace HCtx

variable {G : NatFun} {W : World} {q : ℕ} {r : ℝ} (h : HCtx G W q r)
include h

theorem r1 : 1 < r := one_lt_of_gt_theta h.theta
theorem r0 : 0 < r := by linarith [h.r1]

theorem pureL {l : ℕ} (hl : l ∈ W.L) : PureBase (base l) := h.pure l ⟨W, h.world, hl⟩

theorem one_lt_tau {l : ℕ} (hl : l ∈ W.L) : 1 < tau l r := by
  rw [tau_rec (W.L_pos l hl) h.r0]
  apply Real.one_lt_rpow _ (evalAt_expo_pos l h.r0)
  rcases h.pureL hl with hb | ⟨p, hp, hb⟩
  · rw [hb, evalAt_X0 h.r0]; exact h.r1
  · rw [hb, show evalAt (C (p : ℤ) : MvPolynomial ℕ ℤ) r = p by simp [evalAt]]
    exact_mod_cast hp.one_lt

theorem one_le_tau0 {j : ℕ} (hj : j ∈ insert 0 W.L) : 1 ≤ tau j r := by
  rcases Finset.mem_insert.mp hj with rfl | hj
  · rw [tau_zero h.r0]; exact h.r1.le
  · exact (h.one_lt_tau hj).le

theorem expo_vars {l : ℕ} (hl : l ∈ W.L) {j : ℕ} (hj : j ∈ (expoM l).support) :
    j ∈ insert 0 W.L ∧ j < l := by
  rw [hs_expoM_support] at hj
  refine ⟨?_, vars_expo_lt (W.L_pos l hl) hj⟩
  by_cases h0 : j = 0
  · rw [h0]; exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (W.closed l hl j (Finset.mem_union_right _ hj) h0)

theorem varsG {j : ℕ} (hj : j ∈ (P G).vars) : j ∈ insert 0 W.L := by
  by_cases h0 : j = 0
  · rw [h0]; exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (h.world.1 j hj h0)

theorem evalAt_expo_eq (l : ℕ) : evalAt (monomial (expoM l) (1 : ℤ)) r = evalAt (expo l) r := by
  rw [expo_eq_M]

theorem tau_le_G {l : ℕ} (hl : l ∈ W.L) : tau l r ≤ value G r := by
  rw [IsWorldOf'_L h.world] at hl
  obtain ⟨-, s, hs, hs0, hreach⟩ := mem_closureL.mp hl
  suffices ∀ c, Relation.ReflTransGen ChildIdx s c → c ∈ W.L ∧ tau c r ≤ value G r from
    (this l hreach).2
  intro c hc
  induction hc with
  | refl =>
    refine ⟨h.world.1 s hs hs0, ?_⟩
    obtain ⟨m, hm, hsm⟩ := (mem_vars_iff_mem_support s).mp hs
    refine le_trans (hs_tau_le_mono (R := ℕ) (fun j hj => h.one_le_tau0 ?_) hsm)
      (evalAt_monomial_le_value G hm h.r1)
    exact h.varsG ((mem_vars_iff_mem_support j).mpr ⟨m, hm, hj⟩)
  | tail _ hbc ih =>
    obtain ⟨hbL, hb⟩ := ih
    obtain ⟨hb1, hc0, hcv⟩ := hbc
    refine ⟨W.closed _ hbL _ hcv hc0, ?_⟩
    rcases Finset.mem_union.mp hcv with hcv | hcv
    · exact absurd (PureBase.vars (h.pureL hbL) hcv) hc0
    · rw [← hs_expoM_support] at hcv
      have h1 : tau _ r ≤ evalAt (monomial (expoM _) (1 : ℤ)) r :=
        hs_tau_le_mono (fun j hj => h.one_le_tau0 (h.expo_vars hbL hj).1) hcv
      rw [h.evalAt_expo_eq] at h1
      exact h1.trans ((lemma0_b h.theta hb1 (h.pureL hbL)).le.trans hb)

theorem G_lt_q : value G r < q := lemma0_d h.theta h.cross

theorem one_le_expo {l : ℕ} (hl : l ∈ W.L) : 1 ≤ evalAt (expo l) r := by
  rw [← h.evalAt_expo_eq]
  exact hs_one_le_mono fun j hj => h.one_le_tau0 (h.expo_vars hl hj).1

theorem expo_lt_q {l : ℕ} (hl : l ∈ W.L) : evalAt (expo l) r < q :=
  ((lemma0_b h.theta (W.L_pos l hl) (h.pureL hl)).trans_le (h.tau_le_G hl)).trans h.G_lt_q

theorem no_base_q {l : ℕ} (hl : l ∈ W.L) : base l ≠ C (q : ℤ) := by
  intro hb
  have h1 := h.tau_le_G hl
  rw [tau_rec (W.L_pos l hl) h.r0, hb] at h1
  have h2 : evalAt (C (q : ℤ) : MvPolynomial ℕ ℤ) r = q := by
    simp [evalAt]
  rw [h2] at h1
  have h3 : (q : ℝ) ≤ (q : ℝ) ^ evalAt (expo l) r := by
    conv_lhs => rw [← Real.rpow_one (q : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h.prime.one_lt.le) (h.one_le_expo hl)
  linarith [h.G_lt_q]

theorem L_le_M {l : ℕ} (hl : l ∈ W.L) : l ≤ (P G).vars.sup id := by
  rw [IsWorldOf'_L h.world] at hl
  obtain ⟨-, s, hs, -, hreach⟩ := mem_closureL.mp hl
  exact (reach_le hreach).trans (Finset.le_sup (f := id) hs)

theorem mono_lt_q_G {m : ℕ →₀ ℕ} (hm : m ∈ (P G).support) :
    evalAt (monomial m (1 : ℚ)) r < q := by
  have := evalAt_monomial_le_value G hm h.r1
  have e : evalAt (monomial m (1 : ℚ)) r = evalAt (monomial m (1 : ℕ)) r := by
    rw [hs_evalAt_monomial, hs_evalAt_monomial]; simp
  rw [e]; exact this.trans_lt h.G_lt_q

end HCtx

end
end SEANAT

/-! ### Pure case development, part 3 -/

namespace SEANAT
open MvPolynomial
noncomputable section

/-- Indices of `W` on the base `X_0`. -/
def hsLx (W : World) : Finset ℕ := W.L.filter (fun l => base l = X 0)
/-- Indices of `W` on the base `p`. -/
def hsLp (W : World) (p : ℕ) : Finset ℕ := W.L.filter (fun l => base l = C (p : ℤ))
/-- `E_x(A)`: the exponent of `r` in the monomial `A`. -/
def hsEx (W : World) (r : ℝ) (A : ℕ →₀ ℕ) : ℝ :=
  (A 0 : ℝ) + ∑ l ∈ hsLx W, (A l : ℝ) * evalAt (expo l) r
/-- `E_p(A)`: the exponent of `p` in the monomial `A`. -/
def hsEp (W : World) (r : ℝ) (p : ℕ) (A : ℕ →₀ ℕ) : ℝ :=
  ∑ l ∈ hsLp W p, (A l : ℝ) * evalAt (expo l) r
/-- The prime of a constant base. -/
def hsBP (l : ℕ) : ℕ := ((base l).coeff 0).toNat
/-- The prime bases of `W`. -/
def hsPB (W : World) : Finset ℕ := (W.L.filter (fun l => base l ≠ X 0)).image hsBP

theorem hs_X0_ne_C (a : ℤ) : (X 0 : MvPolynomial ℕ ℤ) ≠ C a := by
  intro h
  have := congrArg (coeff (Finsupp.single 0 1)) h
  rw [coeff_X, coeff_C, if_neg (Finsupp.single_ne_zero.mpr one_ne_zero).symm] at this
  simp at this

theorem hs_BP_C (l p : ℕ) (h : base l = C (p : ℤ)) : hsBP l = p := by
  rw [hsBP, h, coeff_C, if_pos rfl, Int.toNat_natCast]

namespace HCtx

variable {G : NatFun} {W : World} {q : ℕ} {r : ℝ} (h : HCtx G W q r)
include h

theorem base_C {l : ℕ} (hl : l ∈ W.L) (hx : base l ≠ X 0) :
    (hsBP l).Prime ∧ base l = C (hsBP l : ℤ) := by
  rcases h.pureL hl with hb | ⟨p, hp, hb⟩
  · exact absurd hb hx
  · rw [hs_BP_C l p hb]; exact ⟨hp, hb⟩

theorem fiber_iff {l : ℕ} (hl : l ∈ W.L) (p : ℕ) :
    (base l ≠ X 0 ∧ hsBP l = p) ↔ base l = C (p : ℤ) := by
  constructor
  · rintro ⟨hx, rfl⟩; exact (h.base_C hl hx).2
  · intro hb
    exact ⟨by rw [hb]; exact (hs_X0_ne_C _).symm, hs_BP_C l p hb⟩

theorem prime_of_PB {p : ℕ} (hp : p ∈ hsPB W) : p.Prime := by
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hp
  have hl' := Finset.mem_filter.mp hl
  exact (h.base_C hl'.1 hl'.2).1

theorem hsLp_empty {p : ℕ} (hp : p ∉ hsPB W) : hsLp W p = ∅ := by
  ext l
  simp only [hsLp, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
  intro hl hb
  apply hp
  refine Finset.mem_image.mpr ⟨l, Finset.mem_filter.mpr ⟨hl, ?_⟩, hs_BP_C l p hb⟩
  rw [hb]; exact (hs_X0_ne_C _).symm

theorem hsLp_q : hsLp W q = ∅ := by
  ext l
  simp only [hsLp, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
  exact fun hl => h.no_base_q hl

/-- `log A(t) = E_x(A) ln r + Σ_p E_p(A) ln p`. -/
theorem log_mono (A : ℕ →₀ ℕ) (hA : ∀ j ∈ A.support, j ∈ insert 0 W.L) (Ps : Finset ℕ)
    (hPs : hsPB W ⊆ Ps) :
    Real.log (evalAt (monomial A (1 : ℚ)) r) =
      hsEx W r A * Real.log r + ∑ p ∈ Ps, hsEp W r p A * Real.log p := by
  classical
  have hpos : ∀ j, 0 < tau j r := fun j => tau_pos j h.r0
  rw [hs_evalAt_monomial, map_one, one_mul, Finsupp.prod,
    Real.log_prod (fun j _ => (pow_pos (hpos j) _).ne')]
  simp only [Real.log_pow]
  rw [Finset.sum_subset hA (fun j _ hj => by rw [Finsupp.notMem_support_iff.mp hj]; simp)]
  have h0 : (0 : ℕ) ∉ W.L := fun h0 => by have := W.L_pos 0 h0; omega
  rw [Finset.sum_insert h0, tau_zero h.r0]
  have hlog : ∀ l ∈ W.L, Real.log (tau l r) = evalAt (expo l) r * Real.log (evalAt (base l) r) := by
    intro l hl
    rw [tau_rec (W.L_pos l hl) h.r0, Real.log_rpow (evalAt_base_pos (isBase_base l) h.r0)]
  rw [Finset.sum_congr rfl (fun l hl => by rw [hlog l hl]),
    ← Finset.sum_filter_add_sum_filter_not W.L (fun l => base l = X 0)]
  have hx : ∑ l ∈ W.L with base l = X 0,
      (A l : ℝ) * (evalAt (expo l) r * Real.log (evalAt (base l) r)) =
      (∑ l ∈ hsLx W, (A l : ℝ) * evalAt (expo l) r) * Real.log r := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [(Finset.mem_filter.mp hl).2, evalAt_X0 h.r0]; ring
  have hp : ∑ l ∈ W.L with ¬ base l = X 0,
      (A l : ℝ) * (evalAt (expo l) r * Real.log (evalAt (base l) r)) =
      ∑ p ∈ Ps, hsEp W r p A * Real.log p := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := hsBP) (t := Ps) (fun l hl => hPs
      (Finset.mem_image.mpr ⟨l, hl, rfl⟩))]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hsEp, Finset.sum_mul, Finset.filter_filter]
    apply Finset.sum_congr
    · ext l
      simp only [hsLp, Finset.mem_filter]
      constructor
      · rintro ⟨hl, hx, hb⟩; exact ⟨hl, (h.fiber_iff hl p).mp ⟨hx, hb⟩⟩
      · rintro ⟨hl, hb⟩; exact ⟨hl, (h.fiber_iff hl p).mpr hb⟩
    · intro l hl
      rw [(Finset.mem_filter.mp hl).2, show evalAt (C (p : ℤ) : MvPolynomial ℕ ℤ) r = p by
        simp [evalAt]]
      ring
  rw [hx, hp, hsEx]; ring

end HCtx

end
end SEANAT

/-! ### Pure case development, part 4 -/

namespace SEANAT
open MvPolynomial
noncomputable section

theorem hs_exists_basis (s : Finset ℕ) (f : ℕ → ℝ) :
    ∃ (κ : Type) (_ : Fintype κ) (σ : κ → ℕ), (∀ k, σ k ∈ s) ∧
      AlgebraicIndependent ℚ (fun k => f (σ k)) ∧
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (f '' ↑s)) = Fintype.card κ := by
  classical
  obtain ⟨u, hu, hb⟩ := basis_self (f '' ↑s)
  have hfin : u.Finite := by
    have : (f '' ↑s).Finite := s.finite_toSet.image f
    exact (this.preimage Subtype.val_injective.injOn).subset hu
  haveI := hfin.fintype
  have hex : ∀ w : u, ∃ j ∈ s, f j = ((w : IntermediateField.adjoin ℚ (f '' ↑s)) : ℝ) := fun w => by
    obtain ⟨j, hj, he⟩ := hu w.2
    exact ⟨j, hj, he⟩
  choose σ hσs hσ using hex
  refine ⟨u, inferInstance, σ, hσs, ?_, ?_⟩
  · have h1 : AlgebraicIndependent ℚ ((IntermediateField.adjoin ℚ (f '' ↑s)).val ∘
        (Subtype.val : u → IntermediateField.adjoin ℚ (f '' ↑s))) :=
      hb.1.map' (IntermediateField.adjoin ℚ (f '' ↑s)).val.injective
    convert h1 using 1
    funext w; exact hσ w
  · rw [← hb.cardinalMk_eq_trdeg, Cardinal.mk_fintype]

theorem hs_card_contra {T : Cardinal} {n : ℕ} (h1 : (n : Cardinal) ≤ T) (h2 : T + 1 ≤ n) : False := by
  have hT : T < Cardinal.aleph0 :=
    lt_of_le_of_lt (le_self_add) (h2.trans_lt Cardinal.natCast_lt_aleph0)
  obtain ⟨m, rfl⟩ := Cardinal.lt_aleph0.mp hT
  norm_cast at h1 h2
  omega

/-- `ℚ(P)`, `P = (r, t_l)_(l ∈ W)`. -/
def hsEP (W : World) (r : ℝ) : IntermediateField ℚ ℝ :=
  IntermediateField.adjoin ℚ ((fun j => tau j r) '' ↑(insert 0 W.L))

/-- `ℚ(P)(ln r, ln p : p ∈ Ps)`. -/
def hsEPs (W : World) (r : ℝ) (Ps : Finset ℕ) : IntermediateField ℚ ℝ :=
  IntermediateField.adjoin ℚ ((fun j => tau j r) '' ↑(insert 0 W.L) ∪
    ↑(insert (Real.log r) (Ps.image (fun p : ℕ => Real.log p))))

namespace HCtx

variable {G : NatFun} {W : World} {q : ℕ} {r : ℝ} (h : HCtx G W q r)
include h

theorem tau_mem_EP {j : ℕ} (hj : j ∈ insert 0 W.L) : tau j r ∈ hsEP W r :=
  IntermediateField.subset_adjoin _ _ ⟨j, hj, rfl⟩

theorem EP_le (Ps : Finset ℕ) : hsEP W r ≤ hsEPs W r Ps :=
  IntermediateField.adjoin.mono _ _ _ Set.subset_union_left

theorem expo_mem_EP {l : ℕ} (hl : l ∈ W.L) : evalAt (expo l) r ∈ hsEP W r :=
  evalAt_mem _ _ _ fun j hj => h.tau_mem_EP (h.expo_vars hl (by rwa [hs_expoM_support])).1

theorem G_mem_EP : value G r ∈ hsEP W r := by
  rw [value_eq_evalAt G h.r0]
  exact evalAt_nat_mem _ _ _ fun j hj => h.tau_mem_EP (h.varsG hj)

theorem logr_mem (Ps : Finset ℕ) : Real.log r ∈ hsEPs W r Ps :=
  IntermediateField.subset_adjoin _ _ (Or.inr (Finset.mem_insert_self _ _))

theorem logp_mem {Ps : Finset ℕ} {p : ℕ} (hp : p ∈ Ps) : Real.log p ∈ hsEPs W r Ps :=
  IntermediateField.subset_adjoin _ _
    (Or.inr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hp)))

theorem logq : Real.log q = value G r * Real.log r := by
  rw [← h.cross, Real.log_rpow h.r0]

theorem logtau_mem {Ps : Finset ℕ} (hPB : hsPB W ⊆ Ps) {j : ℕ} (hj : j ∈ insert 0 W.L) :
    Real.log (tau j r) ∈ hsEPs W r Ps := by
  rcases Finset.mem_insert.mp hj with rfl | hl
  · rw [tau_zero h.r0]; exact h.logr_mem Ps
  · rw [tau_rec (W.L_pos j hl) h.r0, Real.log_rpow (evalAt_base_pos (isBase_base j) h.r0)]
    refine mul_mem (h.EP_le Ps (h.expo_mem_EP hl)) ?_
    by_cases hx : base j = X 0
    · rw [hx, evalAt_X0 h.r0]; exact h.logr_mem Ps
    · rw [(h.base_C hl hx).2, show evalAt (C ((hsBP j : ℕ) : ℤ) : MvPolynomial ℕ ℤ) r = hsBP j by
        simp [evalAt]]
      exact h.logp_mem (hPB (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hl, hx⟩, rfl⟩))

/-- Upper bound for `trdeg` through a generating set. -/
theorem trdeg_le_of_le {Ps : Finset ℕ} {Y : Finset ℝ}
    (hY : hsEPs W r Ps ≤ IntermediateField.adjoin ℚ ((fun j => tau j r) '' ↑(insert 0 W.L) ∪ ↑Y)) :
    Algebra.trdeg ℚ (hsEPs W r Ps) ≤ Algebra.trdeg ℚ (hsEP W r) + Y.card :=
  (trdeg_mono hY).trans (hs_trdeg_union_le _ _)

theorem mem_adj_B {Y : Finset ℝ} {x : ℝ} (hx : x ∈ hsEP W r) :
    x ∈ IntermediateField.adjoin ℚ ((fun j => tau j r) '' ↑(insert 0 W.L) ∪ ↑Y) :=
  (IntermediateField.adjoin.mono _ _ _ Set.subset_union_left) hx

theorem mem_adj_Y {Y : Finset ℝ} {x : ℝ} (hx : x ∈ Y) :
    x ∈ IntermediateField.adjoin ℚ ((fun j => tau j r) '' ↑(insert 0 W.L) ∪ ↑Y) :=
  IntermediateField.subset_adjoin _ _ (Or.inr hx)

/-- The count without relation: `trdeg ℚ(P)(logs) ≤ trdeg ℚ(P) + |Ps|` (`ln q = G(r) ln r`). -/
theorem trdeg_EPs_le {Ps : Finset ℕ} (hq : q ∈ Ps) :
    Algebra.trdeg ℚ (hsEPs W r Ps) ≤ Algebra.trdeg ℚ (hsEP W r) + Ps.card := by
  classical
  set Y : Finset ℝ := insert (Real.log r) ((Ps.erase q).image (fun p : ℕ => Real.log p))
  have hY : Y.card ≤ Ps.card := by
    calc Y.card ≤ ((Ps.erase q).image (fun p : ℕ => Real.log p)).card + 1 := Finset.card_insert_le _ _
      _ ≤ (Ps.erase q).card + 1 := by gcongr; exact Finset.card_image_le
      _ = Ps.card := Finset.card_erase_add_one hq
  have hlr : Real.log r ∈ IntermediateField.adjoin ℚ
      ((fun j => tau j r) '' ↑(insert 0 W.L) ∪ ↑Y) := h.mem_adj_Y (Finset.mem_insert_self _ _)
  refine (h.trdeg_le_of_le (Y := Y) ?_).trans (by gcongr)
  rw [hsEPs, IntermediateField.adjoin_le_iff]
  rintro x (hx | hx)
  · exact IntermediateField.subset_adjoin _ _ (Or.inl hx)
  · rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hlr
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      by_cases hpq : p = q
      · rw [hpq, h.logq]; exact mul_mem (h.mem_adj_B h.G_mem_EP) hlr
      · exact h.mem_adj_Y (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hpq, hp⟩)))

/-- The SC lower bound: `trdeg ℚ(P) + |Ps| ≤ trdeg ℚ(P)(logs)`. -/
theorem sc_lower (hSC : SchanuelConjecture) {κ : Type} [Fintype κ] (σ : κ → ℕ)
    (hσ : ∀ k, σ k ∈ insert 0 W.L) (hind : AlgebraicIndependent ℚ (fun k => tau (σ k) r))
    {Ps : Finset ℕ} (hPs : ∀ p ∈ Ps, p.Prime) (hPB : hsPB W ⊆ Ps) :
    ((Fintype.card κ + Ps.card : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ (hsEPs W r Ps) := by
  have hz := hs_log_indep (fun k => tau (σ k) r) (fun k => tau_pos _ h.r0)
    (hs_zpow_indep _ (fun k => tau_pos _ h.r0) hind) (Subtype.val : Ps → ℕ)
    Subtype.val_injective (fun p => hPs p.1 p.2)
  have := hs_sc_card_le hSC _ hz (hsEPs W r Ps) ?_ ?_
  · rwa [Fintype.card_sum, Fintype.card_coe] at this
  · rintro (k | p)
    · exact h.logtau_mem hPB (hσ k)
    · exact h.logp_mem p.2
  · rintro (k | p)
    · simp only [Sum.elim_inl]
      rw [Real.exp_log (tau_pos _ h.r0)]
      exact h.EP_le Ps (h.tau_mem_EP (hσ k))
    · simp only [Sum.elim_inr]
      rw [Real.exp_log (by exact_mod_cast (hPs p.1 p.2).pos)]
      exact natCast_mem _ _

end HCtx

end
end SEANAT

/-! ### Pure case development, part 5 -/

namespace SEANAT
open MvPolynomial
noncomputable section

theorem hs_card_contra' {T : Cardinal} {n : ℕ} (h1 : ((n + 1 : ℕ) : Cardinal) ≤ T) (h2 : T ≤ n) :
    False := by
  have := h1.trans h2
  norm_cast at this
  omega

theorem hs_exp_zmul_log {x : ℝ} (hx : 0 < x) (n : ℤ) : Real.exp (n * Real.log x) = x ^ n := by
  rw [exp_int_mul', Real.exp_log hx]

namespace HCtx

variable {G : NatFun} {W : World} {q : ℕ} {r : ℝ} (h : HCtx G W q r)
include h

/-- Key step (Proposition 14.30): under SC, `ln r` and the `ln p` (`p ≠ q`) are linearly
independent over `ℚ(P)` (the only relation among the logarithms is `ln q = G(r) ln r`). -/
theorem key (hSC : SchanuelConjecture) {κ : Type} [Fintype κ] (σ : κ → ℕ)
    (hσ : ∀ k, σ k ∈ insert 0 W.L) (hind : AlgebraicIndependent ℚ (fun k => tau (σ k) r))
    (htr : Algebra.trdeg ℚ (hsEP W r) = Fintype.card κ)
    {Ps : Finset ℕ} (hPs : ∀ p ∈ Ps, p.Prime) (hq : q ∈ Ps) (hPB : hsPB W ⊆ Ps)
    {a : ℝ} {b : ℕ → ℝ} (ha : a ∈ hsEP W r) (hb : ∀ p, b p ∈ hsEP W r)
    (hrel : a * Real.log r + ∑ p ∈ Ps.erase q, b p * Real.log p = 0) :
    a = 0 ∧ ∀ p ∈ Ps.erase q, b p = 0 := by
  classical
  by_contra hne
  obtain ⟨Y, hYc, hY⟩ : ∃ Y : Finset ℝ, Y.card + 1 ≤ Ps.card ∧ hsEPs W r Ps ≤
      IntermediateField.adjoin ℚ ((fun j => tau j r) '' ↑(insert 0 W.L) ∪ ↑Y) := by
    have hgen : ∀ Y : Finset ℝ, Real.log r ∈ IntermediateField.adjoin ℚ
          ((fun j => tau j r) '' ↑(insert 0 W.L) ∪ ↑Y) →
        (∀ p ∈ Ps.erase q, Real.log p ∈ IntermediateField.adjoin ℚ
          ((fun j => tau j r) '' ↑(insert 0 W.L) ∪ ↑Y)) →
        hsEPs W r Ps ≤ IntermediateField.adjoin ℚ ((fun j => tau j r) '' ↑(insert 0 W.L) ∪ ↑Y) := by
      intro Y hr hP
      rw [hsEPs, IntermediateField.adjoin_le_iff]
      rintro x (hx | hx)
      · exact IntermediateField.subset_adjoin _ _ (Or.inl hx)
      · rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hr
        · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
          by_cases hpq : p = q
          · rw [hpq, h.logq]; exact mul_mem (h.mem_adj_B h.G_mem_EP) hr
          · exact hP p (Finset.mem_erase.mpr ⟨hpq, hp⟩)
    have hcq := Finset.card_erase_add_one hq
    by_cases ha0 : a = 0
    · have : ∃ p0 ∈ Ps.erase q, b p0 ≠ 0 := by
        by_contra hc; push Not at hc; exact hne ⟨ha0, hc⟩
      obtain ⟨p0, hp0, hb0⟩ := this
      have hcp := Finset.card_erase_add_one hp0
      refine ⟨insert (Real.log r) (((Ps.erase q).erase p0).image (fun p : ℕ => Real.log p)), ?_, ?_⟩
      · calc _ ≤ (((Ps.erase q).erase p0).image (fun p : ℕ => Real.log p)).card + 1 + 1 := by
              gcongr; exact Finset.card_insert_le _ _
          _ ≤ ((Ps.erase q).erase p0).card + 1 + 1 := by gcongr; exact Finset.card_image_le
          _ = Ps.card := by omega
      · have hr := h.mem_adj_Y (Finset.mem_insert_self (Real.log r)
          (((Ps.erase q).erase p0).image (fun p : ℕ => Real.log p)))
        refine hgen _ hr fun p hp => ?_
        by_cases hpp : p = p0
        · subst hpp
          rw [ha0, zero_mul, zero_add, ← Finset.add_sum_erase _ _ hp0] at hrel
          have : Real.log p = -(∑ x ∈ (Ps.erase q).erase p, b x * Real.log x) / b p := by
            field_simp; linarith
          rw [this]
          refine div_mem (neg_mem (sum_mem fun x hx => mul_mem (h.mem_adj_B (hb x))
            (h.mem_adj_Y (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx))))) (h.mem_adj_B (hb p))
        · exact h.mem_adj_Y (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
            (Finset.mem_erase.mpr ⟨hpp, hp⟩)))
    · refine ⟨(Ps.erase q).image (fun p : ℕ => Real.log p), ?_, ?_⟩
      · calc _ ≤ (Ps.erase q).card + 1 := by gcongr; exact Finset.card_image_le
          _ = Ps.card := hcq
      · have hp : ∀ p ∈ Ps.erase q, Real.log p ∈ IntermediateField.adjoin ℚ
            ((fun j => tau j r) '' ↑(insert 0 W.L) ∪
              ↑((Ps.erase q).image (fun p : ℕ => Real.log p))) :=
          fun p hp => h.mem_adj_Y (Finset.mem_image_of_mem _ hp)
        refine hgen _ ?_ hp
        have : Real.log r = -(∑ p ∈ Ps.erase q, b p * Real.log p) / a := by
          field_simp; linarith
        rw [this]
        exact div_mem (neg_mem (sum_mem fun p hp' => mul_mem (h.mem_adj_B (hb p)) (hp p hp')))
          (h.mem_adj_B ha)
  have hup := h.trdeg_le_of_le hY
  have hlow := h.sc_lower hSC σ hσ hind hPs hPB
  rw [htr] at hup
  refine hs_card_contra hlow ?_
  calc Algebra.trdeg ℚ (hsEPs W r Ps) + 1 ≤ (Fintype.card κ : Cardinal) + Y.card + 1 := by gcongr
    _ ≤ ((Fintype.card κ + Ps.card : ℕ) : Cardinal) := by
      exact_mod_cast (show Fintype.card κ + Y.card + 1 ≤ Fintype.card κ + Ps.card by omega)

/-- DEC (Lemma T setup, from SC): every coordinate has a power equal to a rational times a
Laurent monomial in a transcendence basis. -/
theorem dec (hSC : SchanuelConjecture) {κ : Type} [Fintype κ] (σ : κ → ℕ)
    (hσ : ∀ k, σ k ∈ insert 0 W.L) (hind : AlgebraicIndependent ℚ (fun k => tau (σ k) r))
    (htr : Algebra.trdeg ℚ (hsEP W r) = Fintype.card κ) {j : ℕ} (hj : j ∈ insert 0 W.L) :
    ∃ D : ℕ, 0 < D ∧ ∃ c : ℚ, ∃ w : κ → ℤ, tau j r ^ D = c * ∏ k, tau (σ k) r ^ w k := by
  classical
  set Ps := insert q (hsPB W) with hPsdef
  have hPs : ∀ p ∈ Ps, p.Prime := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact h.prime
    · exact h.prime_of_PB hp
  have hPB : hsPB W ⊆ Ps := Finset.subset_insert _ _
  have hz := hs_log_indep (fun k => tau (σ k) r) (fun k => tau_pos _ h.r0)
    (hs_zpow_indep _ (fun k => tau_pos _ h.r0) hind) (Subtype.val : Ps → ℕ)
    Subtype.val_injective (fun p => hPs p.1 p.2)
  set z : κ ⊕ Ps → ℝ := Sum.elim (fun k => Real.log (tau (σ k) r))
    (fun p => Real.log ((p : ℕ) : ℝ)) with hzdef
  have hmem : Real.log (tau j r) ∈ Submodule.span ℚ (Set.range z) := by
    by_contra hns
    have hli := linearIndependent_option'.mpr ⟨hz, hns⟩
    have := hs_sc_card_le hSC _ hli (hsEPs W r Ps) ?_ ?_
    · rw [Fintype.card_option, Fintype.card_sum, Fintype.card_coe] at this
      have hup := h.trdeg_EPs_le (Finset.mem_insert_self q _ : q ∈ Ps)
      rw [htr] at hup
      exact hs_card_contra' this (by exact_mod_cast hup)
    · rintro (_ | (k | p))
      · exact h.logtau_mem hPB hj
      · exact h.logtau_mem hPB (hσ k)
      · exact h.logp_mem p.2
    · rintro (_ | (k | p))
      · show Real.exp (Real.log (tau j r)) ∈ _
        rw [Real.exp_log (tau_pos _ h.r0)]
        exact h.EP_le Ps (h.tau_mem_EP hj)
      · show Real.exp (Real.log (tau (σ k) r)) ∈ _
        rw [Real.exp_log (tau_pos _ h.r0)]
        exact h.EP_le Ps (h.tau_mem_EP (hσ k))
      · show Real.exp (Real.log ((p : ℕ) : ℝ)) ∈ _
        rw [Real.exp_log (by exact_mod_cast (hPs p.1 p.2).pos)]
        exact natCast_mem _ _
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hmem
  obtain ⟨D, hD, hn⟩ := hs_common_den c
  choose n hn using hn
  refine ⟨D, hD, ∏ p : Ps, ((p : ℕ) : ℚ) ^ n (Sum.inr p), fun k => n (Sum.inl k), ?_⟩
  have h1 : ((D : ℤ) : ℝ) * Real.log (tau j r) = ∑ i, (n i : ℝ) * z i := by
    rw [← hc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := congrArg (fun x : ℚ => (x : ℝ)) (hn i)
    push_cast at this
    rw [Rat.smul_def, ← this]; push_cast; ring
  have h2 := congrArg Real.exp h1
  rw [Real.exp_sum, Fintype.prod_sum_type, hs_exp_zmul_log (tau_pos _ h.r0), zpow_natCast] at h2
  rw [h2]
  simp only [hzdef, Sum.elim_inl, Sum.elim_inr]
  rw [Finset.prod_congr rfl (fun k _ => hs_exp_zmul_log (tau_pos (σ k) h.r0) (n (Sum.inl k))),
    Finset.prod_congr rfl (fun (p : Ps) _ => hs_exp_zmul_log
      (by exact_mod_cast (hPs p.1 p.2).pos : (0:ℝ) < ((p : ℕ) : ℝ)) (n (Sum.inr p)))]
  push_cast
  ring

end HCtx

end
end SEANAT

/-! ### Pure case development, part 6 -/

namespace SEANAT
open MvPolynomial
noncomputable section

theorem hs_log_nat {n : ℕ} (hn : n ≠ 0) (Ps : Finset ℕ) (hsub : n.primeFactors ⊆ Ps) :
    Real.log (n : ℝ) = ∑ p ∈ Ps, (n.factorization p : ℝ) * Real.log p := by
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  rw [Finsupp.prod, Nat.support_factorization]
  push_cast
  rw [Real.log_prod (fun p hp => pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero))]
  simp only [Real.log_pow]
  refine Finset.sum_subset hsub fun p _ hp => ?_
  rw [← Nat.support_factorization] at hp
  rw [Finsupp.notMem_support_iff.mp hp]; simp

/-- `y` has a power equal to a rational times a Laurent monomial in `R`. -/
def hsInM {κ : Type} [Fintype κ] (R : κ → ℝ) (y : ℝ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∃ c : ℚ, ∃ γ : κ → ℤ, y ^ d = c * ∏ k, R k ^ γ k

theorem hsInM_pow_d {κ : Type} [Fintype κ] {R : κ → ℝ} {y : ℝ} {d : ℕ} {c : ℚ} {γ : κ → ℤ}
    (h : y ^ d = c * ∏ k, R k ^ γ k) (n : ℕ) :
    y ^ (d * n) = ((c ^ n : ℚ) : ℝ) * ∏ k, R k ^ ((n : ℤ) * γ k) := by
  rw [pow_mul, h, mul_pow, ← Finset.prod_pow]
  push_cast
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← zpow_natCast, ← zpow_mul, mul_comm]

theorem hsInM_one {κ : Type} [Fintype κ] (R : κ → ℝ) : hsInM R 1 :=
  ⟨1, one_pos, 1, 0, by simp⟩

theorem hsInM_mul {κ : Type} [Fintype κ] {R : κ → ℝ} (hR : ∀ k, R k ≠ 0) {y z : ℝ}
    (hy : hsInM R y) (hz : hsInM R z) : hsInM R (y * z) := by
  obtain ⟨d1, hd1, c1, γ1, h1⟩ := hy
  obtain ⟨d2, hd2, c2, γ2, h2⟩ := hz
  refine ⟨d1 * d2, Nat.mul_pos hd1 hd2, c1 ^ d2 * c2 ^ d1, fun k => d2 * γ1 k + d1 * γ2 k, ?_⟩
  rw [mul_pow, hsInM_pow_d h1 d2, mul_comm d1 d2, hsInM_pow_d h2 d1]
  push_cast
  rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [zpow_add₀ (hR k)]

theorem hsInM_pow {κ : Type} [Fintype κ] {R : κ → ℝ} (hR : ∀ k, R k ≠ 0) {y : ℝ}
    (hy : hsInM R y) (n : ℕ) : hsInM R (y ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact hsInM_one R
  | succ n ih => rw [pow_succ]; exact hsInM_mul hR ih hy

/-- A common exponent for finitely many elements. -/
theorem hsInM_common {κ ι : Type} [Fintype κ] [Fintype ι] {R : κ → ℝ} {x : ι → ℝ}
    (hx : ∀ i, hsInM R (x i)) :
    ∃ d : ℕ, 0 < d ∧ ∃ c : ι → ℚ, ∃ γ : ι → κ → ℤ, ∀ i, x i ^ d = c i * ∏ k, R k ^ γ i k := by
  classical
  choose d hd c γ h using hx
  refine ⟨∏ i, d i, Finset.prod_pos fun i _ => hd i,
    fun i => c i ^ (∏ j ∈ Finset.univ.erase i, d j),
    fun i k => ((∏ j ∈ Finset.univ.erase i, d j : ℕ) : ℤ) * γ i k, fun i => ?_⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), hsInM_pow_d (h i)]

namespace HCtx

variable {G : NatFun} {W : World} {q : ℕ} {r : ℝ} (h : HCtx G W q r)
include h

theorem mono_pos (A : ℕ →₀ ℕ) : 0 < evalAt (monomial A (1 : ℚ)) r := by
  rw [hs_evalAt_monomial, map_one, one_mul, Finsupp.prod]
  exact Finset.prod_pos fun j _ => pow_pos (tau_pos j h.r0) _

theorem hsEx_mem (A : ℕ →₀ ℕ) : hsEx W r A ∈ hsEP W r := by
  refine add_mem (natCast_mem _ _) (sum_mem fun l hl => mul_mem (natCast_mem _ _) ?_)
  exact h.expo_mem_EP (Finset.mem_filter.mp hl).1

theorem hsEp_mem (p : ℕ) (A : ℕ →₀ ℕ) : hsEp W r p A ∈ hsEP W r :=
  sum_mem fun l hl => mul_mem (natCast_mem _ _) (h.expo_mem_EP (Finset.mem_filter.mp hl).1)

theorem hsEp_q (A : ℕ →₀ ℕ) : hsEp W r q A = 0 := by
  rw [hsEp, h.hsLp_q, Finset.sum_empty]

/-- Proposition S (i) (Proposition 14.30, under SC): if `A(t)/A'(t) = c ∈ ℚ`, then
`E_x(A) - E_x(A') = b G(r)` with `b ∈ ℤ`, and `E_p(A) - E_p(A') ∈ ℤ` for `p ≠ q`. -/
theorem propS (hSC : SchanuelConjecture) {κ : Type} [Fintype κ] (σ : κ → ℕ)
    (hσ : ∀ k, σ k ∈ insert 0 W.L) (hind : AlgebraicIndependent ℚ (fun k => tau (σ k) r))
    (htr : Algebra.trdeg ℚ (hsEP W r) = Fintype.card κ) {A A' : ℕ →₀ ℕ}
    (hA : ∀ j ∈ A.support, j ∈ insert 0 W.L) (hA' : ∀ j ∈ A'.support, j ∈ insert 0 W.L)
    {c : ℚ} (hc : evalAt (monomial A (1 : ℚ)) r = c * evalAt (monomial A' (1 : ℚ)) r) :
    ∃ b : ℤ, hsEx W r A - hsEx W r A' = b * value G r ∧
      ∀ p : ℕ, p ≠ q → ∃ k : ℤ, hsEp W r p A - hsEp W r p A' = k := by
  classical
  have hA0 := h.mono_pos A
  have hA'0 := h.mono_pos A'
  have hc0 : (0 : ℝ) < c := by
    have : (c : ℝ) = evalAt (monomial A (1 : ℚ)) r / evalAt (monomial A' (1 : ℚ)) r := by
      rw [hc, mul_div_assoc, div_self hA'0.ne', mul_one]
    rw [this]; exact div_pos hA0 hA'0
  have hcq : 0 < c := by exact_mod_cast hc0
  set Ps := insert q (hsPB W ∪ c.num.natAbs.primeFactors ∪ c.den.primeFactors) with hPsdef
  have hPs : ∀ p ∈ Ps, p.Prime := by
    intro p hp
    simp only [hPsdef, Finset.mem_insert, Finset.mem_union] at hp
    rcases hp with rfl | (hp | hp) | hp
    · exact h.prime
    · exact h.prime_of_PB hp
    · exact Nat.prime_of_mem_primeFactors hp
    · exact Nat.prime_of_mem_primeFactors hp
  have hq : q ∈ Ps := Finset.mem_insert_self _ _
  have hPB : hsPB W ⊆ Ps := fun p hp => by simp [hPsdef, hp]
  set v : ℕ → ℤ := fun p => (c.num.natAbs.factorization p : ℤ) - (c.den.factorization p : ℤ)
  have hlogc : Real.log c = ∑ p ∈ Ps, (v p : ℝ) * Real.log p := by
    have hnum : c.num.natAbs ≠ 0 := by
      rw [Int.natAbs_ne_zero]; exact (Rat.num_pos.mpr hcq).ne'
    have hcc : (c : ℝ) = (c.num.natAbs : ℝ) / (c.den : ℝ) := by
      have e : ((c.num.natAbs : ℕ) : ℝ) = (c.num : ℝ) := by
        rw [Nat.cast_natAbs, Int.cast_abs, abs_of_pos (by exact_mod_cast Rat.num_pos.mpr hcq)]
      rw [e, Rat.cast_def]
    rw [hcc, Real.log_div (by exact_mod_cast hnum) (by exact_mod_cast c.den_ne_zero),
      hs_log_nat hnum Ps (fun p hp => by simp [hPsdef, hp]),
      hs_log_nat c.den_ne_zero Ps (fun p hp => by simp [hPsdef, hp]), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [v]; push_cast; ring
  have hmain : Real.log (evalAt (monomial A (1 : ℚ)) r) - Real.log (evalAt (monomial A' (1 : ℚ)) r) =
      Real.log c := by
    rw [hc, Real.log_mul hc0.ne' hA'0.ne']; ring
  rw [h.log_mono A hA Ps hPB, h.log_mono A' hA' Ps hPB, hlogc,
    ← Finset.add_sum_erase _ _ hq, ← Finset.add_sum_erase _ _ hq, ← Finset.add_sum_erase _ _ hq,
    h.hsEp_q, h.hsEp_q, h.logq] at hmain
  have hrel : (hsEx W r A - hsEx W r A' - (v q : ℝ) * value G r) * Real.log r +
      ∑ p ∈ Ps.erase q, (hsEp W r p A - hsEp W r p A' - v p) * Real.log p = 0 := by
    have e1 : ∑ p ∈ Ps.erase q, (hsEp W r p A - hsEp W r p A' - v p) * Real.log p =
        ∑ p ∈ Ps.erase q, hsEp W r p A * Real.log p - ∑ p ∈ Ps.erase q, hsEp W r p A' * Real.log p -
          ∑ p ∈ Ps.erase q, (v p : ℝ) * Real.log p := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_; ring
    rw [e1]; linarith
  obtain ⟨ha, hb⟩ := h.key hSC σ hσ hind htr hPs hq hPB
    (sub_mem (sub_mem (h.hsEx_mem A) (h.hsEx_mem A')) (mul_mem (intCast_mem _ _) h.G_mem_EP))
    (fun p => sub_mem (sub_mem (h.hsEp_mem p A) (h.hsEp_mem p A')) (intCast_mem _ _)) hrel
  refine ⟨v q, by linarith, fun p hpq => ?_⟩
  by_cases hp : p ∈ Ps
  · exact ⟨v p, by linarith [hb p (Finset.mem_erase.mpr ⟨hpq, hp⟩)]⟩
  · have hpb : p ∉ hsPB W := fun h' => hp (hPB h')
    refine ⟨0, ?_⟩
    simp [hsEp, h.hsLp_empty hpb]

end HCtx

end
end SEANAT

/-! ### Pure case development, part 7 -/

namespace SEANAT
open MvPolynomial
noncomputable section

/-- `A_l - A'_l`. -/
def hsDl (A A' : ℕ →₀ ℕ) (l : ℕ) : ℚ := (A l : ℚ) - A' l

/-- The relation on the base `X_0`: `(k - k') + Σ (c_l - c'_l) q_l - b G`. -/
def hsFx (W : World) (G : NatFun) (A A' : ℕ →₀ ℕ) (b : ℚ) : MvPolynomial ℕ ℚ :=
  C (hsDl A A' 0) + ∑ l ∈ hsLx W, monomial (expoM l) (hsDl A A' l) -
    C b * map (Nat.castRingHom ℚ) (P G)

/-- The relation on the base `p`: `Σ (c_l - c'_l) q_l - b_p`. -/
def hsFp (W : World) (A A' : ℕ →₀ ℕ) (p : ℕ) (k : ℚ) : MvPolynomial ℕ ℚ :=
  ∑ l ∈ hsLp W p, monomial (expoM l) (hsDl A A' l) - C k

theorem hs_evalAt_eq_sum {R : Type*} [CommSemiring R] [Algebra R ℝ] (F : MvPolynomial ℕ R) (r : ℝ) :
    evalAt F r = ∑ m ∈ F.support, algebraMap R ℝ (coeff m F) * evalAt (monomial m (1 : R)) r := by
  conv_lhs => rw [F.as_sum]
  rw [evalAt, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [aeval_monomial, evalAt, aeval_monomial]; simp

theorem hs_aeval_expoM (l : ℕ) (d : ℚ) (r : ℝ) :
    aeval (fun j => tau j r) (monomial (expoM l) d) = d * aeval (fun j => tau j r) (expo l) := by
  rw [expo_eq_M, aeval_monomial, aeval_monomial]; simp

theorem hs_aeval_mapP (G : NatFun) {r : ℝ} (hr : 0 < r) :
    aeval (fun j => tau j r) (map (Nat.castRingHom ℚ) (P G)) = value G r := by
  rw [value_eq_evalAt G hr, evalAt,
    show Nat.castRingHom ℚ = algebraMap ℕ ℚ from rfl, aeval_map_algebraMap]

theorem hs_coeff_sum_expoM (s : Finset ℕ) (d : ℕ → ℚ) (m : ℕ →₀ ℕ) :
    coeff m (∑ l ∈ s, monomial (expoM l) (d l)) = ∑ l ∈ s, if expoM l = m then d l else 0 := by
  rw [coeff_sum]; simp only [coeff_monomial]

theorem hs_evalAt_Fx (W : World) (G : NatFun) (A A' : ℕ →₀ ℕ) (b : ℚ) {r : ℝ} (hr : 0 < r) :
    evalAt (hsFx W G A A' b) r = hsEx W r A - hsEx W r A' - b * value G r := by
  simp only [hsFx, hsEx, hsDl, evalAt, map_sub, map_add, map_mul, map_sum, aeval_C,
    hs_aeval_expoM, hs_aeval_mapP G hr, eq_ratCast, Rat.cast_sub, Rat.cast_natCast, sub_mul,
    Finset.sum_sub_distrib]
  ring

theorem hs_evalAt_Fp (W : World) (A A' : ℕ →₀ ℕ) (p : ℕ) (k : ℚ) (r : ℝ) :
    evalAt (hsFp W A A' p k) r = hsEp W r p A - hsEp W r p A' - k := by
  simp only [hsFp, hsEp, hsDl, evalAt, map_sub, map_sum, aeval_C,
    hs_aeval_expoM, eq_ratCast, Rat.cast_sub, Rat.cast_natCast, sub_mul, Finset.sum_sub_distrib]

/-- Distinct indices with the same base have distinct exponent monomials. -/
theorem hs_expoM_inj {l l' : ℕ} (hl : 1 ≤ l) (hl' : 1 ≤ l') (hb : base l = base l')
    (he : expoM l = expoM l') : l = l' :=
  index_eq hl hl' hb (by rw [expo_eq_M, expo_eq_M, he])

theorem hs_coeff_sum_single (W : World) {s : Finset ℕ} (hs : s ⊆ W.L) {β : MvPolynomial ℕ ℤ}
    (hβ : ∀ l ∈ s, base l = β) (d : ℕ → ℚ) {l0 : ℕ} (hl0 : l0 ∈ s) :
    coeff (expoM l0) (∑ l ∈ s, monomial (expoM l) (d l)) = d l0 := by
  rw [hs_coeff_sum_expoM, Finset.sum_eq_single l0]
  · rw [if_pos rfl]
  · intro l hl hne
    rw [if_neg]
    intro he
    exact hne (hs_expoM_inj (W.L_pos l (hs hl)) (W.L_pos l0 (hs hl0))
      (by rw [hβ l hl, hβ l0 hl0]) he)
  · intro h; exact absurd hl0 h

namespace HCtx

variable {G : NatFun} {W : World} {q : ℕ} {r : ℝ} (h : HCtx G W q r)
include h

theorem hsLx_sub : hsLx W ⊆ W.L := Finset.filter_subset _ _
theorem hsLp_sub (p : ℕ) : hsLp W p ⊆ W.L := Finset.filter_subset _ _

/-- Step of the proof of Theorem H: if the relations of the bases are trivial identities, `A = A'`. -/
theorem reduce {A A' : ℕ →₀ ℕ} (hA : ∀ j ∈ A.support, j ∈ insert 0 W.L)
    (hA' : ∀ j ∈ A'.support, j ∈ insert 0 W.L) (hx : hsFx W G A A' 0 = 0)
    (k : ℕ → ℚ) (hp : ∀ p, hsFp W A A' p (k p) = 0) : A = A' := by
  classical
  have hd : ∀ j, hsDl A A' j = 0 → A j = A' j := by
    intro j hj; simp only [hsDl, sub_eq_zero] at hj; exact_mod_cast hj
  ext j
  by_cases hj : j ∈ insert 0 W.L
  · apply hd
    rcases Finset.mem_insert.mp hj with rfl | hl
    · have := congrArg (coeff 0) hx
      rw [hsFx, coeff_sub, coeff_add, coeff_C, if_pos rfl, hs_coeff_sum_expoM,
        Finset.sum_eq_zero (fun l _ => if_neg (expoM_ne_zero l)), C_0, zero_mul, coeff_zero] at this
      simpa using this
    · by_cases hx0 : base j = X 0
      · have hjx : j ∈ hsLx W := Finset.mem_filter.mpr ⟨hl, hx0⟩
        have := congrArg (coeff (expoM j)) hx
        rw [hsFx, coeff_sub, coeff_add, coeff_C, if_neg (expoM_ne_zero j).symm,
          hs_coeff_sum_single W h.hsLx_sub (fun l hl => (Finset.mem_filter.mp hl).2) _ hjx,
          C_0, zero_mul, coeff_zero] at this
        simpa using this
      · have hb := (h.base_C hl hx0).2
        have hjp : j ∈ hsLp W (hsBP j) := Finset.mem_filter.mpr ⟨hl, hb⟩
        have := congrArg (coeff (expoM j)) (hp (hsBP j))
        rw [hsFp, coeff_sub, coeff_C, if_neg (expoM_ne_zero j).symm,
          hs_coeff_sum_single W (h.hsLp_sub _) (fun l hl => (Finset.mem_filter.mp hl).2) _ hjp,
          coeff_zero] at this
        simpa using this
  · rw [Finsupp.notMem_support_iff.mp (fun h' => hj (hA j h')),
      Finsupp.notMem_support_iff.mp (fun h' => hj (hA' j h'))]

end HCtx

end
end SEANAT

/-! ### Pure case development, part 8 -/

namespace SEANAT
open MvPolynomial
noncomputable section

/-- A monomial of `(*)_N`: variables of `W` of index `< N`, value `< q`. -/
def HGood (W : World) (q : ℕ) (r : ℝ) (N : ℕ) (m : ℕ →₀ ℕ) : Prop :=
  (∀ j ∈ m.support, j ∈ insert 0 W.L ∧ j < N) ∧ evalAt (monomial m (1 : ℚ)) r < q

theorem hs_supp_Fx {W : World} {G : NatFun} {A A' : ℕ →₀ ℕ} {b : ℚ} {m : ℕ →₀ ℕ}
    (hm : m ∈ (hsFx W G A A' b).support) :
    m = 0 ∨ (∃ l ∈ hsLx W, hsDl A A' l ≠ 0 ∧ m = expoM l) ∨ (b ≠ 0 ∧ m ∈ (P G).support) := by
  classical
  by_contra hc
  push Not at hc
  obtain ⟨h0, hl, hb⟩ := hc
  apply mem_support_iff.mp hm
  rw [hsFx, coeff_sub, coeff_add, coeff_C, if_neg (Ne.symm h0), hs_coeff_sum_expoM,
    Finset.sum_eq_zero, coeff_C_mul, coeff_map]
  · by_cases hb0 : b = 0
    · simp [hb0]
    · rw [notMem_support_iff.mp (hb hb0)]; simp
  · intro l hl'
    by_cases hd : hsDl A A' l = 0
    · simp [hd]
    · rw [if_neg (fun he => hl l hl' hd he.symm)]

theorem hs_supp_Fp {W : World} {A A' : ℕ →₀ ℕ} {p : ℕ} {k : ℚ} {m : ℕ →₀ ℕ}
    (hm : m ∈ (hsFp W A A' p k).support) :
    m = 0 ∨ ∃ l ∈ hsLp W p, hsDl A A' l ≠ 0 ∧ m = expoM l := by
  classical
  by_contra hc
  push Not at hc
  obtain ⟨h0, hl⟩ := hc
  apply mem_support_iff.mp hm
  rw [hsFp, coeff_sub, coeff_C, if_neg (Ne.symm h0), hs_coeff_sum_expoM, Finset.sum_eq_zero, sub_zero]
  intro l hl'
  by_cases hd : hsDl A A' l = 0
  · simp [hd]
  · rw [if_neg (fun he => hl l hl' hd he.symm)]

theorem hs_dl_mem {A A' : ℕ →₀ ℕ} {l : ℕ} (h : hsDl A A' l ≠ 0) :
    l ∈ A.support ∨ l ∈ A'.support := by
  by_contra hc
  push Not at hc
  apply h
  rw [hsDl, Finsupp.notMem_support_iff.mp hc.1, Finsupp.notMem_support_iff.mp hc.2]; simp

namespace HCtx

variable {G : NatFun} {W : World} {q : ℕ} {r : ℝ} (h : HCtx G W q r)
include h

theorem good_zero (N : ℕ) : HGood W q r N 0 := by
  refine ⟨by simp, ?_⟩
  rw [hs_evalAt_monomial]; simp; exact_mod_cast h.prime.one_lt

theorem good_expoM {l N : ℕ} (hl : l ∈ W.L) (hlN : l ≤ N) : HGood W q r N (expoM l) := by
  refine ⟨fun j hj => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := h.expo_vars hl hj; exact ⟨h1, by omega⟩
  · have := hs_aeval_expoM l 1 r
    rw [Rat.cast_one, one_mul] at this
    rw [evalAt, this]; exact h.expo_lt_q hl

theorem monoInM {κ : Type} [Fintype κ] (σ : κ → ℕ) (hdec : ∀ j ∈ insert 0 W.L,
      ∃ D : ℕ, 0 < D ∧ ∃ c : ℚ, ∃ w : κ → ℤ, tau j r ^ D = c * ∏ k, tau (σ k) r ^ w k)
    {A : ℕ →₀ ℕ} (hA : ∀ j ∈ A.support, j ∈ insert 0 W.L) :
    hsInM (fun k => tau (σ k) r) (evalAt (monomial A (1 : ℚ)) r) := by
  rw [hs_evalAt_monomial, map_one, one_mul, Finsupp.prod]
  have hR : ∀ k, tau (σ k) r ≠ 0 := fun k => (tau_pos _ h.r0).ne'
  refine Finset.prod_induction _ _ (fun a b ha hb => hsInM_mul hR ha hb) (hsInM_one _) ?_
  intro j hj
  exact hsInM_pow hR (hdec j (hA j hj)) _

/-- Step of the proof of Theorem H: `0 ≤ E_A(r) < G(r)` when `A(t) < q`. -/
theorem ex_bounds {A : ℕ →₀ ℕ} (hA : ∀ j ∈ A.support, j ∈ insert 0 W.L)
    (hq : evalAt (monomial A (1 : ℚ)) r < q) : 0 ≤ hsEx W r A ∧ hsEx W r A < value G r := by
  have hexp : ∀ l ∈ W.L, 0 ≤ evalAt (expo l) r := fun l _ => (evalAt_expo_pos l h.r0).le
  refine ⟨add_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun l hl =>
    mul_nonneg (Nat.cast_nonneg _) (hexp l (Finset.mem_filter.mp hl).1)), ?_⟩
  have h1 := h.log_mono A hA (hsPB W) le_rfl
  have h2 : 0 ≤ ∑ p ∈ hsPB W, hsEp W r p A * Real.log p :=
    Finset.sum_nonneg fun p _ => mul_nonneg (Finset.sum_nonneg fun l hl =>
      mul_nonneg (Nat.cast_nonneg _) (hexp l (Finset.mem_filter.mp hl).1))
        (Real.log_natCast_nonneg p)
  have h3 : Real.log (evalAt (monomial A (1 : ℚ)) r) < Real.log q :=
    Real.log_lt_log (h.mono_pos A) hq
  rw [h.logq] at h3
  have hlr : 0 < Real.log r := Real.log_pos h.r1
  have : hsEx W r A * Real.log r < value G r * Real.log r := by linarith
  exact lt_of_mul_lt_mul_right this hlr.le

theorem b_zero_of_bounds {A A' : ℕ →₀ ℕ} {b : ℤ}
    (hA : 0 ≤ hsEx W r A ∧ hsEx W r A < value G r) (hA' : 0 ≤ hsEx W r A' ∧ hsEx W r A' < value G r)
    (hb : hsEx W r A - hsEx W r A' = b * value G r) : b = 0 := by
  have hG := value_pos G h.r0
  have h1 : (b : ℝ) * value G r < 1 * value G r := by linarith
  have h2 : (-1 : ℝ) * value G r < b * value G r := by linarith
  have h1' := lt_of_mul_lt_mul_right h1 hG.le
  have h2' := lt_of_mul_lt_mul_right h2 hG.le
  have : (b : ℝ) < 1 := h1'
  have : (-1 : ℝ) < b := h2'
  have hb1 : b < 1 := by exact_mod_cast ‹(b : ℝ) < 1›
  have hb2 : -1 < b := by exact_mod_cast ‹(-1 : ℝ) < b›
  omega

/-- The prime parts `b_p` as a total function (`0` off the primes `≠ q` given by `propS`). -/
theorem exists_k {A A' : ℕ →₀ ℕ}
    (hk : ∀ p : ℕ, p ≠ q → ∃ k : ℤ, hsEp W r p A - hsEp W r p A' = k) :
    ∃ k : ℕ → ℚ, ∀ p, evalAt (hsFp W A A' p (k p)) r = 0 := by
  classical
  refine ⟨fun p => if hp : p = q then 0 else ((hk p hp).choose : ℚ), fun p => ?_⟩
  rw [hs_evalAt_Fp]
  by_cases hp : p = q
  · subst hp; simp [h.hsEp_q]
  · simp only [dif_neg hp]
    have e := (hk p hp).choose_spec
    push_cast; linarith

set_option maxHeartbeats 1000000 in
theorem hstar_step (hSC : SchanuelConjecture) {κ : Type} [Fintype κ] (σ : κ → ℕ)
    (hσ : ∀ k, σ k ∈ insert 0 W.L) (hind : AlgebraicIndependent ℚ (fun k => tau (σ k) r))
    (htr : Algebra.trdeg ℚ (hsEP W r) = Fintype.card κ) (N : ℕ)
    (ih : ∀ n, N = n + 1 → ∀ F : MvPolynomial ℕ ℚ, (∀ m ∈ F.support, HGood W q r n m) →
      evalAt F r = 0 → F = 0)
    (F : MvPolynomial ℕ ℚ) (hgood : ∀ m ∈ F.support, HGood W q r N m) (hev : evalAt F r = 0) :
    F = 0 := by
  classical
  by_contra hF
  obtain ⟨m0, hm0⟩ := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hF)
  haveI : Nonempty {m // m ∈ F.support} := ⟨⟨m0, hm0⟩⟩
  have hsupp : ∀ m : {m // m ∈ F.support}, ∀ j ∈ m.1.support, j ∈ insert 0 W.L :=
    fun m j hj => ((hgood m.1 m.2).1 j hj).1
  obtain ⟨d, hd, cc, γ, hdec⟩ := hsInM_common (R := fun k => tau (σ k) r)
    (x := fun m : {m // m ∈ F.support} => evalAt (monomial m.1 (1 : ℚ)) r)
    (fun m => h.monoInM σ (fun j hj => h.dec hSC σ hσ hind htr hj) (hsupp m))
  have hrel : ∑ m : {m // m ∈ F.support}, coeff m.1 F * evalAt (monomial m.1 (1 : ℚ)) r = 0 := by
    rw [← hev, hs_evalAt_eq_sum, ← Finset.sum_coe_sort F.support]
    simp
  obtain ⟨i, j, hij, c, hc⟩ := exists_rat_ratio_of_rel
    (fun m : {m // m ∈ F.support} => evalAt (monomial m.1 (1 : ℚ)) r) (fun m => h.mono_pos m.1)
    (fun k => tau (σ k) r) (fun k => tau_pos _ h.r0) hind d hd cc γ hdec
    (fun m => coeff m.1 F) (fun m => mem_support_iff.mp m.2) hrel
  have hc' : evalAt (monomial i.1 (1 : ℚ)) r = c * evalAt (monomial j.1 (1 : ℚ)) r := by
    rw [← hc, div_mul_cancel₀ _ (h.mono_pos j.1).ne']
  apply hij
  apply Subtype.ext
  rcases N with _ | n
  · ext x
    by_cases hx : x ∈ i.1.support
    · exact absurd ((hgood i.1 i.2).1 x hx).2 (Nat.not_lt_zero _)
    · by_cases hx' : x ∈ j.1.support
      · exact absurd ((hgood j.1 j.2).1 x hx').2 (Nat.not_lt_zero _)
      · rw [Finsupp.notMem_support_iff.mp hx, Finsupp.notMem_support_iff.mp hx']
  · obtain ⟨b, hb, hk⟩ := h.propS hSC σ hσ hind htr (hsupp i) (hsupp j) hc'
    have hb0 : b = 0 := h.b_zero_of_bounds (h.ex_bounds (hsupp i) (hgood i.1 i.2).2)
      (h.ex_bounds (hsupp j) (hgood j.1 j.2).2) hb
    obtain ⟨k, hkev⟩ := h.exists_k hk
    have hlt : ∀ l, hsDl i.1 j.1 l ≠ 0 → l ≤ n := by
      intro l hl
      rcases hs_dl_mem hl with hl | hl
      · have := ((hgood i.1 i.2).1 l hl).2; omega
      · have := ((hgood j.1 j.2).1 l hl).2; omega
    refine h.reduce (hsupp i) (hsupp j) (ih n rfl _ ?_ ?_) k (fun p => ih n rfl _ ?_ (hkev p))
    · intro m hm
      rcases hs_supp_Fx hm with rfl | ⟨l, hl, hd, rfl⟩ | ⟨hb', -⟩
      · exact h.good_zero n
      · exact h.good_expoM (h.hsLx_sub hl) (hlt l hd)
      · exact absurd rfl hb'
    · rw [hs_evalAt_Fx _ _ _ _ _ h.r0, hb, hb0]; simp
    · intro m hm
      rcases hs_supp_Fp hm with rfl | ⟨l, hl, hd, rfl⟩
      · exact h.good_zero n
      · exact h.good_expoM (h.hsLp_sub p hl) (hlt l hd)

/-- Theorem H (Theorem 14.31), for the monomials of `W_G`: under SC the values at `r` of distinct
monomials of `W_G` of value `< q` are `ℚ`-linearly independent. Induction on a bound `N` of the
indices (in place of the height of 2.4: the indices of `q_l` are `< l`). -/
theorem hstar (hSC : SchanuelConjecture) {κ : Type} [Fintype κ] (σ : κ → ℕ)
    (hσ : ∀ k, σ k ∈ insert 0 W.L) (hind : AlgebraicIndependent ℚ (fun k => tau (σ k) r))
    (htr : Algebra.trdeg ℚ (hsEP W r) = Fintype.card κ) (N : ℕ) :
    ∀ F : MvPolynomial ℕ ℚ, (∀ m ∈ F.support, HGood W q r N m) → evalAt F r = 0 → F = 0 := by
  induction N with
  | zero => exact h.hstar_step hSC σ hσ hind htr 0 (fun n hn => absurd hn (by omega))
  | succ n ih => exact h.hstar_step hSC σ hσ hind htr (n + 1) (fun m hm => by
      rw [show m = n by omega]; exact ih)

end HCtx

end
end SEANAT

/-! ### Pure case development, part 9 -/

namespace SEANAT
open MvPolynomial
noncomputable section

namespace HCtx

variable {G : NatFun} {W : World} {q : ℕ} {r : ℝ} (h : HCtx G W q r)
include h

/-- For `G` non-constant, the relation on the base `X_0` cannot contain `b G` (a monomial of `G`
containing its largest variable is no `q_l`, `l ∈ W_G`). -/
theorem b_zero_of_Fx (hnc : ¬ ∃ c : ℕ, ∀ s, 0 < s → value G s = c) {A A' : ℕ →₀ ℕ} {b : ℚ}
    (hx : hsFx W G A A' b = 0) : b = 0 := by
  classical
  have hne : (P G).vars.Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty] at hem
    have h0 : ∀ m ∈ (P G).support, m = 0 := by
      intro m hm
      ext j
      by_contra hj
      have : j ∈ (P G).vars := (mem_vars_iff_mem_support j).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr hj⟩
      rw [hem] at this; simp at this
    apply hnc
    refine ⟨coeff 0 (P G), fun s hs => ?_⟩
    rw [value_eq_evalAt G hs, hs_evalAt_eq_sum]
    by_cases h0m : (0 : ℕ →₀ ℕ) ∈ (P G).support
    · rw [Finset.sum_eq_single_of_mem 0 h0m (fun m hm hne => absurd (h0 m hm) hne),
        hs_evalAt_monomial]; simp
    · rw [Finset.sum_eq_zero (fun m hm => absurd (h0 m hm ▸ hm) h0m)]
      rw [notMem_support_iff.mp h0m]; simp
  obtain ⟨M, hM, hMmax⟩ := Finset.exists_max_image (P G).vars id hne
  obtain ⟨m, hm, hMm⟩ := (mem_vars_iff_mem_support M).mp hM
  have hm0 : m ≠ 0 := by rintro rfl; simp at hMm
  have := congrArg (coeff m) hx
  rw [hsFx, coeff_sub, coeff_add, coeff_C, if_neg (Ne.symm hm0), hs_coeff_sum_expoM,
    Finset.sum_eq_zero, coeff_C_mul, coeff_map, coeff_zero] at this
  · have hc : ((Nat.castRingHom ℚ) (coeff m (P G))) ≠ 0 := by
      simpa using mem_support_iff.mp hm
    simp only [zero_add, zero_sub, neg_eq_zero, mul_eq_zero] at this
    exact this.resolve_right hc
  · intro l hl
    rw [if_neg]
    intro he
    have hlL := h.hsLx_sub hl
    have h1 := (h.expo_vars hlL (he ▸ hMm)).2
    have h2 := h.L_le_M hlL
    have h3 : (P G).vars.sup id ≤ M := Finset.sup_le fun j hj => hMmax j hj
    omega

theorem good_big {m : ℕ →₀ ℕ} (hm : ∀ j ∈ m.support, j ∈ insert 0 W.L)
    (hv : evalAt (monomial m (1 : ℚ)) r < q) : HGood W q r ((insert 0 W.L).sup id + 1) m :=
  ⟨fun j hj => ⟨hm j hj, by
    have : j ≤ (insert 0 W.L).sup id := Finset.le_sup (f := id) (hm j hj)
    omega⟩, hv⟩

/-- `Λ = 0` (Corollary A, first part): under SC, no non-trivial monomial relation `A(t) = c A'(t)`
holds among the variables of `W_G`. -/
theorem main (hSC : SchanuelConjecture) (hnc : ¬ ∃ c : ℕ, ∀ s, 0 < s → value G s = c)
    {A A' : ℕ →₀ ℕ} (hA : ∀ j ∈ A.support, j ∈ insert 0 W.L)
    (hA' : ∀ j ∈ A'.support, j ∈ insert 0 W.L) {c : ℚ}
    (hc : evalAt (monomial A (1 : ℚ)) r = c * evalAt (monomial A' (1 : ℚ)) r) : A = A' := by
  classical
  obtain ⟨κ, _, σ, hσ, hind, htr⟩ := hs_exists_basis (insert 0 W.L) (fun j => tau j r)
  have htr' : Algebra.trdeg ℚ (hsEP W r) = Fintype.card κ := htr
  obtain ⟨b, hb, hk⟩ := h.propS hSC σ hσ hind htr' hA hA' hc
  obtain ⟨k, hkev⟩ := h.exists_k hk
  have hLle : ∀ l ∈ W.L, l ≤ (insert 0 W.L).sup id + 1 := fun l hl => by
    have : l ≤ (insert 0 W.L).sup id := Finset.le_sup (f := id) (Finset.mem_insert_of_mem hl)
    omega
  have hgoodE : ∀ l ∈ W.L, HGood W q r ((insert 0 W.L).sup id + 1) (expoM l) :=
    fun l hl => h.good_expoM hl (hLle l hl)
  have hx := h.hstar hSC σ hσ hind htr' ((insert 0 W.L).sup id + 1) (hsFx W G A A' b) (by
      intro m hm
      rcases hs_supp_Fx hm with rfl | ⟨l, hl, -, rfl⟩ | ⟨-, hm⟩
      · exact h.good_zero ((insert 0 W.L).sup id + 1)
      · exact hgoodE l (h.hsLx_sub hl)
      · exact h.good_big (fun j hj => h.varsG ((mem_vars_iff_mem_support j).mpr ⟨m, hm, hj⟩))
          (h.mono_lt_q_G hm))
    (by rw [hs_evalAt_Fx _ _ _ _ _ h.r0, hb]; simp)
  have hb0 := h.b_zero_of_Fx hnc hx
  rw [hb0] at hx
  refine h.reduce hA hA' hx k (fun p => h.hstar hSC σ hσ hind htr' ((insert 0 W.L).sup id + 1) _ ?_ (hkev p))
  intro m hm
  rcases hs_supp_Fp hm with rfl | ⟨l, hl, -, rfl⟩
  · exact h.good_zero ((insert 0 W.L).sup id + 1)
  · exact hgoodE l (h.hsLp_sub p hl)

/-- Under SC, `r` and the `t_l` (`l ∈ W_G`) are multiplicatively free. -/
theorem mult_free (hSC : SchanuelConjecture) (hnc : ¬ ∃ c : ℕ, ∀ s, 0 < s → value G s = c)
    (v : ↥(insert 0 W.L) → ℤ) (c : ℚ) (hv : ∏ j, tau j.1 r ^ v j = (c : ℝ)) : v = 0 := by
  classical
  let A : ℕ →₀ ℕ := ∑ j : ↥(insert 0 W.L), Finsupp.single j.1 (v j).toNat
  let A' : ℕ →₀ ℕ := ∑ j : ↥(insert 0 W.L), Finsupp.single j.1 (-v j).toNat
  have hval : ∀ f : ↥(insert 0 W.L) → ℕ,
      evalAt (monomial (∑ j : ↥(insert 0 W.L), Finsupp.single j.1 (f j)) (1 : ℚ)) r =
        ∏ j, tau j.1 r ^ f j := by
    intro f
    rw [monomial_sum_one, evalAt, map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [aeval_monomial]; simp
  have happ : ∀ f : ↥(insert 0 W.L) → ℕ, ∀ j : ↥(insert 0 W.L),
      (∑ i : ↥(insert 0 W.L), Finsupp.single i.1 (f i)) j.1 = f j := by
    intro f j
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hij; rw [Finsupp.single_apply, if_neg (fun he => hij (Subtype.ext he))]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hsupp : ∀ f : ↥(insert 0 W.L) → ℕ, ∀ j ∈ (∑ i : ↥(insert 0 W.L),
      Finsupp.single i.1 (f i)).support, j ∈ insert 0 W.L := by
    intro f j hj
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hj)
    have := Finsupp.support_single_subset hi
    rw [Finset.mem_singleton.mp this]; exact i.2
  have hpos : ∀ j : ↥(insert 0 W.L), 0 < tau j.1 r := fun j => tau_pos _ h.r0
  have hc : evalAt (monomial A (1 : ℚ)) r = c * evalAt (monomial A' (1 : ℚ)) r := by
    rw [hval, hval, ← hv, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hpos j).ne']
    congr 1; omega
  have hAA := h.main hSC hnc (hsupp _) (hsupp _) hc
  funext j
  have := congrArg (fun F : ℕ →₀ ℕ => F j.1) hAA
  simp only [A, A', happ] at this
  simp only [Pi.zero_apply]
  omega

/-- The SC count with `Λ = 0`: `trdeg ℚ(r, t_l) ≥ |W_G| + 1`. -/
theorem card_le_trdeg (hSC : SchanuelConjecture) (hnc : ¬ ∃ c : ℕ, ∀ s, 0 < s → value G s = c) :
    (((insert 0 W.L).card : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ (hsEP W r) := by
  classical
  set Ps := insert q (hsPB W)
  have hPs : ∀ p ∈ Ps, p.Prime := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact h.prime
    · exact h.prime_of_PB hp
  have hPB : hsPB W ⊆ Ps := Finset.subset_insert _ _
  have hz := hs_log_indep (fun j : ↥(insert 0 W.L) => tau j.1 r) (fun j => tau_pos _ h.r0)
    (h.mult_free hSC hnc) (Subtype.val : Ps → ℕ) Subtype.val_injective (fun p => hPs p.1 p.2)
  have hlow := hs_sc_card_le hSC _ hz (hsEPs W r Ps) ?_ ?_
  · rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe] at hlow
    have hup := h.trdeg_EPs_le (Finset.mem_insert_self q _ : q ∈ Ps)
    obtain ⟨κ, _, σ, -, -, htr⟩ := hs_exists_basis (insert 0 W.L) (fun j => tau j r)
    have htr' : Algebra.trdeg ℚ (hsEP W r) = Fintype.card κ := htr
    rw [htr'] at hup ⊢
    have := hlow.trans hup
    have hP : Ps.card = (insert q (hsPB W)).card := rfl
    norm_cast at this ⊢
    omega
  · rintro (j | p)
    · exact h.logtau_mem hPB j.2
    · exact h.logp_mem p.2
  · rintro (j | p)
    · show Real.exp (Real.log (tau j.1 r)) ∈ _
      rw [Real.exp_log (tau_pos _ h.r0)]
      exact h.EP_le Ps (h.tau_mem_EP j.2)
    · show Real.exp (Real.log ((p : ℕ) : ℝ)) ∈ _
      rw [Real.exp_log (by exact_mod_cast (hPs p.1 p.2).pos)]
      exact natCast_mem _ _

end HCtx

end
end SEANAT

/-! ### Pure case development, part 10 -/

namespace SEANAT
open MvPolynomial
noncomputable section

theorem corollaryA' (hSC : SchanuelConjecture) {G : NatFun} (hG : IsPure G)
    (hnc : ¬ ∃ c : ℕ, ∀ s, 0 < s → value G s = c) {q : ℕ} (hq : q.Prime)
    {r : ℝ} (hrθ : Real.exp (Real.exp (-1)) < r) (hcross : r ^ value G r = q) :
    ∀ W, IsPure.IsWorldOf' G W → World.NoPureRelation W r := by
  intro W hW
  have h : HCtx G W q r := ⟨hG, hW, hq, hrθ, hcross⟩
  have hL0 : AlgebraicIndependent ℚ (fun j : ↥(insert 0 W.L) => tau j.1 r) := by
    apply indep_of_card_le
    have : Set.range (fun j : ↥(insert 0 W.L) => tau j.1 r) =
        (fun j => tau j r) '' ↑(insert 0 W.L) := by
      ext x; simp
    rw [this, Cardinal.mk_coe_finset]
    exact h.card_le_trdeg hSC hnc
  have hmem : ∀ v : {v : GVar // v ∈ W.genVars ∧ v.isLeft},
      Sum.elim id (fun _ => 0) v.1 ∈ insert 0 W.L := by
    rintro ⟨v, hv, hl⟩
    rcases v with j | ρ
    · rcases hv with (hv | ⟨k, hk, he⟩) | ⟨ρ, -, he⟩
      · have : j = 0 := Sum.inl_injective (Set.mem_singleton_iff.mp hv)
        subst this; exact Finset.mem_insert_self _ _
      · cases he; exact Finset.mem_insert_of_mem hk
      · cases he
    · simp at hl
  let e : {v : GVar // v ∈ W.genVars ∧ v.isLeft} → ↥(insert 0 W.L) := fun v => ⟨_, hmem v⟩
  have he : Function.Injective e := by
    rintro ⟨v, hv, hl⟩ ⟨w, hw, hl'⟩ hvw
    rcases v with j | ρ
    · rcases w with k | σ
      · have := congrArg Subtype.val hvw
        simp [e] at this
        subst this; rfl
      · simp at hl'
    · simp at hl
  have := hL0.comp e he
  show AlgebraicIndependent ℚ (fun v : {v : GVar // v ∈ W.genVars ∧ v.isLeft} ↦ genVal r v.1)
  convert this using 1
  funext v
  obtain ⟨v, hv, hl⟩ := v
  rcases v with j | ρ
  · rfl
  · simp at hl

end
end SEANAT

/-! ### Pure case development, part 11 -/

namespace SEANAT
open MvPolynomial
noncomputable section

theorem pc_isBase_C {p : ℕ} (hp : p.Prime) : IsBase (C (p : ℤ) : MvPolynomial ℕ ℤ) := by
  right
  refine ⟨fun a _ => by simp; exact_mod_cast hp.pos, ?_, ?_, ?_⟩
  · exact ((prime_C_iff ℕ).mpr (Nat.prime_iff_prime_int.mp hp)).irreducible
  · intro h1
    have := congrArg (coeff 0) h1
    rw [coeff_C, if_pos rfl, coeff_one, if_pos rfl] at this
    exact hp.one_lt.ne' (by exact_mod_cast this)
  · intro i h1
    have := congrArg (coeff (Finsupp.single i 1)) h1
    rw [coeff_X, coeff_C, if_neg (Finsupp.single_ne_zero.mpr one_ne_zero).symm] at this
    simp at this

/-- `W_G` with the base `q` added (the world `W⁻` of Lemma W for the pure case). -/
def pcWm (W : World) {q : ℕ} (hq : q.Prime) : World :=
  addBase W (C (q : ℤ)) (pc_isBase_C hq) (fun j hj => by rw [vars_C] at hj; simp at hj)

/-- The data (D) of Lemma W for H3 (Proposition 14.33): `D* = (G/c*) Λ_0 - (1/c*) Λ_q`. -/
def pcData (W : World) (G : NatFun) {q : ℕ} (hq : q.Prime) (mst : ℕ →₀ ℕ)
    (hm : coeff mst (P G) ≠ 0) (hm0 : mst ≠ 0) (hv : ∀ j ∈ (P G).vars, j ∈ insert 0 W.L) :
    WData where
  Wm := pcWm W hq
  M := C (((coeff mst (P G) : ℕ) : ℚ)⁻¹) * rename Sum.inl (map (Nat.castRingHom ℚ) (P G))
  mstar := mGV mst
  L' := C (((coeff mst (P G) : ℕ) : ℚ)⁻¹) * X (Sum.inr (C (q : ℤ)))
  M_mem := by
    rw [mem_supported]
    intro v hv'
    have hc : (((coeff mst (P G) : ℕ) : ℚ)⁻¹) ≠ 0 := by simpa using hm
    rw [Finset.mem_coe, vars_C_mul _ hc] at hv'
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (vars_rename _ _ hv')
    refine ⟨j, ?_, rfl⟩
    have := hv j (vars_map _ _ hj)
    simpa [pcWm, addBase] using this
  mstar_mem := by
    rw [mem_support_iff, coeff_C_mul, mGV, coeff_rename_mapDomain _ Sum.inl_injective, coeff_map]
    simpa using hm
  mstar_coeff := by
    rw [coeff_C_mul, mGV, coeff_rename_mapDomain _ Sum.inl_injective, coeff_map]
    have : ((coeff mst (P G) : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hm
    simp [this]
  mstar_ne := mGV_ne_zero hm0

end
end SEANAT

/-! ### Pure case development, part 12 -/

namespace SEANAT
open MvPolynomial
noncomputable section

theorem pc_lamCoeff_CX (a : ℚ) (ρ σ : MvPolynomial ℕ ℤ) :
    lamCoeff (C a * X (Sum.inr ρ) : MvPolynomial GVar ℚ) σ = if σ = ρ then C a else 0 := by
  rw [lamCoeff, Derivation.leibniz, pderiv_C, smul_zero, add_zero, smul_eq_mul]
  by_cases hσ : σ = ρ
  · subst hσ; rw [pderiv_X_self, if_pos rfl, mul_one]
  · rw [pderiv_X_of_ne (fun he => hσ (Sum.inr_injective he).symm), if_neg hσ, mul_zero]

/-- Labels for embedding the exponents of `W⁻` into the family `(ln t_j, ln p)`. -/
def pcLab (L0 Ps : Finset ℕ) : GVar → (↥L0 ⊕ ↥Ps) → Prop
  | Sum.inl l, Sum.inl j => j.1 = l
  | Sum.inr ρ, Sum.inl j => j.1 = 0 ∧ ρ = X 0
  | Sum.inr ρ, Sum.inr p => ρ = C (p.1 : ℤ)
  | Sum.inl _, Sum.inr _ => False

theorem expVal_inl_eq {l : ℕ} (hl : 1 ≤ l) {r : ℝ} (hr : 0 < r) :
    expVal r (Sum.inl l) = Real.log (tau l r) := by
  rw [← exp_expVal_inl hl hr, Real.log_exp]

theorem expVal_inr_eq (ρ : MvPolynomial ℕ ℤ) (r : ℝ) :
    expVal r (Sum.inr ρ) = Real.log (evalAt ρ r) := by
  simp only [expVal, formalExp, ev, aeval_X, genVal]

namespace HCtx

variable {G : NatFun} {W : World} {q : ℕ} {r : ℝ} (h : HCtx G W q r)
include h

/-- (W2) for `W⁻`: the exponents `z_l`, `ln r`, `ln p` are independent (Corollary A). -/
theorem pc_W2 (hSC : SchanuelConjecture) (hnc : ¬ ∃ c : ℕ, ∀ s, 0 < s → value G s = c)
    (hR : ∀ ρ ∈ W.R, ρ = X 0 ∨ ∃ l ∈ W.L, base l = ρ) :
    LinearIndependent ℚ (fun v : (pcWm W h.prime).expIdx ↦ expVal r v.1) := by
  classical
  set Ps := insert q (hsPB W) with hPsdef
  have hPs : ∀ p ∈ Ps, p.Prime := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact h.prime
    · exact h.prime_of_PB hp
  have hz := hs_log_indep (fun j : ↥(insert 0 W.L) => tau j.1 r) (fun j => tau_pos _ h.r0)
    (h.mult_free hSC hnc) (Subtype.val : Ps → ℕ) Subtype.val_injective (fun p => hPs p.1 p.2)
  set z := Sum.elim (fun j : ↥(insert 0 W.L) => Real.log (tau j.1 r))
    (fun p : Ps => Real.log ((p : ℕ) : ℝ)) with hzdef
  have hex : ∀ v : (pcWm W h.prime).expIdx, ∃ i, pcLab (insert 0 W.L) Ps v.1 i ∧
      z i = expVal r v.1 := by
    rintro ⟨v, hv⟩
    rcases hv with ⟨l, hl, rfl⟩ | ⟨ρ, hρ, rfl⟩
    · have hl' : l ∈ W.L := hl
      refine ⟨Sum.inl ⟨l, Finset.mem_insert_of_mem hl'⟩, rfl, ?_⟩
      rw [expVal_inl_eq (W.L_pos l hl') h.r0]; rfl
    · rw [expVal_inr_eq]
      have hρ' : ρ ∈ insert (C (q : ℤ)) W.R := hρ
      have hX0 : ρ = X 0 → ∃ i, pcLab (insert 0 W.L) Ps (Sum.inr ρ) i ∧
          z i = Real.log (evalAt ρ r) := by
        rintro rfl
        refine ⟨Sum.inl ⟨0, Finset.mem_insert_self _ _⟩, ⟨rfl, rfl⟩, ?_⟩
        simp only [hzdef, Sum.elim_inl]; rw [tau_zero h.r0, evalAt_X0 h.r0]
      have hCp : ∀ p (hp : p ∈ Ps), ρ = C (p : ℤ) → ∃ i, pcLab (insert 0 W.L) Ps (Sum.inr ρ) i ∧
          z i = Real.log (evalAt ρ r) := by
        rintro p hp rfl
        refine ⟨Sum.inr ⟨p, hp⟩, rfl, ?_⟩
        simp only [hzdef, Sum.elim_inr]
        rw [show evalAt (C (p : ℤ) : MvPolynomial ℕ ℤ) r = p by simp [evalAt]]
      rcases Finset.mem_insert.mp hρ' with rfl | hρW
      · exact hCp q (Finset.mem_insert_self _ _) rfl
      · rcases hR ρ hρW with hx | ⟨l, hl, rfl⟩
        · exact hX0 hx
        · by_cases hx : base l = X 0
          · exact hX0 hx
          · exact hCp _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr
              ⟨l, Finset.mem_filter.mpr ⟨hl, hx⟩, rfl⟩)) (h.base_C hl hx).2
  choose φ hφ hφz using hex
  have hinj : Function.Injective φ := by
    rintro ⟨v, hv⟩ ⟨w, hw⟩ he
    have h1 := hφ ⟨v, hv⟩
    have h2 := hφ ⟨w, hw⟩
    simp only at he h1 h2
    rw [he] at h1
    have hpos : ∀ u ∈ (pcWm W h.prime).expIdx, ∀ l, u = Sum.inl l → 1 ≤ l := by
      rintro u (⟨l, hl, rfl⟩ | ⟨ρ, -, rfl⟩) l' he'
      · cases he'; exact W.L_pos _ hl
      · cases he'
    apply Subtype.ext
    simp only
    generalize φ ⟨w, hw⟩ = i at h1 h2
    have hv1 := hpos _ hv
    have hw1 := hpos _ hw
    rcases v with l | ρ <;> rcases w with l' | ρ' <;> rcases i with j | p <;>
      simp only [pcLab] at h1 h2
    · rw [← h1, ← h2]
    · have := hv1 l rfl; omega
    · have := hw1 l' rfl; omega
    · rw [h1.2, h2.2]
    · rw [h1, h2]
  have := hz.comp φ hinj
  convert this using 1
  funext v
  exact (hφz v).symm

end HCtx

end
end SEANAT

/-! ### Pure case development, part 13 -/

namespace SEANAT
open MvPolynomial
noncomputable section

namespace HCtx

variable {G : NatFun} {W : World} {q : ℕ} {r : ℝ} (h : HCtx G W q r)
include h

theorem pc_lamCoeff_X0 {mst : ℕ →₀ ℕ} (hm : coeff mst (P G) ≠ 0) (hm0 : mst ≠ 0) :
    lamCoeff (pcData W G h.prime mst hm hm0 (fun j hj => h.varsG hj)).Dstar (X 0) =
      (pcData W G h.prime mst hm hm0 (fun j hj => h.varsG hj)).M := by
  rw [WData.lamCoeff_Dstar, if_pos rfl]
  show _ - lamCoeff (C _ * X (Sum.inr (C (q : ℤ)))) (X 0) = _
  rw [pc_lamCoeff_CX, if_neg (hs_X0_ne_C _), sub_zero]

theorem pc_lamCoeff_q {mst : ℕ →₀ ℕ} (hm : coeff mst (P G) ≠ 0) (hm0 : mst ≠ 0) :
    lamCoeff (pcData W G h.prime mst hm hm0 (fun j hj => h.varsG hj)).L' (C (q : ℤ)) =
      C (((coeff mst (P G) : ℕ) : ℚ)⁻¹) := by
  show lamCoeff (C _ * X (Sum.inr (C (q : ℤ)))) (C (q : ℤ)) = _
  rw [pc_lamCoeff_CX, if_pos rfl]

/-- The hypotheses (W1)-(W3) of Lemma W for the pure case. -/
theorem pc_hyp (hSC : SchanuelConjecture) (hnc : ¬ ∃ c : ℕ, ∀ s, 0 < s → value G s = c)
    (hR : ∀ ρ ∈ W.R, ρ = X 0 ∨ ∃ l ∈ W.L, base l = ρ)
    {mst : ℕ →₀ ℕ} (hm : coeff mst (P G) ≠ 0) (hm0 : mst ≠ 0) :
    (pcData W G h.prime mst hm hm0 (fun j hj => h.varsG hj)).Hyp r := by
  classical
  have hc : ((coeff mst (P G) : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hm
  refine ⟨?_, ?_, h.pc_W2 hSC hnc hR, ?_⟩
  · refine ⟨fun σ => if σ = C (q : ℤ) then C (((coeff mst (P G) : ℕ) : ℚ)⁻¹) else 0,
      fun σ => ?_, ?_⟩
    · dsimp only
      split_ifs
      · exact Subalgebra.algebraMap_mem _ _
      · exact Subalgebra.zero_mem _
    · show C _ * X (Sum.inr (C (q : ℤ))) = ∑ σ ∈ (pcWm W h.prime).R, _
      simp only [ite_mul, zero_mul]
      rw [Finset.sum_ite_eq' _ (C (q : ℤ)), if_pos (by simp [pcWm, addBase])]
  · show ev r (C _ * rename Sum.inl (map (Nat.castRingHom ℚ) (P G)) * X (Sum.inr (X 0)) -
      C _ * X (Sum.inr (C (q : ℤ)))) = 0
    rw [map_sub, map_mul, map_mul, map_mul, ev_X, ev_X, ev, aeval_C, aeval_rename]
    have e1 : aeval (genVal r ∘ Sum.inl) (map (Nat.castRingHom ℚ) (P G)) = value G r :=
      hs_aeval_mapP G h.r0
    rw [e1]
    simp only [genVal]
    rw [evalAt_X0 h.r0, show evalAt (C (q : ℤ) : MvPolynomial ℕ ℤ) r = q by simp [evalAt], h.logq]
    ring
  · intro a _ hdiv
    have := hdiv (C (q : ℤ)) (Finset.mem_insert_self _ _)
    rw [WData.lamCoeff_Dstar, if_neg (hs_X0_ne_C _).symm, h.pc_lamCoeff_q hm hm0, zero_sub] at this
    refine isUnit_totalDegree (isUnit_of_dvd_unit this ?_)
    rw [← map_neg]
    exact (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr (inv_ne_zero hc))).map C

/-- Admissibility by criterion (C2) of Lemma W: no base `q` and no index `x^(m*)`. -/
theorem pc_admissible {mst : ℕ →₀ ℕ} (hm : coeff mst (P G) ≠ 0) (hm0 : mst ≠ 0) {W' : World}
    (hsub : W'.Sub (pcWm W h.prime)) (hnoq : ∀ l ∈ W'.L, base l ≠ C (q : ℤ))
    (hnot : ∀ l ∈ W'.L, base l = X 0 → expo l ≠ monomial mst 1) :
    (pcData W G h.prime mst hm hm0 (fun j hj => h.varsG hj)).Admissible W' := by
  have hc : ((coeff mst (P G) : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hm
  refine WData.admissible_of_C2 _ hsub (σ₁ := C (q : ℤ)) (Finset.mem_insert_self _ _)
    (hs_X0_ne_C _).symm ⟨_, inv_ne_zero hc, h.pc_lamCoeff_q hm hm0⟩ hnoq ?_ ?_
  · rw [h.pc_lamCoeff_X0 hm hm0]
    exact (pcData W G h.prime mst hm hm0 (fun j hj => h.varsG hj)).mstar_mem
  · intro l hl hb he
    apply hnot l hl hb
    rw [expoQ_eq] at he
    have h1 := monomial_left_injective (one_ne_zero : (1 : ℚ) ≠ 0) he
    have h2 : expoM l = mst := Finsupp.mapDomain_injective Sum.inl_injective h1
    rw [expo_eq_M, h2]

end HCtx

end
end SEANAT

/-! ### Pure case development, part 14 -/

namespace SEANAT
open MvPolynomial
noncomputable section

theorem pc_value_le (G : NatFun) {r : ℝ} (hr : 1 < r) {μ : ℝ}
    (hμ : ∀ m ∈ (P G).support, evalAt (monomial m (1 : ℕ)) r ≤ μ) :
    value G r ≤ (∑ m ∈ (P G).support, ((coeff m (P G) : ℕ) : ℝ)) * μ := by
  rw [value_eq_evalAt _ (by linarith), hs_evalAt_eq_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun m hm => ?_
  have e : algebraMap ℕ ℝ (coeff m (P G)) = ((coeff m (P G) : ℕ) : ℝ) := by simp
  rw [e]
  exact mul_le_mul_of_nonneg_left (hμ m hm) (Nat.cast_nonneg _)

theorem pc_rpow_big {C μ r : ℝ} (hC : 0 ≤ C) (hr : C + 3 ≤ r) (hμ : 1 ≤ μ) : C * μ < r ^ μ := by
  have he : Real.exp 1 ≤ r := by linarith [Real.exp_one_lt_d9]
  have h1 : r ^ μ = r * r ^ (μ - 1) := by
    conv_lhs => rw [show μ = 1 + (μ - 1) by ring]
    rw [Real.rpow_add (by linarith), Real.rpow_one]
  have h2 : μ ≤ r ^ (μ - 1) :=
    calc μ ≤ Real.exp (μ - 1) := by linarith [Real.add_one_le_exp (μ - 1)]
      _ = Real.exp 1 ^ (μ - 1) := (Real.exp_one_rpow _).symm
      _ ≤ r ^ (μ - 1) := Real.rpow_le_rpow (Real.exp_pos 1).le he (by linarith)
  rw [h1]
  nlinarith

theorem pc_exists_mono {G : NatFun} (hnc : ¬ ∃ c : ℕ, ∀ s, 0 < s → value G s = c) :
    ∃ m ∈ (P G).support, m ≠ 0 := by
  classical
  by_contra hne
  push Not at hne
  apply hnc
  refine ⟨coeff 0 (P G), fun s hs => ?_⟩
  rw [value_eq_evalAt _ hs, hs_evalAt_eq_sum,
    Finset.sum_eq_single 0 (fun m hm h0 => absurd (hne m hm) h0)
      (fun h0 => by rw [notMem_support_iff.mp h0]; simp)]
  simp [evalAt]

/-- The constant natural function `n + 1`. -/
def pcConst : ℕ → NatFun
  | 0 => 1
  | n + 1 => pcConst n + 1

theorem value_pcConst (n : ℕ) {s : ℝ} (hs : 0 < s) : value (pcConst n) s = n + 1 := by
  induction n with
  | zero => simp [pcConst, value_one' hs]
  | succ n ih => rw [pcConst, value_add _ _ hs, ih, value_one' hs]; push_cast; ring

/-- Theorem pure (Theorem 14.35) at a crossing: no `f ≠ G` with `f(r) = G(r)`. -/
theorem pc_core (hSC : SchanuelConjecture) {G : NatFun} (hG : IsPure G)
    (hnc : ¬ ∃ c : ℕ, ∀ s, 0 < s → value G s = c) {q : ℕ} (hq : q.Prime) {r : ℝ}
    (hrθ : Real.exp (Real.exp (-1)) < r) (hcross : r ^ value G r = q)
    (hrC : (∑ m ∈ (P G).support, ((coeff m (P G) : ℕ) : ℝ)) + 3 ≤ r)
    {f : NatFun} (hfG : f ≠ G) (hfr : value f r = value G r) : False := by
  classical
  have hr1 : 1 < r := one_lt_of_gt_theta hrθ
  have hC : 0 ≤ ∑ m ∈ (P G).support, ((coeff m (P G) : ℕ) : ℝ) :=
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  set W := pcMkWorld (pcCl (P G).vars) (fun _ hl => (mem_pcCl.1 hl).2.1) (pcCl_closed _) with hWdef
  have hW : IsPure.IsWorldOf' G W := ⟨subset_pcCl _, fun W' hW' _ hl => (mem_pcCl.1 hl).2.2 W' hW'⟩
  have h : HCtx G W q r := ⟨hG, hW, hq, hrθ, hcross⟩
  have hR : ∀ ρ ∈ W.R, ρ = X 0 ∨ ∃ l ∈ W.L, base l = ρ := by
    intro ρ hρ
    rcases Finset.mem_insert.mp hρ with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Finset.mem_image.mp h1)
  obtain ⟨m1, hm1, hm10⟩ := pc_exists_mono hnc
  have hne : ((P G).support.erase 0).Nonempty := ⟨m1, Finset.mem_erase.mpr ⟨hm10, hm1⟩⟩
  obtain ⟨mst, hmst, hmax⟩ :=
    Finset.exists_max_image _ (fun m => evalAt (monomial m (1 : ℕ)) r) hne
  obtain ⟨hm0, hmS⟩ := Finset.mem_erase.mp hmst
  have hm : coeff mst (P G) ≠ 0 := mem_support_iff.mp hmS
  have hμ1 : 1 ≤ evalAt (monomial mst (1 : ℕ)) r := one_le_evalAt_monomial_of_mem_support G hmS hr1
  have hall : ∀ m ∈ (P G).support,
      evalAt (monomial m (1 : ℕ)) r ≤ evalAt (monomial mst (1 : ℕ)) r := by
    intro m hm'
    by_cases h0 : m = 0
    · subst h0
      have : evalAt (monomial (0 : ℕ →₀ ℕ) (1 : ℕ)) r = 1 := by simp [evalAt]
      rw [this]; exact hμ1
    · exact hmax m (Finset.mem_erase.mpr ⟨h0, hm'⟩)
  have hGμ : value G r < r ^ evalAt (monomial mst (1 : ℕ)) r :=
    (pc_value_le G hr1 hall).trans_lt (pc_rpow_big hC hrC hμ1)
  have hmstar : IsExpMonomial (monomial mst (1 : ℤ)) := ⟨mst, hm0, rfl⟩
  have hev : evalAt (monomial mst (1 : ℤ)) r = evalAt (monomial mst (1 : ℕ)) r := by
    rw [hs_evalAt_monomial, hs_evalAt_monomial]; simp
  have hmG : evalAt (monomial mst (1 : ℤ)) r ≤ value G r :=
    hev ▸ evalAt_monomial_le_value G hmS hr1
  obtain ⟨Wf, hWf⟩ := exists_isWorldOf' f
  have hADM : ¬ ((∃ l ∈ Wf.L, base l = C (q : ℤ)) ∨ idx (X 0) (monomial mst (1 : ℤ)) ∈ Wf.L) := by
    intro hc
    have := lemmaADM hG hq hrθ hcross _ hmstar hmG f ⟨Wf, hWf, hc⟩
    rw [hev, hfr] at this; linarith
  push Not at hADM
  obtain ⟨hfq, hfidx⟩ := hADM
  have hidx := idx_spec (Or.inl rfl : IsBase (X 0)) hmstar
  have hWidx : idx (X 0) (monomial mst (1 : ℤ)) ∉ W.L := by
    intro hl
    have h1 := h.tau_le_G hl
    rw [tau_idx (Or.inl rfl) hmstar h.r0, evalAt_X0 h.r0, hev] at h1
    linarith
  have hsub : (World.union Wf (pcWm W hq)).Sub (pcWm W hq) :=
    ⟨Finset.subset_union_right, Finset.subset_union_right⟩
  have hnoq : ∀ l ∈ (World.union Wf (pcWm W hq)).L, base l ≠ C (q : ℤ) := by
    intro l hl
    rcases Finset.mem_union.mp hl with hl | hl
    · exact hfq l hl
    · exact h.no_base_q hl
  have hnot : ∀ l ∈ (World.union Wf (pcWm W hq)).L, base l = X 0 → expo l ≠ monomial mst 1 := by
    intro l hl hb he
    have := index_eq ((World.union Wf (pcWm W hq)).L_pos l hl) hidx.1
      (hb.trans hidx.2.1.symm) (he.trans hidx.2.2.symm)
    rw [this] at hl
    rcases Finset.mem_union.mp hl with hl | hl
    · exact hfidx hl
    · exact hWidx hl
  have hadm := h.pc_admissible hm hm0 hsub hnoq hnot
  have hyp := h.pc_hyp hSC hnc hR hm hm0
  have hNP := ((pcData W G h.prime mst hm hm0 (fun j hj => h.varsG hj)).lemmaW hSC h.r1 hyp hadm).2.2
  have hPeq : P f = P G := by
    refine eq_of_noPure hNP (fun j hj => ?_) (fun j hj => ?_) ?_
    · by_cases hj0 : j = 0
      · exact Or.inl hj0
      · exact Or.inr (Finset.mem_union_left _ (hWf.1 j hj hj0))
    · rcases Finset.mem_insert.mp (h.varsG hj) with h0 | h0
      · exact Or.inl h0
      · exact Or.inr (Finset.mem_union_right _ h0)
    · rw [← value_eq_evalAt _ h.r0, ← value_eq_evalAt _ h.r0, hfr]
  exact hfG (P_injective hPeq)

theorem pureCase' (hSC : SchanuelConjecture) {G : NatFun} (hG : IsPure G)
    (hnc : ¬ ∃ c : ℕ, ∀ s, 0 < s → value G s = c) : Sp G ≠ Sp (input ^ G) := by
  classical
  set C : ℝ := ∑ m ∈ (P G).support, ((coeff m (P G) : ℕ) : ℝ) with hCdef
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  set r0 : ℝ := C + 3 with hr0def
  set φ : ℝ → ℝ := fun s => s ^ value G s with hφ
  obtain ⟨q, hqge, hq⟩ := Nat.exists_infinite_primes (⌈r0 + φ r0⌉₊ + 1)
  have hφ0 : 0 ≤ φ r0 := Real.rpow_nonneg (by linarith) _
  have hq1 : r0 + φ r0 < q := by
    have h1 := Nat.le_ceil (r0 + φ r0)
    have h2 : ((⌈r0 + φ r0⌉₊ + 1 : ℕ) : ℝ) ≤ q := by exact_mod_cast hqge
    push_cast at h2
    linarith
  have hr0q : r0 ≤ q := by linarith
  have hcont : ContinuousOn φ (Set.Icc r0 q) := by
    refine ContinuousOn.rpow continuousOn_id ((value_continuousOn G).mono ?_) ?_
    · intro x hx
      show 0 < x
      linarith [hx.1]
    · intro x hx
      left
      exact (show (0 : ℝ) < x by linarith [hx.1]).ne'
  have hφq : (q : ℝ) ≤ φ q := by
    show (q : ℝ) ≤ (q : ℝ) ^ value G q
    have h1 : (1 : ℝ) < q := by linarith
    calc (q : ℝ) = (q : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h1.le (one_le_value_of_one_lt G h1)
  obtain ⟨r, hrI, hr⟩ := intermediate_value_Icc hr0q hcont ⟨by linarith, hφq⟩
  have hrr0 : r0 ≤ r := hrI.1
  have hrpos : 0 < r := by linarith
  have hrθ : Real.exp (Real.exp (-1)) < r := theta_lt_two.trans (by linarith)
  have hcross : r ^ value G r = q := hr
  have hrin : r ∈ Sp (input ^ G) := by
    refine ⟨hrpos, pcConst (q - 1), ?_, ?_⟩
    · intro he
      have h1 := congrArg (fun f => value f 1) he
      simp only [value_pcConst _ one_pos, value_pow _ _ one_pos, value_input one_pos,
        Real.one_rpow] at h1
      have h2 : ((q - 1 : ℕ) : ℝ) = 0 := by linarith
      have h3 : q - 1 = 0 := by exact_mod_cast h2
      have := hq.two_le
      omega
    · rw [value_pcConst _ hrpos, value_pow _ _ hrpos, value_input hrpos, hcross]
      have : 1 ≤ q := hq.one_lt.le
      push_cast [Nat.cast_sub this]
      ring
  intro hSp
  rw [← hSp] at hrin
  obtain ⟨-, f, hfG, hfr⟩ := hrin
  exact pc_core hSC hG hnc hq hrθ hcross hrr0 hfG hfr

end
end SEANAT

namespace SEANAT
open MvPolynomial
noncomputable section

-- The hypothesis `hnc` ("G non-constant") is needed: without it the statement is false,
-- see `corollaryA_counterexample` (`G = 1 + 1`, `r = √3`, world `start`).
-- Route of the proof of Corollary A (Corollary 14.32; same notions as the paper).
-- (1) Theorem H is proved only for the monomials of `W_G` (`HCtx.hstar`), with a single SC
--     application per finite prime set `Π` inside the world `W_G` itself (`HCtx.propS`, logs of the
--     primes adjoined); no auxiliary world `W*` is built.
-- (2) The rank equality of Lemma T is replaced by a decomposition statement (`HCtx.dec`): each
--     coordinate power is a rational times a Laurent monomial in a transcendence basis (from SC);
--     the abstract ratio lemma `exists_rat_ratio_of_rel` (Lemma T(2)) is used for one step.
-- (3) The induction runs on a bound `N` for the indices (the indices of `q_l` are `< l`)
--     instead of on the height.
-- (4) Corollary A then follows directly for `W_G`: `Λ = 0` by Prop S(i) + H* + a maximal-variable
--     argument, and an SC count gives the transcendence degree bound (`HCtx.card_le_trdeg`).
/-- Corollary A (Corollary 14.32): at `r > θ` with `r^(G(r)) = q` prime, `r` and the `t_l` of `W_G` are
algebraically independent. -/
theorem corollaryA (hSC : SchanuelConjecture) {G : NatFun} (hG : IsPure G)
    (hnc : ¬ ∃ c : ℕ, ∀ s, 0 < s → value G s = c) {q : ℕ} (hq : q.Prime)
    {r : ℝ} (hrθ : Real.exp (Real.exp (-1)) < r) (hcross : r ^ value G r = q) :
    ∀ W, IsPure.IsWorldOf' G W → World.NoPureRelation W r :=
  corollaryA' hSC hG hnc hq hrθ hcross

-- Proof of the pure case (Theorem 14.35). The crossing `r` is chosen by the
-- intermediate value theorem on `[C + 3, q]` (`C` = sum of the coefficients of `P(G)`), with `q` a
-- prime above `(C+3)^(G(C+3))`; `m*` is a nonconstant monomial of `P(G)` of maximal value at `r`, so
-- `G(r) ≤ C·m*(r) < r^(m*(r))`. H3 is the instance `pcData` of `WData.lemmaW` (fully proved in
-- LemmaW.lean) on `W⁻ = W_G + {q}`, with hypothesis (W2) from Corollary As machinery
-- (`HCtx.pc_W2`) and admissibility by criterion (C2). Lemma ADM (contrapositive) shows that
-- the world of a partner `f` has no base `q` and not the index `x^(m*)`, so `W_f ∪ W⁻` is
-- admissible; `NoPureRelation` and `eq_of_noPure` give `P f = P G`. The constant `q`
-- (`pcConst (q - 1)`) is a partner of `x^G` at `r`.
/-- The pure case. Assume SC. If `G` is pure and not constant, then `Sp(G) ≠ Sp(x^G)`. -/
theorem pureCase (hSC : SchanuelConjecture) {G : NatFun} (hG : IsPure G)
    (hnc : ¬ ∃ c : ℕ, ∀ s, 0 < s → value G s = c) : Sp G ≠ Sp (input ^ G) :=
  pureCase' hSC hG hnc

end
end SEANAT
