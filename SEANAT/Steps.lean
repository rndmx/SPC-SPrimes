import SEANAT.Worlds

/-!
# Steps: constructions, edge lemma, classification, first-dependence lemma (Lemmas 14.6–14.10 of the paper)

The construction-based statements (classification TI/AD/AI, at most one AI step) are stated through the
quantity `e(W) = trdeg K_W - dim span(exponents)` along a chain of worlds; the chain is a list of worlds each
obtained from the previous one by one step.
-/

namespace SEANAT

open MvPolynomial

noncomputable section

/-! ## Helpers: formal exponents are pairwise distinct monomials -/

/-- The exponent vector of `q_l` (`expo l = X^(expoM l)`). -/
def expoM (l : ℕ) : ℕ →₀ ℕ := Finsupp.mapDomain Fin.val
      (Natfunbasis.Wilkie.canonicalGeneratorSequence.pair (l - 1)).exponent.exponents

theorem expo_eq_M (l : ℕ) : expo l = monomial (expoM l) 1 := expo_eq l

theorem expoM_ne_zero (l : ℕ) : expoM l ≠ 0 := by
  obtain ⟨m, hm, he⟩ := isExpMonomial_expo l
  rw [expo_eq_M] at he
  have := monomial_left_injective (R := ℤ) (σ := ℕ) one_ne_zero he
  rw [this]; exact hm

/-- The exponent vector of the formal exponent `formalExp v`. -/
def mexp : GVar → (GVar →₀ ℕ)
  | Sum.inl l => Finsupp.mapDomain Sum.inl (expoM l) + Finsupp.single (Sum.inr (base l)) 1
  | Sum.inr ρ => Finsupp.single (Sum.inr ρ) 1

theorem formalExp_eq (v : GVar) : formalExp v = monomial (mexp v) 1 := by
  cases v with
  | inl l =>
    simp only [formalExp, mexp, expo_eq_M, map_monomial, rename_monomial, X, monomial_mul]
    simp
  | inr ρ => rfl

theorem mapDomain_inl_apply_inr (m : ℕ →₀ ℕ) (ρ : MvPolynomial ℕ ℤ) :
    Finsupp.mapDomain (Sum.inl : ℕ → GVar) m (Sum.inr ρ) = 0 := by
  rw [Finsupp.mapDomain_notin_range]; simp

theorem mexp_inl_apply_inl (l i : ℕ) : mexp (Sum.inl l) (Sum.inl i) = expoM l i := by
  simp [mexp, Finsupp.mapDomain_apply Sum.inl_injective]

theorem mexp_inl_apply_inr (l : ℕ) (ρ) :
    mexp (Sum.inl l) (Sum.inr ρ) = if base l = ρ then 1 else 0 := by
  simp [mexp, mapDomain_inl_apply_inr, Finsupp.single_apply]

theorem mexp_inr_apply_inl (ρ) (i : ℕ) : mexp (Sum.inr ρ) (Sum.inl i) = 0 := by
  simp [mexp]

theorem mexp_inj {v w : GVar} (hv : ∀ l, v = Sum.inl l → 1 ≤ l) (hw : ∀ l, w = Sum.inl l → 1 ≤ l)
    (h : mexp v = mexp w) : v = w := by
  cases v with
  | inl l =>
    cases w with
    | inl l' =>
      have h1 : expoM l = expoM l' := by
        ext i; have := congrArg (fun f ↦ f (Sum.inl i)) h; simpa [mexp_inl_apply_inl] using this
      have h2 := congrArg (fun f ↦ f (Sum.inr (base l))) h
      simp only [mexp_inl_apply_inr] at h2
      by_cases hb : base l' = base l
      · rw [index_eq (hv l rfl) (hw l' rfl) hb.symm (by rw [expo_eq_M, expo_eq_M, h1])]
      · simp [hb] at h2
    | inr ρ =>
      exfalso
      obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp (expoM_ne_zero l)
      have := congrArg (fun f ↦ f (Sum.inl i)) h
      simp only [mexp_inl_apply_inl, mexp_inr_apply_inl] at this
      exact hi this
  | inr ρ =>
    cases w with
    | inl l' =>
      exfalso
      obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp (expoM_ne_zero l')
      have := congrArg (fun f ↦ f (Sum.inl i)) h
      simp only [mexp_inl_apply_inl, mexp_inr_apply_inl] at this
      exact hi this.symm
    | inr ρ' =>
      have := congrArg (fun f ↦ f (Sum.inr ρ)) h
      simp [mexp, Finsupp.single_apply] at this
      rw [this]

theorem mexp_ne_zero (v : GVar) : mexp v ≠ 0 := by
  intro h
  cases v with
  | inl l =>
    have := congrArg (fun f ↦ f (Sum.inr (base l))) h
    simp [mexp, mapDomain_inl_apply_inr] at this
  | inr ρ =>
    have := congrArg (fun f ↦ f (Sum.inr ρ)) h
    simp [mexp] at this

theorem coeff_span_formalExp {s : Set GVar} {m : GVar →₀ ℕ} (hs : ∀ v ∈ s, mexp v ≠ m)
    {p : MvPolynomial GVar ℚ} (hp : p ∈ Submodule.span ℚ (formalExp '' s)) : coeff m p = 0 := by
  have : Submodule.span ℚ (formalExp '' s) ≤ LinearMap.ker (lcoeff ℚ m) := by
    rw [Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    simp [formalExp_eq, coeff_monomial, hs v hv]
  exact this hp

/-! ## Helpers: exponentials of the exponents -/

theorem eq_of_dvd_pos {ρ g : MvPolynomial ℕ ℤ} (hρ : Prime ρ) (hρpos : PositiveOnOrthant ρ)
    (hg : Irreducible g) (hgpos : 0 < aeval (fun _ ↦ (1 : ℝ)) g) (h : ρ ∣ g) : ρ = g := by
  obtain ⟨u, hu⟩ := hρ.irreducible.associated_of_dvd hg h
  obtain ⟨c, hc, hcu⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  have hρ1 := hρpos (fun _ ↦ 1) (fun _ ↦ one_pos)
  rcases Int.isUnit_iff.mp hc with rfl | rfl
  · rw [← hu, hcu]; simp
  · exfalso
    rw [← hu, hcu] at hgpos
    simp at hgpos
    linarith

theorem exp_int_mul' (n : ℤ) (x : ℝ) : Real.exp (n * x) = Real.exp x ^ n := by
  rw [mul_comm, Real.exp_mul, Real.rpow_intCast]

theorem zpow_split {x : ℝ} (hx : 0 < x) (a : ℤ) : x ^ a = x ^ a.toNat / x ^ (-a).toNat := by
  conv_lhs => rw [← Int.toNat_sub_toNat_neg a]
  rw [zpow_sub₀ hx.ne', zpow_natCast, zpow_natCast]

theorem exp_expVal_inr {σ : MvPolynomial ℕ ℤ} (hσ : IsBase σ) {r : ℝ} (hr : 0 < r) :
    Real.exp (expVal r (Sum.inr σ)) = evalAt σ r := by
  simp only [expVal, formalExp, ev, aeval_X, genVal]
  exact Real.exp_log (evalAt_base_pos hσ hr)

theorem exp_expVal_inl {j : ℕ} (hj : 1 ≤ j) {r : ℝ} (hr : 0 < r) :
    Real.exp (expVal r (Sum.inl j)) = tau j r := by
  simp only [expVal, formalExp, map_mul, ev_rename_expo]
  rw [tau_rec hj hr, Real.rpow_def_of_pos (evalAt_base_pos (isBase_base j) hr)]
  simp only [ev, aeval_X, genVal]
  ring_nf

/-- The polynomial whose value is `e^(exponent)`: `X_j` for `z_j`, `σ` for `λ_σ`. -/
def expPoly : GVar → MvPolynomial ℕ ℤ
  | Sum.inl j => X j
  | Sum.inr σ => σ

/-! ## Helpers: transcendence degree of finitely generated subfields of `ℝ` -/

theorem exists_basis_sub (S T : Set ℝ)
    (hS : ∀ s (hs : s ∈ S), IsAlgebraic
      (IntermediateField.adjoin ℚ (Subtype.val ⁻¹' T : Set (IntermediateField.adjoin ℚ S)))
      (⟨s, IntermediateField.subset_adjoin ℚ S hs⟩ : IntermediateField.adjoin ℚ S)) :
    ∃ u ⊆ (Subtype.val ⁻¹' T : Set (IntermediateField.adjoin ℚ S)),
      IsTranscendenceBasis ℚ (Subtype.val : u → IntermediateField.adjoin ℚ S) := by
  set F := IntermediateField.adjoin ℚ S
  set E := IntermediateField.adjoin ℚ (Subtype.val ⁻¹' T : Set F)
  have hC : ∀ y : F, IsAlgebraic E y := by
    let C : IntermediateField ℚ ℝ := (((algebraicClosure E F).restrictScalars ℚ).map F.val)
    have hle : F ≤ C := by
      rw [IntermediateField.adjoin_le_iff]
      intro s hs
      refine ⟨⟨s, IntermediateField.subset_adjoin ℚ S hs⟩, ?_, rfl⟩
      exact mem_algebraicClosure_iff.mpr (hS s hs)
    intro y
    obtain ⟨z, hz, hzy⟩ := hle y.2
    have : z = y := Subtype.ext hzy
    subst this
    exact mem_algebraicClosure_iff.mp hz
  haveI : Algebra.IsAlgebraic E F := ⟨hC⟩
  haveI : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Subtype.val ⁻¹' T : Set F)) F :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mp inferInstance
  exact exists_isTranscendenceBasis_subset _

theorem mem_adjoin_preimage {S T : Set ℝ} (hT : T ⊆ IntermediateField.adjoin ℚ S)
    (y : IntermediateField.adjoin ℚ S) (hy : (y : ℝ) ∈ IntermediateField.adjoin ℚ T) :
    y ∈ IntermediateField.adjoin ℚ (Subtype.val ⁻¹' T : Set (IntermediateField.adjoin ℚ S)) := by
  have h := IntermediateField.adjoin_map ℚ (Subtype.val ⁻¹' T : Set (IntermediateField.adjoin ℚ S))
    (IntermediateField.adjoin ℚ S).val
  have himg : ⇑(IntermediateField.adjoin ℚ S).val '' (Subtype.val ⁻¹' T) = T := by
    rw [IntermediateField.coe_val,
      Set.image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact hT)]
  rw [himg] at h
  rw [← h] at hy
  obtain ⟨z, hz, hzy⟩ := hy
  have : z = y := Subtype.ext hzy
  rwa [← this]

theorem card_le_trdeg_of_indep {F K : IntermediateField ℚ ℝ} (u : Set F)
    (hu : AlgebraicIndependent ℚ (Subtype.val : u → F)) (hK : ∀ w ∈ u, (w : ℝ) ∈ K) :
    Cardinal.mk u ≤ Algebra.trdeg ℚ K := by
  let g : u → K := fun w ↦ ⟨w.1.1, hK w.1 w.2⟩
  have h1 : AlgebraicIndependent ℚ (F.val ∘ (Subtype.val : u → F)) := hu.map' F.val.injective
  have h2 : AlgebraicIndependent ℚ g := AlgebraicIndependent.of_comp K.val h1
  exact h2.cardinalMk_le_trdeg

theorem basis_self (S : Set ℝ) :
    ∃ u ⊆ (Subtype.val ⁻¹' S : Set (IntermediateField.adjoin ℚ S)),
      IsTranscendenceBasis ℚ (Subtype.val : u → IntermediateField.adjoin ℚ S) :=
  exists_basis_sub S S (fun s hs ↦ by
    have hm : (⟨s, IntermediateField.subset_adjoin ℚ S hs⟩ : IntermediateField.adjoin ℚ S) ∈
        IntermediateField.adjoin ℚ (Subtype.val ⁻¹' S : Set (IntermediateField.adjoin ℚ S)) :=
      IntermediateField.subset_adjoin _ _ hs
    exact isAlgebraic_algebraMap (⟨_, hm⟩ :
      IntermediateField.adjoin ℚ (Subtype.val ⁻¹' S : Set (IntermediateField.adjoin ℚ S))))

theorem trdeg_le_card (S : Set ℝ) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S) ≤ Cardinal.mk S := by
  obtain ⟨u, hu, hb⟩ := basis_self S
  rw [← hb.cardinalMk_eq_trdeg]
  exact (Cardinal.mk_le_mk_of_subset hu).trans
    (Cardinal.mk_preimage_of_injective _ _ Subtype.val_injective)

theorem trdeg_insert_le_of_pow (S : Set ℝ) (x : ℝ) {m : ℕ} (hm : 0 < m)
    (hx : x ^ m ∈ IntermediateField.adjoin ℚ S) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (insert x S)) ≤
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S) := by
  have hSF : S ⊆ IntermediateField.adjoin ℚ (insert x S) :=
    fun s hs ↦ IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ hs)
  obtain ⟨u, hu, hb⟩ := exists_basis_sub (insert x S) S (fun s hs ↦ by
    rcases hs with rfl | hs
    · refine IsAlgebraic.of_pow hm ?_
      have hm' := mem_adjoin_preimage hSF
        (⟨s, IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _)⟩ ^ m) hx
      exact isAlgebraic_algebraMap (⟨_, hm'⟩ : IntermediateField.adjoin ℚ
        (Subtype.val ⁻¹' S : Set (IntermediateField.adjoin ℚ (insert s S))))
    · have hm : (⟨s, IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ hs)⟩ :
          IntermediateField.adjoin ℚ (insert x S)) ∈
          IntermediateField.adjoin ℚ (Subtype.val ⁻¹' S :
            Set (IntermediateField.adjoin ℚ (insert x S))) :=
        IntermediateField.subset_adjoin _ _ hs
      exact isAlgebraic_algebraMap (⟨_, hm⟩ : IntermediateField.adjoin ℚ
        (Subtype.val ⁻¹' S : Set (IntermediateField.adjoin ℚ (insert x S)))))
  rw [← hb.cardinalMk_eq_trdeg]
  exact card_le_trdeg_of_indep u hb.1 (fun w hw ↦ IntermediateField.subset_adjoin _ _ (hu hw))

theorem trdeg_insert_le_succ (S : Set ℝ) (x : ℝ) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (insert x S)) ≤
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S) + 1 := by
  obtain ⟨u, hu, hb⟩ := basis_self (insert x S)
  rw [← hb.cardinalMk_eq_trdeg]
  set u' := u ∩ (Subtype.val ⁻¹' S) with hu'
  have hsub : u ⊆ insert (⟨x, IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)⟩ :
      IntermediateField.adjoin ℚ (insert x S)) u' := by
    intro w hw
    rcases hu hw with h | h
    · left; exact Subtype.ext h
    · right; exact ⟨hw, h⟩
  have hi : AlgebraicIndependent ℚ (Subtype.val : u' → IntermediateField.adjoin ℚ (insert x S)) :=
    hb.1.comp (Set.inclusion Set.inter_subset_left) (Set.inclusion_injective _)
  have := card_le_trdeg_of_indep (K := IntermediateField.adjoin ℚ S) u' hi
    (fun w hw ↦ IntermediateField.subset_adjoin _ _ hw.2)
  calc Cardinal.mk u ≤ Cardinal.mk (insert _ u' : Set _) := Cardinal.mk_le_mk_of_subset hsub
    _ ≤ Cardinal.mk u' + 1 := Cardinal.mk_insert_le
    _ ≤ _ := by gcongr

theorem indep_of_card_le {ι : Type} [Finite ι] (f : ι → ℝ)
    (h : Cardinal.mk ι ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range f))) :
    AlgebraicIndependent ℚ f := by
  obtain ⟨u, hu, hb⟩ := basis_self (Set.range f)
  rw [← hb.cardinalMk_eq_trdeg] at h
  set t := (Subtype.val ⁻¹' Set.range f : Set (IntermediateField.adjoin ℚ (Set.range f)))
  have htf : t.Finite := by
    have : (Set.range f).Finite := Set.finite_range f
    exact this.preimage Subtype.val_injective.injOn
  have hct : Cardinal.mk t = Cardinal.mk (Set.range f) :=
    Cardinal.mk_preimage_of_injective_of_subset_range _ _ Subtype.val_injective
      (by rw [Subtype.range_coe]; exact IntermediateField.subset_adjoin _ _)
  have hrange : Cardinal.mk (Set.range f) ≤ Cardinal.mk ι := Cardinal.mk_range_le
  have hncard : ∀ s : Set (IntermediateField.adjoin ℚ (Set.range f)), s.Finite →
      (s.ncard : Cardinal) = Cardinal.mk s := by
    intro s hs
    haveI := hs.to_subtype
    rw [← Nat.card_coe_set_eq, Nat.cast_card]
  have hut : u = t := by
    apply Set.eq_of_subset_of_ncard_le hu _ htf
    have : (t.ncard : Cardinal) ≤ u.ncard := by
      rw [hncard t htf, hncard u (htf.subset hu), hct]; exact hrange.trans h
    exact_mod_cast this
  have hinj : Function.Injective f := by
    have hcard : Cardinal.mk (Set.range f) = Cardinal.mk ι :=
      le_antisymm hrange (by rw [← hct, ← hut]; exact h)
    obtain ⟨e⟩ := Cardinal.eq.mp hcard.symm
    have hs : Function.Surjective (Set.rangeFactorization f) := Set.rangeFactorization_surjective
    have hi := (Finite.injective_iff_surjective_of_equiv e).mpr hs
    intro a b hab
    exact hi (Subtype.ext hab)
  have h1 : AlgebraicIndependent ℚ
      ((IntermediateField.adjoin ℚ (Set.range f)).val ∘ (Subtype.val : u → _)) :=
    hb.1.map' (IntermediateField.adjoin ℚ (Set.range f)).val.injective
  let g : ι → u := fun i ↦
    ⟨⟨f i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩, by rw [hut]; exact ⟨i, rfl⟩⟩
  have hg : Function.Injective g := by
    intro a b hab
    apply hinj
    have := congrArg (fun w : u ↦ (w.1 : ℝ)) hab
    exact this
  exact h1.comp g hg

theorem rank_span_insert_not_mem (T : Set ℝ) (y : ℝ) (hy : y ∉ Submodule.span ℚ T) :
    Module.rank ℚ (Submodule.span ℚ (insert y T)) = Module.rank ℚ (Submodule.span ℚ T) + 1 := by
  have hy0 : y ≠ 0 := by rintro rfl; exact hy (Submodule.zero_mem _)
  rw [Submodule.span_insert]
  have h := Submodule.rank_sup_add_rank_inf_eq (R := ℚ) (ℚ ∙ y) (Submodule.span ℚ T)
  have hinf : (ℚ ∙ y) ⊓ Submodule.span ℚ T = ⊥ := by
    rw [← disjoint_iff]
    exact ((Submodule.disjoint_span_singleton' hy0).mpr hy).symm
  have h1 : Module.rank ℚ (ℚ ∙ y) = 1 := by
    rw [← Module.finrank_eq_rank, finrank_span_singleton hy0]; simp
  rw [hinf, rank_bot, add_zero, h1] at h
  rw [h, add_comm]

theorem exp_mul_mem_of_span (K : IntermediateField ℚ ℝ) (T : Set ℝ)
    (hT : ∀ x ∈ T, Real.exp x ∈ K) {y : ℝ} (hy : y ∈ Submodule.span ℚ T) :
    ∃ m : ℕ, 0 < m ∧ Real.exp (m * y) ∈ K := by
  induction hy using Submodule.span_induction with
  | mem x hx => exact ⟨1, one_pos, by simpa using hT x hx⟩
  | zero => exact ⟨1, one_pos, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, hxa⟩ := hx
    obtain ⟨b, hb, hyb⟩ := hy
    refine ⟨a * b, Nat.mul_pos ha hb, ?_⟩
    have : Real.exp (((a * b : ℕ) : ℝ) * (x + y)) =
        Real.exp (a * x) ^ b * Real.exp (b * y) ^ a := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    rw [this]
    exact mul_mem (pow_mem hxa _) (pow_mem hyb _)
  | smul c x _ hx =>
    obtain ⟨a, ha, hxa⟩ := hx
    refine ⟨a * c.den, Nat.mul_pos ha c.den_pos, ?_⟩
    have : Real.exp (((a * c.den : ℕ) : ℝ) * (c • x)) = Real.exp (a * x) ^ c.num := by
      rw [← exp_int_mul']
      congr 1
      rw [Rat.smul_def]
      have : ((c.den : ℝ) * (c : ℝ)) = (c.num : ℝ) := by exact_mod_cast Rat.den_mul_eq_num c
      push_cast
      linear_combination (a * x) * this
    rw [this]
    exact zpow_mem hxa _

namespace World

theorem inl0_mem (W : World) : (Sum.inl 0 : GVar) ∈ W.genVars := by
  simp [genVars]

theorem ev_eq_zero_of_free {W : World} {r : ℝ} (hF : W.Free r) {p : MvPolynomial GVar ℚ}
    (hp : p ∈ W.PW) (h0 : ev r p = 0) : p = 0 := by
  rw [PW, supported_eq_range_rename] at hp
  obtain ⟨q, rfl⟩ := hp
  change aeval _ (rename _ q) = 0 at h0
  rw [aeval_rename] at h0
  change rename _ q = 0
  rw [(injective_iff_map_eq_zero _).mp hF q h0, map_zero]

theorem formalExp_inl_mem {W : World} {l : ℕ} (hvars : ∀ j ∈ (expo l).vars, j ≠ 0 → j ∈ W.L)
    (hb : base l ∈ W.R) : formalExp (Sum.inl l) ∈ W.PW := by
  apply Subalgebra.mul_mem
  · rw [PW, mem_supported]
    intro x hx
    have hx' := vars_rename _ _ hx
    simp only [Finset.mem_image] at hx'
    obtain ⟨j, hj, rfl⟩ := hx'
    have hj' := vars_map _ _ hj
    by_cases j0 : j = 0
    · subst j0; left; left; rfl
    · left; right; exact ⟨j, hvars j hj' j0, rfl⟩
  · rw [PW, mem_supported, vars_X]
    simp only [Finset.coe_singleton, Set.singleton_subset_iff]
    right; exact ⟨base l, hb, rfl⟩

theorem formalExp_mem {W : World} {v : GVar} (hv : v ∈ W.expIdx) : formalExp v ∈ W.PW := by
  rcases hv with ⟨l, hl, rfl⟩ | ⟨ρ, hρ, rfl⟩
  · exact formalExp_inl_mem (fun j hj j0 ↦ W.closed l hl j (Finset.mem_union_right _ hj) j0)
      (W.base_mem l hl)
  · rw [formalExp, PW, mem_supported, vars_X]
    simp only [Finset.coe_singleton, Set.singleton_subset_iff]
    right; exact ⟨ρ, hρ, rfl⟩

theorem expIdx_pos {W : World} {v : GVar} (hv : v ∈ W.expIdx) : ∀ l, v = Sum.inl l → 1 ≤ l := by
  rintro l rfl
  rcases hv with ⟨l', hl', h⟩ | ⟨ρ, -, h⟩
  · cases h; exact W.L_pos _ hl'
  · cases h

theorem formalExp_linIndep (W : World) :
    LinearIndependent ℚ (fun v : W.expIdx ↦ formalExp v.1) := by
  have : (fun v : W.expIdx ↦ formalExp v.1) =
      (basisMonomials GVar ℚ) ∘ (fun v : W.expIdx ↦ mexp v.1) := by
    funext v; simp [formalExp_eq, coe_basisMonomials]
  rw [this]
  refine (basisMonomials GVar ℚ).linearIndependent.comp _ ?_
  intro a b h
  exact Subtype.ext (mexp_inj (expIdx_pos a.2) (expIdx_pos b.2) h)

theorem span_formalExp_le (W : World) :
    Submodule.span ℚ (formalExp '' W.expIdx) ≤ Subalgebra.toSubmodule W.PW := by
  rw [Submodule.span_le]
  rintro _ ⟨v, hv, rfl⟩
  exact formalExp_mem hv

theorem expSpan_eq_map (W : World) (r : ℝ) :
    W.expSpan r = (Submodule.span ℚ (formalExp '' W.expIdx)).map (ev r).toLinearMap := by
  rw [expSpan, ← Submodule.span_image, Set.image_image]
  rfl

/-- `W` is obtained from `V` by one index step `l`. -/
def IndexStep (V W : World) (l : ℕ) : Prop :=
  l ∉ V.L ∧ W.L = insert l V.L ∧ W.R = V.R

/-- `W` is obtained from `V` by one base step `ρ`. -/
def BaseStep (V W : World) (ρ : MvPolynomial ℕ ℤ) : Prop :=
  ρ ∉ V.R ∧ W.L = V.L ∧ W.R = insert ρ V.R

/-! ## Helpers: constructions (Lemma 14.6) -/

theorem ext' {V W : World} (hL : V.L = W.L) (hR : V.R = W.R) : V = W := by
  cases V; cases W; simp only at hL hR; subst hL; subst hR; rfl

/-- The world `V + l` (index step). -/
def mkIndex (V : World) (l : ℕ) (hl : 1 ≤ l)
    (hvars : ∀ j ∈ (base l).vars ∪ (expo l).vars, j ≠ 0 → j ∈ V.L) (hb : base l ∈ V.R) : World where
  L := insert l V.L
  R := V.R
  L_pos := by
    intro l' h; rcases Finset.mem_insert.mp h with rfl | h
    · exact hl
    · exact V.L_pos l' h
  closed := by
    intro l' h j hj j0; rcases Finset.mem_insert.mp h with rfl | h
    · exact Finset.mem_insert_of_mem (hvars j hj j0)
    · exact Finset.mem_insert_of_mem (V.closed l' h j hj j0)
  X0_mem := V.X0_mem
  base_mem := by
    intro l' h; rcases Finset.mem_insert.mp h with rfl | h
    · exact hb
    · exact V.base_mem l' h
  R_isBase := V.R_isBase
  R_vars := fun ρ h j hj j0 ↦ Finset.mem_insert_of_mem (V.R_vars ρ h j hj j0)

/-- The world `V + ρ` (base step). -/
def mkBase (V : World) (ρ : MvPolynomial ℕ ℤ) (hρ : IsBase ρ)
    (hvars : ∀ j ∈ ρ.vars, j ≠ 0 → j ∈ V.L) : World where
  L := V.L
  R := insert ρ V.R
  L_pos := V.L_pos
  closed := V.closed
  X0_mem := Finset.mem_insert_of_mem V.X0_mem
  base_mem := fun l h ↦ Finset.mem_insert_of_mem (V.base_mem l h)
  R_isBase := by
    intro ρ' h; rcases Finset.mem_insert.mp h with rfl | h
    · exact hρ
    · exact V.R_isBase ρ' h
  R_vars := by
    intro ρ' h; rcases Finset.mem_insert.mp h with rfl | h
    · exact hvars
    · exact V.R_vars ρ' h

/-- One step from `V` towards `W ⊇ V`, when `V ≠ W`. -/
theorem exists_next {V W : World} (h : W.Sub V)
    (hne : (W.L \ V.L).Nonempty ∨ (W.R \ V.R).Nonempty) :
    ∃ V' : World, W.Sub V' ∧ V'.Sub V ∧
      (((∃ l, IndexStep V V' l) ∨ (∃ ρ, BaseStep V V' ρ))) ∧
      (W.L \ V'.L).card + (W.R \ V'.R).card + 1 = (W.L \ V.L).card + (W.R \ V.R).card := by
  by_cases hL : (W.L \ V.L).Nonempty
  · set l := (W.L \ V.L).min' hL with hl
    have hlmem : l ∈ W.L \ V.L := Finset.min'_mem _ hL
    have hlW : l ∈ W.L := (Finset.mem_sdiff.mp hlmem).1
    have hlV : l ∉ V.L := (Finset.mem_sdiff.mp hlmem).2
    have hl1 : 1 ≤ l := W.L_pos l hlW
    have hvars : ∀ j ∈ (base l).vars ∪ (expo l).vars, j ≠ 0 → j ∈ V.L := by
      intro j hj j0
      have hjW := W.closed l hlW j hj j0
      have hjl : j < l := by
        rcases Finset.mem_union.mp hj with hj | hj
        · exact vars_base_lt hl1 hj
        · exact vars_expo_lt hl1 hj
      by_contra hjV
      have := Finset.min'_le (W.L \ V.L) j (Finset.mem_sdiff.mpr ⟨hjW, hjV⟩)
      omega
    by_cases hb : base l ∈ V.R
    · refine ⟨mkIndex V l hl1 hvars hb, ⟨?_, h.2⟩, ⟨Finset.subset_insert _ _, subset_rfl⟩,
        Or.inl ⟨l, hlV, rfl, rfl⟩, ?_⟩
      · exact Finset.insert_subset hlW h.1
      · simp only [mkIndex]
        rw [Finset.sdiff_insert, Finset.card_erase_of_mem hlmem]
        have := Finset.card_pos.mpr hL
        omega
    · have hbW : base l ∈ W.R := W.base_mem l hlW
      have hbv : ∀ j ∈ (base l).vars, j ≠ 0 → j ∈ V.L :=
        fun j hj j0 ↦ hvars j (Finset.mem_union_left _ hj) j0
      refine ⟨mkBase V (base l) (isBase_base l) hbv, ⟨h.1, ?_⟩,
        ⟨subset_rfl, Finset.subset_insert _ _⟩, Or.inr ⟨base l, hb, rfl, rfl⟩, ?_⟩
      · exact Finset.insert_subset hbW h.2
      · simp only [mkBase]
        have hmem : base l ∈ W.R \ V.R := Finset.mem_sdiff.mpr ⟨hbW, hb⟩
        rw [Finset.sdiff_insert, Finset.card_erase_of_mem hmem]
        have := Finset.card_pos.mpr ⟨_, hmem⟩
        omega
  · have hR : (W.R \ V.R).Nonempty := hne.resolve_left hL
    obtain ⟨ρ, hρ⟩ := hR
    have hρW := (Finset.mem_sdiff.mp hρ).1
    have hρV := (Finset.mem_sdiff.mp hρ).2
    have hLsub : W.L ⊆ V.L := by
      intro j hj; by_contra hjV; exact hL ⟨j, Finset.mem_sdiff.mpr ⟨hj, hjV⟩⟩
    refine ⟨mkBase V ρ (W.R_isBase ρ hρW) (fun j hj j0 ↦ hLsub (W.R_vars ρ hρW j hj j0)),
      ⟨h.1, ?_⟩, ⟨subset_rfl, Finset.subset_insert _ _⟩, Or.inr ⟨ρ, hρV, rfl, rfl⟩, ?_⟩
    · exact Finset.insert_subset hρW h.2
    · simp only [mkBase]
      rw [Finset.sdiff_insert, Finset.card_erase_of_mem hρ]
      have := Finset.card_pos.mpr ⟨_, hρ⟩
      omega

theorem sub_trans {A B C : World} (h1 : A.Sub B) (h2 : B.Sub C) : A.Sub C :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem sub_refl (A : World) : A.Sub A := ⟨subset_rfl, subset_rfl⟩

/-- Constructions (Lemma 14.6), with the containments as in the paper: every `U` of the chain satisfies
`V ⊆ U ⊆ W` (i.e. `U.Sub V ∧ W.Sub U`, since `X.Sub Y` means `Y ⊆ X`). -/
theorem exists_construction' {V W : World} (h : W.Sub V) :
    ∃ chain : List World, chain.head? = some V ∧ chain.getLast? = some W ∧
      chain.IsChain (fun A B ↦ (∃ l, IndexStep A B l) ∨ (∃ ρ, BaseStep A B ρ)) ∧
      ∀ U ∈ chain, U.Sub V ∧ W.Sub U := by
  suffices H : ∀ n, ∀ V : World, W.Sub V → (W.L \ V.L).card + (W.R \ V.R).card = n →
      ∃ chain : List World, chain.head? = some V ∧ chain.getLast? = some W ∧
      chain.IsChain (fun A B ↦ (∃ l, IndexStep A B l) ∨ (∃ ρ, BaseStep A B ρ)) ∧
      ∀ U ∈ chain, U.Sub V ∧ W.Sub U from H _ V h rfl
  intro n
  induction n with
  | zero =>
    intro V h hn
    have hL : W.L \ V.L = ∅ := Finset.card_eq_zero.mp (by omega)
    have hR : W.R \ V.R = ∅ := Finset.card_eq_zero.mp (by omega)
    have hVW : V = W := ext' (Finset.Subset.antisymm h.1 (Finset.sdiff_eq_empty_iff_subset.mp hL))
      (Finset.Subset.antisymm h.2 (Finset.sdiff_eq_empty_iff_subset.mp hR))
    subst hVW
    refine ⟨[V], rfl, rfl, List.isChain_singleton _, ?_⟩
    intro U hU
    rw [List.mem_singleton] at hU; subst hU
    exact ⟨sub_refl _, sub_refl _⟩
  | succ n ih =>
    intro V h hn
    have hne : (W.L \ V.L).Nonempty ∨ (W.R \ V.R).Nonempty := by
      by_contra hc
      simp only [not_or, Finset.not_nonempty_iff_eq_empty] at hc
      rw [hc.1, hc.2] at hn; simp at hn
    obtain ⟨V', hWV', hV'V, hstep, hcard⟩ := exists_next h hne
    obtain ⟨c, hhead, hlast, hc, hmem⟩ := ih V' hWV' (by omega)
    obtain ⟨c', rfl⟩ : ∃ c', c = V' :: c' := by
      cases c with
      | nil => simp at hhead
      | cons a c' => simp at hhead; exact ⟨c', by rw [hhead]⟩
    refine ⟨V :: V' :: c', rfl, ?_, ?_, ?_⟩
    · rw [List.getLast?_cons_cons]; exact hlast
    · exact List.IsChain.cons_cons hstep hc
    · intro U hU
      rcases List.mem_cons.mp hU with rfl | hU
      · exact ⟨sub_refl _, h⟩
      · obtain ⟨h1, h2⟩ := hmem U hU
        exact ⟨sub_trans h1 hV'V, h2⟩

/-- The conclusion of `exists_construction` as literally stated forces `V = W`. -/
theorem construction_literal_forces_eq {V W : World} (h : W.Sub V) (chain : List World)
    (hhead : chain.head? = some V) (hmem : ∀ U ∈ chain, V.Sub U ∧ U.Sub W) : V = W := by
  have hV : V ∈ chain := List.mem_of_mem_head? hhead
  obtain ⟨-, h2⟩ := hmem V hV
  exact ext' (Finset.Subset.antisymm h.1 h2.1) (Finset.Subset.antisymm h.2 h2.2)

/-- The start world `W_s = (∅, {X_0})`. -/
def start : World where
  L := ∅
  R := {X 0}
  L_pos := by simp
  closed := by simp
  X0_mem := by simp
  base_mem := by simp
  R_isBase := by intro ρ h; rw [Finset.mem_singleton] at h; exact Or.inl h
  R_vars := by
    intro ρ h j hj j0
    rw [Finset.mem_singleton] at h; subst h
    rw [vars_X] at hj; exact absurd (Finset.mem_singleton.mp hj) j0

theorem exists_index_X0 : ∃ l, 1 ≤ l ∧ base l = X 0 ∧ expo l = X 0 :=
  (existsUnique_index (Or.inl rfl) ⟨Finsupp.single 0 1, by simp, rfl⟩).exists

/-- The world `({l₀}, {X_0})` with `p_(l₀) = q_(l₀) = X_0`, strictly containing the start world. -/
def start1 : World where
  L := {exists_index_X0.choose}
  R := {X 0}
  L_pos := by
    intro l h; rw [Finset.mem_singleton] at h; subst h; exact exists_index_X0.choose_spec.1
  closed := by
    intro l h j hj j0
    rw [Finset.mem_singleton] at h; subst h
    rw [exists_index_X0.choose_spec.2.1, exists_index_X0.choose_spec.2.2, vars_X] at hj
    simp at hj; exact absurd hj j0
  X0_mem := by simp
  base_mem := by
    intro l h; rw [Finset.mem_singleton] at h; subst h
    rw [exists_index_X0.choose_spec.2.1]; simp
  R_isBase := by intro ρ h; rw [Finset.mem_singleton] at h; exact Or.inl h
  R_vars := by
    intro ρ h j hj j0
    rw [Finset.mem_singleton] at h; subst h
    rw [vars_X] at hj; exact absurd (Finset.mem_singleton.mp hj) j0

theorem start1_sub : start1.Sub start := ⟨by simp [start], subset_rfl⟩

theorem start_ne_start1 : start ≠ start1 := by
  intro h
  have := congrArg World.L h
  simp [start, start1] at this

/-- `exists_construction`, as literally stated, is false (counterexample `V = start`, `W = start1`). -/
theorem not_exists_construction_literal :
    ¬ ∃ chain : List World, chain.head? = some start ∧ chain.getLast? = some start1 ∧
      chain.IsChain (fun A B ↦ (∃ l, IndexStep A B l) ∨ (∃ ρ, BaseStep A B ρ)) ∧
      ∀ U ∈ chain, start.Sub U ∧ U.Sub start1 := by
  rintro ⟨chain, hhead, -, -, hmem⟩
  exact start_ne_start1 (construction_literal_forces_eq start1_sub chain hhead hmem)

/-- Constructions (Lemma 14.6). -/
theorem exists_construction {V W : World} (h : W.Sub V) :
    ∃ chain : List World, chain.head? = some V ∧ chain.getLast? = some W ∧
      chain.IsChain (fun A B ↦ (∃ l, IndexStep A B l) ∨ (∃ ρ, BaseStep A B ρ)) ∧
      ∀ U ∈ chain, U.Sub V ∧ W.Sub U :=
  exists_construction' h

/-- No relation without logarithm: `r` and the `t_l` are algebraically independent. -/
def NoPureRelation (W : World) (r : ℝ) : Prop :=
  AlgebraicIndependent ℚ (fun v : {v : GVar // v ∈ W.genVars ∧ v.isLeft} ↦ genVal r v.1)

/-! ## Helpers: the edge lemma, part (1) -/

/-- The indices of `r = t_0` and the `t_j`, `j ∈ L_V`. -/
def leftIdx (V : World) : Set ℕ := {j | j = 0 ∨ j ∈ V.L}

theorem eq_zero_of_noPure {V : World} {r : ℝ} (hV : NoPureRelation V r) {p : MvPolynomial ℕ ℤ}
    (hp : p ∈ supported ℤ V.leftIdx) (h0 : evalAt p r = 0) : p = 0 := by
  let ι : V.leftIdx → {v : GVar // v ∈ V.genVars ∧ v.isLeft} := fun j ↦
    ⟨Sum.inl j.1, by
      rcases j.2 with h | h
      · rw [h]; exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr ⟨j.1, h, rfl⟩), rfl⟩
  have hι : Function.Injective ι := by
    intro a b h
    have := congrArg Subtype.val h
    exact Subtype.ext (Sum.inl_injective this)
  have hT := hV.comp ι hι
  rw [supported_eq_range_rename] at hp
  obtain ⟨q, rfl⟩ := hp
  change aeval _ (rename _ q) = 0 at h0
  rw [aeval_rename, ← aeval_map_algebraMap ℚ] at h0
  have h1 : map (algebraMap ℤ ℚ) q = 0 := (injective_iff_map_eq_zero _).mp hT _ h0
  have h2 : q = 0 := by
    apply map_injective _ (RingHom.injective_int (algebraMap ℤ ℚ))
    rw [h1, map_zero]
  change rename _ q = 0
  rw [h2, map_zero]

theorem exp_expVal_eq {V : World} {v : GVar} (hv : v ∈ V.expIdx) {r : ℝ} (hr : 0 < r) :
    Real.exp (expVal r v) = evalAt (expPoly v) r := by
  rcases hv with ⟨j, hj, rfl⟩ | ⟨σ, hσ, rfl⟩
  · rw [exp_expVal_inl (V.L_pos j hj) hr]; simp [expPoly, evalAt]
  · exact exp_expVal_inr (V.R_isBase σ hσ) hr

theorem expPoly_mem {V : World} {v : GVar} (hv : v ∈ V.expIdx) :
    expPoly v ∈ supported ℤ V.leftIdx := by
  rw [mem_supported]
  rcases hv with ⟨j, hj, rfl⟩ | ⟨σ, hσ, rfl⟩
  · simp only [expPoly, vars_X, Finset.coe_singleton, Set.singleton_subset_iff]
    exact Or.inr hj
  · intro i hi
    by_cases i0 : i = 0
    · exact Or.inl i0
    · exact Or.inr (V.R_vars σ hσ i hi i0)

theorem expPoly_eq {V : World} {v : GVar} (hv : v ∈ V.expIdx) {ρ : MvPolynomial ℕ ℤ} (hρ : InA ρ)
    (h : ρ ∣ expPoly v) : ρ ∈ V.R := by
  rcases hv with ⟨j, hj, rfl⟩ | ⟨σ, hσ, rfl⟩
  · exfalso
    have := eq_of_dvd_pos (prime_of_inA hρ) hρ.1 MvPolynomial.X_prime.irreducible (by simp) h
    exact hρ.2.2.2 j this
  · have hσb := V.R_isBase σ hσ
    have : ρ = σ := by
      rcases hσb with rfl | hA
      · exact eq_of_dvd_pos (prime_of_inA hρ) hρ.1 MvPolynomial.X_prime.irreducible (by simp) h
      · exact eq_of_dvd_pos (prime_of_inA hρ) hρ.1 hA.2.1 (hA.1 _ (fun _ ↦ one_pos)) h
    rw [this]; exact hσ

/-- Proof of Lemma 14.7 (1): exponentiate, clear denominators, use unique factorisation. -/
theorem log_not_mem_span {V : World} {r : ℝ} (hr : 0 < r) (hV : NoPureRelation V r)
    {ρ : MvPolynomial ℕ ℤ} (hρ : InA ρ) (hρV : ρ ∉ V.R) (hρvars : ρ ∈ supported ℤ V.leftIdx) :
    Real.log (evalAt ρ r) ∉ Submodule.span ℚ (expVal r '' V.expIdx) := by
  intro hmem
  rw [Finsupp.mem_span_image_iff_linearCombination] at hmem
  obtain ⟨c, hc, hsum⟩ := hmem
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at hsum
  rw [Finsupp.mem_supported] at hc
  set S := c.support with hS
  set d : ℕ := ∏ v ∈ S, (c v).den with hd
  have hd0 : 0 < d := Finset.prod_pos (fun v _ ↦ (c v).den_pos)
  have hint : ∀ v, ∃ z : ℤ, (d : ℚ) * c v = z := by
    intro v
    by_cases hv : v ∈ S
    · obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun v ↦ (c v).den) hv
      refine ⟨k * (c v).num, ?_⟩
      rw [hd, hk]; push_cast
      rw [mul_comm ((c v).den : ℚ) k, mul_assoc, Rat.den_mul_eq_num]
    · refine ⟨0, ?_⟩; rw [Finsupp.notMem_support_iff.mp hv]; simp
  choose a ha using hint
  have hρpos : 0 < evalAt ρ r := hρ.1 _ (fun l ↦ tau_pos l hr)
  have hreal : Real.log (evalAt ρ r ^ d) = ∑ v ∈ S, (a v : ℝ) * expVal r v := by
    rw [Real.log_pow, ← hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun v _ ↦ ?_)
    have := congrArg (Rat.cast : ℚ → ℝ) (ha v)
    push_cast at this
    rw [Rat.smul_def, ← mul_assoc, this]
  have hexp := congrArg Real.exp hreal
  rw [Real.exp_log (pow_pos hρpos _), Real.exp_sum] at hexp
  have hval : ∀ v ∈ S, Real.exp ((a v : ℝ) * expVal r v) =
      evalAt (expPoly v) r ^ (a v).toNat / evalAt (expPoly v) r ^ (-a v).toNat := by
    intro v hv
    rw [exp_int_mul', exp_expVal_eq (hc hv) hr, zpow_split]
    rw [← exp_expVal_eq (hc hv) hr]; exact Real.exp_pos _
  rw [Finset.prod_congr rfl hval, Finset.prod_div_distrib] at hexp
  have hnegpos : 0 < ∏ v ∈ S, evalAt (expPoly v) r ^ (-a v).toNat := by
    apply Finset.prod_pos; intro v hv
    apply pow_pos; rw [← exp_expVal_eq (hc hv) hr]; exact Real.exp_pos _
  rw [eq_div_iff hnegpos.ne'] at hexp
  set P1 := ρ ^ d * ∏ v ∈ S, expPoly v ^ (-a v).toNat
  set P2 := ∏ v ∈ S, expPoly v ^ (a v).toNat
  have hev : evalAt (P1 - P2) r = 0 := by
    simp only [P1, P2, evalAt, map_sub, map_mul, map_prod, map_pow]
    simp only [evalAt] at hexp
    rw [hexp, sub_self]
  have hmemP : P1 - P2 ∈ supported ℤ V.leftIdx := by
    refine Subalgebra.sub_mem _ (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hρvars _)
      (Subalgebra.prod_mem _ (fun v hv ↦ Subalgebra.pow_mem _ (expPoly_mem (hc hv)) _)))
      (Subalgebra.prod_mem _ (fun v hv ↦ Subalgebra.pow_mem _ (expPoly_mem (hc hv)) _))
  have hP : P1 = P2 := sub_eq_zero.mp (eq_zero_of_noPure hV hmemP hev)
  have hdvd : ρ ∣ P2 := by
    rw [← hP]; exact dvd_mul_of_dvd_left (dvd_pow_self ρ hd0.ne') _
  obtain ⟨v, hv, hdv⟩ := ((prime_of_inA hρ).dvd_finsetProd_iff _).mp hdvd
  exact hρV (expPoly_eq (hc hv) hρ ((prime_of_inA hρ).dvd_of_dvd_pow hdv))

/-- Edge lemma (Lemma 14.7) (1) (no SC): a base step adds an independent exponent. -/
theorem edge_base {V W : World} {ρ : MvPolynomial ℕ ℤ} (hstep : BaseStep V W ρ) {r : ℝ} (hr : 1 < r)
    (hV : NoPureRelation V r) : expVal r (Sum.inr ρ) ∉ V.expSpan r := by
  obtain ⟨hρV, hWL, hWR⟩ := hstep
  have hρW : ρ ∈ W.R := by rw [hWR]; exact Finset.mem_insert_self _ _
  have hA : InA ρ := by
    rcases W.R_isBase ρ hρW with h | h
    · exact absurd (h ▸ V.X0_mem) hρV
    · exact h
  have hvars : ρ ∈ supported ℤ V.leftIdx := by
    rw [mem_supported]
    intro j hj
    by_cases j0 : j = 0
    · exact Or.inl j0
    · exact Or.inr (hWL ▸ W.R_vars ρ hρW j hj j0)
  have : expVal r (Sum.inr ρ) = Real.log (evalAt ρ r) := by
    simp [expVal, formalExp, ev, genVal]
  rw [this, expSpan]
  exact log_not_mem_span (by linarith) hV hA hρV hvars

/-- Edge lemma 1.1 (2) (no SC): a dependent index step gives a non-zero relation of Λ-degree 1 in `J_V`
whose coefficients lie in the spans `S_σ(W)`. -/
theorem edge_index {V W : World} {l : ℕ} (hstep : IndexStep V W l) {r : ℝ} (hr : 1 < r)
    (hV : NoPureRelation V r) (hdep : expVal r (Sum.inl l) ∈ V.expSpan r) :
    ∃ F ∈ V.J r, F ≠ 0 ∧ F.totalDegree ≥ 1 := by
  obtain ⟨hlV, hWL, hWR⟩ := hstep
  have hlW : l ∈ W.L := by rw [hWL]; exact Finset.mem_insert_self _ _
  have hl1 : 1 ≤ l := W.L_pos l hlW
  rw [expSpan_eq_map] at hdep
  obtain ⟨p, hp, hpe⟩ := hdep
  have hmemV : formalExp (Sum.inl l) ∈ V.PW := by
    refine formalExp_inl_mem (fun j hj j0 ↦ ?_) (hWR ▸ W.base_mem l hlW)
    have hjW := W.closed l hlW j (Finset.mem_union_right _ hj) j0
    rw [hWL, Finset.mem_insert] at hjW
    rcases hjW with rfl | h
    · exact absurd (vars_expo_lt hl1 hj) (lt_irrefl _)
    · exact h
  have hne : ∀ v ∈ V.expIdx, mexp v ≠ mexp (Sum.inl l) := by
    intro v hv he
    have := mexp_inj (expIdx_pos hv) (fun l' h ↦ by cases h; exact hl1) he
    subst this
    rcases hv with ⟨l', hl', h⟩ | ⟨ρ, -, h⟩
    · cases h; exact hlV hl'
    · cases h
  have hF0 : formalExp (Sum.inl l) - p ≠ 0 := by
    intro h0
    have hc := congrArg (coeff (mexp (Sum.inl l))) h0
    rw [coeff_sub, coeff_span_formalExp hne hp, formalExp_eq, coeff_monomial, if_pos rfl] at hc
    simp at hc
  refine ⟨formalExp (Sum.inl l) - p,
    ⟨Subalgebra.sub_mem _ hmemV (span_formalExp_le V hp), ?_⟩, hF0, ?_⟩
  · rw [map_sub]
    change expVal r (Sum.inl l) - (ev r).toLinearMap p = 0
    rw [hpe, sub_self]
  · by_contra hdeg
    have h0 : (formalExp (Sum.inl l) - p).totalDegree = 0 := by omega
    rw [totalDegree_eq_zero_iff_eq_C] at h0
    have hc0 : coeff 0 (formalExp (Sum.inl l) - p) = 0 := by
      rw [coeff_sub, coeff_span_formalExp (s := V.expIdx) (fun v _ ↦ mexp_ne_zero v) hp,
        formalExp_eq, coeff_monomial, if_neg (mexp_ne_zero _)]
      simp
    rw [hc0, map_zero] at h0
    exact hF0 h0

/-- `e(W) = trdeg K_W - dim span(exponents)` (as cardinals, read with `≤`). -/
def eLe (W : World) (r : ℝ) (e : ℕ) : Prop :=
  Algebra.trdeg ℚ (W.K r) ≤ Module.rank ℚ (W.expSpan r) + e

/-- A step `A → B` is AI: algebraic generator, independent exponent. -/
def IsAI (A B : World) (r : ℝ) : Prop :=
  Algebra.trdeg ℚ (B.K r) = Algebra.trdeg ℚ (A.K r) ∧
    Module.rank ℚ (B.expSpan r) = Module.rank ℚ (A.expSpan r) + 1

/-! ## Helpers: the classification (Lemma 14.8 (a)) in natural numbers -/

theorem genVars_index {V W : World} {l : ℕ} (h : IndexStep V W l) :
    W.genVars = insert (Sum.inl l) V.genVars := by
  obtain ⟨-, hL, hR⟩ := h
  ext x; simp only [genVars, hL, hR, Finset.coe_insert, Set.image_insert_eq]
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

theorem expIdx_index {V W : World} {l : ℕ} (h : IndexStep V W l) :
    W.expIdx = insert (Sum.inl l) V.expIdx := by
  obtain ⟨-, hL, hR⟩ := h
  ext x; simp only [expIdx, hL, hR, Finset.coe_insert, Set.image_insert_eq]
  simp only [Set.mem_union, Set.mem_insert_iff]
  tauto

theorem genVars_base {V W : World} {ρ} (h : BaseStep V W ρ) :
    W.genVars = insert (Sum.inr ρ) V.genVars := by
  obtain ⟨-, hL, hR⟩ := h
  ext x; simp only [genVars, hL, hR, Finset.coe_insert, Set.image_insert_eq]
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

theorem expIdx_base {V W : World} {ρ} (h : BaseStep V W ρ) :
    W.expIdx = insert (Sum.inr ρ) V.expIdx := by
  obtain ⟨-, hL, hR⟩ := h
  ext x; simp only [expIdx, hL, hR, Finset.coe_insert, Set.image_insert_eq]
  simp only [Set.mem_union, Set.mem_insert_iff]
  tauto

theorem genVars_finite (W : World) : W.genVars.Finite :=
  ((Set.finite_singleton _).union (W.L.finite_toSet.image _)).union (W.R.finite_toSet.image _)

theorem trdeg_lt (W : World) (r : ℝ) : Algebra.trdeg ℚ (W.K r) < Cardinal.aleph0 :=
  (trdeg_le_card _).trans_lt (W.genVars_finite.image _).lt_aleph0

theorem rank_lt (W : World) (r : ℝ) : Module.rank ℚ (W.expSpan r) < Cardinal.aleph0 :=
  (rank_span_le _).trans_lt (W.expIdx_finite.image _).lt_aleph0

/-- `trdeg K_W` as a natural number. -/
def tN (W : World) (r : ℝ) : ℕ := (Algebra.trdeg ℚ (W.K r)).toNat

/-- `dim span(exponents of W)` as a natural number. -/
def dN (W : World) (r : ℝ) : ℕ := (Module.rank ℚ (W.expSpan r)).toNat

theorem tN_cast (W : World) (r : ℝ) : (W.tN r : Cardinal) = Algebra.trdeg ℚ (W.K r) :=
  Cardinal.cast_toNat_of_lt_aleph0 (W.trdeg_lt r)

theorem dN_cast (W : World) (r : ℝ) : (W.dN r : Cardinal) = Module.rank ℚ (W.expSpan r) :=
  Cardinal.cast_toNat_of_lt_aleph0 (W.rank_lt r)

theorem expSpan_le_K (V : World) (r : ℝ) {y : ℝ} (hy : y ∈ V.expSpan r) : y ∈ V.K r :=
  (Submodule.span_le (p := Subalgebra.toSubmodule (V.K r).toSubalgebra)).mpr
    (by rintro _ ⟨w, hw, rfl⟩; exact V.expVal_mem_K hw) hy

theorem step_generic {V W : World} {r : ℝ} {g v : GVar}
    (hg : W.genVars = insert g V.genVars) (hv : W.expIdx = insert v V.expIdx)
    (halg : expVal r v ∈ V.expSpan r → ∃ m : ℕ, 0 < m ∧ genVal r g ^ m ∈ V.K r) :
    (expVal r v ∈ V.expSpan r → W.dN r = V.dN r ∧ W.tN r ≤ V.tN r) ∧
    (expVal r v ∉ V.expSpan r → W.dN r = V.dN r + 1 ∧ W.tN r ≤ V.tN r + 1) := by
  have hK : W.K r = IntermediateField.adjoin ℚ (insert (genVal r g) (genVal r '' V.genVars)) := by
    rw [K, hg, Set.image_insert_eq]
  have hE : W.expSpan r = Submodule.span ℚ (insert (expVal r v) (expVal r '' V.expIdx)) := by
    rw [expSpan, hv, Set.image_insert_eq]
  have ht := W.tN_cast r
  have ht' := V.tN_cast r
  have hd := W.dN_cast r
  have hd' := V.dN_cast r
  refine ⟨fun hmem ↦ ⟨?_, ?_⟩, fun hmem ↦ ⟨?_, ?_⟩⟩
  · rw [hE, Submodule.span_insert_eq_span hmem] at hd
    exact_mod_cast hd.trans hd'.symm
  · obtain ⟨m, hm, hgm⟩ := halg hmem
    have := trdeg_insert_le_of_pow _ _ hm hgm
    rw [← hK] at this
    have h2 : (W.tN r : Cardinal) ≤ V.tN r := by rw [ht, ht']; exact this
    exact_mod_cast h2
  · rw [hE, rank_span_insert_not_mem _ _ hmem] at hd
    have h2 : (W.dN r : Cardinal) = (V.dN r + 1 : ℕ) := by rw [hd]; push_cast; rw [hd']; rfl
    exact_mod_cast h2
  · have := trdeg_insert_le_succ (genVal r '' V.genVars) (genVal r g)
    rw [← hK] at this
    have h2 : (W.tN r : Cardinal) ≤ (V.tN r + 1 : ℕ) := by push_cast; rw [ht, ht']; exact this
    exact_mod_cast h2

theorem step_index {V W : World} {l : ℕ} (h : IndexStep V W l) {r : ℝ} (hr : 0 < r) :
    (expVal r (Sum.inl l) ∈ V.expSpan r → W.dN r = V.dN r ∧ W.tN r ≤ V.tN r) ∧
    (expVal r (Sum.inl l) ∉ V.expSpan r → W.dN r = V.dN r + 1 ∧ W.tN r ≤ V.tN r + 1) := by
  have hl1 : 1 ≤ l := W.L_pos l (by rw [h.2.1]; exact Finset.mem_insert_self _ _)
  refine step_generic (genVars_index h) (expIdx_index h) (fun hmem ↦ ?_)
  obtain ⟨m, hm, hmem'⟩ := exp_mul_mem_of_span (V.K r) _
    (by rintro x ⟨w, hw, rfl⟩; exact V.exp_expVal_mem_K hr hw) hmem
  refine ⟨m, hm, ?_⟩
  rw [Real.exp_nat_mul, exp_expVal_inl hl1 hr] at hmem'
  exact hmem'

theorem step_base {V W : World} {ρ} (h : BaseStep V W ρ) {r : ℝ} :
    (expVal r (Sum.inr ρ) ∈ V.expSpan r → W.dN r = V.dN r ∧ W.tN r ≤ V.tN r) ∧
    (expVal r (Sum.inr ρ) ∉ V.expSpan r → W.dN r = V.dN r + 1 ∧ W.tN r ≤ V.tN r + 1) := by
  refine step_generic (genVars_base h) (expIdx_base h) (fun hmem ↦ ⟨1, one_pos, ?_⟩)
  rw [pow_one]
  have : genVal r (Sum.inr ρ) = expVal r (Sum.inr ρ) := by simp [expVal, formalExp, ev_X]
  rw [this]; exact V.expSpan_le_K r hmem

/-- `e` is non-increasing along a step. -/
theorem e_step {V W : World} (hs : (∃ l, IndexStep V W l) ∨ (∃ ρ, BaseStep V W ρ)) {r : ℝ}
    (hr : 0 < r) : W.tN r + V.dN r ≤ V.tN r + W.dN r := by
  rcases hs with ⟨l, h⟩ | ⟨ρ, h⟩
  · obtain ⟨h1, h2⟩ := step_index h hr
    by_cases hm : expVal r (Sum.inl l) ∈ V.expSpan r
    · have := h1 hm; omega
    · have := h2 hm; omega
  · obtain ⟨h1, h2⟩ := step_base h (r := r)
    by_cases hm : expVal r (Sum.inr ρ) ∈ V.expSpan r
    · have := h1 hm; omega
    · have := h2 hm; omega

theorem isAI_nat {V W : World} {r : ℝ} (h : IsAI V W r) :
    W.tN r = V.tN r ∧ W.dN r = V.dN r + 1 := by
  obtain ⟨h1, h2⟩ := h
  rw [← tN_cast, ← tN_cast] at h1
  rw [← dN_cast, ← dN_cast] at h2
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

theorem start_genVars : start.genVars = {Sum.inl 0, Sum.inr (X 0)} := by
  ext x; simp [genVars, start]; tauto

theorem start_expIdx : start.expIdx = {Sum.inr (X 0)} := by
  ext x; simp [expIdx, start]

theorem start_dN {r : ℝ} (hr : 1 < r) : start.dN r = 1 := by
  have hy : expVal r (Sum.inr (X 0)) ≠ 0 := by
    have : expVal r (Sum.inr (X 0)) = Real.log r := by
      simp [expVal, formalExp, ev_X, genVal, evalAt, tau_zero (by linarith : (0 : ℝ) < r)]
    rw [this]; exact (Real.log_pos hr).ne'
  have h : Module.rank ℚ (start.expSpan r) = 1 := by
    rw [expSpan, start_expIdx, Set.image_singleton, ← Module.finrank_eq_rank,
      finrank_span_singleton hy]
    simp
  have := start.dN_cast r
  rw [h] at this
  exact_mod_cast this

theorem start_card_le : Cardinal.mk start.genVars ≤ 2 := by
  rw [start_genVars]
  refine Cardinal.mk_insert_le.trans ?_
  rw [Cardinal.mk_singleton]; norm_num

theorem start_tN_le (r : ℝ) : start.tN r ≤ 2 := by
  have h1 := trdeg_le_card (genVal r '' start.genVars)
  have h2 : (start.tN r : Cardinal) ≤ 2 := by
    rw [tN_cast]; exact h1.trans (Cardinal.mk_image_le.trans start_card_le)
  exact_mod_cast h2

theorem free_card_le {V : World} {r : ℝ} (hF : V.Free r) :
    Cardinal.mk V.genVars ≤ Algebra.trdeg ℚ (V.K r) := by
  let g : V.genVars → V.K r := fun v ↦ ⟨genVal r v.1, V.genVal_mem_K v.2⟩
  have : AlgebraicIndependent ℚ g := AlgebraicIndependent.of_comp (V.K r).val hF
  exact this.cardinalMk_le_trdeg

theorem free_of_card_le {W : World} {r : ℝ}
    (h : Cardinal.mk W.genVars ≤ Algebra.trdeg ℚ (W.K r)) : W.Free r := by
  haveI := W.genVars_finite.to_subtype
  apply indep_of_card_le
  rw [← Set.image_eq_range]; exact h

theorem Free.noPure {V : World} {r : ℝ} (hF : V.Free r) : NoPureRelation V r := by
  let ι : {v : GVar // v ∈ V.genVars ∧ v.isLeft} → V.genVars := fun v ↦ ⟨v.1, v.2.1⟩
  have hι : Function.Injective ι := by
    intro a b h
    have h' : (ι a).1 = (ι b).1 := congrArg Subtype.val h
    exact Subtype.ext h'
  have := AlgebraicIndependent.comp hF ι hι
  exact this

theorem start_ok {r : ℝ} (hr : 1 < r) :
    start.tN r ≤ start.dN r + 1 ∧ (start.tN r = start.dN r + 1 → start.Free r) := by
  rw [start_dN hr]
  refine ⟨start_tN_le r, fun h ↦ free_of_card_le ?_⟩
  rw [← tN_cast, h]
  exact start_card_le.trans (by norm_num)

theorem free_step {V W : World} (hs : (∃ l, IndexStep V W l) ∨ (∃ ρ, BaseStep V W ρ)) {r : ℝ}
    (hr : 1 < r) (hV : V.tN r ≤ V.dN r + 1 ∧ (V.tN r = V.dN r + 1 → V.Free r)) :
    W.tN r ≤ W.dN r + 1 ∧ (W.tN r = W.dN r + 1 → W.Free r) := by
  have hr0 : (0 : ℝ) < r := by linarith
  obtain ⟨g, P, hg, hD, hI, hfree⟩ : ∃ g : GVar, ∃ P : Prop, W.genVars = insert g V.genVars ∧
      (P → W.dN r = V.dN r ∧ W.tN r ≤ V.tN r) ∧
      (¬ P → W.dN r = V.dN r + 1 ∧ W.tN r ≤ V.tN r + 1) ∧ (V.Free r → ¬ P) := by
    rcases hs with ⟨l, h⟩ | ⟨ρ, h⟩
    · refine ⟨_, _, genVars_index h, (step_index h hr0).1, (step_index h hr0).2, fun hF hmem ↦ ?_⟩
      obtain ⟨F, hFJ, hF0, -⟩ := edge_index h hr hF.noPure hmem
      exact hF0 (ev_eq_zero_of_free hF hFJ.1 hFJ.2)
    · exact ⟨_, _, genVars_base h, (step_base h).1, (step_base h).2,
        fun hF ↦ edge_base h hr hF.noPure⟩
  by_cases hP : P
  · obtain ⟨h1, h2⟩ := hD hP
    refine ⟨by omega, fun heq ↦ ?_⟩
    exact absurd hP (hfree (hV.2 (by omega)))
  · obtain ⟨h1, h2⟩ := hI hP
    refine ⟨by omega, fun heq ↦ ?_⟩
    have hVt : V.tN r = V.dN r + 1 := by omega
    have hVF := hV.2 hVt
    have htt : W.tN r = V.tN r + 1 := by omega
    apply free_of_card_le
    rw [← tN_cast, htt, hg]
    push_cast
    rw [tN_cast]
    exact Cardinal.mk_insert_le.trans (by gcongr; exact free_card_le hVF)

/-- Lemma 14.8 (a), with SC: a construction from the start world has at most one AI step. -/
theorem at_most_one_AI (hSC : SchanuelConjecture) {r : ℝ} (hr : 1 < r) (chain : List World)
    (hstart : chain.head? = some start)
    (hchain : chain.IsChain (fun A B ↦ (∃ l, IndexStep A B l) ∨ (∃ ρ, BaseStep A B ρ)))
    {i j : ℕ} (hi : i + 1 < chain.length) (hj : j + 1 < chain.length)
    (hAIi : IsAI chain[i] chain[i + 1] r) (hAIj : IsAI chain[j] chain[j + 1] r) : i = j := by
  have hr0 : (0 : ℝ) < r := by linarith
  set c : ℕ → World := fun k ↦ chain.getD k start with hc
  have hci : ∀ k (hk : k < chain.length), chain[k] = c k :=
    fun k hk ↦ (List.getD_eq_getElem _ _ hk).symm
  have hc0 : c 0 = start := by
    simp only [hc, List.getD_eq_getElem?_getD, ← List.head?_eq_getElem?, hstart, Option.getD_some]
  have hstep : ∀ k, k + 1 < chain.length →
      (c (k + 1)).tN r + (c k).dN r ≤ (c k).tN r + (c (k + 1)).dN r := by
    intro k hk
    have := List.isChain_iff_getElem.mp hchain k hk
    rw [hci k (by omega), hci (k + 1) hk] at this
    exact e_step this hr0
  have hmono : ∀ a b, a ≤ b → b < chain.length →
      (c b).tN r + (c a).dN r ≤ (c a).tN r + (c b).dN r := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => intro _; omega
    | succ b hab ih =>
      intro hb
      have := hstep b hb
      have := ih (by omega)
      omega
  have hSCk : ∀ k, (c k).dN r ≤ (c k).tN r := fun k ↦ by
    have := (c k).sc_count hSC hr
    rw [← tN_cast, ← dN_cast] at this
    exact_mod_cast this
  have hAI : ∀ k (hk : k + 1 < chain.length), IsAI chain[k] chain[k + 1] r →
      (c (k + 1)).tN r = (c k).tN r ∧ (c (k + 1)).dN r = (c k).dN r + 1 := by
    intro k hk h
    rw [hci k (by omega), hci (k + 1) hk] at h
    exact isAI_nat h
  have h0t := start_tN_le r
  have h0d := start_dN hr
  rw [← hc0] at h0t h0d
  obtain ⟨ht1, hd1⟩ := hAI i hi hAIi
  obtain ⟨ht2, hd2⟩ := hAI j hj hAIj
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have m1 := hmono 0 i (Nat.zero_le _) (by omega)
    have m2 := hmono (i + 1) j hlt (by omega)
    have s := hSCk (j + 1)
    omega
  · have m1 := hmono 0 j (Nat.zero_le _) (by omega)
    have m2 := hmono (j + 1) i hlt (by omega)
    have s := hSCk (i + 1)
    omega

/-- Lemma 1.3 (first-dependence lemma; no SC): if `trdeg K_W = G(W) + 1 - μ` with
`μ = G(W) - dim span(exponents)`, then `μ = 0` and `W` is free. Stated as: `trdeg K_W = dim span + 1`
implies freeness. -/
theorem free_of_trdeg (W : World) {r : ℝ} (hr : 1 < r)
    (h : Algebra.trdeg ℚ (W.K r) = Module.rank ℚ (W.expSpan r) + 1) : W.Free r := by
  have hsub : W.Sub start :=
    ⟨by simp [start], by simp only [start, Finset.singleton_subset_iff]; exact W.X0_mem⟩
  obtain ⟨chain, hhead, hlast, hchain, -⟩ := exists_construction hsub
  set c : ℕ → World := fun k ↦ chain.getD k start with hc
  have hci : ∀ k (hk : k < chain.length), chain[k] = c k :=
    fun k hk ↦ (List.getD_eq_getElem _ _ hk).symm
  have hc0 : c 0 = start := by
    simp only [hc, List.getD_eq_getElem?_getD, ← List.head?_eq_getElem?, hhead, Option.getD_some]
  have hlen : 0 < chain.length := by
    cases chain with
    | nil => simp at hhead
    | cons a l => simp
  have hcl : c (chain.length - 1) = W := by
    simp only [hc, List.getD_eq_getElem?_getD, ← List.getLast?_eq_getElem?, hlast,
      Option.getD_some]
  have key : ∀ k, k < chain.length →
      (c k).tN r ≤ (c k).dN r + 1 ∧ ((c k).tN r = (c k).dN r + 1 → (c k).Free r) := by
    intro k
    induction k with
    | zero => intro _; rw [hc0]; exact start_ok hr
    | succ k ih =>
      intro hk
      have := List.isChain_iff_getElem.mp hchain k hk
      rw [hci k (by omega), hci (k + 1) hk] at this
      exact free_step this hr (ih (by omega))
  have hW := key (chain.length - 1) (by omega)
  rw [hcl] at hW
  apply hW.2
  rw [← tN_cast, ← dN_cast] at h
  exact_mod_cast h

/-- Lemma 14.8 (b): freeness gives `r` transcendental and independent exponents. -/
theorem Free.transcendental {W : World} {r : ℝ} (h : W.Free r) : Transcendental ℚ r := by
  have ht := AlgebraicIndependent.transcendental h ⟨Sum.inl 0, inl0_mem W⟩
  simp only [genVal] at ht
  by_cases hr : 0 < r
  · rwa [tau_zero hr] at ht
  · exfalso
    rw [tau, dif_neg hr] at ht
    exact ht isAlgebraic_zero

theorem Free.expIndep {W : World} {r : ℝ} (h : W.Free r) :
    LinearIndependent ℚ (fun v : W.expIdx ↦ expVal r v.1) := by
  have := (formalExp_linIndep W).map (f := (ev r).toLinearMap) ?_
  · exact this
  · rw [Submodule.disjoint_def]
    intro p hp hk
    apply ev_eq_zero_of_free h _ hk
    refine (Submodule.span_le (p := Subalgebra.toSubmodule W.PW)).mpr ?_ hp
    rintro _ ⟨v, rfl⟩
    exact formalExp_mem v.2

end World

end

end SEANAT
