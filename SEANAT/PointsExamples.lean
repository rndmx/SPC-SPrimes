import SEANAT.PointsCriterion

/-!
# Points in no spectrum (Theorem `sp:thm:points`), under Schanuel's conjecture

Parts (a)–(e) of the theorem, the uniqueness and the decimals of the two numbers defined by an
equation, and the closing remark on the solution of `x ^ x = 2`. Hermite–Lindemann is not a
hypothesis: the cases that are needed are derived from Schanuel's conjecture.
-/

namespace SEANAT

open MvPolynomial

noncomputable section

/-! ## Transcendence degree and algebraicity -/

theorem alg_of_mem {L : Type} [Field L] [Algebra ℚ L] {T : Set L} {x : L}
    (hx : x ∈ IntermediateField.adjoin ℚ T) : IsAlgebraic (IntermediateField.adjoin ℚ T) x :=
  isAlgebraic_algebraMap (⟨x, hx⟩ : IntermediateField.adjoin ℚ T)

theorem alg_of_mem_set {L : Type} [Field L] [Algebra ℚ L] {T : Set L} {x : L}
    (hx : x ∈ T) : IsAlgebraic (IntermediateField.adjoin ℚ T) x :=
  alg_of_mem (IntermediateField.subset_adjoin _ _ hx)

/-- If the elements of `S` are algebraic over `ℚ(T)`, then `trdeg ℚ(S) ≤ |T|`. -/
theorem trdeg_adjoin_le {k L : Type} [Field k] [Field L] [Algebra k L] (T S : Set L)
    (h : ∀ x ∈ S, IsAlgebraic (IntermediateField.adjoin k T) x) :
    Algebra.trdeg k (IntermediateField.adjoin k S) ≤ Cardinal.mk T := by
  set E := IntermediateField.adjoin k T with hE
  let M : IntermediateField E L := algebraicClosure E L
  have hle : IntermediateField.adjoin k S ≤ M.restrictScalars k := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    exact mem_algebraicClosure_iff.2 (h x hx)
  have h1 := trdeg_le_of_injective (R := k) (IntermediateField.inclusion hle)
    (IntermediateField.inclusion hle).injective
  haveI : FaithfulSMul E M :=
    (faithfulSMul_iff_algebraMap_injective E M).mpr (algebraMap E M).injective
  have h2 : Algebra.trdeg k E + Algebra.trdeg E M = Algebra.trdeg k (M.restrictScalars k) :=
    trdeg_add_eq k E (A := M)
  haveI : Algebra.IsAlgebraic E M := algebraicClosure.isAlgebraic E L
  have h3 : Algebra.trdeg E M = 0 := trdeg_eq_zero
  have h4 : Algebra.trdeg k E ≤ Cardinal.mk T := by
    let x : T → E := fun i ↦ ⟨i.1, IntermediateField.subset_adjoin _ _ i.2⟩
    haveI : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range x)) E := by
      refine ⟨fun y ↦ ?_⟩
      obtain ⟨y, hy⟩ := y
      induction hy using IntermediateField.adjoin_induction with
      | mem z hz =>
        exact isAlgebraic_algebraMap
          (⟨x ⟨z, hz⟩, Algebra.subset_adjoin ⟨_, rfl⟩⟩ : Algebra.adjoin k (Set.range x))
      | algebraMap c =>
        exact isAlgebraic_algebraMap (algebraMap k (Algebra.adjoin k (Set.range x)) c)
      | add a b ha hb iha ihb => exact iha.add ihb
      | inv a ha iha => exact iha.inv
      | mul a b ha hb iha ihb => exact iha.mul ihb
    exact (Algebra.IsAlgebraic.trdeg_le_cardinalMk k (Set.range x)).trans Cardinal.mk_range_le
  rw [h3, add_zero] at h2
  exact h1.trans (h2.symm.le.trans h4)

theorem isAlgebraic_ofReal {T : Set ℝ} {x : ℝ}
    (h : IsAlgebraic (IntermediateField.adjoin ℚ T) x) :
    IsAlgebraic (IntermediateField.adjoin ℚ (ofRealQ '' T)) (x : ℂ) := by
  have hm : ∀ y : IntermediateField.adjoin ℚ T,
      ((ofRealQ : ℝ →+* ℂ).comp (algebraMap (IntermediateField.adjoin ℚ T) ℝ)) y ∈
        IntermediateField.adjoin ℚ (ofRealQ '' T) := by
    intro y
    rw [← IntermediateField.adjoin_map]
    exact ⟨y.1, y.2, rfl⟩
  let f : IntermediateField.adjoin ℚ T →+* IntermediateField.adjoin ℚ (ofRealQ '' T) :=
    RingHom.codRestrict ((ofRealQ : ℝ →+* ℂ).comp
      (algebraMap (IntermediateField.adjoin ℚ T) ℝ)) _ hm
  exact h.ringHom_of_comp_eq f (ofRealQ : ℝ →+* ℂ) f.injective (by ext; rfl)

/-- `a` is not algebraic over `ℚ(b)` when `a`, `b` are algebraically independent. -/
theorem not_alg_of_pair {a b : ℝ} (h : AlgebraicIndependent ℚ ![a, b]) :
    ¬ IsAlgebraic (IntermediateField.adjoin ℚ {b}) a := by
  intro ha
  have h1 := trdeg_adjoin_le {b} (Set.range ![a, b]) (by
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact ha
    · exact alg_of_mem_set rfl)
  let g : Fin 2 → IntermediateField.adjoin ℚ (Set.range ![a, b]) := fun i ↦
    ⟨![a, b] i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
  have hg : AlgebraicIndependent ℚ g :=
    AlgebraicIndependent.of_comp (IntermediateField.adjoin ℚ (Set.range ![a, b])).val h
  have h2 := hg.cardinalMk_le_trdeg.trans h1
  rw [Cardinal.mk_singleton, Cardinal.mk_fin] at h2
  have : (2 : ℕ) ≤ 1 := by exact_mod_cast h2
  omega

/-! ## Consequences of Schanuel's conjecture -/

/-- Hermite–Lindemann, from Schanuel's conjecture. -/
theorem exp_transcendental (hSC : SchanuelConjecture) {a : ℂ} (ha : IsAlgebraic ℚ a)
    (h0 : a ≠ 0) : Transcendental ℚ (Complex.exp a) := by
  intro he
  have h1 := hSC 1 (fun _ ↦ a) (linearIndependent_unique_iff.2 h0)
  have h2 := h1.trans (trdeg_adjoin_le ∅ _ (by
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ha.tower_top _
    · exact he.tower_top _))
  rw [Cardinal.mk_eq_zero] at h2
  have : (1 : ℕ) ≤ 0 := by exact_mod_cast h2
  omega

theorem real_exp_transcendental (hSC : SchanuelConjecture) {a : ℝ} (ha : IsAlgebraic ℚ a)
    (h0 : a ≠ 0) : Transcendental ℚ (Real.exp a) := by
  intro he
  refine exp_transcendental hSC (a := (a : ℂ)) (ha.algHom ofRealQ) (by exact_mod_cast h0) ?_
  rw [← Complex.ofReal_exp]
  exact he.algHom ofRealQ

theorem isAlgebraic_I : IsAlgebraic ℚ Complex.I := by
  refine ⟨Polynomial.X ^ 2 + 1, ?_, by simp⟩
  intro h
  have := congrArg (Polynomial.eval 0) h
  simp at this

/-- `π` is transcendental, from Schanuel's conjecture. -/
theorem pi_transcendental (hSC : SchanuelConjecture) : Transcendental ℚ Real.pi := by
  intro h
  have h1 : IsAlgebraic ℚ ((Real.pi : ℂ) * Complex.I) := (h.algHom ofRealQ).mul isAlgebraic_I
  refine exp_transcendental hSC h1 (mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero) ?_
  rw [Complex.exp_pi_mul_I]
  exact isAlgebraic_one.neg

/-- Two numbers generating `x, y, e^x, e^y`, with `x, y` linearly independent over `ℚ`, are
algebraically independent. -/
theorem pair_indep (hSC : SchanuelConjecture) {x y a b : ℝ} (hli : LinearIndependent ℚ ![x, y])
    (hx : x ∈ IntermediateField.adjoin ℚ (Set.range ![a, b]))
    (hy : y ∈ IntermediateField.adjoin ℚ (Set.range ![a, b]))
    (hex : Real.exp x ∈ IntermediateField.adjoin ℚ (Set.range ![a, b]))
    (hey : Real.exp y ∈ IntermediateField.adjoin ℚ (Set.range ![a, b])) :
    AlgebraicIndependent ℚ ![a, b] := by
  apply indep_of_card_le
  have h1 := hSC.real 2 ![x, y] hli
  rw [Cardinal.mk_fin]
  refine h1.trans (trdeg_mono ?_)
  rw [IntermediateField.adjoin_le_iff]
  rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> fin_cases i
  · exact hx
  · exact hy
  · exact hex
  · exact hey

theorem linIndep_one_of_irrational {y : ℝ} (hy : Irrational y) :
    LinearIndependent ℚ ![(1 : ℝ), y] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  rw [Rat.smul_def, Rat.smul_def, mul_one] at h
  have ht : t = 0 := by
    by_contra ht
    apply hy
    refine ⟨-s / t, ?_⟩
    have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht
    push_cast
    rw [div_eq_iff ht']
    linarith
  subst ht
  refine ⟨?_, rfl⟩
  simpa using h

/-! ## The families of (H2) and (H3) for a transcendental `r` -/

theorem ne_one_of_transcendental {r : ℝ} (ht : Transcendental ℚ r) : r ≠ 1 := by
  rintro rfl; exact ht isAlgebraic_one

theorem linIndep_pow_log {r : ℝ} (hr : 0 < r) (ht : Transcendental ℚ r) :
    LinearIndependent ℚ (fun n : ℕ ↦ r ^ n * Real.log r) := by
  have hl := Real.log_ne_zero_of_pos_of_ne_one hr (ne_one_of_transcendental ht)
  rw [linearIndependent_iff']
  intro s g hg i hi
  set q : Polynomial ℚ := ∑ n ∈ s, Polynomial.monomial n (g n) with hq
  have h1 : Polynomial.aeval r q * Real.log r = 0 := by
    rw [← hg, hq, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Polynomial.aeval_monomial, Algebra.smul_def, mul_assoc]
  have h2 : q = 0 := (transcendental_iff.mp ht) q ((mul_eq_zero.mp h1).resolve_right hl)
  have h3 := congrArg (fun p ↦ Polynomial.coeff p i) h2
  simpa [hq, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, hi] using h3

theorem expVal_inr (r : ℝ) (ρ : MvPolynomial ℕ ℤ) :
    expVal r (Sum.inr ρ) = Real.log (evalAt ρ r) := by
  rw [expVal, formalExp, ev_X]; rfl

theorem le_zero_of_vars {ρ : MvPolynomial ℕ ℤ} (h : ρ.vars ⊆ {0}) : ∀ j ∈ ρ.vars, j ≤ 0 :=
  fun _ hj ↦ (Finset.mem_singleton.mp (h hj)).le

/-- For `r` transcendental, the `ln ρ(r)`, `ρ = X_0` or `ρ ∈ A_0`, are linearly independent. -/
theorem linIndepOn_logs {r : ℝ} (hr : 0 < r) (ht : Transcendental ℚ r) :
    LinearIndepOn ℚ (fun ρ : MvPolynomial ℕ ℤ ↦ Real.log (evalAt ρ r))
      {ρ | ρ = X 0 ∨ InA0 ρ} := by
  classical
  have hX : Real.log (evalAt (X 0 : MvPolynomial ℕ ℤ) r) = Real.log r := by simp [evalAt, tau_zero hr]
  have key : ∀ R : Finset (MvPolynomial ℕ ℤ), (∀ ρ ∈ R, InA0 ρ) →
      LinearIndepOn ℚ (fun ρ : MvPolynomial ℕ ℤ ↦ Real.log (evalAt ρ r))
        (insert (X 0) (R : Set (MvPolynomial ℕ ℤ))) := by
    intro R
    induction R using Finset.induction_on with
    | empty =>
      intro _
      rw [Finset.coe_empty, insert_empty_eq, linearIndepOn_singleton_iff, hX]
      exact Real.log_ne_zero_of_pos_of_ne_one hr (ne_one_of_transcendental ht)
    | insert ρ R hρR ih =>
      intro hA
      have hρ := hA ρ (Finset.mem_insert_self _ _)
      have hR : ∀ σ ∈ R, InA0 σ := fun σ hσ ↦ hA σ (Finset.mem_insert_of_mem hσ)
      have hne : ρ ≠ X 0 := hρ.1.2.2.2 0
      rw [Finset.coe_insert, Set.insert_comm, linearIndepOn_insert (by
        rintro (h | h)
        · exact hne h
        · exact hρR h)]
      refine ⟨ih hR, fun hmem ↦ ?_⟩
      let V := World.level 0 R (fun σ hσ ↦ (hR σ hσ).1) (fun σ hσ ↦ le_zero_of_vars (hR σ hσ).2)
      have hnp : V.NoPureRelation r := by
        have h1 : AlgebraicIndependent ℚ (fun _ : Unit ↦ r) :=
          algebraicIndependent_unique_type_iff.mpr ht
        have h0 : ∀ v : {v : GVar // v ∈ V.genVars ∧ v.isLeft}, v.1 = Sum.inl 0 := by
          rintro ⟨v, (h | ⟨j, hj, rfl⟩) | ⟨σ, -, rfl⟩, hl⟩
          · exact h
          · have := Finset.mem_Icc.mp (Finset.mem_coe.mp hj); omega
          · cases hl
        have h2 := h1.comp (fun _ : {v : GVar // v ∈ V.genVars ∧ v.isLeft} ↦ ())
          (fun a b _ ↦ Subtype.ext ((h0 a).trans (h0 b).symm))
        unfold World.NoPureRelation
        convert h2 using 1
        funext v
        rw [h0 v, genVal_inl0 hr]; rfl
      refine World.log_not_mem_span (V := V) hr hnp hρ.1 ?_ ?_ (Submodule.span_mono ?_ hmem)
      · intro h
        rcases Finset.mem_insert.mp h with h | h
        · exact hne h
        · rcases Finset.mem_union.mp h with h | h
          · obtain ⟨l, hl, -⟩ := Finset.mem_image.mp h
            have := Finset.mem_Icc.mp hl; omega
          · exact hρR h
      · rw [mem_supported]
        intro j hj
        exact Or.inl (Finset.mem_singleton.mp (hρ.2 hj))
      · rintro _ ⟨σ, hσ, rfl⟩
        refine ⟨Sum.inr σ, Or.inr ⟨σ, ?_, rfl⟩, expVal_inr r σ⟩
        rcases hσ with h | h
        · exact Finset.mem_coe.mpr (h ▸ V.X0_mem)
        · exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_union_right _ h))
  refine linearIndepOn_of_finite _ fun t htA hfin ↦ ?_
  refine (key (hfin.toFinset.erase (X 0)) ?_).mono ?_
  · intro ρ hρ
    obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hρ
    exact (htA (hfin.mem_toFinset.mp h2)).resolve_left h1
  · intro ρ hρ
    by_cases h : ρ = X 0
    · exact Or.inl h
    · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨h, hfin.mem_toFinset.mpr hρ⟩))

/-- The real family `ln r`, `ln ρ(r)` (`ρ ∈ A_0`) of (H3). -/
def logs (r : ℝ) : Unit ⊕ {ρ // InA0 ρ} → ℝ :=
  Sum.elim (fun _ ↦ Real.log r) (fun ρ ↦ Real.log (evalAt ρ.1 r))

theorem linIndep_logs {r : ℝ} (hr : 0 < r) (ht : Transcendental ℚ r) :
    LinearIndependent ℚ (logs r) := by
  have h := linIndepOn_logs hr ht
  let j : Unit ⊕ {ρ // InA0 ρ} → {ρ : MvPolynomial ℕ ℤ | ρ = X 0 ∨ InA0 ρ} :=
    Sum.elim (fun _ ↦ ⟨X 0, Or.inl rfl⟩) (fun ρ ↦ ⟨ρ.1, Or.inr ρ.2⟩)
  have hj : Function.Injective j := by
    rintro (a | a) (b | b) hab <;> have h' := congrArg Subtype.val hab <;>
      simp only [j, Sum.elim_inl, Sum.elim_inr] at h'
    · rfl
    · exact absurd h'.symm (b.2.1.2.2.2 0)
    · exact absurd h' (a.2.1.2.2.2 0)
    · exact congrArg _ (Subtype.ext h')
  convert LinearIndependent.comp h j hj using 1
  funext x
  rcases x with a | a
  · simp [logs, j, evalAt, tau_zero hr]
  · rfl

theorem linIndep_ofReal {ι : Type} {g : ι → ℝ} (h : LinearIndependent ℚ g) :
    LinearIndependent ℚ (fun i ↦ (g i : ℂ)) :=
  h.map' ofRealQ.toLinearMap (LinearMap.ker_eq_bot.mpr Complex.ofReal_injective)

theorem mem_span_ofReal {ι : Type} {g : ι → ℝ} {z : ℂ}
    (h : z ∈ Submodule.span ℚ (Set.range fun i ↦ (g i : ℂ))) :
    ∃ y ∈ Submodule.span ℚ (Set.range g), (y : ℂ) = z := by
  have : (Set.range fun i ↦ (g i : ℂ)) = ofRealQ.toLinearMap '' Set.range g := by
    rw [← Set.range_comp]; rfl
  rw [this, Submodule.span_image] at h
  exact h

theorem logs_ofReal (r : ℝ) : (Sum.elim (fun _ : Unit ↦ ((Real.log r : ℝ) : ℂ))
    (fun ρ : {ρ // InA0 ρ} ↦ ((Real.log (evalAt ρ.1 r) : ℝ) : ℂ))) = fun i ↦ (logs r i : ℂ) := by
  funext x; rcases x with a | a <;> rfl

theorem linIndep_zero {ι : Type} {f : ι → ℂ} (hf : LinearIndependent ℚ f) (u : Fin 0 → ℂ) :
    LinearIndependent ℚ (Sum.elim u f) := by
  have := hf.comp (Equiv.emptySum (Fin 0) ι) (Equiv.injective _)
  convert this using 1
  funext x
  rcases x with a | a
  · exact a.elim0
  · rfl

theorem linIndep_one {ι : Type} {f : ι → ℂ} (hf : LinearIndependent ℚ f) {c : ℂ}
    (hc : c ∉ Submodule.span ℚ (Set.range f)) :
    LinearIndependent ℚ (Sum.elim (fun _ : Fin 1 ↦ c) f) := by
  have h := linearIndependent_option'.mpr ⟨hf, hc⟩
  let j : Fin 1 ⊕ ι → Option ι := Sum.elim (fun _ ↦ none) some
  have hj : Function.Injective j := by
    rintro (a | a) (b | b) hab
    · exact congrArg _ (Subsingleton.elim _ _)
    · cases hab
    · cases hab
    · exact congrArg _ (Option.some_injective _ hab)
  have e : Sum.elim (fun _ : Fin 1 ↦ c) f = (fun o ↦ Option.casesOn' o c f) ∘ j := by
    funext x
    rcases x with a | a <;> rfl
  rw [e]
  exact h.comp j hj

theorem mk_pair_le (a b : ℝ) : Cardinal.mk (ofRealQ '' {a, b}) ≤ ((1 : ℕ) : Cardinal) + 1 := by
  refine Cardinal.mk_image_le.trans (Cardinal.mk_insert_le.trans ?_)
  rw [Cardinal.mk_singleton, Nat.cast_one]

/-- (H2) and (H3) for one number `u_1 = c`. -/
theorem critHyp_one {r : ℝ} {c : ℂ} (hr : 0 < r) (ht : Transcendental ℚ r)
    (H1 : Algebra.trdeg ℚ (K0 (fun _ : Fin 1 ↦ c) r) ≤ ((1 : ℕ) : Cardinal) + 1)
    (h2 : ∀ y ∈ Submodule.span ℚ (Set.range fun n : ℕ ↦ r ^ n * Real.log r), (y : ℂ) ≠ c)
    (h3 : ∀ y ∈ Submodule.span ℚ (Set.range (logs r)), (y : ℂ) ≠ c) :
    CritHyp (fun _ : Fin 1 ↦ c) r where
  pos := hr
  H1 := H1
  H2 := linIndep_one (linIndep_ofReal (linIndep_pow_log hr ht)) (fun h ↦ by
    obtain ⟨y, hy, e⟩ := mem_span_ofReal h
    exact h2 y hy e)
  H3 := by
    rw [logs_ofReal]
    exact linIndep_one (linIndep_ofReal (linIndep_logs hr ht)) (fun h ↦ by
      obtain ⟨y, hy, e⟩ := mem_span_ofReal h
      exact h3 y hy e)

/-! ## Part (a) -/

/-- **Part (a)**: `r > 0` transcendental with `ln r` algebraic over `ℚ(r)`. -/
theorem points_a (hSC : SchanuelConjecture) {r : ℝ} (hr : 0 < r) (ht : Transcendental ℚ r)
    (hl : IsAlgebraic (IntermediateField.adjoin ℚ {r}) (Real.log r)) :
    AlgebraicIndependent ℚ (fun l ↦ tau l r) := by
  refine criterion_tau_indep hSC (s := 0) (u := Fin.elim0) ⟨hr, ?_, ?_, ?_⟩
  · refine (trdeg_adjoin_le (ofRealQ '' {r}) _ ?_).trans ?_
    · rintro _ ((⟨i, -⟩ | ⟨i, -⟩) | (rfl | rfl))
      · exact i.elim0
      · exact i.elim0
      · exact alg_of_mem_set ⟨r, rfl, rfl⟩
      · exact isAlgebraic_ofReal hl
    · refine Cardinal.mk_image_le.trans ?_
      rw [Cardinal.mk_singleton]; simp
  · exact linIndep_zero (linIndep_ofReal (linIndep_pow_log hr ht)) _
  · rw [logs_ofReal]
    exact linIndep_zero (linIndep_ofReal (linIndep_logs hr ht)) _

/-- `e^a`, `a ≠ 0` real algebraic. -/
theorem points_exp (hSC : SchanuelConjecture) {a : ℝ} (ha : IsAlgebraic ℚ a) (h0 : a ≠ 0) :
    AlgebraicIndependent ℚ (fun l ↦ tau l (Real.exp a)) :=
  points_a hSC (Real.exp_pos a) (real_exp_transcendental hSC ha h0)
    (by rw [Real.log_exp]; exact ha.tower_top _)

/-- `e`. -/
theorem points_e (hSC : SchanuelConjecture) :
    AlgebraicIndependent ℚ (fun l ↦ tau l (Real.exp 1)) :=
  points_exp hSC isAlgebraic_one one_ne_zero

theorem mul_log_of_rpow {r y : ℝ} (hr : 0 < r) (h : r ^ r = Real.exp y) : r * Real.log r = y := by
  have := congrArg Real.log h
  rwa [Real.log_rpow hr, Real.log_exp] at this

/-- The solution of `x ^ x = e`. -/
theorem points_xx (hSC : SchanuelConjecture) {r : ℝ} (hr : 0 < r) (h : r ^ r = Real.exp 1) :
    AlgebraicIndependent ℚ (fun l ↦ tau l r) := by
  have h1 := mul_log_of_rpow hr h
  have h2 : Real.log r = r⁻¹ := eq_inv_of_mul_eq_one_right h1
  refine points_a hSC hr ?_ ?_
  · intro ha
    refine real_exp_transcendental hSC ha.inv (inv_ne_zero hr.ne') ?_
    rwa [← h2, Real.exp_log hr]
  · rw [h2]
    exact alg_of_mem (inv_mem (IntermediateField.subset_adjoin _ _ rfl))

/-- `e^w` with `w e^w = 1`, that is `w = W(1)`, solves `x ^ x = e`. -/
theorem exp_rpow_self (w : ℝ) : Real.exp w ^ Real.exp w = Real.exp (w * Real.exp w) :=
  (Real.exp_mul _ _).symm

/-! ## Part (b) -/

/-- **Part (b)**: `π`. -/
theorem points_pi (hSC : SchanuelConjecture) :
    AlgebraicIndependent ℚ (fun l ↦ tau l Real.pi) := by
  have him : ∀ y : ℝ, (y : ℂ) ≠ (Real.pi : ℂ) * Complex.I := by
    intro y h
    have := congrArg Complex.im h
    simp at this
    exact Real.pi_ne_zero this.symm
  refine criterion_tau_indep hSC (critHyp_one (c := (Real.pi : ℂ) * Complex.I) Real.pi_pos
    (pi_transcendental hSC) ?_ (fun y _ ↦ him y) (fun y _ ↦ him y))
  refine (trdeg_adjoin_le (ofRealQ '' {Real.pi, Real.log Real.pi}) _ ?_).trans (mk_pair_le _ _)
  have hp : IsAlgebraic (IntermediateField.adjoin ℚ (ofRealQ '' {Real.pi, Real.log Real.pi}))
      (Real.pi : ℂ) := alg_of_mem_set ⟨Real.pi, Or.inl rfl, rfl⟩
  rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | (rfl | rfl))
  · exact hp.mul (isAlgebraic_I.tower_top _)
  · change IsAlgebraic _ (Complex.exp ((Real.pi : ℂ) * Complex.I))
    rw [Complex.exp_pi_mul_I]
    exact isAlgebraic_one.neg
  · exact hp
  · exact alg_of_mem_set ⟨Real.log Real.pi, Or.inr rfl, rfl⟩

/-! ## Part (c) -/

/-- The exponential of a rational combination of `ln r` and the `ln ρ(r)` is algebraic over
`ℚ(r)`. -/
theorem exp_alg_of_mem_span {r : ℝ} (hr : 0 < r) {y : ℝ}
    (hy : y ∈ Submodule.span ℚ (Set.range (logs r))) :
    IsAlgebraic (IntermediateField.adjoin ℚ {r}) (Real.exp y) := by
  have hrm : r ∈ IntermediateField.adjoin ℚ {r} := IntermediateField.subset_adjoin _ _ rfl
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i | ρ, rfl⟩ := hx
    · change IsAlgebraic _ (Real.exp (Real.log r))
      rw [Real.exp_log hr]; exact alg_of_mem hrm
    · change IsAlgebraic _ (Real.exp (Real.log (evalAt ρ.1 r)))
      rw [Real.exp_log (evalAt_base_pos (Or.inr ρ.2.1) hr)]
      refine alg_of_mem (evalAt_mem _ _ _ fun j hj ↦ ?_)
      rw [Finset.mem_singleton.mp (ρ.2.2 hj), tau_zero hr]
      exact hrm
  | zero => rw [Real.exp_zero]; exact isAlgebraic_one
  | add x y _ _ hx hy => rw [Real.exp_add]; exact hx.mul hy
  | smul q x _ hx =>
    refine IsAlgebraic.of_pow q.den_pos ?_
    have e : Real.exp (q • x) ^ q.den = Real.exp x ^ q.num := by
      rw [← Real.exp_nat_mul, ← exp_int_mul', Rat.smul_def, ← mul_assoc]
      congr 2
      exact_mod_cast (Rat.den_mul_eq_num q)
    rw [e]
    obtain ⟨n, h | h⟩ := Int.eq_nat_or_neg q.num
    · rw [h, zpow_natCast]; exact hx.pow n
    · rw [h, zpow_neg, zpow_natCast]; exact (hx.pow n).inv

theorem exists_mul_log_of_mem_span {r y : ℝ}
    (hy : y ∈ Submodule.span ℚ (Set.range fun n : ℕ ↦ r ^ n * Real.log r)) :
    ∃ z ∈ IntermediateField.adjoin ℚ {r}, y = z * Real.log r := by
  have hrm : r ∈ IntermediateField.adjoin ℚ {r} := IntermediateField.subset_adjoin _ _ rfl
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n, rfl⟩ := hx
    exact ⟨r ^ n, pow_mem hrm n, rfl⟩
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact ⟨a + b, add_mem ha hb, by ring⟩
  | smul q x _ hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    refine ⟨q • a, ?_, by rw [smul_mul_assoc]⟩
    rw [Algebra.smul_def]
    exact mul_mem (IntermediateField.algebraMap_mem _ _) ha

/-- **Part (c)**: `e` and `r > 0` algebraically independent, `ln r` algebraic over `ℚ(e, r)`. -/
theorem points_c (hSC : SchanuelConjecture) {r : ℝ} (hr : 0 < r)
    (hi : AlgebraicIndependent ℚ ![Real.exp 1, r])
    (hl : IsAlgebraic (IntermediateField.adjoin ℚ {Real.exp 1, r}) (Real.log r)) :
    AlgebraicIndependent ℚ (fun l ↦ tau l r) := by
  have ht : Transcendental ℚ r := hi.transcendental 1
  by_cases ha : IsAlgebraic (IntermediateField.adjoin ℚ {r}) (Real.log r)
  · exact points_a hSC hr ht ha
  refine criterion_tau_indep hSC (critHyp_one (c := 1) hr ht ?_ ?_ ?_)
  · refine (trdeg_adjoin_le (ofRealQ '' {Real.exp 1, r}) _ ?_).trans (mk_pair_le _ _)
    rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | (rfl | rfl))
    · exact isAlgebraic_one
    · exact alg_of_mem_set ⟨Real.exp 1, Or.inl rfl, by
        rw [ofRealQ_apply, Complex.ofReal_exp, Complex.ofReal_one]⟩
    · exact alg_of_mem_set ⟨r, Or.inr rfl, rfl⟩
    · exact isAlgebraic_ofReal hl
  · intro y hy h1
    have h1' : y = 1 := by exact_mod_cast h1
    obtain ⟨z, hz, e⟩ := exists_mul_log_of_mem_span hy
    apply ha
    have : Real.log r = z⁻¹ := eq_inv_of_mul_eq_one_right (e.symm.trans h1')
    rw [this]
    exact alg_of_mem (inv_mem hz)
  · intro y hy h1
    have h1' : y = 1 := by exact_mod_cast h1
    exact not_alg_of_pair hi (h1' ▸ exp_alg_of_mem_span hr hy)

/-! ## Parts (d) and (e) -/

theorem range_pair (a b : ℝ) : Set.range ![a, b] = {a, b} := by
  simp [Matrix.range_cons, Set.pair_comm]

/-- **Part (d)**: `θ = e^(1/e)`. -/
theorem points_theta (hSC : SchanuelConjecture) :
    AlgebraicIndependent ℚ (fun l ↦ tau l (Real.exp (1 / Real.exp 1))) := by
  have he := real_exp_transcendental hSC isAlgebraic_one one_ne_zero
  have hirr : Irrational (1 / Real.exp 1) := by
    apply Transcendental.irrational
    intro h
    apply he
    have := h.inv
    rwa [one_div, inv_inv] at this
  have hem : Real.exp 1 ∈
      IntermediateField.adjoin ℚ (Set.range ![Real.exp 1, Real.exp (1 / Real.exp 1)]) :=
    IntermediateField.subset_adjoin _ _ ⟨0, rfl⟩
  have hi := pair_indep hSC (linIndep_one_of_irrational hirr)
    (a := Real.exp 1) (b := Real.exp (1 / Real.exp 1)) (one_mem _)
    (div_mem (one_mem _) hem) hem (IntermediateField.subset_adjoin _ _ ⟨1, rfl⟩)
  refine points_c hSC (Real.exp_pos _) hi ?_
  rw [Real.log_exp, ← range_pair]
  exact alg_of_mem (div_mem (one_mem _) hem)

/-- **Part (e)**: `r_1 = e^w`, where `w e^w = 1/e`. -/
theorem points_r1 (hSC : SchanuelConjecture) {w : ℝ} (hw : w * Real.exp w = 1 / Real.exp 1) :
    AlgebraicIndependent ℚ (fun l ↦ tau l (Real.exp w)) := by
  have hwp : 0 < w := by
    have : 0 < w * Real.exp w := by rw [hw]; positivity
    exact (mul_pos_iff_of_pos_right (Real.exp_pos w)).mp this
  have hirr : Irrational w := by
    rintro ⟨q, hq⟩
    have halg : IsAlgebraic ℚ w := hq ▸ isAlgebraic_algebraMap q
    refine real_exp_transcendental hSC (halg.add isAlgebraic_one) (by positivity) ?_
    have : Real.exp (w + 1) = w⁻¹ := by
      rw [Real.exp_add]
      apply eq_inv_of_mul_eq_one_right
      rw [← mul_assoc, hw, one_div, inv_mul_cancel₀ (Real.exp_pos 1).ne']
    rw [this]
    exact halg.inv
  have hwe : w = 1 / (Real.exp 1 * Real.exp w) := by
    rw [← div_div, ← hw, mul_div_assoc, div_self (Real.exp_pos w).ne', mul_one]
  have h0 : Real.exp 1 ∈ IntermediateField.adjoin ℚ (Set.range ![Real.exp 1, Real.exp w]) :=
    IntermediateField.subset_adjoin _ _ ⟨0, rfl⟩
  have h1 : Real.exp w ∈ IntermediateField.adjoin ℚ (Set.range ![Real.exp 1, Real.exp w]) :=
    IntermediateField.subset_adjoin _ _ ⟨1, rfl⟩
  have hwm : w ∈ IntermediateField.adjoin ℚ (Set.range ![Real.exp 1, Real.exp w]) := by
    have := div_mem (one_mem _) (mul_mem h0 h1)
    rwa [← hwe] at this
  have hi := pair_indep hSC (linIndep_one_of_irrational hirr)
    (a := Real.exp 1) (b := Real.exp w) (one_mem _) hwm h0 h1
  refine points_c hSC (Real.exp_pos _) hi ?_
  rw [Real.log_exp, ← range_pair]
  exact alg_of_mem hwm

/-- `r_1 ^ r_1 = θ` is equivalent to `r_1 = e^w` with `w e^w = 1/e`. -/
theorem r1_iff {r : ℝ} (hr : 0 < r) : r ^ r = Real.exp (1 / Real.exp 1) ↔
    ∃ w, w * Real.exp w = 1 / Real.exp 1 ∧ r = Real.exp w := by
  constructor
  · intro h
    refine ⟨Real.log r, ?_, (Real.exp_log hr).symm⟩
    rw [Real.exp_log hr, mul_comm]
    exact mul_log_of_rpow hr h
  · rintro ⟨w, hw, rfl⟩
    rw [exp_rpow_self, hw]

/-! ## Existence, uniqueness and decimals of the solutions of `x ^ x = c` -/

theorem one_lt_of_mul_log_pos {r : ℝ} (hr : 0 < r) (h : 0 < r * Real.log r) : 1 < r :=
  (Real.log_pos_iff hr.le).mp ((mul_pos_iff_of_pos_left hr).mp h)

theorem mul_log_le {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) : a * Real.log a ≤ b * Real.log b :=
  mul_le_mul hab (Real.log_le_log (by linarith) hab) (Real.log_nonneg ha) (by linarith)

theorem mul_log_lt {a b : ℝ} (ha : 1 ≤ a) (hab : a < b) : a * Real.log a < b * Real.log b :=
  (mul_le_mul_of_nonneg_right hab.le (Real.log_nonneg ha)).trans_lt
    (mul_lt_mul_of_pos_left (Real.log_lt_log (by linarith) hab) (by linarith))

/-- For `y > 0` the equation `x ^ x = e^y` has exactly one solution `x > 0`. -/
theorem existsUnique_rpow_self {y : ℝ} (hy : 0 < y) :
    ∃! r : ℝ, 0 < r ∧ r ^ r = Real.exp y := by
  have hc : ContinuousOn (fun x : ℝ ↦ x * Real.log x) (Set.Icc 1 (Real.exp y)) :=
    Real.continuous_mul_log.continuousOn
  have h1 : (1 : ℝ) ≤ Real.exp y := Real.one_le_exp hy.le
  have hmem : y ∈ Set.Icc ((1 : ℝ) * Real.log 1) (Real.exp y * Real.log (Real.exp y)) := by
    rw [Real.log_one, mul_zero, Real.log_exp]
    exact ⟨hy.le, by nlinarith⟩
  obtain ⟨r, hr, hry⟩ := intermediate_value_Icc h1 hc hmem
  have hr0 : 0 < r := by linarith [hr.1]
  refine ⟨r, ⟨hr0, ?_⟩, ?_⟩
  · rw [Real.rpow_def_of_pos hr0, mul_comm]; exact congrArg _ hry
  · rintro r' ⟨hr', h'⟩
    have e' := mul_log_of_rpow hr' h'
    have e : r * Real.log r = y := hry
    have l' := one_lt_of_mul_log_pos hr' (e'.symm ▸ hy)
    have l := one_lt_of_mul_log_pos hr0 (e.symm ▸ hy)
    rcases lt_trichotomy r' r with h | h | h
    · have := mul_log_lt l'.le h; linarith
    · exact h
    · have := mul_log_lt l.le h; linarith

theorem lt_of_mul_log_lt {a r y : ℝ} (hr : 0 < r) (hy : 0 < y) (h : r * Real.log r = y)
    (ha : a * Real.log a < y) : a < r := by
  by_contra hn
  have := mul_log_le (one_lt_of_mul_log_pos hr (h.symm ▸ hy)).le (not_lt.mp hn)
  linarith

theorem lt_of_lt_mul_log {b r y : ℝ} (hb : 1 ≤ b) (h : r * Real.log r = y)
    (hby : y < b * Real.log b) : r < b := by
  by_contra hn
  have := mul_log_le hb (not_lt.mp hn)
  linarith

/-- The solution of `x ^ x = e` is `1.763…`. -/
theorem xx_decimals {r : ℝ} (hr : 0 < r) (h : r ^ r = Real.exp 1) : 1.763 < r ∧ r < 1.764 := by
  have h1 := mul_log_of_rpow hr h
  constructor
  · refine lt_of_mul_log_lt hr one_pos h1 ?_
    have hx : |(763 / 1763 : ℝ)| < 1 := by rw [abs_of_pos] <;> norm_num
    have := (abs_le.mp (Real.abs_log_sub_add_sum_range_le hx 12)).1
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 763 / 1763),
      show (1 : ℝ) - 763 / 1763 = (1.763)⁻¹ by norm_num, Real.log_inv] at this
    norm_num [Finset.sum_range_succ] at this ⊢
    linarith
  · refine lt_of_lt_mul_log (by norm_num) h1 ?_
    have hx : |(764 / 1764 : ℝ)| < 1 := by rw [abs_of_pos] <;> norm_num
    have := (abs_le.mp (Real.abs_log_sub_add_sum_range_le hx 12)).2
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 764 / 1764),
      show (1 : ℝ) - 764 / 1764 = (1.764)⁻¹ by norm_num, Real.log_inv] at this
    norm_num [Finset.sum_range_succ] at this ⊢
    linarith

/-- `r_1 = 1.3210…`. -/
theorem r1_decimals {r : ℝ} (hr : 0 < r) (h : r ^ r = Real.exp (1 / Real.exp 1)) :
    1.3210 < r ∧ r < 1.3211 := by
  have h1 := mul_log_of_rpow hr h
  have e1 : 0.36787944 < 1 / Real.exp 1 := by
    rw [lt_div_iff₀ (Real.exp_pos 1)]
    have := Real.exp_one_lt_d9
    norm_num at this ⊢; linarith
  have e2 : 1 / Real.exp 1 < 0.36787945 := by
    rw [div_lt_iff₀ (Real.exp_pos 1)]
    have := Real.exp_one_gt_d9
    norm_num at this ⊢; linarith
  constructor
  · refine lt_of_mul_log_lt hr (by positivity) h1 (lt_trans ?_ e1)
    have hx : |(321 / 1321 : ℝ)| < 1 := by rw [abs_of_pos] <;> norm_num
    have := (abs_le.mp (Real.abs_log_sub_add_sum_range_le hx 12)).1
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 321 / 1321),
      show (1 : ℝ) - 321 / 1321 = (1.3210)⁻¹ by norm_num, Real.log_inv] at this
    norm_num [Finset.sum_range_succ] at this ⊢
    linarith
  · refine lt_of_lt_mul_log (by norm_num) h1 (lt_trans e2 ?_)
    have hx : |(3211 / 13211 : ℝ)| < 1 := by rw [abs_of_pos] <;> norm_num
    have := (abs_le.mp (Real.abs_log_sub_add_sum_range_le hx 12)).2
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 3211 / 13211),
      show (1 : ℝ) - 3211 / 13211 = (1.3211)⁻¹ by norm_num, Real.log_inv] at this
    norm_num [Finset.sum_range_succ] at this ⊢
    linarith

/-! ## The theorem -/

/-- **Theorem** (`sp:thm:points`). Under Schanuel's conjecture, the following reals lie in no
spectrum: (a) every transcendental `r > 0` with `ln r` algebraic over `ℚ(r)`, for instance `e^a`
(`a ≠ 0` real algebraic), `e`, and the solution of `x ^ x = e`; (b) `π`; (c) every `r > 0` such that
`e`, `r` are algebraically independent and `ln r` is algebraic over `ℚ(e, r)`; (d) `e^(1/e)`;
(e) `e^w` with `w e^w = 1/e`. -/
theorem points (hSC : SchanuelConjecture) :
    (∀ r : ℝ, 0 < r → Transcendental ℚ r →
      IsAlgebraic (IntermediateField.adjoin ℚ {r}) (Real.log r) → ∀ f, r ∉ Sp f) ∧
    (∀ a : ℝ, IsAlgebraic ℚ a → a ≠ 0 → ∀ f, Real.exp a ∉ Sp f) ∧
    (∀ f, Real.exp 1 ∉ Sp f) ∧
    (∀ r : ℝ, 0 < r → r ^ r = Real.exp 1 → ∀ f, r ∉ Sp f) ∧
    (∀ f, Real.pi ∉ Sp f) ∧
    (∀ r : ℝ, 0 < r → AlgebraicIndependent ℚ ![Real.exp 1, r] →
      IsAlgebraic (IntermediateField.adjoin ℚ {Real.exp 1, r}) (Real.log r) → ∀ f, r ∉ Sp f) ∧
    (∀ f, Real.exp (1 / Real.exp 1) ∉ Sp f) ∧
    (∀ w : ℝ, w * Real.exp w = 1 / Real.exp 1 → ∀ f, Real.exp w ∉ Sp f) :=
  ⟨fun _ hr ht hl ↦ not_mem_Sp_of_algebraicIndependent hr (points_a hSC hr ht hl),
    fun _ ha h0 ↦ not_mem_Sp_of_algebraicIndependent (Real.exp_pos _) (points_exp hSC ha h0),
    not_mem_Sp_of_algebraicIndependent (Real.exp_pos _) (points_e hSC),
    fun _ hr h ↦ not_mem_Sp_of_algebraicIndependent hr (points_xx hSC hr h),
    not_mem_Sp_of_algebraicIndependent Real.pi_pos (points_pi hSC),
    fun _ hr hi hl ↦ not_mem_Sp_of_algebraicIndependent hr (points_c hSC hr hi hl),
    not_mem_Sp_of_algebraicIndependent (Real.exp_pos _) (points_theta hSC),
    fun _ hw ↦ not_mem_Sp_of_algebraicIndependent (Real.exp_pos _) (points_r1 hSC hw)⟩

/-! ## The closing remark: `x ^ x = 2` -/

/-- For the solution `r` of `x ^ x = 2` and `u_1 = ln 2`: `r` lies in a spectrum, (H1) holds and
(H2) fails. -/
theorem remark_xx_two {r : ℝ} (hr : 0 < r) (h : r ^ r = 2) :
    r ∈ Sp (1 + 1) ∧
    Algebra.trdeg ℚ (K0 (fun _ : Fin 1 ↦ ((Real.log 2 : ℝ) : ℂ)) r) ≤ ((1 : ℕ) : Cardinal) + 1 ∧
    ¬ LinearIndependent ℚ (Sum.elim (fun _ : Fin 1 ↦ ((Real.log 2 : ℝ) : ℂ))
      (fun n : ℕ ↦ ((r ^ n * Real.log r : ℝ) : ℂ))) := by
  have hl : r * Real.log r = Real.log 2 := by
    rw [← h, Real.log_rpow hr]
  refine ⟨⟨hr, input ^ input, fun he ↦ ?_, ?_⟩, ?_, ?_⟩
  · have := congrArg (fun f ↦ value f 1) he
    simp only [value_pow _ _ one_pos, value_add _ _ one_pos, value_input one_pos,
      value_one' one_pos, Real.one_rpow] at this
    norm_num at this
  · rw [value_pow _ _ hr, value_add _ _ hr, value_input hr, value_one' hr, h]
    norm_num
  · refine (trdeg_adjoin_le (ofRealQ '' {r, Real.log 2}) _ ?_).trans (mk_pair_le _ _)
    have hrm : r ∈ IntermediateField.adjoin ℚ {r, Real.log 2} :=
      IntermediateField.subset_adjoin _ _ (Or.inl rfl)
    have h2m : Real.log 2 ∈ IntermediateField.adjoin ℚ {r, Real.log 2} :=
      IntermediateField.subset_adjoin _ _ (Or.inr rfl)
    rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | (rfl | rfl))
    · exact isAlgebraic_ofReal (alg_of_mem h2m)
    · change IsAlgebraic _ (Complex.exp ((Real.log 2 : ℝ) : ℂ))
      rw [← Complex.ofReal_exp, Real.exp_log two_pos]
      exact isAlgebraic_ofReal (alg_of_mem (ofNat_mem _ 2))
    · exact isAlgebraic_ofReal (alg_of_mem hrm)
    · have : Real.log r = Real.log 2 / r := by rw [← hl]; field_simp
      rw [this]
      exact isAlgebraic_ofReal (alg_of_mem (div_mem h2m hrm))
  · intro hli
    have := hli.injective (a₁ := Sum.inl 0) (a₂ := Sum.inr 1) (by
      simp only [Sum.elim_inl, Sum.elim_inr, pow_one, hl])
    cases this

end

end SEANAT
