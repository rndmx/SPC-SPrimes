import SEANAT.Tower

/-!
# Statements of the sections on steps and on the tower of `x`'s

Lemma class (a) (last clause: `class_a_zero`), (b) (`class_b`), (c) (`class_c_trdeg`, `class_c_step`),
Lemma TC (`lemmaTC`) and Lemma NT (`lemmaNT`), as stated in the paper. The other parts of Lemma class (a)
are `World.e_step`, `World.start_tN_le`, `World.sc_count` and `World.at_most_one_AI`.

A step `A → B` with generator `v` and exponent `w` is T or A according as `genVal r v` is transcendental
or algebraic over `K_A`, and I or D according as `expVal r w` lies outside or inside the span of the
exponents of `A` (index and base steps are `StepRel`s: `stepRel_index`, `stepRel_base`).
-/

namespace SEANAT
open MvPolynomial
noncomputable section

namespace World

/-- Lemma class (a), last clause (SC): from a world with `e = 0`, `e` stays `0` and the step is not AI. -/
theorem class_a_zero (hSC : SchanuelConjecture) {r : ℝ} (hr : 1 < r) {A B : World}
    (hs : (∃ l, IndexStep A B l) ∨ (∃ ρ, BaseStep A B ρ)) (he : A.tN r = A.dN r) :
    B.tN r = B.dN r ∧ ¬ IsAI A B r := by
  have hr0 : (0 : ℝ) < r := by linarith
  have h1 := e_step hs hr0
  have h2 : B.dN r ≤ B.tN r := by
    have := B.sc_count hSC hr
    rw [← tN_cast, ← dN_cast] at this
    exact_mod_cast this
  refine ⟨by omega, fun hAI => ?_⟩
  have := isAI_nat hAI
  omega

theorem genVars_eq_insert (W : World) : W.genVars = insert (Sum.inl 0) W.expIdx := by
  ext x
  simp only [genVars, expIdx, Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff]
  tauto

theorem inl0_notMem_expIdx (W : World) : (Sum.inl 0 : GVar) ∉ W.expIdx := by
  rintro (⟨l, hl, he⟩ | ⟨ρ, -, he⟩)
  · cases he; have := W.L_pos 0 hl; omega
  · cases he

/-- Lemma class (b): if `W` is free, then `r` is transcendental, the exponents of `W` are independent,
`e = 1`, and every step from `W` is I (so an A step is AI). -/
theorem class_b {W : World} {r : ℝ} (hr : 1 < r) (hF : W.Free r) :
    Transcendental ℚ r ∧ LinearIndependent ℚ (fun v : W.expIdx ↦ expVal r v.1) ∧
      W.tN r = W.dN r + 1 ∧
      (∀ B l, IndexStep W B l → expVal r (Sum.inl l) ∉ W.expSpan r) ∧
      (∀ B ρ, BaseStep W B ρ → expVal r (Sum.inr ρ) ∉ W.expSpan r) := by
  have hind := hF.expIndep
  refine ⟨hF.transcendental, hind, ?_, fun B l h hmem => ?_, fun B ρ h => edge_base h hr hF.noPure⟩
  · have hK : Algebra.trdeg ℚ (W.K r) = Cardinal.mk W.genVars :=
      le_antisymm ((trdeg_le_card _).trans Cardinal.mk_image_le) (free_card_le hF)
    have hS : Module.rank ℚ (W.expSpan r) = Cardinal.mk W.expIdx := by
      rw [expSpan, Set.image_eq_range, rank_span hind, Cardinal.mk_range_eq _ hind.injective]
    have hG : Cardinal.mk W.genVars = Cardinal.mk W.expIdx + 1 := by
      rw [genVars_eq_insert, Cardinal.mk_insert (inl0_notMem_expIdx W)]
    have : (W.tN r : Cardinal) = (W.dN r : Cardinal) + 1 := by
      rw [tN_cast, dN_cast, hK, hS, hG]
    exact_mod_cast this
  · obtain ⟨F, hFJ, hF0, -⟩ := edge_index h hr hF.noPure hmem
    exact hF0 (ev_eq_zero_of_free hF hFJ.1 hFJ.2)

end World

theorem StepRel.bound0 {A B : World} {v w : GVar} {r : ℝ} (h : StepRel A B v w r)
    (hA : Algebra.trdeg ℚ (A.K r) ≤ (A.sN r : Cardinal)) :
    Algebra.trdeg ℚ (B.K r) ≤ (B.sN r : Cardinal) := by
  by_cases he : B.sN r = A.sN r
  · rw [h.trdeg_eq_of_alg (h.nd (h.mem_of_sN_eq he)), he]; exact hA
  · have hs : B.sN r = A.sN r + 1 := by have := h.sN_le; have := h.sN_le_succ; omega
    calc Algebra.trdeg ℚ (B.K r) ≤ Algebra.trdeg ℚ (A.K r) + 1 := h.trdeg_le
      _ ≤ (A.sN r : Cardinal) + 1 := add_le_add hA le_rfl
      _ = (B.sN r : Cardinal) := by rw [hs, Nat.cast_add, Nat.cast_one]

theorem start_one_le_sN {r : ℝ} (hr : 1 < r) : 1 ≤ World.start.sN r := by
  by_contra h0
  have h0 : World.start.sN r = 0 := by omega
  rw [World.sN, Submodule.finrank_eq_zero] at h0
  have hmem : expVal r (Sum.inr (X 0)) ∈ World.start.expSpan r :=
    Submodule.subset_span ⟨Sum.inr (X 0), Or.inr ⟨X 0, by simp [World.start], rfl⟩, rfl⟩
  rw [h0, Submodule.mem_bot] at hmem
  have hr0 : (0 : ℝ) < r := by linarith
  have : expVal r (Sum.inr (X 0)) = Real.log r := by
    simp [expVal, formalExp, ev, genVal, evalAt, tau_zero hr0]
  rw [this] at hmem
  exact (Real.log_pos hr).ne' hmem

theorem start_trdeg_le_of_alg {r : ℝ} (hr : 1 < r) (halg : IsAlgebraic ℚ r) :
    Algebra.trdeg ℚ (World.start.K r) ≤ (World.start.sN r : Cardinal) := by
  have hr0 : (0 : ℝ) < r := by linarith
  have h1 : Algebra.trdeg ℚ (World.start.K r) ≤ 1 := by
    rw [World.K, SEANAT.start_genVars, Set.image_insert_eq, Set.image_insert_eq, Set.image_empty]
    have hg : genVal r (Sum.inl 0) = r := by simp [genVal, tau_zero hr0]
    rw [trdeg_insert_alg]
    · have := trdeg_insert_le (∅ : Set ℝ) (genVal r (Sum.inr (X 0)))
      rwa [trdeg_adjoin_empty, zero_add] at this
    · rw [hg]
      exact halg.tower_top _
  exact h1.trans (by exact_mod_cast start_one_le_sN hr)

/-- Lemma class (c), `e ≡ 0` (SC): if `r` is algebraic, `trdeg K_W = dim span(exponents of W)` for every
world `W`. -/
theorem class_c_trdeg (hSC : SchanuelConjecture) {r : ℝ} (hr : 1 < r) (halg : IsAlgebraic ℚ r)
    (W : World) : Algebra.trdeg ℚ (W.K r) = W.sN r := by
  have hr0 : (0 : ℝ) < r := by linarith
  refine le_antisymm ?_ (by rw [← W.rank_expSpan]; exact W.sc_count hSC hr)
  obtain ⟨c, hhead, hlast, hc, -⟩ :=
    World.exists_construction (V := World.start) (W := W)
      ⟨by simp [World.start], by simp [World.start, W.X0_mem]⟩
  refine chain_all _ (fun W ↦ Algebra.trdeg ℚ (W.K r) ≤ (W.sN r : Cardinal)) ?_ c _ hhead hc
    (start_trdeg_le_of_alg hr halg) W (List.mem_of_getLast? hlast)
  rintro A B (⟨l, -, hL, hR⟩ | ⟨ρ, -, hL, hR⟩) hA
  · have hl : 1 ≤ l := B.L_pos l (by rw [hL]; exact Finset.mem_insert_self _ _)
    exact (stepRel_index hL hR hl hr0).bound0 hA
  · exact (stepRel_base hL hR).bound0 hA

/-- Lemma class (c) (SC): if `r` is algebraic, every step is TI or AD. -/
theorem class_c_step (hSC : SchanuelConjecture) {r : ℝ} (hr : 1 < r) (halg : IsAlgebraic ℚ r)
    {A B : World} {v w : GVar} (h : StepRel A B v w r) :
    (IsAlgebraic (A.K r) (genVal r v) ∧ expVal r w ∈ A.expSpan r) ∨
      (Transcendental (A.K r) (genVal r v) ∧ expVal r w ∉ A.expSpan r) := by
  by_cases hm : expVal r w ∈ A.expSpan r
  · exact Or.inl ⟨h.nd hm, hm⟩
  · refine Or.inr ⟨fun hal => ?_, hm⟩
    have hs : B.sN r = A.sN r + 1 := by
      have := h.sN_le; have := h.sN_le_succ
      have hne : B.sN r ≠ A.sN r := fun he => hm (h.mem_of_sN_eq he)
      omega
    have := h.trdeg_eq_of_alg hal
    rw [class_c_trdeg hSC hr halg B, class_c_trdeg hSC hr halg A, hs] at this
    norm_cast at this
    omega

/-! ## Lemmas TC and NT -/

section Levels

variable {r : ℝ} (W₁ : World) (U : ℕ → World)

theorem level_step (hr0 : 0 < r) (hU : ∀ j, IsLevelExtension W₁ (U j) j) (j : ℕ) :
    StepRel (U j) (U (j + 1)) (Sum.inl (Y (j + 1))) (Sum.inl (Y (j + 1))) r := by
  refine stepRel_index ?_ (by rw [(hU _).1, (hU _).1]) (Y_succ_spec j).1 hr0
  have hI : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [(hU _).2, (hU _).2, hI, Finset.image_insert, Finset.union_insert]

theorem level_exp (hr0 : 0 < r) (j : ℕ) :
    expVal r (Sum.inl (Y (j + 1))) = value (V j) r * Real.log r := by
  obtain ⟨-, hb, he⟩ := Y_succ_spec j
  simp only [expVal, formalExp, map_mul, ev_rename_expo, ev_X, genVal, hb, he]
  rw [value_V_eq_tau hr0]
  simp [evalAt, tau_zero hr0]

theorem log_mem_K (hr0 : 0 < r) (W : World) : Real.log r ∈ W.K r := by
  have := W.genVal_mem_K (r := r) (v := Sum.inr (X 0)) (Or.inr ⟨X 0, W.X0_mem, rfl⟩)
  simpa [genVal, evalAt, tau_zero hr0] using this

/-- Lemma NT: for `j_0 + 1 ≤ i`, if the step `Y_i` is T, the step `Y_(i+1)` is I. -/
theorem lemmaNT (hr : 1 < r) (hU : ∀ j, IsLevelExtension W₁ (U j) j) {i : ℕ}
    (hi : W₁.j0 + 1 ≤ i) (hT : Transcendental ((U (i - 1)).K r) (tau (Y i) r)) :
    expVal r (Sum.inl (Y (i + 1))) ∉ (U i).expSpan r := by
  have hr0 : (0 : ℝ) < r := by linarith
  have hlog : Real.log r ≠ 0 := (Real.log_pos hr).ne'
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hT
  intro hmem
  have hle : ∀ x ∈ (U (m + 1)).expSpan r, x ∈ (U m).K r := by
    intro x hx
    rw [(level_step W₁ U hr0 hU m).expSpan_eq] at hx
    have : Submodule.span ℚ (insert (expVal r (Sum.inl (Y (m + 1)))) (expVal r '' (U m).expIdx)) ≤
        Subalgebra.toSubmodule ((U m).K r).toSubalgebra := by
      rw [Submodule.span_le]
      rintro _ (rfl | ⟨v, hv, rfl⟩)
      · show expVal r (Sum.inl (Y (m + 1))) ∈ (U m).K r
        rw [level_exp hr0, value_V_eq_tau hr0]
        refine mul_mem ((U m).tau_mem_K ?_) (log_mem_K hr0 (U m))
        intro hY0
        have hm : 1 ≤ m := by
          rcases Nat.eq_zero_or_pos m with h0 | h0
          · subst h0; exact absurd Y_zero hY0
          · exact h0
        rw [(hU m).2]
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm, le_rfl⟩, rfl⟩)
      · exact (U m).expVal_mem_K hv
    exact this hx
  have h1 := hle _ hmem
  rw [level_exp hr0] at h1
  have h2 : tau (Y (m + 1)) r ∈ (U m).K r := by
    have := div_mem h1 (log_mem_K hr0 (U m))
    rwa [mul_div_cancel_right₀ _ hlog, value_V_eq_tau hr0] at this
  exact hT (isAlgebraic_algebraMap (⟨_, h2⟩ : (U m).K r))

open Classical in
/-- Lemma TC (SC): for `r ∈ (1,2)` and `k > j_0`, at least `k - g` of the fresh levels
`Y_(j_0+1), ..., Y_k` are I steps (`g = G(W_1)`). -/
theorem lemmaTC (hSC : SchanuelConjecture) (hr : 1 < r) (hr2 : r < 2)
    (hU : ∀ j, IsLevelExtension W₁ (U j) j) {k : ℕ} (hk : W₁.j0 < k) :
    k ≤ W₁.G + ((Finset.Icc (W₁.j0 + 1) k).filter
      (fun i => expVal r (Sum.inl (Y i)) ∉ (U (i - 1)).expSpan r)).card := by
  classical
  have hr0 : (0 : ℝ) < r := by linarith
  have hlog : Real.log r ≠ 0 := (Real.log_pos hr).ne'
  obtain ⟨-, hj0Y, -⟩ := W₁.j0_spec
  set j0 := W₁.j0 with hj0
  have hstep := level_step W₁ U hr0 hU
  have hUj0 : U j0 = W₁ := by
    refine World.ext' ?_ (hU j0).1
    rw [(hU j0).2]
    apply Finset.union_eq_left.mpr
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_Icc] at hi
    exact hj0Y i hi.1 hi.2
  set P : ℕ → Prop := fun i => expVal r (Sum.inl (Y i)) ∉ (U (i - 1)).expSpan r with hP
  have hcount : ∀ n, (U (j0 + n)).sN r ≤
      (U j0).sN r + ((Finset.Icc (j0 + 1) (j0 + n)).filter P).card := by
    intro n
    induction n with
    | zero =>
      have : Finset.Icc (j0 + 1) (j0 + 0) = ∅ := by ext x; simp only [Finset.mem_Icc]; simp
      rw [this]; simp
    | succ n ih =>
      show (U (j0 + n + 1)).sN r ≤ _ + ((Finset.Icc (j0 + 1) (j0 + n + 1)).filter P).card
      have hI : Finset.Icc (j0 + 1) (j0 + n + 1) = insert (j0 + n + 1) (Finset.Icc (j0 + 1) (j0 + n)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : j0 + n + 1 ∉ (Finset.Icc (j0 + 1) (j0 + n)).filter P := by
        simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [hI, Finset.filter_insert]
      by_cases hp : P (j0 + n + 1)
      · rw [if_pos hp, Finset.card_insert_of_notMem hnot]
        have := (hstep (j0 + n)).sN_le_succ
        omega
      · rw [if_neg hp]
        have hm : expVal r (Sum.inl (Y (j0 + n + 1))) ∈ (U (j0 + n)).expSpan r := by
          by_contra hc
          exact hp (by simp only [hP, Nat.add_sub_cancel]; exact hc)
        have he : (U (j0 + n + 1)).sN r = (U (j0 + n)).sN r := by
          unfold World.sN
          rw [(hstep (j0 + n)).expSpan_eq, Submodule.span_insert_eq_span hm]
          rfl
        omega
  have hy : ∀ i, ytow 1 r i = value (V i) r := by
    intro i
    induction i with
    | zero => show r ^ (1 : ℕ) = value input r; rw [pow_one, value_input hr0]
    | succ i ih => show r ^ ytow 1 r i = _; rw [ih, value_V_succ hr0]
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hTC : k' + 1 ≤ (U (k' + 1)).sN r := by
    have hFT := FT_one hSC hr hr2 k'
    let f : ℝ →ₗ[ℚ] ℝ := LinearMap.mulLeft ℚ (Real.log r)
    have hf : Function.Injective f := fun a b h ↦ mul_left_cancel₀ hlog h
    have hmap : (Sj 1 r k').map f ≤ (U (k' + 1)).expSpan r := by
      rw [Sj, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨y, hy', rfl⟩
      rcases hy' with rfl | ⟨i, hi, rfl⟩
      · apply Submodule.subset_span
        refine ⟨Sum.inr (X 0), Or.inr ⟨X 0, by rw [(hU _).1]; exact W₁.X0_mem, rfl⟩, ?_⟩
        simp [f, expVal, formalExp, ev, genVal, evalAt, tau_zero hr0]
      · apply Submodule.subset_span
        have hi' : i ≤ k' := Set.mem_Iic.mp hi
        refine ⟨Sum.inl (Y (i + 1)), Or.inl ⟨Y (i + 1), ?_, rfl⟩, ?_⟩
        · rw [(hU _).2]
          exact Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩)
        · rw [level_exp hr0, hy]; simp [f, mul_comm]
    have h1 := (Submodule.equivMapOfInjective f hf (Sj 1 r k')).rank_eq
    have h2 := Submodule.rank_mono hmap
    rw [(U (k' + 1)).rank_expSpan] at h2
    have : ((k' + 1 : ℕ) : Cardinal) ≤ (U (k' + 1)).sN r := hFT.trans (h1.le.trans h2)
    exact_mod_cast this
  have hc := hcount (k' + 1 - j0)
  rw [Nat.add_sub_cancel' (by omega : j0 ≤ k' + 1)] at hc
  have hSW : (U j0).sN r ≤ W₁.G := by rw [hUj0]; exact W₁.sN_le_G r
  calc k' + 1 ≤ W₁.G + ((Finset.Icc (j0 + 1) (k' + 1)).filter P).card := by omega
    _ = _ := by congr 1

end Levels

end
end SEANAT
