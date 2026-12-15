import SEANAT.Main
import SEANAT.StepsExtra

/-!
# Statements of Section 14 in the form of the paper, assembled from existing proofs

Facts E1, E2, E3, E5 (`factE1`, `factE2`, `factE3`, `factE5`; E4 is `value_one_eq_one`),
Lemma subexpr (`lemma_subexpr_a`, `lemma_subexpr_b`, `lemma_subexpr_c`), Lemma X (`lemmaX_full`),
Corollary X (`corX_full`), the edge lemma (2) (`lemma_edge_two`), Lemma first dependence
(`lemma_firstdep`), Lemma TS (`towerSkeleton_full`), Proposition E (`propositionE`), Proposition B
(`propositionB`) and Lemma Ded (`lemmaDed`).
-/

namespace SEANAT
open MvPolynomial

noncomputable section

/-- Lemma subexpr (a): if `g ⊑ f` then `Sp(g) ⊆ Sp(f)`. -/
theorem lemma_subexpr_a {g f : NatFun} (h : SubExpr g f) : Sp g ⊆ Sp f := Sp_mono h

/-- Lemma subexpr (b): `⊑` is antisymmetric, and the only `g ⊑ 1` is `1`. -/
theorem lemma_subexpr_b :
    (∀ f g : NatFun, SubExpr g f → SubExpr f g → f = g) ∧ (∀ g : NatFun, SubExpr g 1 → g = 1) :=
  ⟨fun _ _ h₁ h₂ => SubExpr.antisymm h₂ h₁, fun _ h => subExpr_one h⟩

/-- `S_2(f) = {g ⊑ f : g(1) ≥ 2}`. -/
def S2 (f : NatFun) : Set NatFun := {g | SubExpr g f ∧ 2 ≤ value g 1}

/-- Lemma subexpr (c): `S_2(x^b) = S_2(b)` for every `b`. -/
theorem lemma_subexpr_c (b : NatFun) : S2 (input ^ b) = S2 b := by
  ext g
  constructor
  · rintro ⟨h, h2⟩
    exact ⟨(subExpr_xpow h b rfl).1 h2, h2⟩
  · rintro ⟨h, h2⟩
    exact ⟨h.trans (SubExpr.powExp b input input_ne_one), h2⟩

/-- Lemma Ded (Dedekind): distinct homomorphisms from a group to the multiplicative monoid of a field
`L` are `L`-linearly independent. -/
theorem lemmaDed (G L : Type*) [Group G] [Field L] :
    LinearIndependent L (fun χ : G →* L => (χ : G → L)) :=
  linearIndependent_monoidHom G L

/-- Lemma first dependence: with `μ = G(W) - dim span(exponents)` (here `G(W)` is the number of
exponents, `W.expIdx`), if `trdeg K_W = G(W) + 1 - μ = dim span(exponents) + 1`, then `μ = 0` and `W` is
free. -/
theorem lemma_firstdep (W : World) {r : ℝ} (hr : 1 < r)
    (h : Algebra.trdeg ℚ (W.K r) = Module.rank ℚ (W.expSpan r) + 1) :
    Module.rank ℚ (W.expSpan r) = Cardinal.mk W.expIdx ∧ W.Free r := by
  have hF := W.free_of_trdeg hr h
  have hind := (World.class_b hr hF).2.1
  refine ⟨?_, hF⟩
  rw [World.expSpan, Set.image_eq_range, rank_span hind, Cardinal.mk_range_eq _ hind.injective]

/-- Proposition B (SC), in the form of the paper: `r` is transcendental, `U_k` is free, and the exponents
of `W_0` are independent. The freeness of `U_k` is the case AI of the proof of `propB_c` (the case AD
being impossible by `propB_caseAD`); transcendence follows by Lemma class (b). -/
theorem propositionB (hSC : SchanuelConjecture) {G m : NatFun} (hG : ¬ IsPure G) (hm : IsChosenAtom G m)
    {k : ℕ} (hk : (worldG G).G + 2 ≤ k) (hk1 : 1 ≤ k) {r : ℝ} (hr : 1 < r)
    (hrθ : r < Real.exp (Real.exp (-1))) (hcross : value (input ^ m) r = value (V k) r + 1) :
    Transcendental ℚ r ∧ (levelWorldG (worldG G) k).Free r ∧
      LinearIndependent ℚ (fun v : (worldZero G k hk1).expIdx ↦ expVal r v.1) := by
  have hFree : (levelWorldG (worldG G) k).Free r := by
    classical
    have hr0 : (0 : ℝ) < r := by linarith
    have hnot := propB_caseAD hSC hG hm hk hr hrθ hcross
    set W := levelWorldG (worldG G) k with hWdef
    set y := tau (Y k) r with hydef
    have hy0 : 0 < y := tau_pos _ hr0
    have hYk : Y k ∈ W.L := Y_mem_levelWorldG _ hk1
    have hcross' : r ^ value m r = y + 1 := by
      rw [value_pow _ _ hr0, value_input hr0, value_V_eq_tau hr0] at hcross; exact hcross
    set lam := Real.log (y + 1) with hlamdef
    have hlam : lam = value m r * Real.log r := by
      rw [hlamdef, ← hcross', Real.log_rpow hr0]
    have hexp_lam : Real.exp lam = y + 1 := Real.exp_log (by linarith)
    -- Case AI: `U_k` is free
    have hlogK : Real.log r ∈ W.K r := by
      have := W.genVal_mem_K (r := r) (v := Sum.inr (X 0)) (Or.inr ⟨X 0, W.X0_mem, rfl⟩)
      simpa [genVal, evalAt, tau_zero hr0] using this
    have hmK : value m r ∈ W.K r := by
      rw [value_eq_evalAt m hr0]
      obtain ⟨μ, hμ, hPm, -⟩ := hm.1
      refine evalAt_nat_mem _ _ _ fun j hj => W.tau_mem_K fun hj0 => ?_
      rw [hPm, vars_monomial one_ne_zero] at hj
      have hjG : j ∈ (P G).vars := (mem_vars_iff_mem_support j).2 ⟨μ, hμ, hj⟩
      exact Finset.mem_union_left _ ((isWorldOfG_worldG G).1.1 j hjG hj0)
    have hsc := FTaux.sc_span hSC (insert lam (expVal r '' W.expIdx))
      ((W.expIdx_finite.image _).insert lam) (W.K r) (by
        rintro z (rfl | ⟨v, hv, rfl⟩)
        · refine ⟨?_, ?_⟩
          · rw [hlam]; exact mul_mem hmK hlogK
          · rw [hexp_lam]; exact add_mem (W.tau_mem_K fun _ => hYk) (one_mem _)
        · exact ⟨W.expVal_mem_K hv, W.exp_expVal_mem_K hr0 hv⟩)
    rw [rank_span_insert_not_mem _ _ hnot] at hsc
    have hle := W.trdeg_le_sN_succ hr
    rw [← W.rank_expSpan] at hle
    exact W.free_of_trdeg hr (le_antisymm hle hsc)
  exact ⟨(World.class_b hr hFree).1, hFree, propB_c hSC hG hm hk hk1 hr hrθ hcross⟩

/-- Edge lemma (2): let `W = V + l` be an index step and `z_l = ∑ c_ρ λ_ρ + ∑ c_j z_j`, i.e. `z_l = ev(p)`
with `p` in the span of the formal exponents of `V`. Then `F = q_l Λ_(p_l) - p` is a non-zero element of
`J_V`, homogeneous of degree `1` in the `Λ` (`lamGrade F = F · X`), and `F_σ ∈ S_σ(W)` for every `σ`.
(No independence hypothesis, as in the paper.) -/
theorem lemma_edge_two {V W : World} {l : ℕ} (hstep : World.IndexStep V W l) {r : ℝ}
    {p : MvPolynomial GVar ℚ} (hp : p ∈ Submodule.span ℚ (formalExp '' V.expIdx))
    (hpe : ev r p = expVal r (Sum.inl l)) :
    formalExp (Sum.inl l) - p ∈ V.J r ∧ formalExp (Sum.inl l) - p ≠ 0 ∧
      lamGrade (formalExp (Sum.inl l) - p) =
        Polynomial.C (formalExp (Sum.inl l) - p) * Polynomial.X ∧
      ∀ σ, lamCoeff (formalExp (Sum.inl l) - p) σ ∈ W.Sspan σ := by
  obtain ⟨hlV, hWL, hWR⟩ := hstep
  have hlW : l ∈ W.L := by rw [hWL]; exact Finset.mem_insert_self _ _
  have hl1 : 1 ≤ l := W.L_pos l hlW
  have hmemV : formalExp (Sum.inl l) ∈ V.PW := by
    refine World.formalExp_inl_mem (fun j hj j0 ↦ ?_) (hWR ▸ W.base_mem l hlW)
    have hjW := W.closed l hlW j (Finset.mem_union_right _ hj) j0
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
  have hVW : V.expIdx ⊆ W.expIdx := by
    rintro _ (⟨j, hj, rfl⟩ | ⟨ρ, hρ, rfl⟩)
    · exact Or.inl ⟨j, by rw [hWL]; exact Finset.mem_insert_of_mem hj, rfl⟩
    · exact Or.inr ⟨ρ, by rw [hWR]; exact hρ, rfl⟩
  refine ⟨⟨Subalgebra.sub_mem _ hmemV (World.span_formalExp_le V hp), ?_⟩, ?_, ?_, fun σ ↦ ?_⟩
  · rw [map_sub, hpe]; exact sub_self _
  · intro h0
    have hc := congrArg (coeff (mexp (Sum.inl l))) h0
    rw [coeff_sub, coeff_span_formalExp hne hp, formalExp_eq, coeff_monomial, if_pos rfl] at hc
    simp at hc
  · rw [map_sub, lamGrade_formalExp, lamGrade_span hp, map_sub, sub_mul]
  · rw [lamCoeff, map_sub]
    exact Submodule.sub_mem _ (pderiv_formalExp_mem (Or.inl ⟨l, hlW, rfl⟩) σ) (pderiv_span_mem hVW hp σ)

/-- Lemma X (full form): if `Z = X_m` (`m = 0`, or `p_m = X_0`) divides `nf(g)`, then `g = x^b g''` with
`nf(x^b) = Z` (`b = 1` if `m = 0`, `nf(b) = q_m` otherwise) and `nf(g'') = nf(g)/Z`. -/
theorem lemmaX_full (g : NatFun) {m : ℕ} (hm : X0Based m) (hZ : X m ∣ P g) :
    ∃ b g'' : NatFun, g = input ^ b * g'' ∧ P (input ^ b) = X m ∧ XData m b ∧ P g = X m * P g'' := by
  obtain ⟨b, w, hbP, hbD, hu⟩ := lemmaX g m hm hZ
  refine ⟨b, w, hu, hbP, hbD, ?_⟩
  rw [hu, P_mul, hbP]

/-- `q_m` for an `X_0`-based index (`q_0 = 1`). -/
def qOf (m : ℕ) : MvPolynomial ℕ ℤ := if m = 0 then 1 else expo m

theorem corX_full_aux : ∀ n : ℕ, ∀ u : NatFun, (P u).totalDegree = n →
    ∃ (u'' : NatFun) (a : ℕ →₀ ℕ), (∀ m ∈ a.support, X0Based m) ∧ NoX0 (P u'') ∧
      P u = monomial a 1 * P u'' ∧
      ((a = 0 ∧ u = u'') ∨ ∃ β, u = input ^ β * u'' ∧
        map (algebraMap ℕ ℤ) (P β) = a.sum (fun m c => (c : MvPolynomial ℕ ℤ) * qOf m)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro u hn
  by_cases hX : NoX0 (P u)
  · exact ⟨u, 0, by simp, hX, by simp, Or.inl ⟨rfl, rfl⟩⟩
  simp only [NoX0, not_forall, not_not] at hX
  obtain ⟨m, hm, hdvd⟩ := hX
  obtain ⟨b, w, hu, hbP, hbD, hPu⟩ := lemmaX_full u hm hdvd
  have hdeg : (P w).totalDegree < n := by
    rw [← hn, hPu, totalDegree_mul_of_isDomain (X_ne_zero m) (P_ne_zero w), totalDegree_X]
    omega
  obtain ⟨u'', a, ha, h1, hPw, h3⟩ := ih _ hdeg w rfl
  have hb : map (algebraMap ℕ ℤ) (P b) = qOf m := by
    rcases hbD with ⟨rfl, rfl⟩ | ⟨hm1, -, hmap⟩
    · simp [qOf, P_one]
    · rw [hmap, qOf, if_neg (by omega)]
  have hsum : ∀ a' : ℕ →₀ ℕ, (Finsupp.single m 1 + a').sum
      (fun m c => (c : MvPolynomial ℕ ℤ) * qOf m) =
      qOf m + a'.sum (fun m c => (c : MvPolynomial ℕ ℤ) * qOf m) := by
    intro a'
    rw [Finsupp.sum_add_index' (by simp) (by intros; push_cast; ring),
      Finsupp.sum_single_index (by simp)]
    simp
  refine ⟨u'', Finsupp.single m 1 + a, ?_, h1, ?_, Or.inr ?_⟩
  · intro j hj
    rcases Finset.mem_union.1 (Finsupp.support_add hj) with hj | hj
    · rw [Finsupp.mem_support_iff, Finsupp.single_apply] at hj
      split_ifs at hj with h
      · exact h ▸ hm
      · exact absurd rfl hj
    · exact ha j hj
  · rw [hPu, hPw, ← mul_assoc, X, monomial_mul, one_mul]
  · rcases h3 with ⟨rfl, rfl⟩ | ⟨β, hβ, hβP⟩
    · exact ⟨b, hu, by rw [hb, add_zero, Finsupp.sum_single_index (by simp)]; simp⟩
    · refine ⟨b + β, ?_, ?_⟩
      · rw [hu, hβ, Natfunbasis.NaturalFunction.pow_add_function, mul_assoc]
      · rw [P_add, map_add, hb, hβP, hsum]

/-- Corollary X (full form): every `u` is `x^β u''` (`β ∈ NF ∪ {0}`, the case `β = 0` being `u = u''`),
with `nf(u'')` divisible neither by `X_0` nor by an `x`-based variable, `nf(u) = X_0^(a_0) ∏ X_m^(a_m) ·
nf(u'')` (so `X_0^(a_0) ∏ X_m^(a_m)` is the largest monomial in `X_0` and `x`-based variables dividing
`nf(u)`), and `nf(β) = a_0 + ∑ a_m q_m`. -/
theorem corX_full (u : NatFun) :
    ∃ (u'' : NatFun) (a : ℕ →₀ ℕ), (∀ m ∈ a.support, X0Based m) ∧ NoX0 (P u'') ∧
      P u = monomial a 1 * P u'' ∧
      ((a = 0 ∧ u = u'') ∨ ∃ β, u = input ^ β * u'' ∧
        map (algebraMap ℕ ℤ) (P β) = a.sum (fun m c => (c : MvPolynomial ℕ ℤ) * qOf m)) :=
  corX_full_aux _ u rfl

/-- Lemma TS (full form, SC). Let `r ∈ (1,2)`, `W_1` a world, `k ≥ G(W_1) + 2`, and assume that the step
`Y_k` is A. Then (a) `r` is transcendental and `W_1` is free; (b) there is `a` such that the fresh levels
`Y_i` (`j_0 < i < a`) are TI, `Y_a` is AI, and `Y_(a+1), ..., Y_k` are AD; (c) `U_(a-1)` is free;
(d) `j_0 + 2 ≤ a ≤ k`. (T/A: `trdeg` grows by one / is unchanged; I/D: the dimension of the span of the
exponents grows by one / is unchanged.) Derived from `towerSkeleton` as in the paper: the worlds before
step `a` have `e = 1`, hence are free (Lemma first dependence), and steps from a free world are I
(Lemma class (b)). -/
theorem towerSkeleton_full (hSC : SchanuelConjecture) {r : ℝ} (hr : 1 < r) (hr2 : r < 2)
    (W₁ : World) (U : ℕ → World) (hU : ∀ j, IsLevelExtension W₁ (U j) j)
    {k : ℕ} (hk : W₁.G + 2 ≤ k)
    (hA : IsAlgebraic ((U (k - 1)).K r) (tau (Y k) r)) :
    Transcendental ℚ r ∧ W₁.Free r ∧
      ∃ a, W₁.j0 + 2 ≤ a ∧ a ≤ k ∧ (U (a - 1)).Free r ∧
        (∀ i, W₁.j0 + 1 ≤ i → i < a →
          Algebra.trdeg ℚ ((U i).K r) = Algebra.trdeg ℚ ((U (i - 1)).K r) + 1 ∧
          Module.rank ℚ ((U i).expSpan r) = Module.rank ℚ ((U (i - 1)).expSpan r) + 1) ∧
        World.IsAI (U (a - 1)) (U a) r ∧
        (∀ i, a < i → i ≤ k →
          Algebra.trdeg ℚ ((U i).K r) = Algebra.trdeg ℚ ((U (i - 1)).K r) ∧
          Module.rank ℚ ((U i).expSpan r) = Module.rank ℚ ((U (i - 1)).expSpan r)) := by
  classical
  have hr0 : (0 : ℝ) < r := by linarith
  obtain ⟨htr, hW1F, a, ha1, hak, haF, hD⟩ := towerSkeleton hSC hr hr2 W₁ U hU hk hA
  obtain ⟨hj0L, hj0Y, hj0G⟩ := W₁.j0_spec
  set j0 := W₁.j0 with hj0
  have hstep := level_step W₁ U hr0 hU
  -- natural-number versions
  set t : ℕ → ℕ := fun j ↦ (U j).tN r with htdef
  set s : ℕ → ℕ := fun j ↦ (U j).sN r with hsdef
  have hsr : ∀ j, (s j : Cardinal) = Module.rank ℚ ((U j).expSpan r) :=
    fun j ↦ ((U j).rank_expSpan r).symm
  have htr' : ∀ j, (t j : Cardinal) = Algebra.trdeg ℚ ((U j).K r) := fun j ↦ (U j).tN_cast r
  have hT1 : ∀ j, t (j + 1) ≤ t j + 1 := by
    intro j; have := (hstep j).trdeg_le; rw [← htr', ← htr'] at this; exact_mod_cast this
  have hT0 : ∀ j, t j ≤ t (j + 1) := by
    intro j; have := (hstep j).trdeg_ge; rw [← htr', ← htr'] at this; exact_mod_cast this
  have hS0 : ∀ j, s j ≤ s (j + 1) := fun j ↦ (hstep j).sN_le
  have hS1 : ∀ j, s (j + 1) ≤ s j + 1 := fun j ↦ (hstep j).sN_le_succ
  have hTalg : ∀ j, IsAlgebraic ((U j).K r) (tau (Y (j + 1)) r) → t (j + 1) = t j := by
    intro j h; have := (hstep j).trdeg_eq_of_alg h; rw [← htr', ← htr'] at this; exact_mod_cast this
  have hmemT : ∀ j, expVal r (Sum.inl (Y (j + 1))) ∈ (U j).expSpan r → t (j + 1) = t j :=
    fun j h ↦ hTalg j ((hstep j).nd h)
  have hNTD : ∀ j, t (j + 1) = t j + 1 → s (j + 1) = s j + 1 := by
    intro j h
    by_contra hne
    have hs : s (j + 1) = s j := by have := hS0 j; have := hS1 j; omega
    have := hmemT j ((hstep j).mem_of_sN_eq hs)
    omega
  have hE0 : ∀ j, s j ≤ t j := by
    intro j; have := (U j).sc_count hSC hr; rw [(U j).rank_expSpan, ← htr'] at this; exact_mod_cast this
  -- free worlds: `e = 1`, and conversely
  have hdN : ∀ j, (U j).dN r = s j := by
    intro j; have h := (U j).dN_cast r; rw [← hsr] at h; exact_mod_cast h
  have hFe : ∀ j, (U j).Free r → t j = s j + 1 := by
    intro j hF; have := (World.class_b hr hF).2.2.1; rw [hdN] at this; exact this
  have heF : ∀ j, t j = s j + 1 → (U j).Free r := by
    intro j h
    refine World.free_of_trdeg _ hr ?_
    rw [← htr', ← hsr, h, Nat.cast_add, Nat.cast_one]
  -- the level steps from `U_j`, `j ≥ j_0`, are index steps
  have hidx : ∀ j, j0 ≤ j → World.IndexStep (U j) (U (j + 1)) (Y (j + 1)) := by
    intro j hj
    refine ⟨?_, ?_, by rw [(hU _).1, (hU _).1]⟩
    · rw [(hU j).2, Finset.mem_union]
      rintro (h | h)
      · have := hj0L _ h; omega
      · obtain ⟨i, hi, he⟩ := Finset.mem_image.mp h
        have := Y_strictMono.injective he
        rw [Finset.mem_Icc] at hi; omega
    · have hI : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [(hU _).2, (hU _).2, hI, Finset.image_insert, Finset.union_insert]
  have hI : ∀ j, j0 ≤ j → (U j).Free r → expVal r (Sum.inl (Y (j + 1))) ∉ (U j).expSpan r :=
    fun j hj hF ↦ (World.class_b hr hF).2.2.2.1 _ _ (hidx j hj)
  have hIs : ∀ j, expVal r (Sum.inl (Y (j + 1))) ∉ (U j).expSpan r → s (j + 1) = s j + 1 := by
    intro j h
    by_contra hne
    exact h ((hstep j).mem_of_sN_eq (show s (j + 1) = s j by have := hS0 j; have := hS1 j; omega))
  -- `e` is non-increasing
  have hmono1 : ∀ j, t (j + 1) + s j ≤ t j + s (j + 1) := by
    intro j
    by_cases hc : t (j + 1) = t j + 1
    · have := hNTD j hc; omega
    · have := hT0 j; have := hT1 j; have := hS0 j; omega
  have hmono : ∀ j n, t (j + n) + s j ≤ t j + s (j + n) := by
    intro j n
    induction n with
    | zero => simp
    | succ n ih => have := hmono1 (j + n); rw [← add_assoc]; omega
  -- `U_(j_0) = W_1`
  have hUj0 : U j0 = W₁ := by
    refine World.ext' ?_ (hU j0).1
    rw [(hU j0).2]
    apply Finset.union_eq_left.mpr
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_Icc] at hi
    exact hj0Y i hi.1 hi.2
  obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
  rw [Nat.add_sub_cancel] at haF
  have hej0 : t j0 = s j0 + 1 := hFe j0 (by rw [hUj0]; exact hW1F)
  have hec : t c = s c + 1 := hFe c haF
  have he1 : ∀ i, j0 ≤ i → i ≤ c → t i = s i + 1 := by
    intro i h1 h2
    obtain ⟨n, rfl⟩ : ∃ n, i = j0 + n := ⟨i - j0, by omega⟩
    obtain ⟨m, hm⟩ : ∃ m, c = j0 + n + m := ⟨c - (j0 + n), by omega⟩
    have a1 := hmono j0 n
    have a2 := hmono (j0 + n) m
    rw [← hm] at a2
    have := hE0 (j0 + n)
    omega
  -- step `a = c + 1` is A
  have hAa : t (c + 1) = t c := by
    rcases Nat.lt_or_ge (c + 1) k with hlt | hge
    · by_contra hne
      have hT : t (c + 1) = t c + 1 := by have := hT0 c; have := hT1 c; omega
      have hs := hIs c (hI c (by omega) haF)
      have hF : (U (c + 1)).Free r := heF _ (by omega)
      have hmem := hD (c + 2) (by omega) (by omega)
      rw [show c + 2 - 1 = c + 1 by omega, ← level_exp hr0] at hmem
      exact hI (c + 1) (by omega) hF hmem
    · have hkc : k = c + 1 := by omega
      subst hkc
      rw [Nat.add_sub_cancel] at hA
      exact hTalg c hA
  refine ⟨htr, hW1F, c + 1, ha1, hak, by rw [Nat.add_sub_cancel]; exact haF, ?_, ?_, ?_⟩
  · intro i hi1 hi2
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    have hs := hIs j (hI j (by omega) (heF j (he1 j (by omega) (by omega))))
    have ht : t (j + 1) = t j + 1 := by have := he1 j (by omega) (by omega)
                                        have := he1 (j + 1) (by omega) (by omega); omega
    refine ⟨?_, ?_⟩
    · rw [← htr', ← htr']; exact_mod_cast ht
    · rw [← hsr, ← hsr]; exact_mod_cast hs
  · rw [Nat.add_sub_cancel]
    have hs := hIs c (hI c (by omega) haF)
    refine ⟨?_, ?_⟩
    · rw [← htr', ← htr']; exact_mod_cast hAa
    · rw [← hsr, ← hsr]; exact_mod_cast hs
  · intro i hi1 hi2
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have hmem := hD (j + 1) hi1 hi2
    rw [Nat.add_sub_cancel] at hmem ⊢
    rw [show value (V j) r * Real.log r = expVal r (Sum.inl (Y (j + 1))) from (level_exp hr0 j).symm]
      at hmem
    have ht := hmemT j hmem
    have hs : s (j + 1) = s j := by
      by_contra hne
      have h1 := hS0 j; have h2 := hS1 j
      have hs1 : s (j + 1) = s j + 1 := by omega
      have := (hstep j).expSpan_eq
      rw [Submodule.span_insert_eq_span hmem] at this
      have h3 : s (j + 1) = s j := by
        show (U (j + 1)).sN r = (U j).sN r
        unfold World.sN; rw [this]; rfl
      omega
    refine ⟨?_, ?_⟩
    · rw [← htr', ← htr']; exact_mod_cast ht
    · rw [← hsr, ← hsr]; exact_mod_cast hs

/-- Proposition E (SC), in the form of the paper. Setting: `f'(1) ≥ 2`, `W_0 = W(f')`, `k ≥ G_0 + 2`,
`r ∈ (1,2)` with `x^(V_k)(r) = f'(r)`. Then (a) `r` is transcendental and `W_0` is free; (b) the exponents
of `U_k = W_0 ∪ {Y_(j_0+1), ..., Y_k}` are independent; (c) for every world `W ⊇ U_k` without index of
`T`-type, `r` and the `t_l` (`l ∈ L_W`) are algebraically independent. -/
theorem propositionE (hSC : SchanuelConjecture) {f' : NatFun} (hf' : 2 ≤ value f' 1) {W₀ : World}
    (hW₀ : IsWorldOf f' W₀) {k : ℕ} (hk : W₀.G + 2 ≤ k) {r : ℝ} (hr : 1 < r) (hr2 : r < 2)
    (hcross : value (input ^ V k) r = value f' r) :
    (Transcendental ℚ r ∧ W₀.Free r) ∧
      LinearIndependent ℚ (fun v : (levelWorld W₀ k).expIdx ↦ expVal r v.1) ∧
      ∀ W : World, W.Sub (levelWorld W₀ k) → (∀ l ∈ W.L, base l = X 0 → Y k ∉ (expo l).vars) →
        World.NoPureRelation W r := by
  have hr0 : (0:ℝ) < r := by linarith
  have hk1 : 1 ≤ k := by omega
  have hYk : Y k ∉ W₀.L := Y_notMem_of_G_le hk
  have hy : tau (Y k) r ∈ W₀.K r := by
    rw [tau_Y_crossing hr hcross]
    exact div_mem (log_value_mem_K hW₀ hr0) (log_r_mem_K W₀ hr0)
  have hA : IsAlgebraic ((levelWorld W₀ (k - 1)).K r) (tau (Y k) r) :=
    isAlgebraic_algebraMap (⟨_, K_le_levelWorld W₀ (k - 1) r hy⟩ : (levelWorld W₀ (k - 1)).K r)
  obtain ⟨-, -, a, ha, hak, hfree, hAD⟩ := towerSkeleton hSC hr hr2 W₀ (levelWorld W₀)
    (isLevelExtension_levelWorld W₀) hk hA
  have hb : LinearIndependent ℚ (fun v : (levelWorld W₀ k).expIdx ↦ expVal r v.1) := by
    rcases eq_or_lt_of_le hak with rfl | hlt
    · exact expIndep_levelWorld_of_free hk1 hYk hr hfree
    · exact (PropEb.propE_b_lt hf' hW₀ hr hcross ha hlt hfree hAD).elim
  refine ⟨propE_a hSC hf' hW₀ hk hr hr2 hcross, hb, fun W hsub hT ↦ ?_⟩
  exact ((wdataE W₀ hk1 f').lemmaW hSC hr (hypE hf' hW₀ hk1 hYk hr hcross hb)
    (admissibleE hk1 hW₀ hYk hsub hT)).2.2

/-- Fact E2: `θ^s ≥ s` for every `s > 0`, and `r^s > s` for `r > θ`, `s > 0` (`θ = e^(1/e)`). -/
theorem factE2 :
    (∀ s : ℝ, 0 < s → s ≤ Real.exp (Real.exp (-1)) ^ s) ∧
    (∀ r s : ℝ, Real.exp (Real.exp (-1)) < r → 0 < s → s < r ^ s) := by
  refine ⟨fun s _ ↦ le_theta_rpow s, fun r s hr hs ↦ ?_⟩
  exact (le_theta_rpow s).trans_lt (Real.rpow_lt_rpow (Real.exp_pos _).le hr hs)

/-- `Υ_0(a) = a`, `Υ_(i+1)(a) = x^(Υ_i(a))`. -/
def Ups : ℕ → NatFun → NatFun
  | 0, a => a
  | i + 1, a => input ^ Ups i a

/-- Fact E5: every `f ∈ NF` is `Υ_i(a)` for some `i ≥ 0` and `a` with `a(1) ≥ 2` or `a = 1`. -/
theorem factE5 (f : NatFun) : ∃ (i : ℕ) (a : NatFun), (2 ≤ value a 1 ∨ a = 1) ∧ f = Ups i a := by
  obtain ⟨n, -, hn⟩ := value_nat f 2 (by norm_num)
  induction n using Nat.strong_induction_on generalizing f with
  | _ n ih =>
  by_cases h2 : 2 ≤ value f 1
  · exact ⟨0, f, Or.inl h2, rfl⟩
  have h1 : value f 1 = 1 := by
    obtain ⟨m, hm, hv⟩ := value_nat f 1 (by norm_num)
    have hv' : value f 1 = m := by simpa using hv
    rw [hv'] at h2 ⊢
    have : m < 2 := by exact_mod_cast not_le.mp h2
    have : m = 1 := by omega
    subst this; simp
  rcases value_one_eq_one h1 with rfl | ⟨b, rfl⟩
  · exact ⟨0, 1, Or.inr rfl, rfl⟩
  obtain ⟨m, -, hm⟩ := value_nat b 2 (by norm_num)
  have hm' : value b 2 = m := by simpa using hm
  have hn' : value (input ^ b) 2 = n := by simpa using hn
  have h2pow : value (input ^ b) 2 = (2 : ℝ) ^ m := by
    rw [value_pow _ _ (by norm_num), value_input (by norm_num), hm', Real.rpow_natCast]
  have hlt : m < n := by
    have : ((2 ^ m : ℕ) : ℝ) = n := by rw [← hn', h2pow]; push_cast; ring
    have : 2 ^ m = n := by exact_mod_cast this
    have := Nat.lt_two_pow_self (n := m)
    omega
  obtain ⟨i, a, ha, rfl⟩ := ih m hlt b (by simpa using hm)
  exact ⟨i + 1, a, ha, rfl⟩

/-- Fact E1: values at positive integers are positive integers; for `r ≥ 1`, `h(r) ≥ 1`; if `h` is
non-constant, `h(r) ≥ r`; if `h ≠ 1`, `h(r) ≥ min(r, 2)`. -/
theorem factE1 (h : NatFun) :
    (∀ m : ℕ, 0 < m → ∃ n : ℕ, 1 ≤ n ∧ value h m = n) ∧
    (∀ r : ℝ, 1 ≤ r → 1 ≤ value h r) ∧
    (¬ IsConstFun h → ∀ r : ℝ, 1 ≤ r → r ≤ value h r) ∧
    (h ≠ 1 → ∀ r : ℝ, 1 ≤ r → min r 2 ≤ value h r) := by
  have h1 : ∀ r : ℝ, 1 ≤ r → 1 ≤ value h r := by
    intro r hr
    rcases eq_or_lt_of_le hr with rfl | hr
    · exact one_le_value_one h
    · exact one_le_value_of_one_lt h hr
  refine ⟨fun m hm ↦ value_nat h m hm, h1, fun hc r hr ↦ ?_, fun hne r hr ↦ ?_⟩
  · rcases eq_or_lt_of_le hr with rfl | hr
    · exact h1 1 le_rfl
    · exact (tri h hr).le_of_not_const hr hc
  · rcases eq_or_lt_of_le hr with rfl | hr
    · exact (min_le_left _ _).trans (h1 1 le_rfl)
    · rw [min_comm]; exact le_value_of_ne_one hne hr

/-- Fact E3: natural functions are real-analytic on `(0,∞)`; two of them that agree on `(1,∞)` are equal;
`x^a = x^b` implies `a = b`, and for `u ≠ 1`, `u^a = u^b` implies `a = b`. -/
theorem factE3 :
    (∀ f : NatFun, ∃ F : ℝ → ℝ, AnalyticOnNhd ℝ F (Set.Ioi 0) ∧ ∀ r, 0 < r → value f r = F r) ∧
    (∀ f g : NatFun, (∀ r : ℝ, 1 < r → value f r = value g r) → f = g) ∧
    (∀ a b : NatFun, input ^ a = input ^ b → a = b) ∧
    (∀ u a b : NatFun, u ≠ 1 → u ^ a = u ^ b → a = b) := by
  refine ⟨value_analytic, fun f g h ↦ eq_of_value_eq_gt_one h, fun a b h ↦ xpow_inj h,
    fun u a b hu h ↦ eq_of_value_eq_gt_one fun s hs ↦ ?_⟩
  have hs0 : (0:ℝ) < s := by linarith
  have hu1 : 1 < value u s := lt_of_lt_of_le (lt_min (by norm_num) hs) (le_value_of_ne_one hu hs)
  have := congrArg (fun f : NatFun ↦ value f s) h
  simp only [value_pow _ _ hs0] at this
  exact (Real.rpow_right_inj (by linarith) hu1.ne').1 this

end
end SEANAT
