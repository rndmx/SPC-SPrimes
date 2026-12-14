import SEANAT.LemmaW
import SEANAT.Tower
import SEANAT.TheoremE

/-!
# Theorem G: `Sp(G) ≠ Sp(x^G)` for `G` not pure (Section 14.5 of the paper: Prop B,
Prop F = Lemma W instance, ending P^ and Lemma 14.24)
-/

namespace SEANAT

open MvPolynomial

noncomputable section

/-- `h` is pure if every variable of its world has base `X_0` or a constant prime. -/
def IsPure (h : NatFun) : Prop :=
  ∀ l, (∃ W, IsWorldOf' h W ∧ l ∈ W.L) → base l = X 0 ∨ ∃ p : ℕ, p.Prime ∧ base l = C (p : ℤ)
where
  /-- Closed sets containing the variables of `P(h)`. -/
  IsWorldOf' (h : NatFun) (W : World) : Prop :=
    (∀ j ∈ (P h).vars, j ≠ 0 → j ∈ W.L) ∧
    ∀ W' : World, (∀ j ∈ (P h).vars, j ≠ 0 → j ∈ W'.L) → W.L ⊆ W'.L

/-- `a` is an atom of `G`: `P(a)` is a non-constant coefficient-one monomial of `P(G)` ([MS] Thm 1.1). -/
def IsAtomOf (G a : NatFun) : Prop :=
  ∃ μ ∈ (P G).support, P a = monomial μ 1 ∧ μ ≠ 0

/-- `top(a)`: the largest index of a variable of `P(a)`. -/
def top (a : NatFun) : ℕ := (P a).vars.sup id

/-- The atom `m` of [GC] 1.2: a non-pure atom of `G` with `top(m)` maximal among the non-pure atoms. -/
def IsChosenAtom (G m : NatFun) : Prop :=
  IsAtomOf G m ∧ ¬ IsPure m ∧ ∀ a, IsAtomOf G a → ¬ IsPure a → top a ≤ top m

/-- The world `W_h` (Section 14.1.5): `L` the closure of the variables of `P(h)`, `R` exactly `X_0`, the bases
of its indices and the factors in `A` of `P(h)`. -/
def IsWorldOfG (h : NatFun) (W : World) : Prop :=
  IsPure.IsWorldOf' h W ∧
  ∀ ρ, ρ ∈ W.R ↔ (ρ = X 0 ∨ (∃ l ∈ W.L, base l = ρ) ∨ (InA ρ ∧ ρ ∣ map (Nat.castRingHom ℤ) (P h)))

/-- Witness that the conclusion of `propB'` fails for an arbitrary `m` and `k`: with `m = 3`, `k = 0`, the
crossing `r^3 = r + 1` (the plastic number `≈ 1.3247`) lies in `(1, e^(1/e))` and is algebraic. -/
theorem propB'_counterexample : ∃ (m : NatFun) (k : ℕ) (r : ℝ), 1 < r ∧ r < Real.exp (Real.exp (-1)) ∧
    value (input ^ m) r = value (V k) r + 1 ∧ ¬ Transcendental ℚ r := by
  have hcont : ContinuousOn (fun x : ℝ => x ^ 3 - x - 1) (Set.Icc 1 1.33) := by fun_prop
  obtain ⟨r, ⟨hr1, hr2⟩, hr⟩ := intermediate_value_Icc (by norm_num : (1:ℝ) ≤ 1.33) hcont
    (show (0:ℝ) ∈ Set.Icc ((fun x : ℝ => x ^ 3 - x - 1) 1) ((fun x : ℝ => x ^ 3 - x - 1) 1.33) by
      simp only [Set.mem_Icc]; norm_num)
  simp only at hr
  have hr1' : 1 < r := by
    rcases eq_or_lt_of_le hr1 with h | h
    · subst h; norm_num at hr
    · exact h
  have hr0 : (0:ℝ) < r := by linarith
  refine ⟨1 + 1 + 1, 0, r, hr1', ?_, ?_, ?_⟩
  · have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h1 : (1:ℝ) / 3 < Real.exp (-1) := by
      rw [Real.exp_neg, one_div]
      exact inv_strictAnti₀ (Real.exp_pos 1) he
    have h2 := Real.add_one_le_exp (Real.exp (-1))
    linarith
  · rw [value_pow _ _ hr0, value_input hr0, value_add _ _ hr0, value_add _ _ hr0, value_one' hr0,
      value_V_eq_tau hr0, Y_zero, tau_zero hr0]
    have : (1 + 1 + 1 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
    rw [this, Real.rpow_natCast]
    linarith
  · rw [Transcendental, not_not]
    refine ⟨Polynomial.X ^ 3 - Polynomial.X - 1, ?_, ?_⟩
    · intro h
      have := congrArg (fun p => Polynomial.coeff p 0) h
      simp at this
    · simp; linarith

/-! ## Helpers for Prop B' -/

/-- A binomial relation `(y + 1)^N = y^z E` makes `y` algebraic over a field containing `E ≠ 0`. -/
theorem isAlg_of_rel (F : IntermediateField ℚ ℝ) {y E : ℝ} (hy : 0 < y) (hE : E ∈ F) (hE0 : E ≠ 0)
    {N : ℕ} (hN : 0 < N) (z : ℤ) (h : (y + 1) ^ N = y ^ z * E) : IsAlgebraic F y := by
  let e : F := ⟨E, hE⟩
  have he0 : e ≠ 0 := fun h0 => hE0 (congrArg Subtype.val h0)
  obtain ⟨w, rfl | rfl⟩ := Int.eq_nat_or_neg z
  · refine ⟨(Polynomial.X + 1) ^ N - Polynomial.C e * Polynomial.X ^ w, ?_, ?_⟩
    · intro h0
      have := congrArg (Polynomial.eval (-1)) h0
      simp [zero_pow hN.ne'] at this
      exact he0 this
    · simp [e, h, zpow_natCast]
      ring
  · refine ⟨Polynomial.X ^ w * (Polynomial.X + 1) ^ N - Polynomial.C e, ?_, ?_⟩
    · intro h0
      have := congrArg (Polynomial.eval (-1)) h0
      simp [zero_pow hN.ne'] at this
      exact he0 this
    · simp [e, h, zpow_neg, zpow_natCast]
      field_simp
      ring

/-- `θ = e^(1/e) < 2`. -/
theorem exp_exp_neg_one_lt_two : Real.exp (Real.exp (-1)) < 2 := by
  have h1 : Real.exp (-1) ≤ 1 / 2 := by
    have := Real.add_one_le_exp 1
    rw [Real.exp_neg]
    rw [div_eq_mul_inv, one_mul]
    exact inv_anti₀ (by norm_num) (by linarith)
  have h2 : Real.exp (1 / 2) < 2 := by
    have he : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_pos (1/2)]
  calc Real.exp (Real.exp (-1)) ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr h1
    _ < 2 := h2

theorem evalAt_nat_mem (K : IntermediateField ℚ ℝ) (r : ℝ) (p : MvPolynomial ℕ ℕ)
    (h : ∀ j ∈ p.vars, tau j r ∈ K) : evalAt p r ∈ K := by
  rw [evalAt, aeval_def, eval₂_eq]
  refine sum_mem fun d hd => mul_mem ?_ (prod_mem fun i hi => pow_mem (h i ?_) _)
  · simp only [eq_natCast]; exact natCast_mem K (p.coeff d)
  · exact (mem_vars_iff_mem_support i).2 ⟨d, hd, hi⟩

/-- The world `W` plus the levels `Y_1, ..., Y_j` (the worlds `U_j` of Section 14.4). -/
def levelWorldG (W : World) (j : ℕ) : World where
  L := W.L ∪ (Finset.Icc 1 j).image Y
  R := W.R
  L_pos := by
    intro l hl
    rcases Finset.mem_union.mp hl with h | h
    · exact W.L_pos l h
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
      exact Y_pos (Finset.mem_Icc.mp hi).1
  closed := by
    intro l hl i hi hi0
    rcases Finset.mem_union.mp hl with h | h
    · exact Finset.mem_union_left _ (W.closed l h i hi hi0)
    · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp h
      rw [Finset.mem_Icc] at hn
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      obtain ⟨-, hb, he⟩ := Y_succ_spec n'
      rw [hb, he] at hi
      simp only [vars_X, Finset.mem_union, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact absurd rfl hi0
      · rcases Nat.eq_zero_or_pos n' with h0 | h0
        · subst h0; exact absurd Y_zero hi0
        · exact Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨n', Finset.mem_Icc.mpr ⟨h0, by omega⟩, rfl⟩)
  X0_mem := W.X0_mem
  base_mem := by
    intro l hl
    rcases Finset.mem_union.mp hl with h | h
    · exact W.base_mem l h
    · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp h
      rw [Finset.mem_Icc] at hn
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      rw [(Y_succ_spec n').2.1]; exact W.X0_mem
  R_isBase := W.R_isBase
  R_vars := fun ρ hρ j hj hj0 => Finset.mem_union_left _ (W.R_vars ρ hρ j hj hj0)

/-- Prop B' (Proposition 14.22): at a crossing `r^(m(r)) = V_k(r) + 1` in `(1, θ)`, with `m` the chosen
atom of `G` and `k ≥ G(W_G) + 2`, `r` is transcendental and the world `W_0 = U_k + ρ*` has independent
exponents. -/
theorem propB' (hSC : SchanuelConjecture) {G m : NatFun} (hG : ¬ IsPure G) (hm : IsChosenAtom G m)
    {WG : World} (hWG : IsWorldOfG G WG) {k : ℕ} (hk : WG.G + 2 ≤ k) {r : ℝ}
    (hr : 1 < r) (hrθ : r < Real.exp (Real.exp (-1)))
    (hcross : value (input ^ m) r = value (V k) r + 1) :
    Transcendental ℚ r := by
  classical
  have hr0 : (0 : ℝ) < r := by linarith
  have hr2 : r < 2 := hrθ.trans exp_exp_neg_one_lt_two
  set U : ℕ → World := levelWorldG WG with hUdef
  have hU : ∀ j, IsLevelExtension WG (U j) j := fun j => ⟨rfl, rfl⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  set y := tau (Y (k' + 1)) r with hydef
  have hy0 : 0 < y := tau_pos _ hr0
  have hYk : Y (k' + 1) ∈ (U (k' + 1)).L :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k' + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, rfl⟩)
  have hcross' : r ^ value m r = y + 1 := by
    rw [value_pow _ _ hr0, value_input hr0, value_V_eq_tau hr0] at hcross; exact hcross
  set lam := Real.log (y + 1) with hlamdef
  have hlam : lam = value m r * Real.log r := by
    rw [hlamdef, ← hcross', Real.log_rpow hr0]
  have hexp_lam : Real.exp lam = y + 1 := Real.exp_log (by linarith)
  by_cases hmem : lam ∈ (U (k' + 1)).expSpan r
  · -- Case AD: the level step `Y_k` is algebraic, then Lemma TS
    have hL : (U (k' + 1)).L = insert (Y (k' + 1)) (U k').L := by
      have hI : Finset.Icc 1 (k' + 1) = insert (k' + 1) (Finset.Icc 1 k') := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      show WG.L ∪ (Finset.Icc 1 (k' + 1)).image Y = insert (Y (k' + 1)) (WG.L ∪ (Finset.Icc 1 k').image Y)
      rw [hI, Finset.image_insert, Finset.union_insert]
    have hstep := stepRel_index (A := U k') (B := U (k' + 1)) hL rfl (Y_succ_spec k').1 hr0
    refine (towerSkeleton hSC hr hr2 WG U hU hk ?_).1
    rw [Nat.add_sub_cancel]
    rw [hstep.expSpan_eq, Submodule.mem_span_insert] at hmem
    obtain ⟨a, s, hs, hls⟩ := hmem
    obtain ⟨n, hn, hns⟩ := exp_mul_mem_of_span ((U k').K r) _
      (by rintro _ ⟨w, hw, rfl⟩; exact (U k').exp_expVal_mem_K hr0 hw) hs
    set u := expVal r (Sum.inl (Y (k' + 1))) with hudef
    have hu : Real.exp u = y := exp_expVal_inl (Y_succ_spec k').1 hr0
    refine isAlg_of_rel _ hy0 (pow_mem hns a.den) (by positivity) (N := n * a.den)
      (Nat.mul_pos hn a.den_pos) (n * a.num) ?_
    have h1 : (y + 1) ^ (n * a.den) = Real.exp (((n * a.den : ℕ) : ℝ) * lam) := by
      rw [Real.exp_nat_mul, hexp_lam]
    have h2 : y ^ ((n : ℤ) * a.num) = Real.exp ((((n : ℤ) * a.num : ℤ) : ℝ) * u) := by
      rw [exp_int_mul', hu]
    have h3 : Real.exp (n * s) ^ a.den = Real.exp (a.den * (n * s)) := (Real.exp_nat_mul _ _).symm
    show (y + 1) ^ (n * a.den) = y ^ ((n : ℤ) * a.num) * Real.exp (n * s) ^ a.den
    rw [h1, h2, h3, ← Real.exp_add]
    congr 1
    rw [hls, Rat.smul_def]
    have : ((a.den : ℝ) * (a : ℝ)) = (a.num : ℝ) := by exact_mod_cast Rat.den_mul_eq_num a
    push_cast
    linear_combination ((n : ℝ) * u) * this
  · -- Case AI: `e(U_k) = 1`, so `U_k` is free
    set W := U (k' + 1)
    have hlogK : Real.log r ∈ W.K r := by
      have := W.genVal_mem_K (r := r) (v := Sum.inr (X 0)) (Or.inr ⟨X 0, W.X0_mem, rfl⟩)
      simpa [genVal, evalAt, tau_zero hr0] using this
    have hmK : value m r ∈ W.K r := by
      rw [value_eq_evalAt m hr0]
      obtain ⟨μ, hμ, hPm, hμ0⟩ := hm.1
      refine evalAt_nat_mem _ _ _ fun j hj => W.tau_mem_K fun hj0 => ?_
      rw [hPm, vars_monomial one_ne_zero] at hj
      have hjG : j ∈ (P G).vars := (mem_vars_iff_mem_support j).2 ⟨μ, hμ, hj⟩
      exact Finset.mem_union_left _ (hWG.1.1 j hjG hj0)
    have hsc := FTaux.sc_span hSC (insert lam (expVal r '' W.expIdx))
      ((W.expIdx_finite.image _).insert lam) (W.K r) (by
        rintro z (rfl | ⟨v, hv, rfl⟩)
        · refine ⟨?_, ?_⟩
          · rw [hlam]; exact mul_mem hmK hlogK
          · rw [hexp_lam]; exact add_mem (W.tau_mem_K fun _ => hYk) (one_mem _)
        · exact ⟨W.expVal_mem_K hv, W.exp_expVal_mem_K hr0 hv⟩)
    rw [rank_span_insert_not_mem _ _ hmem] at hsc
    have hle := W.trdeg_le_sN_succ hr
    rw [← W.rank_expSpan] at hle
    exact (W.free_of_trdeg hr (le_antisymm hle hsc)).transcendental

/-! ## Helpers for Theorem G: closed worlds, purity, atoms -/

/-- One step of the closure: `j ≠ 0` is a variable of the base or of the exponent of `l ≥ 1`. -/
def ChildIdx (l j : ℕ) : Prop := 1 ≤ l ∧ j ≠ 0 ∧ j ∈ (base l).vars ∪ (expo l).vars

theorem childIdx_lt {l j : ℕ} (h : ChildIdx l j) : j < l := by
  obtain ⟨hl, -, hj⟩ := h
  rcases Finset.mem_union.mp hj with hj | hj
  · exact vars_base_lt hl hj
  · exact vars_expo_lt hl hj

theorem reach_le {l j : ℕ} (h : Relation.ReflTransGen ChildIdx l j) : j ≤ l := by
  induction h with
  | refl => exact le_rfl
  | tail _ hc ih => exact (childIdx_lt hc).le.trans ih

/-- `j ≠ 0` is reachable from a non-zero index of `S`. -/
def Reach (S : Finset ℕ) (j : ℕ) : Prop :=
  j ≠ 0 ∧ ∃ l ∈ S, l ≠ 0 ∧ Relation.ReflTransGen ChildIdx l j

open Classical in
/-- The closure of a finite set of indices. -/
def closureL (S : Finset ℕ) : Finset ℕ := (Finset.range (S.sup id + 1)).filter (Reach S)

theorem mem_closureL {S : Finset ℕ} {j : ℕ} : j ∈ closureL S ↔ Reach S j := by
  classical
  unfold closureL
  rw [Finset.mem_filter, Finset.mem_range]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  obtain ⟨-, l, hl, -, hr⟩ := h
  have := Finset.le_sup (f := id) hl
  have := reach_le hr
  simp only [id] at *
  omega

/-- The closed world generated by `S`: `L` the closure of `S`, `R` made of `X_0` and the bases. -/
def closureWorld (S : Finset ℕ) : World where
  L := closureL S
  R := insert (X 0) ((closureL S).image base)
  L_pos := fun l hl => Nat.one_le_iff_ne_zero.mpr (mem_closureL.mp hl).1
  closed := by
    intro l hl j hj hj0
    obtain ⟨hl0, l', hl', hl'0, hr⟩ := mem_closureL.mp hl
    exact mem_closureL.mpr ⟨hj0, l', hl', hl'0, hr.tail ⟨Nat.one_le_iff_ne_zero.mpr hl0, hj0, hj⟩⟩
  X0_mem := Finset.mem_insert_self _ _
  base_mem := fun l hl => Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hl)
  R_isBase := by
    intro ρ hρ
    rcases Finset.mem_insert.mp hρ with rfl | hρ
    · exact Or.inl rfl
    · obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hρ
      exact isBase_base l
  R_vars := by
    intro ρ hρ j hj hj0
    rcases Finset.mem_insert.mp hρ with rfl | hρ
    · rw [vars_X, Finset.mem_singleton] at hj; exact absurd hj hj0
    · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hρ
      obtain ⟨hl0, l', hl', hl'0, hr⟩ := mem_closureL.mp hl
      exact mem_closureL.mpr ⟨hj0, l', hl', hl'0,
        hr.tail ⟨Nat.one_le_iff_ne_zero.mpr hl0, hj0, Finset.mem_union_left _ hj⟩⟩

theorem subset_closureL (S : Finset ℕ) {j : ℕ} (hj : j ∈ S) (hj0 : j ≠ 0) : j ∈ closureL S :=
  mem_closureL.mpr ⟨hj0, j, hj, hj0, Relation.ReflTransGen.refl⟩

theorem closureL_subset {S : Finset ℕ} {W : World} (h : ∀ j ∈ S, j ≠ 0 → j ∈ W.L) :
    closureL S ⊆ W.L := by
  intro j hj
  obtain ⟨-, l, hl, hl0, hr⟩ := mem_closureL.mp hj
  clear hj
  induction hr with
  | refl => exact h l hl hl0
  | tail _ hc ih => exact W.closed _ ih _ hc.2.2 hc.2.1

theorem closureL_reach {S : Finset ℕ} {j l : ℕ} (hj : j ∈ closureL S)
    (hr : Relation.ReflTransGen ChildIdx j l) : l ∈ closureL S := by
  obtain ⟨hj0, l0, hl0, hl00, hr0⟩ := mem_closureL.mp hj
  refine mem_closureL.mpr ⟨?_, l0, hl0, hl00, hr0.trans hr⟩
  rcases hr.cases_tail with rfl | ⟨k, -, hk⟩
  · exact hj0
  · exact hk.2.1

/-- Existence of the world `L(h)` of `h`. -/
theorem isWorldOf'_closureWorld (h : NatFun) :
    IsPure.IsWorldOf' h (closureWorld (P h).vars) :=
  ⟨fun j hj hj0 => subset_closureL _ hj hj0, fun _ hW' => closureL_subset hW'⟩

theorem IsWorldOf'_L {h : NatFun} {W : World} (hW : IsPure.IsWorldOf' h W) :
    W.L = closureL (P h).vars :=
  Finset.Subset.antisymm (hW.2 _ (isWorldOf'_closureWorld h).1) (closureL_subset hW.1)

/-- A pure base: `X_0` or a constant prime. -/
def PureBase (ρ : MvPolynomial ℕ ℤ) : Prop := ρ = X 0 ∨ ∃ p : ℕ, p.Prime ∧ ρ = C (p : ℤ)

theorem PureBase.vars {ρ : MvPolynomial ℕ ℤ} (h : PureBase ρ) {j : ℕ} (hj : j ∈ ρ.vars) : j = 0 := by
  rcases h with rfl | ⟨p, -, rfl⟩
  · rw [vars_X, Finset.mem_singleton] at hj; exact hj
  · rw [vars_C] at hj; simp at hj

theorem isPure_iff (h : NatFun) : IsPure h ↔ ∀ l ∈ closureL (P h).vars, PureBase (base l) := by
  constructor
  · intro hp l hl
    exact hp l ⟨_, isWorldOf'_closureWorld h, hl⟩
  · rintro hp l ⟨W, hW, hl⟩
    rw [IsWorldOf'_L hW] at hl
    exact hp l hl

theorem P_basis {b : NatFun} (hb : Natfunbasis.IsBasis b) : ∃ m : ℕ →₀ ℕ, P b = monomial m 1 :=
  Natfunbasis.NormalForm.nf_basis Natfunbasis.Main.faithfulNormalFormPackage.toNormalFormPackage hb

theorem basisSum_atom : ∀ s : Natfunbasis.BasisSum, s.Valid → ∀ μ ∈ (P s.value).support,
    ∃ b, P b = monomial μ 1 ∧ (s.value = b ∨ ∃ c, s.value = b + c)
  | .single b, hs, μ, hμ => by
    obtain ⟨m, hm⟩ := P_basis (b := b) hs
    have hμm : μ = m := by
      have : μ ∈ (P b).support := hμ
      rw [hm, support_monomial, if_neg one_ne_zero] at this
      exact Finset.mem_singleton.mp this
    exact ⟨b, hμm ▸ hm, Or.inl rfl⟩
  | .cons b rest, hs, μ, hμ => by
    have hv : (Natfunbasis.BasisSum.cons b rest).value = b + rest.value := rfl
    rw [hv, P_add] at hμ
    rcases Finset.mem_union.mp (support_add hμ) with h | h
    · obtain ⟨m, hm⟩ := P_basis (b := b) hs.1
      have hμm : μ = m := by
        rw [hm, support_monomial, if_neg one_ne_zero] at h
        exact Finset.mem_singleton.mp h
      exact ⟨b, hμm ▸ hm, Or.inr ⟨rest.value, hv⟩⟩
    · obtain ⟨b0, hb0, h0⟩ := basisSum_atom rest hs.2 μ h
      refine ⟨b0, hb0, Or.inr ?_⟩
      rcases h0 with h0 | ⟨c, hc⟩
      · exact ⟨b, by rw [hv, h0, add_comm]⟩
      · exact ⟨b + c, by rw [hv, hc, add_left_comm]⟩

/-- [MS] Thm 1.1: every monomial of `P(G)` is `P(a)` for a summand `a` of `G`. -/
theorem exists_atom (G : NatFun) {μ : ℕ →₀ ℕ} (hμ : μ ∈ (P G).support) :
    ∃ a, P a = monomial μ 1 ∧ (G = a ∨ ∃ c, G = a + c) := by
  obtain ⟨s, hs, rfl⟩ := Natfunbasis.exists_basisSum G
  exact basisSum_atom s hs μ hμ

theorem IsAtomOf.decomp {G a : NatFun} (ha : IsAtomOf G a) : G = a ∨ ∃ c, G = a + c := by
  obtain ⟨μ, hμ, hPa, -⟩ := ha
  obtain ⟨b, hPb, hG⟩ := exists_atom G hμ
  rwa [P_injective (hPb.trans hPa.symm)] at hG

/-- (M3): `x^a` is a sub-expression of `x^G` for an atom `a` of `G`. -/
theorem IsAtomOf.subExpr_pow {G a : NatFun} (ha : IsAtomOf G a) :
    SubExpr (input ^ a) (input ^ G) := by
  rcases ha.decomp with rfl | ⟨c, rfl⟩
  · exact SubExpr.refl _
  · rw [Natfunbasis.NaturalFunction.pow_add_function]
    exact SubExpr.mul _ _

theorem vars_P_atom {a : NatFun} {μ : ℕ →₀ ℕ} (h : P a = monomial μ 1) :
    (P a).vars = μ.support := by
  rw [h, vars_monomial one_ne_zero]

theorem mem_support_of_P_eq {a : NatFun} {μ : ℕ →₀ ℕ} (h : P a = monomial μ 1) :
    μ ∈ (P a).support := by
  rw [h, support_monomial, if_neg one_ne_zero]; exact Finset.mem_singleton_self _

/-- `G` is pure iff its atoms are (one direction). -/
theorem exists_nonpure_atom {G : NatFun} (hG : ¬ IsPure G) : ∃ a, IsAtomOf G a ∧ ¬ IsPure a := by
  rw [isPure_iff] at hG
  simp only [not_forall] at hG
  obtain ⟨l, hl, hnp⟩ := hG
  obtain ⟨hl0, l0, hl0m, hl00, hr⟩ := mem_closureL.mp hl
  obtain ⟨μ, hμ, hl0μ⟩ := (mem_vars_iff_mem_support l0).mp hl0m
  obtain ⟨a, hPa, -⟩ := exists_atom G hμ
  refine ⟨a, ⟨μ, hμ, hPa, ?_⟩, ?_⟩
  · rintro rfl; simp at hl0μ
  · rw [isPure_iff]
    intro hp
    refine hnp (hp l (mem_closureL.mpr ⟨hl0, l0, ?_, hl00, hr⟩))
    rw [vars_P_atom hPa]; exact hl0μ

/-- Existence of the chosen atom `m` of 1.2. -/
theorem exists_chosenAtom {G : NatFun} (hG : ¬ IsPure G) : ∃ m, IsChosenAtom G m := by
  classical
  set T := (P G).support.filter (fun μ => μ ≠ 0 ∧ ∃ a, P a = monomial μ 1 ∧ ¬ IsPure a) with hT
  obtain ⟨a0, ⟨μ0, hμ0, hPa0, hμ00⟩, hnp0⟩ := exists_nonpure_atom hG
  have hne : T.Nonempty := ⟨μ0, Finset.mem_filter.mpr ⟨hμ0, hμ00, a0, hPa0, hnp0⟩⟩
  obtain ⟨μ, hμT, hmax⟩ := Finset.exists_max_image T (fun μ : ℕ →₀ ℕ => μ.support.sup id) hne
  obtain ⟨hμ, hμ0', m, hPm, hnp⟩ := Finset.mem_filter.mp hμT
  refine ⟨m, ⟨μ, hμ, hPm, hμ0'⟩, hnp, ?_⟩
  rintro a ⟨ν, hν, hPa, hν0⟩ hnpa
  have := hmax ν (Finset.mem_filter.mpr ⟨hν, hν0, a, hPa, hnpa⟩)
  simpa [top, vars_P_atom hPa, vars_P_atom hPm] using this

/-! ## (M1) and the world `W_G` -/

theorem mem_vars_iff_degreeOf_pos' (p : MvPolynomial ℕ ℤ) (i : ℕ) :
    i ∈ p.vars ↔ 0 < degreeOf i p := by
  classical
  rw [degreeOf_eq_sup, mem_vars_iff_mem_support, Finset.lt_sup_iff]
  simp [Finsupp.mem_support_iff, Nat.pos_iff_ne_zero]

theorem vars_subset_of_dvdG {ρ p : MvPolynomial ℕ ℤ} (hp : p ≠ 0) (h : ρ ∣ p) : ρ.vars ⊆ p.vars := by
  obtain ⟨q, rfl⟩ := h
  have hρ : ρ ≠ 0 := by rintro rfl; simp at hp
  have hq : q ≠ 0 := by rintro rfl; simp at hp
  intro i hi
  rw [mem_vars_iff_degreeOf_pos'] at hi ⊢
  rw [degreeOf_mul_eq hρ hq]; omega

theorem expo_ne_zero (l : ℕ) : expo l ≠ 0 := by
  obtain ⟨ν, -, he⟩ := isExpMonomial_expo l
  rw [he]; exact (monomial_eq_zero).not.mpr one_ne_zero

/-- (M1): no index of `L(G)` is of m-type: `M = P(m)` divides no exponent `q_l`, `l ∈ L(G)`. -/
theorem chosenAtom_mFree {G m : NatFun} (hm : IsChosenAtom G m) {μ : ℕ →₀ ℕ}
    (hPm : P m = monomial μ 1) {l : ℕ} (hl : l ∈ closureL (P G).vars) :
    ¬ (monomial μ (1 : ℤ) ∣ expo l) := by
  intro hdvd
  obtain ⟨hl0, l0, hl0m, hl00, hr⟩ := mem_closureL.mp hl
  obtain ⟨ν, hν, hl0ν⟩ := (mem_vars_iff_mem_support l0).mp hl0m
  obtain ⟨m1, hPm1, -⟩ := exists_atom G hν
  have hl1 : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr hl0
  have hlm1 : l ∈ closureL (P m1).vars :=
    mem_closureL.mpr ⟨hl0, l0, by rw [vars_P_atom hPm1]; exact hl0ν, hl00, hr⟩
  have hμsub : ∀ j ∈ μ.support, j ∈ (expo l).vars := fun j hj =>
    vars_subset_of_dvdG (expo_ne_zero l) hdvd (by rw [vars_monomial one_ne_zero]; exact hj)
  have hsub : ∀ j ∈ closureL (P m).vars, j ∈ closureL (P m1).vars := by
    intro j hj
    obtain ⟨-, j0, hj0m, hj00, hjr⟩ := mem_closureL.mp hj
    rw [vars_P_atom hPm] at hj0m
    exact closureL_reach hlm1 (Relation.ReflTransGen.head
      ⟨hl1, hj00, Finset.mem_union_right _ (hμsub j0 hj0m)⟩ hjr)
  have hnp1 : ¬ IsPure m1 := by
    intro hp1
    apply hm.2.1
    rw [isPure_iff] at hp1 ⊢
    exact fun j hj => hp1 j (hsub j hj)
  have hν0 : ν ≠ 0 := by rintro rfl; simp at hl0ν
  have hle := hm.2.2 m1 ⟨ν, hν, hPm1, hν0⟩ hnp1
  have h1 : top m < l := by
    unfold top
    rw [vars_P_atom hPm]
    exact (Finset.sup_lt_iff (by simpa using Nat.pos_of_ne_zero hl0)).mpr
      fun j hj => vars_expo_lt hl1 (hμsub j hj)
  have h2 : l ≤ top m1 := by
    unfold top
    rw [vars_P_atom hPm1]
    exact (reach_le hr).trans (Finset.le_sup (f := id) hl0ν)
  omega

theorem eq_or_eq_neg_of_associatedG {ρ π : MvPolynomial ℕ ℤ} (h : Associated ρ π) :
    ρ = π ∨ ρ = -π := by
  obtain ⟨u, hu⟩ := h
  have hu1 : (u : MvPolynomial ℕ ℤ) * ((u⁻¹ : (MvPolynomial ℕ ℤ)ˣ) : MvPolynomial ℕ ℤ) = 1 :=
    Units.mul_inv u
  have hu0 : (u : MvPolynomial ℕ ℤ) ≠ 0 := u.ne_zero
  have hv0 : ((u⁻¹ : (MvPolynomial ℕ ℤ)ˣ) : MvPolynomial ℕ ℤ) ≠ 0 := (u⁻¹).ne_zero
  have htd := congrArg totalDegree hu1
  rw [totalDegree_mul_of_isDomain hu0 hv0, totalDegree_one] at htd
  have h0 : (u : MvPolynomial ℕ ℤ).totalDegree = 0 := by omega
  have h0' : ((u⁻¹ : (MvPolynomial ℕ ℤ)ˣ) : MvPolynomial ℕ ℤ).totalDegree = 0 := by omega
  rw [totalDegree_eq_zero_iff_eq_C] at h0 h0'
  rw [h0, h0', ← C_mul] at hu1
  have hc : coeff 0 (u : MvPolynomial ℕ ℤ) *
      coeff 0 ((u⁻¹ : (MvPolynomial ℕ ℤ)ˣ) : MvPolynomial ℕ ℤ) = 1 := by
    have := congrArg (coeff 0) hu1
    rw [coeff_C, if_pos rfl, coeff_one, if_pos rfl] at this
    exact this
  rcases Int.isUnit_iff.mp (IsUnit.of_mul_eq_one _ hc) with hw | hw
  · left; rw [← hu, h0, hw, C_1, mul_one]
  · right; rw [← hu, h0, hw, map_neg, C_1, mul_neg_one, neg_neg]

theorem map_P_ne_zeroG (h : NatFun) : map (Nat.castRingHom ℤ) (P h) ≠ 0 := by
  intro h0
  apply P_ne_zero h
  apply map_injective (Nat.castRingHom ℤ) (by intro a b h; simpa using h)
  rw [h0, map_zero]

open Classical in
/-- The bases in `A` dividing `P(h)`: a finite set (they are `±` the prime factors). -/
def factorBases (h : NatFun) : Finset (MvPolynomial ℕ ℤ) :=
  let F := (UniqueFactorizationMonoid.factors (map (Nat.castRingHom ℤ) (P h))).toFinset
  (F ∪ F.image Neg.neg).filter (fun ρ => InA ρ ∧ ρ ∣ map (Nat.castRingHom ℤ) (P h))

theorem mem_factorBases {h : NatFun} {ρ : MvPolynomial ℕ ℤ} :
    ρ ∈ factorBases h ↔ InA ρ ∧ ρ ∣ map (Nat.castRingHom ℤ) (P h) := by
  classical
  unfold factorBases
  simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image, Multiset.mem_toFinset]
  refine ⟨fun h => h.2, fun hρ => ⟨?_, hρ⟩⟩
  obtain ⟨q, hq, hass⟩ :=
    UniqueFactorizationMonoid.exists_mem_factors_of_dvd (map_P_ne_zeroG h) hρ.1.2.1 hρ.2
  rcases eq_or_eq_neg_of_associatedG hass with rfl | rfl
  · exact Or.inl hq
  · exact Or.inr ⟨q, hq, rfl⟩

/-- The world `W_G` (Section 14.1.5). -/
def worldG (h : NatFun) : World where
  L := closureL (P h).vars
  R := insert (X 0) ((closureL (P h).vars).image base ∪ factorBases h)
  L_pos := fun l hl => Nat.one_le_iff_ne_zero.mpr (mem_closureL.mp hl).1
  closed := by
    intro l hl j hj hj0
    obtain ⟨hl0, l', hl', hl'0, hr⟩ := mem_closureL.mp hl
    exact mem_closureL.mpr ⟨hj0, l', hl', hl'0, hr.tail ⟨Nat.one_le_iff_ne_zero.mpr hl0, hj0, hj⟩⟩
  X0_mem := Finset.mem_insert_self _ _
  base_mem := fun l hl => Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hl))
  R_isBase := by
    intro ρ hρ
    rcases Finset.mem_insert.mp hρ with rfl | hρ
    · exact Or.inl rfl
    · rcases Finset.mem_union.mp hρ with hρ | hρ
      · obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hρ
        exact isBase_base l
      · exact Or.inr (mem_factorBases.mp hρ).1
  R_vars := by
    intro ρ hρ j hj hj0
    rcases Finset.mem_insert.mp hρ with rfl | hρ
    · rw [vars_X, Finset.mem_singleton] at hj; exact absurd hj hj0
    · rcases Finset.mem_union.mp hρ with hρ | hρ
      · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hρ
        obtain ⟨hl0, l', hl', hl'0, hr⟩ := mem_closureL.mp hl
        exact mem_closureL.mpr ⟨hj0, l', hl', hl'0,
          hr.tail ⟨Nat.one_le_iff_ne_zero.mpr hl0, hj0, Finset.mem_union_left _ hj⟩⟩
      · have := vars_subset_of_dvdG (map_P_ne_zeroG h) (mem_factorBases.mp hρ).2 hj
        rw [vars_map_of_injective _ (by intro a b h; simpa using h)] at this
        exact subset_closureL _ this hj0

/-- Existence of the world `W_G`. -/
theorem isWorldOfG_worldG (h : NatFun) : IsWorldOfG h (worldG h) := by
  refine ⟨⟨fun j hj hj0 => subset_closureL _ hj hj0, fun _ hW' => closureL_subset hW'⟩, fun ρ => ?_⟩
  show ρ ∈ insert (X 0) ((closureL (P h).vars).image base ∪ factorBases h) ↔ _
  rw [Finset.mem_insert, Finset.mem_union, Finset.mem_image, mem_factorBases]
  rfl

/-! ## Lemma 1.1: purity through `+`, `·`, `^` -/

theorem isPure_of_vars {h a b : NatFun} (ha : IsPure a) (hb : IsPure b)
    (hv : ∀ j ∈ (P h).vars, j ≠ 0 → j ∈ (P a).vars ∨ j ∈ (P b).vars) : IsPure h := by
  rw [isPure_iff] at ha hb ⊢
  intro l hl
  obtain ⟨hl0, l0, hl0m, hl00, hr⟩ := mem_closureL.mp hl
  rcases hv l0 hl0m hl00 with h | h
  · exact ha l (mem_closureL.mpr ⟨hl0, l0, h, hl00, hr⟩)
  · exact hb l (mem_closureL.mpr ⟨hl0, l0, h, hl00, hr⟩)

theorem isPure_add {a b : NatFun} (ha : IsPure a) (hb : IsPure b) : IsPure (a + b) :=
  isPure_of_vars ha hb fun j hj _ => by
    classical
    rw [P_add] at hj
    exact Finset.mem_union.mp (vars_add_subset _ _ hj)

theorem isPure_mul {a b : NatFun} (ha : IsPure a) (hb : IsPure b) : IsPure (a * b) :=
  isPure_of_vars ha hb fun j hj _ => by
    classical
    rw [P_mul] at hj
    exact Finset.mem_union.mp (vars_mul _ _ hj)

theorem isPure_one : IsPure 1 := by
  rw [isPure_iff, P_one]
  intro l hl
  obtain ⟨-, l0, hl0, -, -⟩ := mem_closureL.mp hl
  simp at hl0

theorem isPure_input : IsPure input := by
  rw [isPure_iff, P_input]
  intro l hl
  obtain ⟨-, l0, hl0, hl00, -⟩ := mem_closureL.mp hl
  rw [vars_X, Finset.mem_singleton] at hl0
  exact absurd hl0 hl00

theorem mem_vars_multiset_prod {M : Multiset (MvPolynomial ℕ ℕ)} {j : ℕ} (h : j ∈ M.prod.vars) :
    ∃ p ∈ M, j ∈ p.vars := by
  classical
  induction M using Multiset.induction_on with
  | empty => simp at h
  | cons a M ih =>
    rw [Multiset.prod_cons] at h
    rcases Finset.mem_union.mp (vars_mul _ _ h) with h | h
    · exact ⟨a, Multiset.mem_cons_self _ _, h⟩
    · obtain ⟨p, hp, hj⟩ := ih h
      exact ⟨p, Multiset.mem_cons_of_mem hp, hj⟩

/-- The variables of `Pow(A, B)`: those of `A` and the new indices `λ(π, d)`. -/
theorem vars_Pow {A B : MvPolynomial ℕ ℕ} {j : ℕ} (h : j ∈ (Pow A B).vars) :
    j ∈ A.vars ∨ ∃ π ∈ UniqueFactorizationMonoid.factors (map (algebraMap ℕ ℤ) A),
      ∃ d ∈ B.support.erase 0, j = lam π d := by
  classical
  unfold Pow at h
  rcases Finset.mem_union.mp (vars_mul _ _ h) with h | h
  · exact Or.inl (vars_pow _ _ h)
  · right
    obtain ⟨p, hp, hj⟩ := mem_vars_multiset_prod h
    obtain ⟨π, hπ, rfl⟩ := Multiset.mem_map.mp hp
    refine ⟨π, hπ, ?_⟩
    have := vars_prod _ hj
    obtain ⟨d, hd, hj⟩ := Finset.mem_biUnion.mp this
    refine ⟨d, hd, ?_⟩
    have := vars_pow _ _ hj
    rw [vars_X, Finset.mem_singleton] at this
    exact this

theorem lam_spec_var {π : MvPolynomial ℕ ℤ} {m : ℕ} (hm : 1 ≤ m) (h : normSign π = X m)
    (d : ℕ →₀ ℕ) :
    1 ≤ lam π d ∧ base (lam π d) = base m ∧ expo (lam π d) = expo m * monomial d 1 := by
  have hex : ∃ m, 1 ≤ m ∧ normSign π = X m := ⟨m, hm, h⟩
  unfold lam
  rw [dif_pos hex]
  have hc := Classical.choose_spec hex
  have : Classical.choose hex = m := X_injective (hc.2.symm.trans h)
  rw [this]
  exact idx_spec (isBase_base m) (isExpMonomial_expo_mul m d)

theorem lam_spec_else {A : MvPolynomial ℕ ℕ} (hA : A ≠ 0) {π : MvPolynomial ℕ ℤ}
    (hπ : π ∈ UniqueFactorizationMonoid.factors (map (algebraMap ℕ ℤ) A))
    (h : ¬ ∃ m, 1 ≤ m ∧ normSign π = X m) {d : ℕ →₀ ℕ} (hd : d ≠ 0) :
    1 ≤ lam π d ∧ base (lam π d) = normSign π ∧ expo (lam π d) = monomial d 1 := by
  obtain ⟨hirr, hpos⟩ := factor_props hA hπ
  unfold lam
  rw [dif_neg h]
  have hμ : IsExpMonomial (monomial d (1 : ℤ)) := ⟨d, hd, rfl⟩
  refine idx_spec ?_ hμ
  by_cases h0 : normSign π = X 0
  · exact Or.inl h0
  · refine Or.inr ⟨hpos, hirr, fun h1 ↦ hirr.not_isUnit (h1 ▸ isUnit_one), fun i hi ↦ ?_⟩
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact h0 hi
    · exact h ⟨i, hi0, hi⟩

theorem mem_vars_of_X_dvd {p : MvPolynomial ℕ ℤ} (hp : p ≠ 0) {n : ℕ} (h : X n ∣ p) : n ∈ p.vars := by
  classical
  obtain ⟨q, rfl⟩ := h
  obtain ⟨μ, hμ⟩ := support_nonempty.mpr hp
  refine (mem_vars_iff_mem_support n).2 ⟨μ, hμ, ?_⟩
  rw [mem_support_iff, coeff_X_mul'] at hμ
  by_contra hn
  exact hμ (if_neg hn)

theorem normSign_dvdG (π : MvPolynomial ℕ ℤ) : normSign π ∣ π := by
  unfold normSign; split_ifs
  · exact dvd_rfl
  · exact (neg_dvd).mpr dvd_rfl

theorem normSign_X (n : ℕ) : normSign (X n : MvPolynomial ℕ ℤ) = X n := by
  unfold normSign
  rw [if_pos]
  intro a ha
  simpa using ha n

theorem normSign_neg_X (n : ℕ) : normSign (-X n : MvPolynomial ℕ ℤ) = X n := by
  unfold normSign
  rw [if_neg, neg_neg]
  intro h
  have := h (fun _ => 1) (fun _ => one_pos)
  simp at this
  linarith

theorem normSign_of_dvd_X {π : MvPolynomial ℕ ℤ} (hπ : Prime π) {n : ℕ} (h : π ∣ X n) :
    normSign π = X n := by
  obtain ⟨q, hq⟩ := h
  have hπ0 : π ≠ 0 := hπ.ne_zero
  have hq0 : q ≠ 0 := by rintro rfl; rw [mul_zero] at hq; exact X_ne_zero n hq
  have htd := congrArg totalDegree hq
  rw [totalDegree_mul_of_isDomain hπ0 hq0, totalDegree_X] at htd
  have hc := congrArg (coeff (Finsupp.single n 1)) hq
  rw [coeff_X, if_pos rfl] at hc
  rcases Nat.eq_zero_or_pos π.totalDegree with h0 | h0
  · exfalso
    rw [totalDegree_eq_zero_iff_eq_C] at h0
    rw [h0, coeff_C_mul] at hc
    apply hπ.not_unit
    rw [h0]
    exact (IsUnit.of_mul_eq_one _ hc.symm).map C
  · have hq0' : q.totalDegree = 0 := by omega
    rw [totalDegree_eq_zero_iff_eq_C] at hq0'
    rw [hq0', mul_comm, coeff_C_mul] at hc
    have hu : IsUnit (coeff 0 q) := IsUnit.of_mul_eq_one _ hc.symm
    rcases Int.isUnit_iff.mp hu with hw | hw
    · rw [hq0', hw, C_1, mul_one] at hq
      rw [← hq]; exact normSign_X n
    · have : π = -X n := by
        rw [hq0', hw, map_neg, C_1, mul_neg_one] at hq
        rw [hq, neg_neg]
      rw [this]; exact normSign_neg_X n

theorem normSign_C_prime {w : ℤ} (hw : Prime w) : ∃ p : ℕ, p.Prime ∧ normSign (C w) = C (p : ℤ) := by
  refine ⟨w.natAbs, Int.prime_iff_natAbs_prime.mp hw, ?_⟩
  unfold normSign
  rcases lt_trichotomy w 0 with h | h | h
  · rw [if_neg]
    · rw [← map_neg]; congr 1; omega
    · intro hp
      have := hp (fun _ => 1) (fun _ => one_pos)
      simp at this
      have : (w : ℝ) < 0 := by exact_mod_cast h
      linarith
  · exact absurd (h ▸ hw) not_prime_zero
  · rw [if_pos]
    · congr 1; omega
    · intro a ha
      simp
      exact_mod_cast h

theorem normSign_of_dvd_C {π : MvPolynomial ℕ ℤ} (hπ : Prime π) {z : ℤ} (hz : z ≠ 0) (h : π ∣ C z) :
    ∃ p : ℕ, p.Prime ∧ normSign π = C (p : ℤ) := by
  obtain ⟨q, hq⟩ := h
  have hπ0 : π ≠ 0 := hπ.ne_zero
  have hq0 : q ≠ 0 := by rintro rfl; rw [mul_zero] at hq; exact hz (C_eq_zero.mp hq)
  have htd := congrArg totalDegree hq
  rw [totalDegree_mul_of_isDomain hπ0 hq0, totalDegree_C] at htd
  have h0 : π.totalDegree = 0 := by omega
  rw [totalDegree_eq_zero_iff_eq_C] at h0
  rw [h0] at hπ ⊢
  exact normSign_C_prime ((MvPolynomial.prime_C_iff ℕ).mp hπ)

/-- A factor `π` whose normalisation is a variable or a constant prime. -/
def GoodFactor (π : MvPolynomial ℕ ℤ) : Prop :=
  (∃ n, normSign π = X n) ∨ ∃ p : ℕ, p.Prime ∧ normSign π = C (p : ℤ)

/-- The factors of a monomial `c X^μ` are good. -/
theorem goodFactor_of_monomial {μ : ℕ →₀ ℕ} {c : ℕ} (hc : c ≠ 0) {π : MvPolynomial ℕ ℤ}
    (hπ : π ∈ UniqueFactorizationMonoid.factors (map (algebraMap ℕ ℤ) (monomial μ c))) :
    GoodFactor π := by
  classical
  have hprime := UniqueFactorizationMonoid.prime_of_factor π hπ
  have hdvd := UniqueFactorizationMonoid.dvd_of_mem_factors hπ
  rw [map_monomial, monomial_eq] at hdvd
  rcases hprime.dvd_or_dvd hdvd with h | h
  · exact Or.inr (normSign_of_dvd_C hprime (by simpa using hc) h)
  · rw [Finsupp.prod] at h
    obtain ⟨n, -, hn⟩ := (hprime.dvd_finsetProd_iff _).mp h
    exact Or.inl ⟨n, normSign_of_dvd_X hprime (hprime.dvd_of_dvd_pow hn)⟩

/-- Analysis of a new index `λ(π, d)` of `Pow` for a good factor `π`. -/
theorem lam_good {A : MvPolynomial ℕ ℕ} (hA : A ≠ 0) {π : MvPolynomial ℕ ℤ}
    (hπ : π ∈ UniqueFactorizationMonoid.factors (map (algebraMap ℕ ℤ) A)) (hg : GoodFactor π)
    (hpA : ∀ l ∈ closureL A.vars, PureBase (base l)) {d : ℕ →₀ ℕ} (hd : d ≠ 0) :
    PureBase (base (lam π d)) ∧
      ∀ j, ChildIdx (lam π d) j → j ∈ closureL A.vars ∨ j ∈ d.support := by
  classical
  by_cases hex : ∃ m, 1 ≤ m ∧ normSign π = X m
  · obtain ⟨m, hm, hX⟩ := hex
    obtain ⟨-, hb, he⟩ := lam_spec_var hm hX d
    have hmA : m ∈ closureL A.vars := by
      have hA' : map (algebraMap ℕ ℤ) A ≠ 0 := by
        intro h; apply hA; apply map_injective (algebraMap ℕ ℤ) (by intro a b h; simpa using h)
        rw [h, map_zero]
      have hdvd : X m ∣ map (algebraMap ℕ ℤ) A :=
        hX ▸ (normSign_dvdG π).trans (UniqueFactorizationMonoid.dvd_of_mem_factors hπ)
      have := mem_vars_of_X_dvd hA' hdvd
      rw [vars_map_of_injective _ (by intro a b h; simpa using h)] at this
      exact mem_closureL.mpr ⟨by omega, m, this, by omega, Relation.ReflTransGen.refl⟩
    refine ⟨hb ▸ hpA m hmA, fun j hj => ?_⟩
    obtain ⟨-, hj0, hjv⟩ := hj
    rw [hb, he] at hjv
    rcases Finset.mem_union.mp hjv with hjv | hjv
    · exact Or.inl (closureL_reach hmA (Relation.ReflTransGen.single
        ⟨hm, hj0, Finset.mem_union_left _ hjv⟩))
    · rcases Finset.mem_union.mp (vars_mul _ _ hjv) with hjv | hjv
      · exact Or.inl (closureL_reach hmA (Relation.ReflTransGen.single
          ⟨hm, hj0, Finset.mem_union_right _ hjv⟩))
      · rw [vars_monomial one_ne_zero] at hjv
        exact Or.inr hjv
  · obtain ⟨-, hb, he⟩ := lam_spec_else hA hπ hex hd
    have hpb : PureBase (normSign π) := by
      rcases hg with ⟨n, hn⟩ | ⟨p, hp, hpc⟩
      · rcases Nat.eq_zero_or_pos n with rfl | hn0
        · exact Or.inl hn
        · exact absurd ⟨n, hn0, hn⟩ hex
      · exact Or.inr ⟨p, hp, hpc⟩
    refine ⟨hb ▸ hpb, fun j hj => ?_⟩
    obtain ⟨-, hj0, hjv⟩ := hj
    rw [hb, he] at hjv
    rcases Finset.mem_union.mp hjv with hjv | hjv
    · exact absurd (hpb.vars hjv) hj0
    · rw [vars_monomial one_ne_zero] at hjv
      exact Or.inr hjv

/-- `a^b` is pure when `a`, `b` are pure and the factors of `P(a)` met by `Pow` are good. -/
theorem isPure_pow {a b : NatFun} (ha : IsPure a) (hb : IsPure b)
    (hgood : ∀ π ∈ UniqueFactorizationMonoid.factors (map (algebraMap ℕ ℤ) (P a)),
      ∀ d ∈ (P b).support.erase 0, GoodFactor π) : IsPure (a ^ b) := by
  have hpA := (isPure_iff a).mp ha
  have hpB := (isPure_iff b).mp hb
  rw [isPure_iff]
  intro l hl
  obtain ⟨hl0, l0, hl0m, hl00, hr⟩ := mem_closureL.mp hl
  rw [P_pow] at hl0m
  rcases vars_Pow hl0m with hA | ⟨π, hπ, d, hd, rfl⟩
  · exact hpA l (mem_closureL.mpr ⟨hl0, l0, hA, hl00, hr⟩)
  · have hd0 : d ≠ 0 := Finset.ne_of_mem_erase hd
    have hdB : d ∈ (P b).support := Finset.mem_of_mem_erase hd
    obtain ⟨hpure, hch⟩ := lam_good (P_ne_zero a) hπ (hgood π hπ d hd) hpA hd0
    rcases hr.cases_head with h | ⟨j, hj, hjr⟩
    · rw [← h]; exact hpure
    · rcases hch j hj with hjA | hjd
      · exact hpA l (closureL_reach hjA hjr)
      · have hjB : j ∈ closureL (P b).vars :=
          subset_closureL _ ((mem_vars_iff_mem_support j).2 ⟨d, hdB, hjd⟩) hj.2.1
        exact hpB l (closureL_reach hjB hjr)

theorem eq_monomial_of_support {p : MvPolynomial ℕ ℕ} {μ : ℕ →₀ ℕ} (h : ∀ ν ∈ p.support, ν = μ) :
    p = monomial μ (coeff μ p) := by
  classical
  ext ν
  rw [coeff_monomial]
  split_ifs with hν
  · rw [hν]
  · by_contra hne
    exact hν (h ν (mem_support_iff.mpr hne)).symm

/-- The power case of Lemma 1.1: if `a`, `b` are pure and `a^b` is not, then `P(a)` has two monomials and
`P(b)` a non-constant monomial. -/
theorem pow_nonpure_cases {a b : NatFun} (ha : IsPure a) (hb : IsPure b) (h : ¬ IsPure (a ^ b)) :
    (∃ μ₁ ∈ (P a).support, ∃ μ₂ ∈ (P a).support, μ₁ ≠ μ₂) ∧ ∃ d ∈ (P b).support, d ≠ 0 := by
  have hex : ∃ π ∈ UniqueFactorizationMonoid.factors (map (algebraMap ℕ ℤ) (P a)),
      ∃ d ∈ (P b).support.erase 0, ¬ GoodFactor π := by
    by_contra hne
    simp only [not_exists, not_and, not_not] at hne
    exact h (isPure_pow ha hb hne)
  obtain ⟨π, hπ, d, hd, hng⟩ := hex
  refine ⟨?_, d, Finset.mem_of_mem_erase hd, Finset.ne_of_mem_erase hd⟩
  by_contra hone
  simp only [not_exists, not_and, not_not] at hone
  obtain ⟨μ, hμ⟩ := support_nonempty.mpr (P_ne_zero a)
  have hPa := eq_monomial_of_support (fun ν hν => hone ν hν μ hμ)
  rw [hPa] at hπ
  exact hng (goodFactor_of_monomial (mem_support_iff.mp hμ) hπ)

/-! ## Lemma 1.1: values at `θ` -/

theorem not_isConstFun_of_support {f : NatFun} {d : ℕ →₀ ℕ} (hd : d ∈ (P f).support) (hd0 : d ≠ 0) :
    ¬ IsConstFun f := by
  rintro ⟨c, hc⟩
  have : P f = C c := eq_of_evalAt_eq fun s hs => by
    rw [← value_eq_evalAt f hs, hc s hs]; simp [evalAt]
  rw [this, mem_support_iff, coeff_C, if_neg (Ne.symm hd0)] at hd
  exact hd rfl

theorem value_ge_of_two_monomials {a : NatFun} {μ₁ μ₂ : ℕ →₀ ℕ} (h1 : μ₁ ∈ (P a).support)
    (h2 : μ₂ ∈ (P a).support) (hne : μ₁ ≠ μ₂) {r : ℝ} (hr : 0 < r) :
    ∃ a₁ a₂, P a₁ = monomial μ₁ 1 ∧ P a₂ = monomial μ₂ 1 ∧ value a₁ r + value a₂ r ≤ value a r := by
  obtain ⟨a₁, hP1, hd⟩ := exists_atom a h1
  rcases hd with rfl | ⟨c, rfl⟩
  · exfalso
    rw [hP1, support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at h2
    exact hne h2.symm
  · have h2c : μ₂ ∈ (P c).support := by
      rw [P_add, mem_support_iff, coeff_add, hP1, coeff_monomial, if_neg hne, zero_add] at h2
      exact mem_support_iff.mpr h2
    obtain ⟨a₂, hP2, hd2⟩ := exists_atom c h2c
    refine ⟨a₁, a₂, hP1, hP2, ?_⟩
    rw [value_add _ _ hr]
    rcases hd2 with rfl | ⟨c', rfl⟩
    · exact le_rfl
    · rw [value_add _ _ hr]; linarith [value_pos c' hr]

/-- A sum of two different atoms is `≥ r + 1` at `r > 1`. -/
theorem value_ge_add_one {a : NatFun} {μ₁ μ₂ : ℕ →₀ ℕ} (h1 : μ₁ ∈ (P a).support)
    (h2 : μ₂ ∈ (P a).support) (hne : μ₁ ≠ μ₂) {r : ℝ} (hr : 1 < r) : r + 1 ≤ value a r := by
  obtain ⟨a₁, a₂, hP1, hP2, hle⟩ := value_ge_of_two_monomials h1 h2 hne (by linarith : (0:ℝ) < r)
  by_cases hμ1 : μ₁ = 0
  · have hμ2 : μ₂ ≠ 0 := fun h => hne (hμ1.trans h.symm)
    have := (tri a₂ hr).le_of_not_const hr (not_isConstFun_of_support (mem_support_of_P_eq hP2) hμ2)
    have := (tri a₁ hr).one_le hr
    linarith
  · have := (tri a₁ hr).le_of_not_const hr (not_isConstFun_of_support (mem_support_of_P_eq hP1) hμ1)
    have := (tri a₂ hr).one_le hr
    linarith

theorem one_lt_theta : 1 < Real.exp (Real.exp (-1)) := Real.one_lt_exp_iff.mpr (Real.exp_pos _)

/-- `θ^s ≥ s`. -/
theorem le_theta_rpow (s : ℝ) : s ≤ Real.exp (Real.exp (-1)) ^ s := by
  rw [← Real.exp_mul]
  have h := Real.add_one_le_exp (Real.exp (-1) * s - 1)
  have he : Real.exp (Real.exp (-1) * s) = Real.exp 1 * Real.exp (Real.exp (-1) * s - 1) := by
    rw [← Real.exp_add]; ring_nf
  have hee : Real.exp 1 * (Real.exp (-1) * s) = s := by
    rw [← mul_assoc, ← Real.exp_add]; norm_num
  rw [he]
  have hpos := Real.exp_pos 1
  nlinarith [mul_le_mul_of_nonneg_left h hpos.le]

/-- Lemma 1.1: a non-pure `h` has `h(θ) ≥ (θ+1)^θ`. -/
theorem lemma11 (h : NatFun) (hh : ¬ IsPure h) :
    (Real.exp (Real.exp (-1)) + 1) ^ Real.exp (Real.exp (-1)) ≤ value h (Real.exp (Real.exp (-1))) := by
  have hθ : 1 < Real.exp (Real.exp (-1)) := one_lt_theta
  have hθ0 : 0 < Real.exp (Real.exp (-1)) := by linarith
  rw [← Natfunbasis.NormalForm.ofExpr_representative h] at hh ⊢
  generalize Natfunbasis.NormalForm.representative h = e at hh ⊢
  revert hh
  induction e with
  | one => intro hh; exact absurd isPure_one hh
  | var x => intro hh; exact absurd isPure_input hh
  | add a b iha ihb =>
    intro hh
    rw [Natfunbasis.NaturalFunction.ofExpr_add] at hh ⊢
    rw [value_add _ _ hθ0]
    by_cases ha : IsPure (Natfunbasis.NaturalFunction.ofExpr a)
    · by_cases hb : IsPure (Natfunbasis.NaturalFunction.ofExpr b)
      · exact absurd (isPure_add ha hb) hh
      · linarith [ihb hb, value_pos (Natfunbasis.NaturalFunction.ofExpr a) hθ0]
    · linarith [iha ha, value_pos (Natfunbasis.NaturalFunction.ofExpr b) hθ0]
  | mul a b iha ihb =>
    intro hh
    rw [Natfunbasis.NaturalFunction.ofExpr_mul] at hh ⊢
    rw [value_mul _ _ hθ0]
    have h1 := (tri (Natfunbasis.NaturalFunction.ofExpr a) hθ).one_le hθ
    have h2 := (tri (Natfunbasis.NaturalFunction.ofExpr b) hθ).one_le hθ
    by_cases ha : IsPure (Natfunbasis.NaturalFunction.ofExpr a)
    · by_cases hb : IsPure (Natfunbasis.NaturalFunction.ofExpr b)
      · exact absurd (isPure_mul ha hb) hh
      · have := ihb hb; nlinarith
    · have := iha ha; nlinarith
  | pow a b iha ihb =>
    intro hh
    rw [Natfunbasis.NaturalFunction.ofExpr_pow] at hh ⊢
    rw [value_pow _ _ hθ0]
    set A := Natfunbasis.NaturalFunction.ofExpr a
    set B := Natfunbasis.NaturalFunction.ofExpr b
    have h1 := (tri A hθ).one_le hθ
    have h2 := (tri B hθ).one_le hθ
    by_cases ha : IsPure A
    · by_cases hb : IsPure B
      · obtain ⟨⟨μ₁, h1', μ₂, h2', hne⟩, d, hd, hd0⟩ := pow_nonpure_cases ha hb hh
        have hA := value_ge_add_one h1' h2' hne hθ
        have hB := (tri B hθ).le_of_not_const hθ (not_isConstFun_of_support hd hd0)
        calc (Real.exp (Real.exp (-1)) + 1) ^ Real.exp (Real.exp (-1))
            ≤ (Real.exp (Real.exp (-1)) + 1) ^ value B (Real.exp (Real.exp (-1))) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) hB
          _ ≤ value A (Real.exp (Real.exp (-1))) ^ value B (Real.exp (Real.exp (-1))) :=
              Real.rpow_le_rpow (by linarith) hA (by linarith)
      · have hA1 : A ≠ 1 := by
          intro hA1
          apply hh
          rw [hA1, Natfunbasis.NaturalFunction.one_pow_function]
          exact isPure_one
        have hAθ : Real.exp (Real.exp (-1)) ≤ value A (Real.exp (Real.exp (-1))) := by
          have := le_value_of_ne_one hA1 hθ
          rwa [min_eq_right exp_exp_neg_one_lt_two.le] at this
        calc _ ≤ value B (Real.exp (Real.exp (-1))) := ihb hb
          _ ≤ Real.exp (Real.exp (-1)) ^ value B (Real.exp (Real.exp (-1))) := le_theta_rpow _
          _ ≤ value A (Real.exp (Real.exp (-1))) ^ value B (Real.exp (Real.exp (-1))) :=
              Real.rpow_le_rpow hθ0.le hAθ (by linarith)
    · calc _ ≤ value A (Real.exp (Real.exp (-1))) := iha ha
        _ = value A (Real.exp (Real.exp (-1))) ^ (1:ℝ) := (Real.rpow_one _).symm
        _ ≤ value A (Real.exp (Real.exp (-1))) ^ value B (Real.exp (Real.exp (-1))) :=
            Real.rpow_le_rpow_of_exponent_le h1 h2

/-! ## Lemma 1.1: numerics -/

theorem theta_ge : (1.443 : ℝ) ≤ Real.exp (Real.exp (-1)) := by
  have hx : (0.36787944 : ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg]
    have := Real.exp_one_lt_d9
    rw [le_inv_comm₀ (by norm_num) (Real.exp_pos 1)]
    have : (1 / 0.36787944 : ℝ) > 2.7182818286 := by norm_num
    linarith [show (0.36787944 : ℝ)⁻¹ = 1 / 0.36787944 by norm_num]
  have h4 : Real.exp (Real.exp (-1)) = Real.exp (Real.exp (-1) / 4) ^ 4 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hq := Real.quadratic_le_exp_of_nonneg (x := Real.exp (-1) / 4) (by positivity)
  have hb : (1.096199 : ℝ) ≤ 1 + Real.exp (-1) / 4 + (Real.exp (-1) / 4) ^ 2 / 2 := by nlinarith
  rw [h4]
  calc (1.443 : ℝ) ≤ 1.096199 ^ 4 := by norm_num
    _ ≤ Real.exp (Real.exp (-1) / 4) ^ 4 := pow_le_pow_left₀ (by norm_num) (hb.trans hq) 4

theorem T_ge : (3.6 : ℝ) ≤ (Real.exp (Real.exp (-1)) + 1) ^ Real.exp (Real.exp (-1)) := by
  have hθ := theta_ge
  have h1 : (2.443 : ℝ) ^ ((36 : ℝ) / 25) ≤
      (Real.exp (Real.exp (-1)) + 1) ^ Real.exp (Real.exp (-1)) := by
    calc (2.443 : ℝ) ^ ((36 : ℝ) / 25) ≤ (2.443 : ℝ) ^ Real.exp (Real.exp (-1)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ ≤ _ := Real.rpow_le_rpow (by norm_num) (by linarith) (by positivity)
  refine le_trans ?_ h1
  have h2 : ((2.443 : ℝ) ^ ((36 : ℝ) / 25)) ^ (25 : ℕ) = (2.443 : ℝ) ^ (36 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  by_contra hlt
  have := pow_lt_pow_left₀ (not_le.mp hlt) (by positivity) (show (25:ℕ) ≠ 0 by norm_num)
  rw [h2] at this
  norm_num at this

theorem eln_lt : Real.exp 1 * Real.log (Real.exp 1 + 1) < 3.6 := by
  have he1 := Real.exp_one_lt_d9
  have he2 := Real.exp_one_gt_d9
  have hpos : 0 < Real.exp 1 := Real.exp_pos 1
  rw [← lt_div_iff₀' hpos, Real.log_lt_iff_lt_exp (by positivity)]
  have hy : (1.3243 : ℝ) ≤ 3.6 / Real.exp 1 := by
    rw [le_div_iff₀ hpos]; nlinarith
  have hsplit : Real.exp (3.6 / Real.exp 1) ≥ Real.exp 1 * Real.exp 0.3243 := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have hq := Real.quadratic_le_exp_of_nonneg (x := (0.3243 : ℝ)) (by norm_num)
  nlinarith

/-- (M2): a non-pure `h` has `h(θ) > e ln(e+1)`. -/
theorem lemma11_strict (h : NatFun) (hh : ¬ IsPure h) :
    Real.exp 1 * Real.log (Real.exp 1 + 1) < value h (Real.exp (Real.exp (-1))) :=
  eln_lt.trans_le (T_ge.trans (lemma11 h hh))

/-! ## Helpers for Theorem G: the crossing -/

theorem value_continuousOn (f : NatFun) : ContinuousOn (value f) (Set.Ioi 0) := by
  obtain ⟨F, hF, hFf⟩ := value_analytic f
  exact hF.continuousOn.congr fun r hr => hFf r hr

theorem value_V_one (k : ℕ) : value (V k) 1 = 1 := by
  induction k with
  | zero => exact value_input one_pos
  | succ k ih => rw [value_V_succ one_pos, Real.one_rpow]

/-- `V_k(θ) < e`. -/
theorem value_V_theta_lt (k : ℕ) : value (V k) (Real.exp (Real.exp (-1))) < Real.exp 1 := by
  have hθ := one_lt_theta
  induction k with
  | zero =>
    show value input _ < _
    rw [value_input (by linarith)]
    have := exp_exp_neg_one_lt_two
    have := Real.add_one_le_exp 1
    linarith
  | succ k ih =>
    rw [value_V_succ (by linarith)]
    calc Real.exp (Real.exp (-1)) ^ value (V k) (Real.exp (Real.exp (-1)))
        < Real.exp (Real.exp (-1)) ^ Real.exp 1 := Real.rpow_lt_rpow_of_exponent_lt hθ ih
      _ = Real.exp 1 := by
        rw [← Real.exp_mul, ← Real.exp_add]; norm_num

/-- `m(θ) > e ln(e+1)` gives `θ^(m(θ)) > e + 1`. -/
theorem theta_pow_gt {m : NatFun}
    (hm : Real.exp 1 * Real.log (Real.exp 1 + 1) < value m (Real.exp (Real.exp (-1)))) :
    Real.exp 1 + 1 < value (input ^ m) (Real.exp (Real.exp (-1))) := by
  have hθ0 : 0 < Real.exp (Real.exp (-1)) := Real.exp_pos _
  rw [value_pow _ _ hθ0, value_input hθ0, ← Real.exp_mul]
  have he : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; norm_num
  have hpos : 0 < Real.exp 1 + 1 := by positivity
  calc Real.exp 1 + 1 = Real.exp (Real.exp (-1) * (Real.exp 1 * Real.log (Real.exp 1 + 1))) := by
        rw [← mul_assoc, he, one_mul, Real.exp_log hpos]
    _ < _ := Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hm (Real.exp_pos _))

/-- The crossing of 1.3: if `θ^(m(θ)) > e + 1`, then `x^m = V_k + 1` at some `r ∈ (1, θ)`. -/
theorem exists_crossing (m : NatFun) (k : ℕ)
    (hm : Real.exp 1 + 1 < value (input ^ m) (Real.exp (Real.exp (-1)))) :
    ∃ r, 1 < r ∧ r < Real.exp (Real.exp (-1)) ∧ value (input ^ m) r = value (V k) r + 1 := by
  set θ := Real.exp (Real.exp (-1))
  have hθ : 1 < θ := one_lt_theta
  set F : ℝ → ℝ := fun r => value (input ^ m) r - value (V k) r - 1
  have hcont : ContinuousOn F (Set.Icc 1 θ) := by
    have hsub : Set.Icc 1 θ ⊆ Set.Ioi 0 := fun x hx => lt_of_lt_of_le one_pos hx.1
    exact (((value_continuousOn _).mono hsub).sub ((value_continuousOn _).mono hsub)).sub
      continuousOn_const
  have hF1 : F 1 = -1 := by
    simp only [F]
    rw [value_pow _ _ one_pos, value_input one_pos, Real.one_rpow, value_V_one]; norm_num
  have hFθ : 0 < F θ := by
    have := value_V_theta_lt k
    simp only [F]; linarith
  obtain ⟨r, ⟨hr1, hr2⟩, hr⟩ := intermediate_value_Icc hθ.le hcont
    (show (0:ℝ) ∈ Set.Icc (F 1) (F θ) from ⟨by rw [hF1]; norm_num, hFθ.le⟩)
  refine ⟨r, ?_, ?_, ?_⟩
  · rcases eq_or_lt_of_le hr1 with h | h
    · subst h; rw [hF1] at hr; norm_num at hr
    · exact h
  · rcases eq_or_lt_of_le hr2 with h | h
    · subst h; linarith
    · exact h
  · simp only [F] at hr; linarith

/-- A crossing lies in `Sp(x^m)` (the partner is `V_k + 1`). -/
theorem mem_Sp_of_crossing {m : NatFun} {k : ℕ} {r : ℝ} (hr : 0 < r)
    (hc : value (input ^ m) r = value (V k) r + 1) : r ∈ Sp (input ^ m) := by
  refine ⟨hr, V k + 1, ?_, ?_⟩
  · intro h
    have := congrArg (fun f => value f 1) h
    rw [value_add _ _ one_pos, value_V_one, value_one' one_pos, value_pow _ _ one_pos,
      value_input one_pos, Real.one_rpow] at this
    norm_num at this
  · rw [value_add _ _ hr, value_one' hr, hc]

/-- A crossing for an atom `m` of `G` lies in `Sp(x^G)` ((M3) and `Sp_mono`). -/
theorem mem_Sp_pow_of_crossing {G m : NatFun} (hm : IsAtomOf G m) {k : ℕ} {r : ℝ} (hr : 0 < r)
    (hc : value (input ^ m) r = value (V k) r + 1) : r ∈ Sp (input ^ G) :=
  Sp_mono hm.subExpr_pow (mem_Sp_of_crossing hr hc)

/-- For the chosen atom `m` of a non-pure `G` and every `k`, a crossing `x^m = V_k + 1` exists in `(1, θ)`
and lies in `Sp(x^G)`. -/
theorem exists_crossing_mem_Sp {G m : NatFun} (hm : IsChosenAtom G m) (k : ℕ) :
    ∃ r, 1 < r ∧ r < Real.exp (Real.exp (-1)) ∧ value (input ^ m) r = value (V k) r + 1 ∧
      r ∈ Sp (input ^ G) := by
  obtain ⟨r, hr1, hrθ, hc⟩ := exists_crossing m k (theta_pow_gt (lemma11_strict m hm.2.1))
  exact ⟨r, hr1, hrθ, hc, mem_Sp_pow_of_crossing hm.1 (by linarith) hc⟩

/-- Sections 1.3 and 3 (a) together: for a non-pure `G`, its chosen atom `m` and `k ≥ G(W_G) + 2`, there is
a crossing `r ∈ (1, θ)` of `x^m` and `V_k + 1`, it lies in `Sp(x^G)`, and (under SC) it is transcendental. -/
theorem exists_transcendental_crossing (hSC : SchanuelConjecture) {G : NatFun} (hG : ¬ IsPure G) :
    ∃ m, IsChosenAtom G m ∧ ∀ k, (worldG G).G + 2 ≤ k →
      ∃ r, 1 < r ∧ r < Real.exp (Real.exp (-1)) ∧ value (input ^ m) r = value (V k) r + 1 ∧
        r ∈ Sp (input ^ G) ∧ Transcendental ℚ r := by
  obtain ⟨m, hm⟩ := exists_chosenAtom hG
  refine ⟨m, hm, fun k hk => ?_⟩
  obtain ⟨r, hr1, hrθ, hc, hSp⟩ := exists_crossing_mem_Sp hm k
  exact ⟨r, hr1, hrθ, hc, hSp, propB' hSC hG hm (isWorldOfG_worldG G) hk hr1 hrθ hc⟩

/-- Reduction of Theorem G to the absence of a partner of `G` at the crossing (Sections 4-5). -/
theorem theoremG_of_noPartner {G : NatFun} (hG : ¬ IsPure G)
    (hnoP : ∀ m, IsChosenAtom G m → ∃ k : ℕ, ∀ r, 1 < r → r < Real.exp (Real.exp (-1)) →
      value (input ^ m) r = value (V k) r + 1 → r ∉ Sp G) :
    Sp G ≠ Sp (input ^ G) := by
  obtain ⟨m, hm⟩ := exists_chosenAtom hG
  obtain ⟨k, hk⟩ := hnoP m hm
  obtain ⟨r, hr1, hrθ, hc, hSp⟩ := exists_crossing_mem_Sp hm k
  intro h
  exact hk r hr1 hrθ hc (h ▸ hSp)

/-! ## Section 4: the world `W_0` and Prop F as an instance of Lemma W -/

theorem totalDegree_eq_zero_of_isUnit {u : MvPolynomial ℕ ℤ} (hu : IsUnit u) : u.totalDegree = 0 := by
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have hu0 : u ≠ 0 := by rintro rfl; simp at hv
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  have := congrArg totalDegree hv
  rw [totalDegree_mul_of_isDomain hu0 hv0, totalDegree_one] at this
  omega

theorem totalDegree_X_add_one (n : ℕ) : (X n + 1 : MvPolynomial ℕ ℤ).totalDegree = 1 := by
  apply le_antisymm
  · refine (totalDegree_add _ _).trans ?_
    simp
  · have hcn : coeff (Finsupp.single n 1) (X n + 1 : MvPolynomial ℕ ℤ) = 1 := by
      rw [coeff_add, coeff_X, if_pos rfl, coeff_one, if_neg]; · simp
      intro h; have := congrArg (fun f => f n) h; simp at this
    have := le_totalDegree (p := (X n + 1 : MvPolynomial ℕ ℤ)) (s := Finsupp.single n 1)
      (mem_support_iff.mpr (by rw [hcn]; exact one_ne_zero))
    simpa using this

/-- `ρ* = Y_k + 1` is in `A`. -/
theorem inA_X_add_one (n : ℕ) : InA (X n + 1 : MvPolynomial ℕ ℤ) := by
  have hc0 : coeff 0 (X n + 1 : MvPolynomial ℕ ℤ) = 1 := by
    simp [coeff_X', coeff_one]
  have hcn : coeff (Finsupp.single n 1) (X n + 1 : MvPolynomial ℕ ℤ) = 1 := by
    rw [coeff_add, coeff_X, if_pos rfl, coeff_one, if_neg]; · simp
    intro h; have := congrArg (fun f => f n) h; simp at this
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ha; simp; linarith [ha n]
  · refine ⟨fun hu => ?_, fun a b hab => ?_⟩
    · have := totalDegree_eq_zero_of_isUnit hu
      rw [totalDegree_X_add_one] at this; omega
    · have ha0 : a ≠ 0 := by rintro rfl; rw [zero_mul] at hab; simpa using congrArg (coeff 0) hab
      have hb0 : b ≠ 0 := by rintro rfl; rw [mul_zero] at hab; simpa using congrArg (coeff 0) hab
      have htd := congrArg totalDegree hab
      rw [totalDegree_X_add_one, totalDegree_mul_of_isDomain ha0 hb0] at htd
      have h0 := congrArg (coeff 0) hab
      rw [hc0] at h0
      rcases Nat.eq_zero_or_pos a.totalDegree with ha | ha
      · left
        rw [totalDegree_eq_zero_iff_eq_C] at ha
        rw [ha, coeff_C_mul] at h0
        rw [ha]
        exact (IsUnit.of_mul_eq_one _ h0.symm).map C
      · right
        have hb : b.totalDegree = 0 := by omega
        rw [totalDegree_eq_zero_iff_eq_C] at hb
        rw [hb, mul_comm, coeff_C_mul] at h0
        rw [hb]
        exact (IsUnit.of_mul_eq_one _ h0.symm).map C
  · intro h
    have := congrArg (coeff (Finsupp.single n 1)) h
    rw [hcn, coeff_one, if_neg] at this
    · exact one_ne_zero this
    · intro h'; have := congrArg (fun f => f n) h'; simp at this
  · intro i h
    have := congrArg (coeff 0) h
    rw [hc0, coeff_X', if_neg] at this
    · exact one_ne_zero this
    · intro h'; have := congrArg (fun f => f i) h'; simp at this

theorem childIdx_Y {i c : ℕ} (h : ChildIdx (Y i) c) : ∃ i', i = i' + 1 ∧ 1 ≤ i' ∧ c = Y i' := by
  obtain ⟨h1, hc0, hc⟩ := h
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := by
    rcases i with _ | i'
    · rw [Y_zero] at h1; omega
    · exact ⟨i', rfl⟩
  obtain ⟨-, hb, he⟩ := Y_succ_spec i'
  rw [hb, he, vars_X, vars_X, Finset.mem_union, Finset.mem_singleton, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl
  · exact absurd rfl hc0
  · refine ⟨i', rfl, ?_, rfl⟩
    rcases i' with _ | i''
    · exact absurd Y_zero hc0
    · omega

theorem closure_V (j : ℕ) {l : ℕ} (hl : l ∈ closureL (P (V j)).vars) : ∃ i, 1 ≤ i ∧ l = Y i := by
  obtain ⟨-, l0, hl0, hl00, hr⟩ := mem_closureL.mp hl
  rw [P_V_Y, vars_X, Finset.mem_singleton] at hl0
  subst hl0
  have hj : 1 ≤ j := by
    rcases j with _ | j
    · exact absurd Y_zero hl00
    · omega
  clear hl
  induction hr with
  | refl => exact ⟨j, hj, rfl⟩
  | tail _ hc ih =>
    obtain ⟨i, -, rfl⟩ := ih
    obtain ⟨i', -, hi', rfl⟩ := childIdx_Y hc
    exact ⟨i', hi', rfl⟩

/-- The tower functions are pure. -/
theorem isPure_V (j : ℕ) : IsPure (V j) := by
  rw [isPure_iff]
  intro l hl
  obtain ⟨i, hi, rfl⟩ := closure_V j hl
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  exact Or.inl (Y_succ_spec i').2.1

theorem chosenAtom_ne_V {G m : NatFun} (hm : IsChosenAtom G m) (j : ℕ) : m ≠ V j := by
  intro h; exact hm.2.1 (h ▸ isPure_V j)

theorem eq_single_of_le {μ : ℕ →₀ ℕ} {a : ℕ} (h : μ ≤ Finsupp.single a 1) (h0 : μ ≠ 0) :
    μ = Finsupp.single a 1 := by
  have hb : ∀ b, b ≠ a → μ b = 0 := fun b hab => by
    have := h b
    simp [Ne.symm hab] at this
    exact this
  have ha : μ a ≤ 1 := by simpa using h a
  have ha1 : μ a = 1 := by
    by_contra hne
    apply h0
    ext c
    by_cases hc : c = a
    · subst hc; simp; omega
    · simp [hb c hc]
  ext b
  by_cases hab : b = a
  · subst hab; simp [ha1]
  · simp [Ne.symm hab, hb b hab]

/-- No level `Y_(i+1)` is of m-type (`M = Y_i` would give `m = V_i`, which is pure). -/
theorem level_not_mType {G m : NatFun} (hm : IsChosenAtom G m) {μ : ℕ →₀ ℕ}
    (hPm : P m = monomial μ 1) (hμ0 : μ ≠ 0) (i : ℕ) :
    ¬ (monomial μ (1 : ℤ) ∣ expo (Y (i + 1))) := by
  intro hd
  have hX : (X (Y i) : MvPolynomial ℕ ℤ) = monomial (Finsupp.single (Y i) 1) 1 := rfl
  rw [(Y_succ_spec i).2.2, hX, monomial_dvd_monomial] at hd
  have hle := hd.1.resolve_left one_ne_zero
  have hμ := eq_single_of_le hle hμ0
  apply chosenAtom_ne_V hm i
  apply P_injective
  rw [hPm, P_V_Y, hμ]; rfl

/-- The world `W` with one more base `ρ`. -/
def addBase (W : World) (ρ : MvPolynomial ℕ ℤ) (hρ : IsBase ρ)
    (hv : ∀ j ∈ ρ.vars, j ≠ 0 → j ∈ W.L) : World where
  L := W.L
  R := insert ρ W.R
  L_pos := W.L_pos
  closed := W.closed
  X0_mem := Finset.mem_insert_of_mem W.X0_mem
  base_mem := fun l hl => Finset.mem_insert_of_mem (W.base_mem l hl)
  R_isBase := by
    intro σ hσ
    rcases Finset.mem_insert.mp hσ with rfl | hσ
    · exact hρ
    · exact W.R_isBase σ hσ
  R_vars := by
    intro σ hσ j hj hj0
    rcases Finset.mem_insert.mp hσ with rfl | hσ
    · exact hv j hj hj0
    · exact W.R_vars σ hσ j hj hj0

theorem vars_X_add_one {n j : ℕ} (hj : j ∈ (X n + 1 : MvPolynomial ℕ ℤ).vars) : j = n := by
  classical
  rcases Finset.mem_union.mp (vars_add_subset _ _ hj) with h | h
  · rw [vars_X, Finset.mem_singleton] at h; exact h
  · simp at h

theorem Y_mem_levelWorldG (W : World) {k : ℕ} (hk : 1 ≤ k) : Y k ∈ (levelWorldG W k).L :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk, le_rfl⟩, rfl⟩)

/-- The world `W_0 = U_k + ρ*`, `ρ* = Y_k + 1`. -/
def worldZero (G : NatFun) (k : ℕ) (hk : 1 ≤ k) : World :=
  addBase (levelWorldG (worldG G) k) (X (Y k) + 1) (Or.inr (inA_X_add_one _))
    (fun j hj _ => by rw [vars_X_add_one hj]; exact Y_mem_levelWorldG _ hk)

/-- `W_0` is m-free. -/
theorem worldZero_mFree {G m : NatFun} (hm : IsChosenAtom G m) {μ : ℕ →₀ ℕ}
    (hPm : P m = monomial μ 1) (hμ0 : μ ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    ∀ l ∈ (worldZero G k hk).L, ¬ (monomial μ (1 : ℤ) ∣ expo l) := by
  intro l hl
  rcases Finset.mem_union.mp hl with h | h
  · exact chosenAtom_mFree hm hPm h
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by have := (Finset.mem_Icc.mp hi).1; omega⟩
    exact level_not_mType hm hPm hμ0 i'

/-- A monomial order on the generator variables (pulled back from a well-order). -/
noncomputable def gvarOrder : MonomialOrder GVar :=
  letI : LinearOrder GVar := IsWellOrder.linearOrder WellOrderingRel
  haveI : WellFoundedLT GVar := ⟨(WellOrderingRel.isWellOrder (α := GVar)).wf⟩
  (MonomialOrder.lex : MonomialOrder GVarᵒᵈ)

/-- `M` with its variables seen as generator variables `T_j`. -/
def mGV (μ : ℕ →₀ ℕ) : GVar →₀ ℕ := Finsupp.mapDomain Sum.inl μ

theorem mGV_ne_zero {μ : ℕ →₀ ℕ} (hμ0 : μ ≠ 0) : mGV μ ≠ 0 := by
  intro h
  apply hμ0
  apply Finsupp.mapDomain_injective Sum.inl_injective
  rw [Finsupp.mapDomain_zero]; exact h

theorem mGV_le_iff {μ ν : ℕ →₀ ℕ} : mGV μ ≤ mGV ν ↔ μ ≤ ν := by
  constructor
  · intro h j
    have := h (Sum.inl j)
    simpa [mGV, Finsupp.mapDomain_apply Sum.inl_injective] using this
  · intro h v
    rcases v with j | ρ
    · simpa [mGV, Finsupp.mapDomain_apply Sum.inl_injective] using h j
    · simp [mGV, Finsupp.mapDomain_notin_range]

/-- The data (D) of Prop F (Proposition 14.23): `W⁻ = W_0`, `M = P(m)`, `L' = Λ_ρ*`. -/
def propFData (W0 : World) (μ : ℕ →₀ ℕ) (hμ : ∀ j ∈ μ.support, j = 0 ∨ j ∈ W0.L) (hμ0 : μ ≠ 0)
    (ρ : MvPolynomial ℕ ℤ) : WData where
  Wm := W0
  M := monomial (mGV μ) 1
  mstar := mGV μ
  L' := X (Sum.inr ρ)
  M_mem := by
    classical
    rw [mem_supported, vars_monomial one_ne_zero]
    intro v hv
    simp only [Finset.mem_coe, mGV] at hv
    have := Finsupp.mapDomain_support (f := Sum.inl) (s := μ) hv
    rw [Finset.mem_image] at this
    obtain ⟨j, hj, rfl⟩ := this
    refine ⟨j, ?_, rfl⟩
    rcases hμ j hj with h | h
    · exact Or.inl h
    · exact Or.inr h
  mstar_mem := by rw [support_monomial, if_neg one_ne_zero]; exact Finset.mem_singleton_self _
  mstar_coeff := by rw [coeff_monomial, if_pos rfl]
  mstar_ne := mGV_ne_zero hμ0

section PropFData

variable {W0 : World} {μ : ℕ →₀ ℕ} {hμ : ∀ j ∈ μ.support, j = 0 ∨ j ∈ W0.L} {hμ0 : μ ≠ 0}
  {ρ : MvPolynomial ℕ ℤ}

theorem propFData_lamCoeff_rho (hρ0 : ρ ≠ X 0) :
    lamCoeff (propFData W0 μ hμ hμ0 ρ).Dstar ρ = -1 := by
  rw [WData.lamCoeff_Dstar, if_neg hρ0]
  show 0 - pderiv (Sum.inr ρ) (X (Sum.inr ρ) : MvPolynomial GVar ℚ) = -1
  rw [pderiv_X_self]; ring

theorem propFData_lamCoeff_X0 (hρ0 : ρ ≠ X 0) :
    lamCoeff (propFData W0 μ hμ hμ0 ρ).Dstar (X 0) = (monomial (mGV μ) 1 : MvPolynomial GVar ℚ) := by
  rw [WData.lamCoeff_Dstar, if_pos rfl]
  show (monomial (mGV μ) 1 : MvPolynomial GVar ℚ) -
    pderiv (Sum.inr (X 0)) (X (Sum.inr ρ) : MvPolynomial GVar ℚ) = _
  rw [pderiv_X_of_ne (by intro h; exact hρ0 (Sum.inr_injective h)), sub_zero]

theorem isUnit_totalDegree {u : MvPolynomial GVar ℚ} (hu : IsUnit u) : u.totalDegree = 0 := by
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have hu0 : u ≠ 0 := by rintro rfl; simp at hv
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  have := congrArg totalDegree hv
  rw [totalDegree_mul_of_isDomain hu0 hv0, totalDegree_one] at this
  omega

/-- (W3) for the data of Prop F: `D*_ρ* = -1`. -/
theorem propFData_W3 (hρR : ρ ∈ W0.R) (hρ0 : ρ ≠ X 0) :
    ∀ a ∈ (propFData W0 μ hμ hμ0 ρ).Wm.coordRing,
      (∀ σ ∈ (propFData W0 μ hμ hμ0 ρ).Wm.R, a ∣ lamCoeff (propFData W0 μ hμ hμ0 ρ).Dstar σ) →
      a.totalDegree = 0 := by
  intro a _ h
  have := h ρ hρR
  rw [propFData_lamCoeff_rho hρ0] at this
  exact isUnit_totalDegree (isUnit_of_dvd_unit this (isUnit_one.neg))

theorem propFData_L'_form (hρR : ρ ∈ W0.R) :
    ∃ c : MvPolynomial ℕ ℤ → MvPolynomial GVar ℚ, (∀ σ, c σ ∈ (propFData W0 μ hμ hμ0 ρ).Wm.coordRing) ∧
      (propFData W0 μ hμ hμ0 ρ).L' = ∑ σ ∈ (propFData W0 μ hμ hμ0 ρ).Wm.R, c σ * X (Sum.inr σ) := by
  classical
  refine ⟨fun σ => if σ = ρ then 1 else 0, fun σ => ?_, ?_⟩
  · show (if σ = ρ then (1 : MvPolynomial GVar ℚ) else 0) ∈ W0.coordRing
    split_ifs
    · exact Subalgebra.one_mem _
    · exact Subalgebra.zero_mem _
  · change (X (Sum.inr ρ) : MvPolynomial GVar ℚ) =
      ∑ σ ∈ W0.R, (if σ = ρ then (1 : MvPolynomial GVar ℚ) else 0) * X (Sum.inr σ)
    simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq' W0.R ρ, if_pos hρR]

theorem ev_monomial_mGV (r : ℝ) (μ : ℕ →₀ ℕ) :
    ev r (monomial (mGV μ) 1 : MvPolynomial GVar ℚ) = evalAt (monomial μ (1 : ℤ)) r := by
  rw [← ev_rename_expo r (monomial μ 1), map_monomial, rename_monomial]
  simp [mGV]

/-- (W1) for the data of Prop F: the relation `D*`, `λ_ρ = M(t) λ_0`. -/
theorem propFData_W1 {r : ℝ} (hr : 0 < r)
    (hrel : evalAt (monomial μ (1 : ℤ)) r * Real.log r = Real.log (evalAt ρ r)) :
    ev r (propFData W0 μ hμ hμ0 ρ).Dstar = 0 := by
  show ev r ((monomial (mGV μ) 1 : MvPolynomial GVar ℚ) * X (Sum.inr (X 0)) - X (Sum.inr ρ)) = 0
  rw [map_sub, map_mul, ev_monomial_mGV, ev_X, ev_X]
  simp only [genVal]
  rw [show evalAt (X 0 : MvPolynomial ℕ ℤ) r = r by simp [evalAt, tau_zero hr], hrel, sub_self]

/-- The m-free worlds containing `W_0` are admissible (criterion (C1)). -/
theorem propFData_admissible (hρ0 : ρ ≠ X 0) {W : World} (hsub : W.Sub W0)
    (hfree : ∀ l ∈ W.L, base l = X 0 → ¬ (monomial μ (1 : ℤ) ∣ expo l)) :
    (propFData W0 μ hμ hμ0 ρ).Admissible W := by
  refine WData.admissible_of_C1 _ hsub gvarOrder ?_ ?_ ?_
  · rw [propFData_lamCoeff_X0 hρ0, support_monomial, if_neg one_ne_zero]
    exact Finset.mem_singleton_self _
  · intro n hn hne
    rw [propFData_lamCoeff_X0 hρ0, support_monomial, if_neg one_ne_zero,
      Finset.mem_singleton] at hn
    exact absurd hn hne
  · rintro l hl hb ⟨q, hq⟩
    apply hfree l hl hb
    have hdvd : (monomial (mGV μ) 1 : MvPolynomial GVar ℚ) ∣ monomial (mGV (expoM l)) 1 := by
      rw [← show expoQ l = monomial (mGV (expoM l)) 1 from expoQ_eq l]
      exact ⟨q, hq⟩
    rw [monomial_dvd_monomial] at hdvd
    have hle : μ ≤ expoM l := by
      rcases hdvd.1 with h | h
      · exact absurd h one_ne_zero
      · exact mGV_le_iff.mp h
    rw [expo_eq_M, monomial_dvd_monomial]
    exact ⟨Or.inr hle, dvd_rfl⟩

end PropFData

/-- Prop F (Proposition 14.23), from Lemma W, assuming (W2) for `W⁻` (Prop B (c)): an m-free world
containing `W⁻` has independent exponents and no pure relation. -/
theorem propF (hSC : SchanuelConjecture) {r : ℝ} (hr : 1 < r) {W0 : World} {μ : ℕ →₀ ℕ}
    (hμ : ∀ j ∈ μ.support, j = 0 ∨ j ∈ W0.L) (hμ0 : μ ≠ 0) {ρ : MvPolynomial ℕ ℤ}
    (hρR : ρ ∈ W0.R) (hρ0 : ρ ≠ X 0)
    (hrel : evalAt (monomial μ (1 : ℤ)) r * Real.log r = Real.log (evalAt ρ r))
    (hW2 : LinearIndependent ℚ (fun v : W0.expIdx ↦ expVal r v.1)) {W : World} (hsub : W.Sub W0)
    (hfree : ∀ l ∈ W.L, base l = X 0 → ¬ (monomial μ (1 : ℤ) ∣ expo l)) :
    LinearIndependent ℚ (fun v : W.expIdx ↦ expVal r v.1) ∧ World.NoPureRelation W r := by
  have h : (propFData W0 μ hμ hμ0 ρ).Hyp r :=
    ⟨propFData_L'_form hρR, propFData_W1 (by linarith) hrel, hW2, propFData_W3 hρR hρ0⟩
  obtain ⟨h1, -, h3⟩ :=
    (propFData W0 μ hμ hμ0 ρ).lemmaW hSC hr h (propFData_admissible hρ0 hsub hfree)
  exact ⟨h1, h3⟩

/-- Prop F for `G`: at a crossing, assuming Prop B (c) (independence of the exponents of `W_0`), every
m-free world containing `W_0` has no pure relation. -/
theorem propF_G (hSC : SchanuelConjecture) {G m : NatFun} (hm : IsChosenAtom G m) {μ : ℕ →₀ ℕ}
    (hPm : P m = monomial μ 1) {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 1 < r)
    (hc : value (input ^ m) r = value (V k) r + 1)
    (hW2 : LinearIndependent ℚ (fun v : (worldZero G k hk).expIdx ↦ expVal r v.1))
    {W : World} (hsub : W.Sub (worldZero G k hk))
    (hfree : ∀ l ∈ W.L, base l = X 0 → ¬ (monomial μ (1 : ℤ) ∣ expo l)) :
    World.NoPureRelation W r := by
  have hr0 : 0 < r := by linarith
  obtain ⟨μ', hμ', hPm', hμ'0⟩ := hm.1
  have hμμ : μ' = μ := monomial_left_injective one_ne_zero (hPm'.symm.trans hPm)
  subst hμμ
  have hμ : ∀ j ∈ μ'.support, j = 0 ∨ j ∈ (worldZero G k hk).L := by
    intro j hj
    by_cases hj0 : j = 0
    · exact Or.inl hj0
    · right
      exact Finset.mem_union_left _
        (subset_closureL _ ((mem_vars_iff_mem_support j).2 ⟨μ', hμ', hj⟩) hj0)
  have hρ0 : (X (Y k) + 1 : MvPolynomial ℕ ℤ) ≠ X 0 := (inA_X_add_one _).2.2.2 0
  have hrel : evalAt (monomial μ' (1 : ℤ)) r * Real.log r =
      Real.log (evalAt (X (Y k) + 1 : MvPolynomial ℕ ℤ) r) := by
    have h1 : evalAt (monomial μ' (1 : ℤ)) r = value m r := by
      rw [value_eq_evalAt m hr0, hPm']; simp [evalAt, aeval_monomial]
    have h2 : evalAt (X (Y k) + 1 : MvPolynomial ℕ ℤ) r = r ^ value m r := by
      have := hc
      rw [value_pow _ _ hr0, value_input hr0, value_V_eq_tau hr0] at this
      rw [this]; simp [evalAt]
    rw [h1, h2, Real.log_rpow hr0]
  exact (propF hSC hr hμ hμ'0 (Finset.mem_insert_self _ _) hρ0 hrel hW2 hsub hfree).2

/-- Corollary of Prop F: on a world without pure relation, polynomials of `ℕ[X]` in its coordinates are
determined by their value at `t`. -/
theorem eq_of_noPure {W : World} {r : ℝ} (hW : World.NoPureRelation W r) {p q : MvPolynomial ℕ ℕ}
    (hp : ∀ j ∈ p.vars, j = 0 ∨ j ∈ W.L) (hq : ∀ j ∈ q.vars, j = 0 ∨ j ∈ W.L)
    (h : evalAt p r = evalAt q r) : p = q := by
  classical
  set f := Nat.castRingHom ℤ
  have hinj : Function.Injective f := fun a b h => by simpa [f] using h
  have hmem : map f p - map f q ∈ supported ℤ W.leftIdx := by
    refine Subalgebra.sub_mem _ ?_ ?_
    · rw [mem_supported, vars_map_of_injective _ hinj]; exact fun j hj => hp j hj
    · rw [mem_supported, vars_map_of_injective _ hinj]; exact fun j hj => hq j hj
  have hev : evalAt (map f p - map f q) r = 0 := by
    have h1 : ∀ s : MvPolynomial ℕ ℕ, evalAt (map f s) r = evalAt s r := fun s => by
      simp only [evalAt]
      rw [show f = algebraMap ℕ ℤ from rfl, aeval_map_algebraMap]
    simp only [evalAt, map_sub] at h1 ⊢
    rw [h1, h1]; simpa [evalAt] using sub_eq_zero.mpr h
  have := World.eq_zero_of_noPure hW hmem hev
  exact map_injective f hinj (sub_eq_zero.mp this)

/-! ## Section 5: the modified normal form `P^` -/

/-- `ρ* = Y_k + 1` in `ℕ[X]`. -/
def rhoN (k : ℕ) : MvPolynomial ℕ ℕ := X (Y k) + 1

/-- `ρ* = Y_k + 1` in `ℤ[X]`. -/
def rhoZ (k : ℕ) : MvPolynomial ℕ ℤ := X (Y k) + 1

/-- The index `l` is a conversion: `p_l = X_0` and `M ∣ q_l`. -/
def IsConvG (μ : ℕ →₀ ℕ) (l : ℕ) : Prop := base l = X 0 ∧ μ ≤ expoM l

open Classical in
/-- `Th` of 5.1, on the index `l = λ(π, μ)`: the variable `X_l`, or after a conversion `ρ*` or
`X_(l(ρ*, q_l / M))`. -/
def ThG (μ : ℕ →₀ ℕ) (k l : ℕ) : MvPolynomial ℕ ℕ :=
  if IsConvG μ l then
    (if expoM l = μ then rhoN k else X (idx (rhoZ k) (monomial (expoM l - μ) 1)))
  else X l

open Classical in
/-- `Pow*(A, B)` of 5.1. -/
def PowS (μ : ℕ →₀ ℕ) (k : ℕ) (A B : MvPolynomial ℕ ℕ) : MvPolynomial ℕ ℕ :=
  A ^ constantCoeff B *
    ((UniqueFactorizationMonoid.factors (map (algebraMap ℕ ℤ) A)).map
      (fun π ↦ ∏ d ∈ B.support.erase 0, ThG μ k (lam π d) ^ coeff d B)).prod

/-- `P^(e)` of 5.1. -/
def PHat (μ : ℕ →₀ ℕ) (k : ℕ) : Natfunbasis.UnaryExpr → MvPolynomial ℕ ℕ
  | .one => 1
  | .var _ => X 0
  | .add a b => PHat μ k a + PHat μ k b
  | .mul a b => PHat μ k a * PHat μ k b
  | .pow a b => PowS μ k (PHat μ k a) (PHat μ k b)

theorem evalAt_rhoN (k : ℕ) (r : ℝ) : evalAt (rhoN k) r = tau (Y k) r + 1 := by
  simp [rhoN, evalAt]

theorem evalAt_rhoZ (k : ℕ) (r : ℝ) : evalAt (rhoZ k) r = tau (Y k) r + 1 := by
  simp [rhoZ, evalAt]

theorem isBase_rhoZ (k : ℕ) : IsBase (rhoZ k) := Or.inr (inA_X_add_one _)

theorem evalAt_monomial_add (r : ℝ) (a b : ℕ →₀ ℕ) :
    evalAt (monomial (a + b) (1 : ℤ)) r =
      evalAt (monomial a (1 : ℤ)) r * evalAt (monomial b (1 : ℤ)) r := by
  rw [← one_mul (1 : ℤ), ← monomial_mul, evalAt, map_mul]; rfl

/-- `Th(π, μ)(t) = π(t)^(μ(t))`: the value of `ThG l` is `t_l` (at the crossing, for a conversion). -/
theorem evalAt_ThG {μ : ℕ →₀ ℕ} {k : ℕ} {r : ℝ} (hr : 0 < r)
    (hcr : evalAt (rhoN k) r = r ^ evalAt (monomial μ (1 : ℤ)) r) {l : ℕ} (hl : 1 ≤ l) :
    evalAt (ThG μ k l) r = tau l r := by
  unfold ThG
  split_ifs with hc he
  · rw [hcr, tau_rec hl hr, hc.1, expo_eq_M, he]
    simp [evalAt, tau_zero hr]
  · have hne : expoM l - μ ≠ 0 := by
      intro h0
      exact he (le_antisymm (tsub_eq_zero_iff_le.mp h0) hc.2)
    simp only [evalAt, aeval_X]
    rw [tau_idx (isBase_rhoZ k) ⟨_, hne, rfl⟩ hr, evalAt_rhoZ, ← evalAt_rhoN, hcr,
      ← Real.rpow_mul hr.le, ← evalAt_monomial_add, add_tsub_cancel_of_le hc.2, tau_rec hl hr, hc.1,
      expo_eq_M]
    simp [evalAt, tau_zero hr]
  · simp [evalAt]

theorem one_le_lam {A : MvPolynomial ℕ ℕ} (hA : A ≠ 0) {π : MvPolynomial ℕ ℤ}
    (hπ : π ∈ UniqueFactorizationMonoid.factors (map (algebraMap ℕ ℤ) A)) {d : ℕ →₀ ℕ}
    (hd : d ≠ 0) : 1 ≤ lam π d := by
  by_cases h : ∃ m, 1 ≤ m ∧ normSign π = X m
  · obtain ⟨m, hm, hπm⟩ := h
    exact (lam_spec_var hm hπm d).1
  · exact (lam_spec_else hA hπ h hd).1

theorem evalAt_PowS {μ : ℕ →₀ ℕ} {k : ℕ} {r : ℝ} (hr : 0 < r)
    (hcr : evalAt (rhoN k) r = r ^ evalAt (monomial μ (1 : ℤ)) r) {A : MvPolynomial ℕ ℕ}
    (hA : A ≠ 0) (B : MvPolynomial ℕ ℕ) :
    evalAt (PowS μ k A B) r = evalAt A r ^ evalAt B r := by
  classical
  rw [← evalAt_Pow hA B hr]
  unfold PowS Pow
  simp only [evalAt, map_mul, map_pow, map_multiset_prod, Multiset.map_map]
  congr 2
  refine Multiset.map_congr rfl fun π hπ => ?_
  simp only [Function.comp, map_prod, map_pow]
  refine Finset.prod_congr rfl fun d hd => ?_
  congr 1
  have := evalAt_ThG hr hcr (one_le_lam hA hπ (Finset.ne_of_mem_erase hd))
  simpa [evalAt] using this

/-- 5.1 (i): `P^(e)(t) = e(r)` at the crossing. -/
theorem evalAt_PHat {μ : ℕ →₀ ℕ} {k : ℕ} {r : ℝ} (hr : 0 < r)
    (hcr : evalAt (rhoN k) r = r ^ evalAt (monomial μ (1 : ℤ)) r) (e : Natfunbasis.UnaryExpr) :
    evalAt (PHat μ k e) r = value (Natfunbasis.NaturalFunction.ofExpr e) r := by
  induction e with
  | one => simp [PHat, evalAt, value_one' hr]
  | var x =>
    show evalAt (X 0 : MvPolynomial ℕ ℕ) r = value input r
    simp [evalAt, tau_zero hr, value_input hr]
  | add a b ha hb =>
    rw [Natfunbasis.NaturalFunction.ofExpr_add, value_add _ _ hr, ← ha, ← hb]
    simp [PHat, evalAt]
  | mul a b ha hb =>
    rw [Natfunbasis.NaturalFunction.ofExpr_mul, value_mul _ _ hr, ← ha, ← hb]
    simp [PHat, evalAt]
  | pow a b ha hb =>
    rw [Natfunbasis.NaturalFunction.ofExpr_pow, value_pow _ _ hr, ← ha, ← hb]
    have hA : PHat μ k a ≠ 0 := by
      intro h0
      have := value_pos (Natfunbasis.NaturalFunction.ofExpr a) hr
      rw [← ha, h0] at this
      simp [evalAt] at this
    exact evalAt_PowS hr hcr hA _

/-! ### Variables of polynomials of `ℕ[X]` -/

theorem vars_mapZ (p : MvPolynomial ℕ ℕ) : (map (algebraMap ℕ ℤ) p).vars = p.vars :=
  vars_map_of_injective _ (fun a b h => by simpa using h)

theorem mapZ_injective :
    Function.Injective (map (algebraMap ℕ ℤ) : MvPolynomial ℕ ℕ → MvPolynomial ℕ ℤ) :=
  map_injective _ (fun a b h => by simpa using h)

theorem mapZ_ne_zero {p : MvPolynomial ℕ ℕ} (hp : p ≠ 0) : map (algebraMap ℕ ℤ) p ≠ 0 := by
  intro h; apply hp; apply mapZ_injective; rw [h, map_zero]

theorem vars_subset_of_dvdN {p q : MvPolynomial ℕ ℕ} (hq : q ≠ 0) (h : p ∣ q) : p.vars ⊆ q.vars := by
  rw [← vars_mapZ p, ← vars_mapZ q]
  exact vars_subset_of_dvdG (mapZ_ne_zero hq) (map_dvd _ h)

theorem vars_add_leftN (p q : MvPolynomial ℕ ℕ) : p.vars ⊆ (p + q).vars := by
  intro j hj
  obtain ⟨d, hd, hjd⟩ := (mem_vars_iff_mem_support j).1 hj
  refine (mem_vars_iff_mem_support j).2 ⟨d, ?_, hjd⟩
  rw [mem_support_iff] at hd ⊢
  rw [coeff_add]
  omega

theorem add_ne_zero_leftN {p : MvPolynomial ℕ ℕ} (hp : p ≠ 0) (q : MvPolynomial ℕ ℕ) : p + q ≠ 0 := by
  intro h
  obtain ⟨d, hd⟩ := support_nonempty.2 hp
  have := congrArg (coeff d) h
  rw [coeff_add, coeff_zero] at this
  rw [mem_support_iff] at hd
  omega

theorem mem_vars_multiset_prodZ {M : Multiset (MvPolynomial ℕ ℤ)} {j : ℕ} (h : j ∈ M.prod.vars) :
    ∃ p ∈ M, j ∈ p.vars := by
  classical
  induction M using Multiset.induction_on with
  | empty => simp at h
  | cons a M ih =>
    rw [Multiset.prod_cons] at h
    rcases Finset.mem_union.mp (vars_mul _ _ h) with h | h
    · exact ⟨a, Multiset.mem_cons_self _ _, h⟩
    · obtain ⟨p, hp, hj⟩ := ih h
      exact ⟨p, Multiset.mem_cons_of_mem hp, hj⟩

theorem exists_factor_of_mem_vars {A : MvPolynomial ℕ ℕ} (hA : A ≠ 0) {j : ℕ} (hj : j ∈ A.vars) :
    ∃ π ∈ UniqueFactorizationMonoid.factors (map (algebraMap ℕ ℤ) A), j ∈ π.vars := by
  classical
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod (mapZ_ne_zero hA)
  rw [← vars_mapZ, ← hu] at hj
  rcases Finset.mem_union.1 (vars_mul _ _ hj) with h | h
  · exact mem_vars_multiset_prodZ h
  · obtain ⟨c, -, hc⟩ := isUnit_iff_eq_C_of_isReduced.mp u.isUnit
    rw [hc, vars_C] at h
    simp at h

theorem exists_factor {A : MvPolynomial ℕ ℕ} (hA : A ≠ 0) (hA1 : A ≠ 1) :
    ∃ π, π ∈ UniqueFactorizationMonoid.factors (map (algebraMap ℕ ℤ) A) := by
  by_contra h
  push Not at h
  have h0 : UniqueFactorizationMonoid.factors (map (algebraMap ℕ ℤ) A) = 0 :=
    Multiset.eq_zero_of_forall_notMem h
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod (mapZ_ne_zero hA)
  rw [h0, Multiset.prod_zero, one_mul] at hu
  obtain ⟨c, hc, hcu⟩ := isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  rcases Int.isUnit_iff.mp hc with rfl | rfl
  · apply hA1; apply mapZ_injective; rw [← hu, hcu, map_one, map_one]
  · have := congrArg (coeff 0) (hu.symm.trans hcu)
    rw [coeff_map, coeff_C, if_pos rfl] at this
    have h2 : (0 : ℤ) ≤ (algebraMap ℕ ℤ) (coeff 0 A) := by simp
    omega

theorem vars_normSignG (π : MvPolynomial ℕ ℤ) : (normSign π).vars = π.vars := by
  unfold normSign; split_ifs
  · rfl
  · exact vars_neg π

theorem vars_factor {A : MvPolynomial ℕ ℕ} (hA : A ≠ 0) {π : MvPolynomial ℕ ℤ}
    (hπ : π ∈ UniqueFactorizationMonoid.factors (map (algebraMap ℕ ℤ) A)) : π.vars ⊆ A.vars := by
  rw [← vars_mapZ A]
  exact vars_subset_of_dvdG (mapZ_ne_zero hA) (UniqueFactorizationMonoid.dvd_of_mem_factors hπ)

/-! ### `ThG` and `Pow*`: non-vanishing, divisibility, variables -/

theorem rhoN_ne_zero (k : ℕ) : rhoN k ≠ 0 := by
  intro h
  have := congrArg (coeff 0) h
  simp [rhoN, coeff_X, coeff_one] at this

theorem ThG_ne_zero (μ : ℕ →₀ ℕ) (k l : ℕ) : ThG μ k l ≠ 0 := by
  unfold ThG; split_ifs
  · exact rhoN_ne_zero k
  · exact X_ne_zero _
  · exact X_ne_zero _

theorem PowS_ne_zero (μ : ℕ →₀ ℕ) (k : ℕ) {A : MvPolynomial ℕ ℕ} (hA : A ≠ 0) (B : MvPolynomial ℕ ℕ) :
    PowS μ k A B ≠ 0 := by
  classical
  unfold PowS
  refine mul_ne_zero (pow_ne_zero _ hA) (Multiset.prod_ne_zero fun h => ?_)
  obtain ⟨π, -, hπ⟩ := Multiset.mem_map.1 h
  exact Finset.prod_ne_zero_iff.2 (fun d _ => pow_ne_zero _ (ThG_ne_zero μ k _)) hπ

theorem ThG_dvd_PowS (μ : ℕ →₀ ℕ) (k : ℕ) {A B : MvPolynomial ℕ ℕ} {π : MvPolynomial ℕ ℤ}
    (hπ : π ∈ UniqueFactorizationMonoid.factors (map (algebraMap ℕ ℤ) A)) {d : ℕ →₀ ℕ}
    (hd : d ∈ B.support.erase 0) : ThG μ k (lam π d) ∣ PowS μ k A B := by
  unfold PowS
  refine Dvd.dvd.mul_left ?_ _
  refine dvd_trans ?_ (Multiset.dvd_prod (Multiset.mem_map_of_mem _ hπ))
  refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ hd)
  exact dvd_pow_self _ (by have := (Finset.mem_erase.1 hd).2; rwa [mem_support_iff] at this)

theorem A_dvd_PowS (μ : ℕ →₀ ℕ) (k : ℕ) {A B : MvPolynomial ℕ ℕ} (hc : constantCoeff B ≠ 0) :
    A ∣ PowS μ k A B := by
  unfold PowS
  exact dvd_trans (dvd_pow_self A hc) (dvd_mul_right _ _)

theorem vars_PowS {μ : ℕ →₀ ℕ} {k : ℕ} {A B : MvPolynomial ℕ ℕ} {j : ℕ}
    (h : j ∈ (PowS μ k A B).vars) :
    j ∈ A.vars ∨ ∃ π ∈ UniqueFactorizationMonoid.factors (map (algebraMap ℕ ℤ) A),
      ∃ d ∈ B.support.erase 0, j ∈ (ThG μ k (lam π d)).vars := by
  classical
  unfold PowS at h
  rcases Finset.mem_union.mp (vars_mul _ _ h) with h | h
  · exact Or.inl (vars_pow _ _ h)
  · right
    obtain ⟨p, hp, hj⟩ := mem_vars_multiset_prod h
    obtain ⟨π, hπ, rfl⟩ := Multiset.mem_map.mp hp
    refine ⟨π, hπ, ?_⟩
    obtain ⟨d, hd, hj⟩ := Finset.mem_biUnion.mp (vars_prod _ hj)
    exact ⟨d, hd, vars_pow _ _ hj⟩

theorem vars_rhoN {k j : ℕ} (h : j ∈ (rhoN k).vars) : j = Y k := by
  classical
  unfold rhoN at h
  rcases Finset.mem_union.1 (vars_add_subset _ _ h) with h | h
  · rwa [vars_X, Finset.mem_singleton] at h
  · simp at h

theorem Yk_mem_vars_rhoN (k : ℕ) : Y k ∈ (rhoN k).vars := by
  refine (mem_vars_iff_mem_support _).2 ⟨Finsupp.single (Y k) 1, ?_, by simp⟩
  have h0 : (0 : ℕ →₀ ℕ) ≠ Finsupp.single (Y k) 1 := (Finsupp.single_ne_zero.2 one_ne_zero).symm
  rw [mem_support_iff, rhoN, coeff_add, coeff_X, coeff_one, if_neg h0]
  simp

theorem vars_ThG {μ : ℕ →₀ ℕ} {k l j : ℕ} (h : j ∈ (ThG μ k l).vars) :
    (IsConvG μ l ∧ (j = Y k ∨ (expoM l ≠ μ ∧ j = idx (rhoZ k) (monomial (expoM l - μ) 1)))) ∨
      (¬ IsConvG μ l ∧ j = l) := by
  unfold ThG at h
  split_ifs at h with hc he
  · exact Or.inl ⟨hc, Or.inl (vars_rhoN h)⟩
  · rw [vars_X, Finset.mem_singleton] at h
    exact Or.inl ⟨hc, Or.inr ⟨he, h⟩⟩
  · rw [vars_X, Finset.mem_singleton] at h
    exact Or.inr ⟨hc, h⟩

/-- The children of `λ(π, d)`: the variables of `d`, the variables of `A`, and their children. -/
theorem lam_children {A : MvPolynomial ℕ ℕ} (hA : A ≠ 0) {π : MvPolynomial ℕ ℤ}
    (hπ : π ∈ UniqueFactorizationMonoid.factors (map (algebraMap ℕ ℤ) A)) {d : ℕ →₀ ℕ} (hd : d ≠ 0)
    {i : ℕ} (hi : i ∈ (base (lam π d)).vars ∪ (expo (lam π d)).vars) :
    i ∈ d.support ∨ ∃ m ∈ A.vars, i = m ∨ (1 ≤ m ∧ i ∈ (base m).vars ∪ (expo m).vars) := by
  classical
  by_cases h : ∃ m, 1 ≤ m ∧ normSign π = X m
  · obtain ⟨m, hm, hπm⟩ := h
    obtain ⟨-, hb, he⟩ := lam_spec_var hm hπm d
    have hmA : m ∈ A.vars := by
      rw [← vars_mapZ]
      refine mem_vars_of_X_dvd (mapZ_ne_zero hA) ?_
      rw [← hπm]
      exact dvd_trans (normSign_dvdG π) (UniqueFactorizationMonoid.dvd_of_mem_factors hπ)
    rw [hb, he] at hi
    rcases Finset.mem_union.1 hi with hi | hi
    · exact Or.inr ⟨m, hmA, Or.inr ⟨hm, Finset.mem_union_left _ hi⟩⟩
    · rcases Finset.mem_union.1 (vars_mul _ _ hi) with hi | hi
      · exact Or.inr ⟨m, hmA, Or.inr ⟨hm, Finset.mem_union_right _ hi⟩⟩
      · rw [vars_monomial one_ne_zero] at hi
        exact Or.inl hi
  · obtain ⟨-, hb, he⟩ := lam_spec_else hA hπ h hd
    rw [hb, he] at hi
    rcases Finset.mem_union.1 hi with hi | hi
    · rw [vars_normSignG] at hi
      exact Or.inr ⟨i, vars_factor hA hπ hi, Or.inl rfl⟩
    · rw [vars_monomial one_ne_zero] at hi
      exact Or.inl hi

/-! ### 5.1 (ii): m-free closed sets of indices -/

/-- A closed set of indices `≥ 1` without index of m-type. -/
def MFreeSet (μ : ℕ →₀ ℕ) (S : Finset ℕ) : Prop :=
  (∀ l ∈ S, 1 ≤ l) ∧ (∀ l ∈ S, ∀ j ∈ (base l).vars ∪ (expo l).vars, j ≠ 0 → j ∈ S) ∧
    ∀ l ∈ S, ¬ IsConvG μ l

/-- The variables of `p` lie in an m-free closed set containing `S0`. -/
def CovG (μ : ℕ →₀ ℕ) (S0 : Finset ℕ) (p : MvPolynomial ℕ ℕ) : Prop :=
  ∃ S, S0 ⊆ S ∧ MFreeSet μ S ∧ ∀ j ∈ p.vars, j ≠ 0 → j ∈ S

theorem MFreeSet.union {μ : ℕ →₀ ℕ} {S T : Finset ℕ} (hS : MFreeSet μ S) (hT : MFreeSet μ T) :
    MFreeSet μ (S ∪ T) := by
  refine ⟨fun l hl => ?_, fun l hl j hj hj0 => ?_, fun l hl => ?_⟩
  · rcases Finset.mem_union.1 hl with h | h
    · exact hS.1 l h
    · exact hT.1 l h
  · rcases Finset.mem_union.1 hl with h | h
    · exact Finset.mem_union_left _ (hS.2.1 l h j hj hj0)
    · exact Finset.mem_union_right _ (hT.2.1 l h j hj hj0)
  · rcases Finset.mem_union.1 hl with h | h
    · exact hS.2.2 l h
    · exact hT.2.2 l h

theorem covG_union {μ : ℕ →₀ ℕ} {S0 : Finset ℕ} {p q r : MvPolynomial ℕ ℕ}
    (hv : r.vars ⊆ p.vars ∪ q.vars) (hp : CovG μ S0 p) (hq : CovG μ S0 q) : CovG μ S0 r := by
  obtain ⟨S, hS0, hS, hpS⟩ := hp
  obtain ⟨T, hT0, hT, hqT⟩ := hq
  refine ⟨S ∪ T, hS0.trans Finset.subset_union_left, hS.union hT, fun j hj hj0 => ?_⟩
  rcases Finset.mem_union.1 (hv hj) with h | h
  · exact Finset.mem_union_left _ (hpS j h hj0)
  · exact Finset.mem_union_right _ (hqT j h hj0)

theorem covG_PowS {μ : ℕ →₀ ℕ} {k : ℕ} {S0 : Finset ℕ} (hY : Y k ∈ S0)
    {A B : MvPolynomial ℕ ℕ} (hA : A ≠ 0) (hcA : CovG μ S0 A) (hcB : CovG μ S0 B) :
    CovG μ S0 (PowS μ k A B) := by
  classical
  obtain ⟨SA, hSA0, hSA, hAS⟩ := hcA
  obtain ⟨SB, hSB0, hSB, hBS⟩ := hcB
  set S := SA ∪ SB with hSdef
  have hS : MFreeSet μ S := hSA.union hSB
  have hS0 : S0 ⊆ S := hSA0.trans Finset.subset_union_left
  -- children of the new indices
  have hch : ∀ π ∈ UniqueFactorizationMonoid.factors (map (algebraMap ℕ ℤ) A), ∀ d ∈ B.support.erase 0,
      ∀ i ∈ (base (lam π d)).vars ∪ (expo (lam π d)).vars, i ≠ 0 → i ∈ S := by
    intro π hπ d hd i hi hi0
    have hd0 := Finset.ne_of_mem_erase hd
    rcases lam_children hA hπ hd0 hi with h | ⟨m, hm, rfl | ⟨hm1, hmi⟩⟩
    · exact Finset.mem_union_right _
        (hBS i ((mem_vars_iff_mem_support i).2 ⟨d, Finset.mem_of_mem_erase hd, h⟩) hi0)
    · exact Finset.mem_union_left _ (hAS _ hm hi0)
    · exact Finset.mem_union_left _ (hSA.2.1 m (hAS m hm (by omega)) i hmi hi0)
  have key : ∀ j ∈ (PowS μ k A B).vars, j ≠ 0 → j ∈ S ∨
      (1 ≤ j ∧ (∀ i ∈ (base j).vars ∪ (expo j).vars, i ≠ 0 → i ∈ S) ∧ ¬ IsConvG μ j) := by
    intro j hj hj0
    rcases vars_PowS hj with h | ⟨π, hπ, d, hd, hj⟩
    · exact Or.inl (Finset.mem_union_left _ (hAS j h hj0))
    have hd0 := Finset.ne_of_mem_erase hd
    rcases vars_ThG hj with ⟨hc, rfl | ⟨he, rfl⟩⟩ | ⟨hc, rfl⟩
    · exact Or.inl (hS0 hY)
    · right
      have hne : expoM (lam π d) - μ ≠ 0 := fun h0 =>
        he (le_antisymm (tsub_eq_zero_iff_le.mp h0) hc.2)
      obtain ⟨h1, hb, hex⟩ := idx_spec (isBase_rhoZ k) (⟨_, hne, rfl⟩ : IsExpMonomial
        (monomial (expoM (lam π d) - μ) (1 : ℤ)))
      refine ⟨h1, fun i hi hi0 => ?_, fun hc' => ?_⟩
      · rw [hb, hex] at hi
        rcases Finset.mem_union.1 hi with hi | hi
        · rw [rhoZ] at hi
          rcases Finset.mem_union.1 (vars_add_subset _ _ hi) with hi | hi
          · rw [vars_X, Finset.mem_singleton] at hi; rw [hi]; exact hS0 hY
          · simp at hi
        · rw [vars_monomial one_ne_zero] at hi
          refine hch π hπ d hd i (Finset.mem_union_right _ ?_) hi0
          rw [expo_eq_M, vars_monomial one_ne_zero]
          exact Finsupp.support_tsub hi
      · have := hc'.1
        rw [hb] at this
        exact (inA_X_add_one (Y k)).2.2.2 0 this
    · exact Or.inr ⟨one_le_lam hA hπ hd0, hch π hπ d hd, hc⟩
  refine ⟨S ∪ (PowS μ k A B).vars.erase 0, hS0.trans Finset.subset_union_left, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro l hl
    rcases Finset.mem_union.1 hl with h | h
    · exact hS.1 l h
    · rcases key l (Finset.mem_of_mem_erase h) (Finset.ne_of_mem_erase h) with h' | h'
      · exact hS.1 l h'
      · exact h'.1
  · intro l hl i hi hi0
    rcases Finset.mem_union.1 hl with h | h
    · exact Finset.mem_union_left _ (hS.2.1 l h i hi hi0)
    · rcases key l (Finset.mem_of_mem_erase h) (Finset.ne_of_mem_erase h) with h' | h'
      · exact Finset.mem_union_left _ (hS.2.1 l h' i hi hi0)
      · exact Finset.mem_union_left _ (h'.2.1 i hi hi0)
  · intro l hl
    rcases Finset.mem_union.1 hl with h | h
    · exact hS.2.2 l h
    · rcases key l (Finset.mem_of_mem_erase h) (Finset.ne_of_mem_erase h) with h' | h'
      · exact hS.2.2 l h'
      · exact h'.2.2
  · intro j hj hj0
    exact Finset.mem_union_right _ (Finset.mem_erase.2 ⟨hj0, hj⟩)

theorem PHat_ne_zero (μ : ℕ →₀ ℕ) (k : ℕ) (e : Natfunbasis.UnaryExpr) : PHat μ k e ≠ 0 := by
  induction e with
  | one => exact one_ne_zero
  | var x => exact X_ne_zero _
  | add a b ha _ => exact add_ne_zero_leftN ha _
  | mul a b ha hb => exact mul_ne_zero ha hb
  | pow a b ha _ => exact PowS_ne_zero μ k ha _

/-- 5.1 (ii): the variables of `P^(e)` lie in an m-free closed set containing `S0`. -/
theorem covG_PHat {μ : ℕ →₀ ℕ} {k : ℕ} {S0 : Finset ℕ} (hS0 : MFreeSet μ S0) (hY : Y k ∈ S0)
    (e : Natfunbasis.UnaryExpr) : CovG μ S0 (PHat μ k e) := by
  classical
  have base0 : ∀ p : MvPolynomial ℕ ℕ, (∀ j ∈ p.vars, j = 0) → CovG μ S0 p := fun p hp =>
    ⟨S0, subset_rfl, hS0, fun j hj hj0 => absurd (hp j hj) hj0⟩
  induction e with
  | one => exact base0 _ (by simp [PHat])
  | var x => exact base0 _ (fun j hj => by
      simpa [PHat, vars_X] using hj)
  | add a b ha hb => exact covG_union (vars_add_subset _ _) ha hb
  | mul a b ha hb => exact covG_union (vars_mul _ _) ha hb
  | pow a b ha hb => exact covG_PowS hY (PHat_ne_zero μ k a) ha hb

/-! ### 5.2: marked variables -/

/-- `OO`: the indices `o ≠ Y_(k-1)` whose closed world contains `Y_(k-1)`. -/
def OOG (k j : ℕ) : Prop := j ≠ Y (k - 1) ∧ Y (k - 1) ∈ closureL {j}

/-- `p` is marked: one of its variables is in `OO`. -/
def MarkedG (k : ℕ) (p : MvPolynomial ℕ ℕ) : Prop := ∃ j ∈ p.vars, OOG k j

theorem OOG.ne_zero {k j : ℕ} (h : OOG k j) : j ≠ 0 := by
  obtain ⟨-, l, hl, hl0, -⟩ := mem_closureL.mp h.2
  rw [Finset.mem_singleton] at hl
  subst hl; exact hl0

theorem closure_child {j i t : ℕ} (hc : ChildIdx j i) (h : t ∈ closureL {i}) : t ∈ closureL {j} := by
  obtain ⟨ht0, l, hl, -, hr⟩ := mem_closureL.mp h
  rw [Finset.mem_singleton] at hl
  subst hl
  exact mem_closureL.mpr ⟨ht0, j, Finset.mem_singleton_self _, by have := hc.1; omega,
    Relation.ReflTransGen.head hc hr⟩

theorem OOG_of_child {k j i : ℕ} (hj : 1 ≤ j) (hne : j ≠ Y (k - 1)) (hi : i ∈ (base j).vars ∪ (expo j).vars)
    (h : OOG k i) : OOG k j :=
  ⟨hne, closure_child ⟨hj, h.ne_zero, hi⟩ (by
    by_cases hiY : i = Y (k - 1)
    · rw [hiY]; exact subset_closureL _ (Finset.mem_singleton_self _) (by
        rw [← hiY]; exact h.ne_zero)
    · exact h.2)⟩

/-- A closed world containing `Y_(k-1)` from an `OO` index. -/
theorem OOG.child {k j : ℕ} (h : OOG k j) :
    ∃ i, ChildIdx j i ∧ (i = Y (k - 1) ∨ OOG k i) := by
  obtain ⟨hne, hcl⟩ := h
  obtain ⟨-, l, hl, -, hr⟩ := mem_closureL.mp hcl
  rw [Finset.mem_singleton] at hl
  subst hl
  rcases hr.cases_head with h | ⟨c, hc, hcr⟩
  · exact absurd h hne
  · refine ⟨c, hc, ?_⟩
    by_cases hcY : c = Y (k - 1)
    · exact Or.inl hcY
    · exact Or.inr ⟨hcY, mem_closureL.mpr ⟨(mem_closureL.mp hcl).1, c, Finset.mem_singleton_self _,
        hc.2.1, hcr⟩⟩

/-- A child of an `OO` index, or `Y_(k-1)` itself, puts `j` in `OO` (if `j ≠ Y_(k-1)`). -/
theorem OOG_of_child' {k j i : ℕ} (hj : 1 ≤ j) (hne : j ≠ Y (k - 1))
    (hi : i ∈ (base j).vars ∪ (expo j).vars) (h : i = Y (k - 1) ∨ OOG k i) (hk : 2 ≤ k) : OOG k j := by
  rcases h with rfl | h
  · have hY0 : Y (k - 1) ≠ 0 := by have := Y_pos (j := k - 1) (by omega); omega
    exact ⟨hne, closure_child ⟨hj, hY0, hi⟩ (subset_closureL _ (Finset.mem_singleton_self _) hY0)⟩
  · exact OOG_of_child hj hne hi h

theorem Y_pred_spec {k : ℕ} (hk : 2 ≤ k) :
    base (Y (k - 1)) = X 0 ∧ expo (Y (k - 1)) = X (Y (k - 2)) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  obtain ⟨-, hb, he⟩ := Y_succ_spec n
  simpa using ⟨hb, he⟩

theorem OOG_Yk {k : ℕ} (hk : 2 ≤ k) : OOG k (Y k) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  have hY1 : Y (n + 1) ≠ 0 := by have := Y_pos (j := n + 1) (by omega); omega
  refine OOG_of_child' (i := Y (n + 1)) (Y_pos (by omega)) ?_ ?_ (Or.inl (by simp)) (by omega)
  · intro h; have := Y_strictMono.injective h; omega
  · rw [(Y_succ_spec (n + 1)).2.2, vars_X]
    exact Finset.mem_union_right _ (Finset.mem_singleton_self _)

theorem one_le_totalDegree_monomial {d : ℕ →₀ ℕ} (hd : d ≠ 0) :
    1 ≤ (monomial d (1 : ℤ)).totalDegree := by
  by_contra h
  have h0 : (monomial d (1 : ℤ)).totalDegree = 0 := by omega
  rw [totalDegree_eq_zero_iff_eq_C, coeff_monomial, if_neg hd, C_0] at h0
  exact one_ne_zero (monomial_eq_zero.mp h0)

/-- `X_(l(p_m, q_m d))` is not `Y_(k-1)` (its exponent has degree `≥ 2`). -/
theorem lam_var_ne_Y {π : MvPolynomial ℕ ℤ} {m : ℕ} (hm : 1 ≤ m) (hπm : normSign π = X m)
    {d : ℕ →₀ ℕ} (hd : d ≠ 0) {k : ℕ} (hk : 2 ≤ k) : lam π d ≠ Y (k - 1) := by
  intro h
  have he := (lam_spec_var hm hπm d).2.2
  rw [h, (Y_pred_spec hk).2] at he
  have h1 := congrArg totalDegree he
  rw [totalDegree_X, totalDegree_mul_of_isDomain (expo_ne_zero m)
    ((monomial_eq_zero).not.mpr one_ne_zero)] at h1
  have h2 := one_le_totalDegree_monomial hd
  have h3 : 1 ≤ (expo m).totalDegree := by
    rw [expo_eq_M]; exact one_le_totalDegree_monomial (expoM_ne_zero m)
  omega

theorem marked_ThG_conv {μ : ℕ →₀ ℕ} {k l : ℕ} (hk : 2 ≤ k) (hc : IsConvG μ l) :
    MarkedG k (ThG μ k l) := by
  unfold ThG
  rw [if_pos hc]
  split_ifs with he
  · exact ⟨Y k, Yk_mem_vars_rhoN k, OOG_Yk hk⟩
  · have hne : expoM l - μ ≠ 0 := fun h0 => he (le_antisymm (tsub_eq_zero_iff_le.mp h0) hc.2)
    obtain ⟨h1, hb, -⟩ := idx_spec (isBase_rhoZ k) (⟨_, hne, rfl⟩ : IsExpMonomial
      (monomial (expoM l - μ) (1 : ℤ)))
    refine ⟨_, by rw [vars_X]; exact Finset.mem_singleton_self _, ?_⟩
    refine OOG_of_child h1 (fun h => ?_) (i := Y k) ?_ (OOG_Yk hk)
    · have := (Y_pred_spec hk).1
      rw [← h, hb] at this
      exact (inA_X_add_one (Y k)).2.2.2 0 this
    · rw [hb, rhoZ]
      refine Finset.mem_union_left _ ?_
      refine (mem_vars_iff_mem_support _).2 ⟨Finsupp.single (Y k) 1, ?_, by simp⟩
      have h0 : (0 : ℕ →₀ ℕ) ≠ Finsupp.single (Y k) 1 := (Finsupp.single_ne_zero.2 one_ne_zero).symm
      rw [mem_support_iff, coeff_add, coeff_X, coeff_one, if_neg h0]
      simp

theorem marked_ThG {μ : ℕ →₀ ℕ} {k l : ℕ} (hk : 2 ≤ k) (h : OOG k l) : MarkedG k (ThG μ k l) := by
  by_cases hc : IsConvG μ l
  · exact marked_ThG_conv hk hc
  · unfold ThG
    rw [if_neg hc]
    exact ⟨l, by rw [vars_X]; exact Finset.mem_singleton_self _, h⟩

/-- 5.2 (1): a factor `π` of `A` containing an index of `OO` gives an index `λ(π, d)` in `OO`. -/
theorem OOG_lam_base {A : MvPolynomial ℕ ℕ} (hA : A ≠ 0) {π : MvPolynomial ℕ ℤ}
    (hπ : π ∈ UniqueFactorizationMonoid.factors (map (algebraMap ℕ ℤ) A)) {d : ℕ →₀ ℕ} (hd : d ≠ 0)
    {k j : ℕ} (hk : 2 ≤ k) (hj : j ∈ π.vars) (hO : OOG k j) : OOG k (lam π d) := by
  by_cases h : ∃ m, 1 ≤ m ∧ normSign π = X m
  · obtain ⟨m, hm, hπm⟩ := h
    have hjm : j = m := by
      rw [← vars_normSignG, hπm, vars_X, Finset.mem_singleton] at hj; exact hj
    subst hjm
    obtain ⟨h1, hb, he⟩ := lam_spec_var hm hπm d
    obtain ⟨i, hi, hiO⟩ := hO.child
    refine OOG_of_child' h1 (lam_var_ne_Y hm hπm hd hk) (i := i) ?_ hiO hk
    rw [hb, he]
    rcases Finset.mem_union.1 hi.2.2 with h' | h'
    · exact Finset.mem_union_left _ h'
    · refine Finset.mem_union_right _ ?_
      exact vars_subset_of_dvdG (mul_ne_zero (expo_ne_zero _) ((monomial_eq_zero).not.mpr one_ne_zero))
        (dvd_mul_right _ _) h'
  · obtain ⟨h1, hb, he⟩ := lam_spec_else hA hπ h hd
    refine OOG_of_child h1 (fun hY => ?_) (i := j) ?_ hO
    · have := (Y_pred_spec hk).1
      rw [← hY, hb] at this
      rw [← vars_normSignG, this, vars_X, Finset.mem_singleton] at hj
      exact hO.ne_zero hj
    · rw [hb, vars_normSignG]; exact Finset.mem_union_left _ hj

/-- 5.2 (2): a monomial `d` containing an index of `OO` gives an index `λ(π, d)` in `OO`. -/
theorem OOG_lam_exp {A : MvPolynomial ℕ ℕ} (hA : A ≠ 0) {π : MvPolynomial ℕ ℤ}
    (hπ : π ∈ UniqueFactorizationMonoid.factors (map (algebraMap ℕ ℤ) A)) {d : ℕ →₀ ℕ}
    {k j : ℕ} (hk : 2 ≤ k) (hj : j ∈ d.support) (hO : OOG k j) : OOG k (lam π d) := by
  have hd : d ≠ 0 := by rintro rfl; simp at hj
  have hjd : j ∈ (monomial d (1 : ℤ)).vars := by rw [vars_monomial one_ne_zero]; exact hj
  by_cases h : ∃ m, 1 ≤ m ∧ normSign π = X m
  · obtain ⟨m, hm, hπm⟩ := h
    obtain ⟨h1, -, he⟩ := lam_spec_var hm hπm d
    refine OOG_of_child h1 (lam_var_ne_Y hm hπm hd hk) (i := j) ?_ hO
    rw [he]
    refine Finset.mem_union_right _ ?_
    exact vars_subset_of_dvdG (mul_ne_zero (expo_ne_zero _) ((monomial_eq_zero).not.mpr one_ne_zero))
      (dvd_mul_left _ _) hjd
  · obtain ⟨h1, -, he⟩ := lam_spec_else hA hπ h hd
    refine OOG_of_child h1 (fun hY => ?_) (i := j) (by rw [he]; exact Finset.mem_union_right _ hjd) hO
    have := (Y_pred_spec hk).2
    rw [← hY, he] at this
    rw [this, vars_X, Finset.mem_singleton] at hjd
    subst hjd
    obtain ⟨-, l, hl, -, hr⟩ := mem_closureL.mp hO.2
    rw [Finset.mem_singleton] at hl
    subst hl
    have h2 := reach_le hr
    have h3 := Y_lt_succ (k - 2)
    rw [show k - 2 + 1 = k - 1 by omega] at h3
    omega

theorem MarkedG.mono {k : ℕ} {p q : MvPolynomial ℕ ℕ} (h : p.vars ⊆ q.vars) (hp : MarkedG k p) :
    MarkedG k q := by
  obtain ⟨j, hj, hO⟩ := hp
  exact ⟨j, h hj, hO⟩

theorem marked_PowS_left {μ : ℕ →₀ ℕ} {k : ℕ} (hk : 2 ≤ k) {A B : MvPolynomial ℕ ℕ} (hA : A ≠ 0)
    (hB : B ≠ 0) (hm : MarkedG k A) : MarkedG k (PowS μ k A B) := by
  classical
  by_cases hc : constantCoeff B ≠ 0
  · exact hm.mono (vars_subset_of_dvdN (PowS_ne_zero μ k hA B) (A_dvd_PowS μ k hc))
  push Not at hc
  obtain ⟨d, hd⟩ := support_nonempty.2 hB
  have hd0 : d ≠ 0 := by
    rintro rfl
    rw [mem_support_iff, ← constantCoeff_eq] at hd
    exact hd hc
  obtain ⟨j, hj, hO⟩ := hm
  obtain ⟨π, hπ, hjπ⟩ := exists_factor_of_mem_vars hA hj
  have hde : d ∈ B.support.erase 0 := Finset.mem_erase.2 ⟨hd0, hd⟩
  exact (marked_ThG hk (OOG_lam_base hA hπ hd0 hk hjπ hO)).mono
    (vars_subset_of_dvdN (PowS_ne_zero μ k hA B) (ThG_dvd_PowS μ k hπ hde))

theorem marked_PowS_right {μ : ℕ →₀ ℕ} {k : ℕ} (hk : 2 ≤ k) {A B : MvPolynomial ℕ ℕ} (hA : A ≠ 0)
    (hA1 : A ≠ 1) (hm : MarkedG k B) : MarkedG k (PowS μ k A B) := by
  classical
  obtain ⟨j, hj, hO⟩ := hm
  obtain ⟨d, hd, hjd⟩ := (mem_vars_iff_mem_support j).1 hj
  have hd0 : d ≠ 0 := by rintro rfl; simp at hjd
  obtain ⟨π, hπ⟩ := exists_factor hA hA1
  have hde : d ∈ B.support.erase 0 := Finset.mem_erase.2 ⟨hd0, hd⟩
  exact (marked_ThG hk (OOG_lam_exp hA hπ hk hjd hO)).mono
    (vars_subset_of_dvdN (PowS_ne_zero μ k hA B) (ThG_dvd_PowS μ k hπ hde))

theorem PowS_eq_Pow {μ : ℕ →₀ ℕ} {k : ℕ} {A B : MvPolynomial ℕ ℕ}
    (h : ∀ π ∈ UniqueFactorizationMonoid.factors (map (algebraMap ℕ ℤ) A), ∀ d ∈ B.support.erase 0,
      ¬ IsConvG μ (lam π d)) : PowS μ k A B = Pow A B := by
  unfold PowS Pow
  congr 1
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun π hπ => Finset.prod_congr rfl fun d hd => ?_)
  unfold ThG
  rw [if_neg (h π hπ d hd)]

theorem Pow_one_left (B : MvPolynomial ℕ ℕ) : Pow 1 B = 1 := by
  unfold Pow
  rw [map_one, UniqueFactorizationMonoid.factors_one]
  simp

/-- Lemma 5.2: `P^(e) = P(h)`, or `P^(e)` is marked. -/
theorem lemma52 {μ : ℕ →₀ ℕ} {k : ℕ} (hk : 2 ≤ k) (e : Natfunbasis.UnaryExpr) :
    PHat μ k e = P (Natfunbasis.NaturalFunction.ofExpr e) ∨ MarkedG k (PHat μ k e) := by
  classical
  induction e with
  | one => left; rw [Natfunbasis.NaturalFunction.ofExpr_one, P_one]; rfl
  | var x => left; show X 0 = P input; rw [P_input]
  | add a b ha hb =>
    show PHat μ k a + PHat μ k b = P (Natfunbasis.NaturalFunction.ofExpr a +
      Natfunbasis.NaturalFunction.ofExpr b) ∨ MarkedG k (PHat μ k a + PHat μ k b)
    rw [P_add]
    rcases ha with ha | ha
    · rcases hb with hb | hb
      · left; rw [ha, hb]
      · right; rw [add_comm]; exact hb.mono (vars_add_leftN _ _)
    · right; exact ha.mono (vars_add_leftN _ _)
  | mul a b ha hb =>
    show PHat μ k a * PHat μ k b = P (Natfunbasis.NaturalFunction.ofExpr a *
      Natfunbasis.NaturalFunction.ofExpr b) ∨ MarkedG k (PHat μ k a * PHat μ k b)
    rw [P_mul]
    have hA := PHat_ne_zero μ k a
    have hB := PHat_ne_zero μ k b
    rcases ha with ha | ha
    · rcases hb with hb | hb
      · left; rw [ha, hb]
      · right; exact hb.mono (vars_subset_of_dvdN (mul_ne_zero hA hB) (dvd_mul_left _ _))
    · right; exact ha.mono (vars_subset_of_dvdN (mul_ne_zero hA hB) (dvd_mul_right _ _))
  | pow a b ha hb =>
    show PowS μ k (PHat μ k a) (PHat μ k b) = P (Natfunbasis.NaturalFunction.ofExpr a ^
      Natfunbasis.NaturalFunction.ofExpr b) ∨ MarkedG k (PowS μ k (PHat μ k a) (PHat μ k b))
    rw [P_pow]
    have hA := PHat_ne_zero μ k a
    have hB := PHat_ne_zero μ k b
    rcases ha with ha | ha
    · by_cases hconv : ∃ π ∈ UniqueFactorizationMonoid.factors (map (algebraMap ℕ ℤ) (PHat μ k a)),
          ∃ d ∈ (PHat μ k b).support.erase 0, IsConvG μ (lam π d)
      · right
        obtain ⟨π, hπ, d, hd, hc⟩ := hconv
        exact (marked_ThG_conv hk hc).mono
          (vars_subset_of_dvdN (PowS_ne_zero μ k hA _) (ThG_dvd_PowS μ k hπ hd))
      · push Not at hconv
        rcases hb with hb | hb
        · left; rw [PowS_eq_Pow hconv, ha, hb]
        · by_cases hA1 : PHat μ k a = 1
          · left
            rw [PowS_eq_Pow hconv, ← ha, hA1, Pow_one_left, Pow_one_left]
          · right; exact marked_PowS_right hk hA hA1 hb
    · right; exact marked_PowS_left hk hA hB ha

/-! ## Section 3: Prop B (c) -/

-- Route of the proof of Case AD (same notions as the paper, shorter route): by Lemma TS
-- (`towerSkeleton`) the AD levels `Y_(a+1), ..., Y_k` do not enlarge the span of the exponents
-- (`expSpan_levelWorld_stable`), so the dependence (+) of `λ_(ρ*)` is a `ℚ`-combination `u` of the formal
-- exponents of `U_a`; `u` and `M Λ_0` are polynomials in the generators of the free world `U_(a-1)` with the
-- same value `m(r) ln r` (relation D*), hence equal; the `Λ_0`-coefficient then writes the monomial `M` in
-- the span of `1` and the `q_l` (`l ∈ U_a`, `p_l = X_0`), which (#) excludes (`worldZero_mFree`). The
-- sub-cases K / R and the relations (R_j) are not needed.
/-- Case AD of Prop B is impossible: `λ_(ρ*) = ln(y_k + 1)` is not in the span of the exponents of `U_k`. -/
theorem propB_caseAD (hSC : SchanuelConjecture) {G m : NatFun} (_hG : ¬ IsPure G) (hm : IsChosenAtom G m)
    {k : ℕ} (hk : (worldG G).G + 2 ≤ k) {r : ℝ} (hr : 1 < r) (hrθ : r < Real.exp (Real.exp (-1)))
    (hcross : value (input ^ m) r = value (V k) r + 1) :
    Real.log (tau (Y k) r + 1) ∉ (levelWorldG (worldG G) k).expSpan r := by
  classical
  intro hmem
  have hr0 : (0 : ℝ) < r := by linarith
  have hr2 : r < 2 := hrθ.trans exp_exp_neg_one_lt_two
  have hk1 : 1 ≤ k := by omega
  obtain ⟨μ, hμG, hPm, hμ0⟩ := hm.1
  set WG := worldG G with hWG
  set U : ℕ → World := levelWorld WG with hUdef
  have hU : ∀ j, IsLevelExtension WG (U j) j := fun j => ⟨rfl, rfl⟩
  change Real.log (tau (Y k) r + 1) ∈ (U k).expSpan r at hmem
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  set y := tau (Y (k' + 1)) r with hydef
  have hy0 : 0 < y := tau_pos _ hr0
  have hcross' : r ^ value m r = y + 1 := by
    rw [value_pow _ _ hr0, value_input hr0, value_V_eq_tau hr0] at hcross; exact hcross
  set lam := Real.log (y + 1) with hlamdef
  have hlam : lam = value m r * Real.log r := by
    rw [hlamdef, ← hcross', Real.log_rpow hr0]
  have hexp_lam : Real.exp lam = y + 1 := Real.exp_log (by linarith)
  -- the level step `Y_k` is algebraic (as in `propB'`)
  have hA : IsAlgebraic ((U k').K r) (tau (Y (k' + 1)) r) := by
    have hmem' := hmem
    have hstep := stepRel_index (A := U k') (B := U (k' + 1)) (levelWorld_L_succ WG k') rfl
      (Y_succ_spec k').1 hr0
    rw [hstep.expSpan_eq, Submodule.mem_span_insert] at hmem'
    obtain ⟨a, s, hs, hls⟩ := hmem'
    obtain ⟨n, hn, hns⟩ := exp_mul_mem_of_span ((U k').K r) _
      (by rintro _ ⟨w, hw, rfl⟩; exact (U k').exp_expVal_mem_K hr0 hw) hs
    set u := expVal r (Sum.inl (Y (k' + 1))) with hudef
    have hu : Real.exp u = y := exp_expVal_inl (Y_succ_spec k').1 hr0
    refine isAlg_of_rel _ hy0 (pow_mem hns a.den) (by positivity) (N := n * a.den)
      (Nat.mul_pos hn a.den_pos) (n * a.num) ?_
    have h1 : (y + 1) ^ (n * a.den) = Real.exp (((n * a.den : ℕ) : ℝ) * lam) := by
      rw [Real.exp_nat_mul, hexp_lam]
    have h2 : y ^ ((n : ℤ) * a.num) = Real.exp ((((n : ℤ) * a.num : ℤ) : ℝ) * u) := by
      rw [exp_int_mul', hu]
    have h3 : Real.exp (n * s) ^ a.den = Real.exp (a.den * (n * s)) := (Real.exp_nat_mul _ _).symm
    show (y + 1) ^ (n * a.den) = y ^ ((n : ℤ) * a.num) * Real.exp (n * s) ^ a.den
    rw [h1, h2, h3, ← Real.exp_add]
    congr 1
    rw [hls, Rat.smul_def]
    have : ((a.den : ℝ) * (a : ℝ)) = (a.num : ℝ) := by exact_mod_cast Rat.den_mul_eq_num a
    push_cast
    linear_combination ((n : ℝ) * u) * this
  -- Lemma TS
  obtain ⟨-, -, a, ha, hak, hfree, hAD⟩ := towerSkeleton hSC hr hr2 WG U hU hk (by
    rw [Nat.add_sub_cancel]; exact hA)
  have hj0 := WG.j0_spec.2.2
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hfree
  have hb1 : 1 ≤ b := by omega
  -- `λ_(ρ*)` lies in the span of the exponents of `U_a`
  have hstab := expSpan_levelWorld_stable WG hr0 hAD (k' + 1 - (b + 1)) (by omega)
  rw [show b + 1 + (k' + 1 - (b + 1)) = k' + 1 by omega] at hstab
  rw [hstab, World.expSpan_eq_map] at hmem
  obtain ⟨u, hu, hev⟩ := hmem
  rw [SetLike.mem_coe] at hu
  have hev' : ev r u = lam := hev
  -- `u` is a polynomial in the generators of `U_(a-1)`, which is free
  have huP : u ∈ (U b).PW := by
    rw [expIdx_levelWorld_succ, Set.image_insert_eq, Submodule.mem_span_insert] at hu
    obtain ⟨c, z, hz, rfl⟩ := hu
    refine Subalgebra.add_mem _ (Subalgebra.smul_mem _ ?_ c) (World.span_formalExp_le _ hz)
    obtain ⟨-, hb, he⟩ := Y_succ_spec b
    show formalExp (Sum.inl (Y (b + 1))) ∈ (U b).PW
    simp only [formalExp, hb, he]
    refine Subalgebra.mul_mem _ ?_ (X_mem_supported.mpr (Or.inr ⟨X 0, (U b).X0_mem, rfl⟩))
    simp only [map_X, rename_X]
    exact X_mem_supported.mpr (Or.inl (Or.inr ⟨Y b, Y_mem_levelWorld WG hb1, rfl⟩))
  set Mq : MvPolynomial GVar ℚ := monomial (mGV μ) 1 * X (Sum.inr (X 0)) with hMq
  have hMP : Mq ∈ (U b).PW := by
    refine Subalgebra.mul_mem _ ?_ (X_mem_supported.mpr (Or.inr ⟨X 0, (U b).X0_mem, rfl⟩))
    show (monomial (mGV μ) 1 : MvPolynomial GVar ℚ) ∈ supported ℚ (U b).genVars
    rw [mem_supported, vars_monomial one_ne_zero]
    intro v hv
    simp only [Finset.mem_coe, mGV] at hv
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hv)
    by_cases hj0 : j = 0
    · subst hj0; exact Or.inl (Or.inl rfl)
    · refine Or.inl (Or.inr ⟨j, Finset.mem_union_left _ ?_, rfl⟩)
      exact (isWorldOfG_worldG G).1.1 j ((mem_vars_iff_mem_support j).2 ⟨μ, hμG, hj⟩) hj0
  have hevM : ev r Mq = lam := by
    rw [hMq, map_mul, ev_monomial_mGV, ev_X, hlam, value_eq_evalAt m hr0, hPm]
    simp [genVal, evalAt, tau_zero hr0, aeval_monomial]
  have heq : u = Mq := sub_eq_zero.1 (World.ev_eq_zero_of_free hfree (Subalgebra.sub_mem _ huP hMP)
    (by rw [map_sub, hev', hevM, sub_self]))
  -- the coefficient of `Λ_0`: `M` would be `1` or some `q_l`, `l ∈ U_a` with `p_l = X_0`
  have hS := pderiv_span_mem (V := U (b + 1)) (W := U (b + 1)) subset_rfl hu (X 0)
  rw [heq] at hS
  have hpd : pderiv (Sum.inr (X 0)) Mq = monomial (mGV μ) 1 := by
    have h0 : pderiv (Sum.inr (X 0)) (monomial (mGV μ) (1 : ℚ)) = 0 := by
      apply pderiv_eq_zero_of_notMem_vars
      intro h
      rw [vars_monomial one_ne_zero, Finsupp.mem_support_iff] at h
      apply h
      simp [mGV, Finsupp.mapDomain_notin_range]
    rw [hMq, Derivation.leibniz, pderiv_X_self, h0, smul_zero, add_zero, smul_eq_mul, mul_one]
  rw [hpd] at hS
  have hl : ∀ l ∈ (U (b + 1)).L, base l = X 0 → expoQ l ≠ monomial (mGV μ) 1 := by
    intro l hl _ he
    rw [expoQ_eq] at he
    have hle : expoM l = μ := Finsupp.mapDomain_injective Sum.inl_injective
      (monomial_left_injective one_ne_zero he)
    have hlk : l ∈ (worldZero G (k' + 1) hk1).L := by
      show l ∈ WG.L ∪ (Finset.Icc 1 (k' + 1)).image Y
      rcases Finset.mem_union.1 hl with h | h
      · exact Finset.mem_union_left _ h
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h
        rw [Finset.mem_Icc] at hi
        exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, Finset.mem_Icc.2 ⟨hi.1, by omega⟩, rfl⟩)
    exact worldZero_mFree hm hPm hμ0 hk1 l hlk (by rw [expo_eq_M, hle])
  have := coeff_Sspan_eq_zero (mGV_ne_zero hμ0) hl hS
  rw [coeff_monomial, if_pos rfl] at this
  exact one_ne_zero this

theorem expIdx_worldZero (G : NatFun) {k : ℕ} (hk : 1 ≤ k) :
    (worldZero G k hk).expIdx =
      insert (Sum.inr (X (Y k) + 1)) (levelWorldG (worldG G) k).expIdx := by
  classical
  show Sum.inl '' ((levelWorldG (worldG G) k).L : Set ℕ) ∪
      Sum.inr '' (↑(insert (X (Y k) + 1) (levelWorldG (worldG G) k).R) : Set (MvPolynomial ℕ ℤ)) = _
  rw [Finset.coe_insert, Set.image_insert_eq, Set.union_insert]
  rfl

/-- Prop B (c) (Proposition 14.22 (c)): the exponents of `W_0` are linearly independent. Case AI is proved
here (as in `propB'`); Case AD is `propB_caseAD`. -/
theorem propB_c (hSC : SchanuelConjecture) {G m : NatFun} (hG : ¬ IsPure G) (hm : IsChosenAtom G m)
    {k : ℕ} (hk : (worldG G).G + 2 ≤ k) (hk1 : 1 ≤ k) {r : ℝ} (hr : 1 < r)
    (hrθ : r < Real.exp (Real.exp (-1))) (hcross : value (input ^ m) r = value (V k) r + 1) :
    LinearIndependent ℚ (fun v : (worldZero G k hk1).expIdx ↦ expVal r v.1) := by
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
  have hF : W.Free r := W.free_of_trdeg hr (le_antisymm hle hsc)
  -- the exponents of `W_0 = U_k + ρ*`
  have hval : expVal r (Sum.inr (X (Y k) + 1)) = lam := by
    simp [expVal, formalExp, ev_X, genVal, evalAt, hlamdef, hydef]
  have hnotin : (Sum.inr (X (Y k) + 1) : GVar) ∉ W.expIdx := fun h =>
    hnot (by rw [← hval]; exact Submodule.subset_span ⟨_, h, rfl⟩)
  show LinearIndepOn ℚ (expVal r) (worldZero G k hk1).expIdx
  rw [expIdx_worldZero G hk1, linearIndepOn_insert hnotin]
  exact ⟨hF.expIndep, by rw [hval]; exact hnot⟩

/-! ## 5.3: Theorem G -/

open Classical in
/-- The world with index set an m-free closed set `S ⊇ L(W_0)` and bases those of `W_0` and of `S`. -/
def worldOfSet (μ : ℕ →₀ ℕ) (W0 : World) (S : Finset ℕ) (hS : MFreeSet μ S) (hsub : W0.L ⊆ S) :
    World where
  L := S
  R := W0.R ∪ S.image base
  L_pos := hS.1
  closed := hS.2.1
  X0_mem := Finset.mem_union_left _ W0.X0_mem
  base_mem := fun l hl => Finset.mem_union_right _ (Finset.mem_image_of_mem _ hl)
  R_isBase := by
    intro ρ hρ
    rcases Finset.mem_union.1 hρ with h | h
    · exact W0.R_isBase ρ h
    · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 h
      exact isBase_base l
  R_vars := by
    intro ρ hρ j hj hj0
    rcases Finset.mem_union.1 hρ with h | h
    · exact hsub (W0.R_vars ρ h j hj hj0)
    · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 h
      exact hS.2.1 l hl j (Finset.mem_union_left _ hj) hj0

/-- 5.3: at the crossing, `G` has no partner (assuming Prop B (c), `propB_c`). -/
theorem noPartnerG (hSC : SchanuelConjecture) {G m : NatFun} (hG : ¬ IsPure G) (hm : IsChosenAtom G m)
    {k : ℕ} (hk : (worldG G).G + 2 ≤ k) {r : ℝ} (hr : 1 < r) (hrθ : r < Real.exp (Real.exp (-1)))
    (hc : value (input ^ m) r = value (V k) r + 1) (h : NatFun) (hv : value h r = value G r) : h = G := by
  classical
  have hr0 : (0 : ℝ) < r := by linarith
  have hk1 : 1 ≤ k := by omega
  have hk2 : 2 ≤ k := by omega
  obtain ⟨μ, -, hPm, hμ0⟩ := hm.1
  have hW2 := propB_c hSC hG hm hk hk1 hr hrθ hc
  set W0 := worldZero G k hk1 with hW0
  have hS0 : MFreeSet μ W0.L := ⟨W0.L_pos, W0.closed, fun l hl hconv =>
    worldZero_mFree hm hPm hμ0 hk1 l hl (by
      rw [expo_eq_M, monomial_dvd_monomial]; exact ⟨Or.inr hconv.2, dvd_rfl⟩)⟩
  have hY : Y k ∈ W0.L := Y_mem_levelWorldG _ hk1
  have hcr : evalAt (rhoN k) r = r ^ evalAt (monomial μ (1 : ℤ)) r := by
    rw [evalAt_rhoN, ← value_V_eq_tau hr0, ← hc, value_pow _ _ hr0, value_input hr0,
      value_eq_evalAt m hr0, hPm]
    simp [evalAt, aeval_monomial]
  obtain ⟨e, he⟩ : ∃ e, Natfunbasis.NaturalFunction.ofExpr e = h :=
    ⟨_, Natfunbasis.NormalForm.ofExpr_representative h⟩
  obtain ⟨S, hS0S, hS, hcov⟩ := covG_PHat (k := k) hS0 hY e
  set W := worldOfSet μ W0 S hS hS0S with hWdef
  have hsub : W.Sub W0 := ⟨hS0S, Finset.subset_union_left⟩
  have hfree : ∀ l ∈ W.L, base l = X 0 → ¬ (monomial μ (1 : ℤ) ∣ expo l) := by
    intro l hl hb hd
    rw [expo_eq_M, monomial_dvd_monomial] at hd
    exact hS.2.2 l hl ⟨hb, hd.1.resolve_left one_ne_zero⟩
  have hNP := propF_G hSC hm hPm hk1 hr hc hW2 hsub hfree
  have hGL : ∀ j ∈ (P G).vars, j = 0 ∨ j ∈ W.L := fun j hj => by
    by_cases hj0 : j = 0
    · exact Or.inl hj0
    · right
      exact hS0S (Finset.mem_union_left _ (subset_closureL _ hj hj0))
  have heq : PHat μ k e = P G := by
    refine eq_of_noPure hNP (fun j hj => ?_) hGL ?_
    · by_cases hj0 : j = 0
      · exact Or.inl hj0
      · exact Or.inr (hcov j hj hj0)
    · rw [evalAt_PHat hr0 hcr, he, hv, value_eq_evalAt G hr0]
  rcases lemma52 (μ := μ) hk2 e with h52 | h52
  · rw [he] at h52
    exact P_injective (h52.symm.trans heq)
  · exfalso
    rw [heq] at h52
    obtain ⟨j, hj, hO⟩ := h52
    have hjL : j ∈ closureL (P G).vars := subset_closureL _ hj hO.ne_zero
    obtain ⟨-, l, hl, -, hr'⟩ := mem_closureL.mp hO.2
    rw [Finset.mem_singleton] at hl
    subst hl
    have hY1 : Y (k - 1) ∈ (worldG G).L := closureL_reach hjL hr'
    have h1 := (worldG G).j0_spec.1 _ hY1
    have h2 := (worldG G).j0_spec.2.2
    omega

-- Route of the proof (assuming SC only): the crossing `x^m = V_k + 1` (`exists_crossing_mem_Sp`) lies in `Sp(x^G)`; Prop B (c) (`propB_c`, Case AD in `propB_caseAD`) gives (W2)
-- for `W_0`; Prop F (`propF_G`) and its Corollary (`eq_of_noPure`) applied to the m-free closed world of
-- `P^(e)` and `L(W_0)` (`covG_PHat`, `worldOfSet`) give `P^(e) = P(G)` for an expression `e` of any `h` with
-- `h(r) = G(r)`; Lemma 14.24 (`lemma52`) and `P` injective give `h = G` (`noPartnerG`). Variant:
-- `Th(π, μ)` is computed from the index `λ(π, μ)` of `Pow` (`ThG`), which is the same case split.
/-- Theorem G. Assume SC. If `G` is not pure, then `Sp(G) ≠ Sp(x^G)`. -/
theorem theoremG (hSC : SchanuelConjecture) {G : NatFun} (hG : ¬ IsPure G) :
    Sp G ≠ Sp (input ^ G) := by
  refine theoremG_of_noPartner hG fun m hm => ⟨(worldG G).G + 2, fun r hr1 hrθ hc hSp => ?_⟩
  obtain ⟨-, h, hne, hv⟩ := hSp
  exact hne (noPartnerG hSC hG hm le_rfl hr1 hrθ hc h hv)

end

end SEANAT
