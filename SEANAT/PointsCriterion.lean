import SEANAT.PointsBasic
import SEANAT.LemmaW

/-!
# The criterion for points in no spectrum (Theorem `sp:thm:crit`), under Schanuel's conjecture

`r > 0` is real, `u : Fin s → ℂ`, `K₀ = ℚ(u, e^u, r, ln r)`. For a world `W`, `W.S u r` says that the
generators of `W` other than `r` and `ln r` are algebraically independent over `K₀`.

* Step A (`linIndep_index`) and Step B (`linIndep_base`): the numbers `u_i` and the exponents of `W`
  are linearly independent over `ℚ`.
* `S_of_linIndep`: Schanuel's conjecture and (H1) then give `W.S u r`.
-/

namespace SEANAT

open MvPolynomial

noncomputable section

/-! ## The field `K₀` and the hypotheses -/

/-- `K₀ = ℚ(u_1, …, u_s, e^(u_1), …, e^(u_s), r, ln r)`. -/
def K0 {s : ℕ} (u : Fin s → ℂ) (r : ℝ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ
    (Set.range u ∪ Set.range (fun i ↦ Complex.exp (u i)) ∪ {(r : ℂ), (Real.log r : ℂ)})

/-- `A_0`: the elements of `A` in the single variable `X_0`. -/
def InA0 (ρ : MvPolynomial ℕ ℤ) : Prop := InA ρ ∧ ρ.vars ⊆ {0}

/-- Hypotheses (H1), (H2), (H3) of the criterion. -/
structure CritHyp {s : ℕ} (u : Fin s → ℂ) (r : ℝ) : Prop where
  pos : 0 < r
  H1 : Algebra.trdeg ℚ (K0 u r) ≤ (s : Cardinal) + 1
  H2 : LinearIndependent ℚ (Sum.elim u (fun n : ℕ ↦ ((r ^ n * Real.log r : ℝ) : ℂ)))
  H3 : LinearIndependent ℚ (Sum.elim u (Sum.elim (fun _ : Unit ↦ ((Real.log r : ℝ) : ℂ))
    (fun ρ : {ρ // InA0 ρ} ↦ ((Real.log (evalAt ρ.1 r) : ℝ) : ℂ))))

section K0mem
variable {s : ℕ} (u : Fin s → ℂ) (r : ℝ)

theorem u_mem_K0 (i : Fin s) : u i ∈ K0 u r :=
  IntermediateField.subset_adjoin _ _ (Or.inl (Or.inl ⟨i, rfl⟩))

theorem exp_u_mem_K0 (i : Fin s) : Complex.exp (u i) ∈ K0 u r :=
  IntermediateField.subset_adjoin _ _ (Or.inl (Or.inr ⟨i, rfl⟩))

theorem r_mem_K0 : (r : ℂ) ∈ K0 u r :=
  IntermediateField.subset_adjoin _ _ (Or.inr (Or.inl rfl))

theorem log_mem_K0 : (Real.log r : ℂ) ∈ K0 u r :=
  IntermediateField.subset_adjoin _ _ (Or.inr (Or.inr rfl))

end K0mem

/-- The embedding `ℝ → ℂ` over `ℚ`. -/
def ofRealQ : ℝ →ₐ[ℚ] ℂ := Complex.ofRealAm.restrictScalars ℚ

theorem ofRealQ_apply (x : ℝ) : ofRealQ x = (x : ℂ) := rfl

theorem genVal_inl0 {r : ℝ} (hr : 0 < r) : genVal r (Sum.inl 0) = r := tau_zero hr

theorem genVal_X0 {r : ℝ} (hr : 0 < r) : genVal r (Sum.inr (X 0)) = Real.log r := by
  simp [genVal, evalAt, tau_zero hr]

/-! ## Consequences of (H2) -/

theorem aeval_mul_log_eq_sum (r : ℝ) (q : Polynomial ℚ) :
    Polynomial.aeval (r : ℂ) q * (Real.log r : ℂ) =
      ∑ n ∈ q.support, q.coeff n • ((r ^ n * Real.log r : ℝ) : ℂ) := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Algebra.smul_def]; push_cast; ring

namespace CritHyp

variable {s : ℕ} {u : Fin s → ℂ} {r : ℝ}

theorem log_ne_zero (h : CritHyp u r) : Real.log r ≠ 0 := by
  have := h.H2.ne_zero (Sum.inr 0)
  intro h0
  apply this
  simp [h0]

/-- (H2) gives the transcendence of `r`. -/
theorem transcendental (h : CritHyp u r) : Transcendental ℚ (r : ℂ) := by
  rw [transcendental_iff]
  intro q hq
  have h2 : LinearIndependent ℚ (fun n : ℕ ↦ ((r ^ n * Real.log r : ℝ) : ℂ)) :=
    h.H2.comp Sum.inr Sum.inr_injective
  have hz := aeval_mul_log_eq_sum r q
  rw [hq, zero_mul] at hz
  have hc := linearIndependent_iff'.mp h2 q.support (fun n ↦ q.coeff n) hz.symm
  ext n
  by_cases hn : n ∈ q.support
  · simpa using hc n hn
  · simpa using Polynomial.notMem_support_iff.mp hn

/-- A relation `∑ a_i u_i + q(r) ln r = 0` is trivial on the `u_i`. -/
theorem eq_zero_of_H2 (h : CritHyp u r) (a : Fin s → ℚ) (q : Polynomial ℚ)
    (h0 : ∑ i, a i • u i + Polynomial.aeval (r : ℂ) q * (Real.log r : ℂ) = 0) :
    ∀ i, a i = 0 := by
  obtain ⟨h1, -, hd⟩ := linearIndependent_sum.mp h.H2
  have m1 : ∑ i, a i • u i ∈ Submodule.span ℚ (Set.range
      (Sum.elim u (fun n : ℕ ↦ ((r ^ n * Real.log r : ℝ) : ℂ)) ∘ Sum.inl)) :=
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have m2 : ∑ i, a i • u i ∈ Submodule.span ℚ (Set.range
      (Sum.elim u (fun n : ℕ ↦ ((r ^ n * Real.log r : ℝ) : ℂ)) ∘ Sum.inr)) := by
    rw [eq_neg_of_add_eq_zero_left h0, aeval_mul_log_eq_sum]
    exact Submodule.neg_mem _ (Submodule.sum_mem _ fun n _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩))
  exact Fintype.linearIndependent_iff.mp h1 a (Submodule.disjoint_def.mp hd _ m1 m2)

end CritHyp

/-- If the values `g v`, `v ∈ N`, are independent over `K` and the other `g v` lie in `K`, a relation
over `K` between the `g v`, `v ∈ S`, holds for all values of the variables in `N`. -/
theorem spec_aux {K σ : Type} [Field K] [Algebra K ℂ] {N S : Set σ} {g : σ → ℂ}
    (hi : AlgebraicIndependent K (fun v : N ↦ g v.1)) (k : σ → K)
    (hk : ∀ v ∈ S, v ∉ N → algebraMap K ℂ (k v) = g v)
    {G : MvPolynomial σ K} (hG : G ∈ supported K S) (h0 : aeval g G = 0)
    (y : σ → ℂ) (hy : ∀ v ∈ S, v ∉ N → y v = g v) : aeval y G = 0 := by
  classical
  let θ : MvPolynomial σ K →ₐ[K] MvPolynomial N K :=
    aeval (fun v ↦ if h : v ∈ N then X ⟨v, h⟩ else C (k v))
  have key : ∀ y : σ → ℂ, (∀ v ∈ S, v ∉ N → y v = g v) →
      aeval (fun v : N ↦ y v.1) (θ G) = aeval y G := by
    intro y hy
    have hle : supported K S ≤
        AlgHom.equalizer ((aeval (fun v : N ↦ y v.1)).comp θ) (aeval y) := by
      rw [supported, Algebra.adjoin_le_iff]
      rintro _ ⟨v, hv, rfl⟩
      change (aeval (fun v : N ↦ y v.1)) (θ (X v)) = aeval y (X v)
      simp only [θ, aeval_X]
      by_cases h : v ∈ N
      · rw [dif_pos h, aeval_X]
      · rw [dif_neg h, aeval_C, hk v hv h, hy v hv h]
    exact hle hG
  have hθ : θ G = 0 := by
    apply (injective_iff_map_eq_zero _).mp hi
    rw [← h0]
    exact key g (fun _ _ _ ↦ rfl)
  rw [← key y hy, hθ, map_zero]

/-! ## The statement `S(W)` -/

namespace World

/-- The generators of `W` other than `r` and `ln r`: the `t_l` (`l ∈ L`) and the `λ_ρ`
(`ρ ∈ R`, `ρ ≠ X_0`). -/
def newVars (W : World) : Set GVar :=
  {v | v ∈ W.genVars ∧ v ≠ Sum.inl 0 ∧ v ≠ Sum.inr (X 0)}

/-- `S(W)`: the generators of `W` other than `r`, `ln r` are algebraically independent over `K₀`. -/
def S (W : World) {s : ℕ} (u : Fin s → ℂ) (r : ℝ) : Prop :=
  AlgebraicIndependent (K0 u r) (fun v : W.newVars ↦ (genVal r v.1 : ℂ))

theorem newVars_finite (W : World) : W.newVars.Finite := W.genVars_finite.subset fun _ h ↦ h.1

theorem expIdx_eq_insert (W : World) : W.expIdx = insert (Sum.inr (X 0)) W.newVars := by
  ext v
  constructor
  · intro h
    by_cases hv : v = Sum.inr (X 0)
    · exact Or.inl hv
    · refine Or.inr ⟨?_, ?_, hv⟩
      · rcases h with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      · rintro rfl
        exact absurd (expIdx_pos (W := W) h 0 rfl) (by omega)
  · rintro (rfl | ⟨(h | h) | h, h0, -⟩)
    · exact Or.inr ⟨_, W.X0_mem, rfl⟩
    · exact absurd h h0
    · exact Or.inl h
    · exact Or.inr h

/-- Specialization: a polynomial relation over `K₀` between the generators of `V` holds for all
values of the generators other than `r` and `ln r`. -/
theorem S.spec {V : World} {s : ℕ} {u : Fin s → ℂ} {r : ℝ} (hr : 0 < r) (hV : V.S u r)
    {G : MvPolynomial GVar (K0 u r)} (hG : G ∈ supported (K0 u r) V.genVars)
    (h0 : aeval (fun v ↦ (genVal r v : ℂ)) G = 0)
    (y : GVar → ℂ) (y0 : y (Sum.inl 0) = r) (y1 : y (Sum.inr (X 0)) = (Real.log r : ℂ)) :
    aeval y G = 0 := by
  classical
  refine spec_aux (N := V.newVars) (S := V.genVars) (g := fun v ↦ (genVal r v : ℂ)) hV
    (fun v ↦ if v = Sum.inl 0 then ⟨r, r_mem_K0 u r⟩ else ⟨Real.log r, log_mem_K0 u r⟩)
    ?_ hG h0 y ?_
  · intro v hv hn
    by_cases h2 : v = Sum.inl 0
    · simp only [if_pos h2]; rw [h2, genVal_inl0 hr]; rfl
    · have h3 : v = Sum.inr (X 0) := by
        by_contra h3; exact hn ⟨hv, h2, h3⟩
      simp only [if_neg h2]; rw [h3, genVal_X0 hr]; rfl
  · intro v hv hn
    by_cases h2 : v = Sum.inl 0
    · rw [h2, genVal_inl0 hr, y0]
    · have h3 : v = Sum.inr (X 0) := by
        by_contra h3; exact hn ⟨hv, h2, h3⟩
      rw [h3, genVal_X0 hr, y1]

/-- If `S(V)` holds and `r` is transcendental, `r` and the `t_l` are independent over `ℚ`. -/
theorem S.noPure {V : World} {s : ℕ} {u : Fin s → ℂ} {r : ℝ} (hr : 0 < r) (hV : V.S u r)
    (ht : Transcendental ℚ (r : ℂ)) : V.NoPureRelation r := by
  classical
  have hx : AlgebraicIndependent ℚ (fun _ : Unit ↦ (⟨r, r_mem_K0 u r⟩ : K0 u r)) := by
    rw [algebraicIndependent_unique_type_iff]
    intro h
    exact ht (h.algHom (K0 u r).val)
  have hs := hx.sumElim_comp hV
  let ι : {v : GVar // v ∈ V.genVars ∧ v.isLeft} → V.newVars ⊕ Unit := fun v ↦
    if h : v.1 = Sum.inl 0 then Sum.inr () else Sum.inl ⟨v.1, v.2.1, h, by
      intro h'; have := v.2.2; rw [h'] at this; cases this⟩
  have hι : Function.Injective ι := by
    intro a b hab
    simp only [ι] at hab
    split_ifs at hab with h1 h2 h2
    · exact Subtype.ext (h1.trans h2.symm)
    · have := congrArg Subtype.val (Sum.inl_injective hab)
      exact Subtype.ext this
  have hc := hs.comp ι hι
  refine AlgebraicIndependent.of_comp ofRealQ ?_
  convert hc using 1
  funext v
  simp only [Function.comp, ι, ofRealQ_apply]
  split_ifs with h
  · rw [h, genVal_inl0 hr]; rfl
  · rfl

/-! ## Step A: an index step -/

/-- The base of an exponent. -/
def baseOf : GVar → MvPolynomial ℕ ℤ
  | Sum.inl l => base l
  | Sum.inr ρ => ρ

/-- The monomial in the `T`'s of an exponent. -/
def qexp : GVar → (ℕ →₀ ℕ)
  | Sum.inl l => expoM l
  | Sum.inr _ => 0

theorem mexp_eq (v : GVar) :
    mexp v = Finsupp.mapDomain Sum.inl (qexp v) + Finsupp.single (Sum.inr (baseOf v)) 1 := by
  cases v <;> simp [mexp, qexp, baseOf]

theorem aeval_formalExp (y : GVar → ℂ) (v : GVar) :
    aeval y (formalExp v) =
      aeval (fun j ↦ y (Sum.inl j)) (monomial (qexp v) (1 : ℚ)) * y (Sum.inr (baseOf v)) := by
  cases v with
  | inl l =>
    simp only [formalExp, qexp, baseOf, map_mul, aeval_X, expo_eq_M, map_monomial, map_one,
      aeval_rename]
    rfl
  | inr ρ => simp [formalExp, qexp, baseOf]

theorem eq_zero_of_noPureQ {V : World} {r : ℝ} (hV : V.NoPureRelation r) {p : MvPolynomial ℕ ℚ}
    (hp : p ∈ supported ℚ V.leftIdx) (h0 : aeval (fun j ↦ (tau j r : ℂ)) p = 0) : p = 0 := by
  let ι : V.leftIdx → {v : GVar // v ∈ V.genVars ∧ v.isLeft} := fun j ↦
    ⟨Sum.inl j.1, by
      rcases j.2 with h | h
      · rw [h]; exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr ⟨j.1, h, rfl⟩), rfl⟩
  have hι : Function.Injective ι := by
    intro a b h
    exact Subtype.ext (Sum.inl_injective (congrArg Subtype.val h))
  have hT := (hV.comp ι hι).map' (f := ofRealQ) ofRealQ.injective
  rw [supported_eq_range_rename] at hp
  obtain ⟨q, rfl⟩ := hp
  change aeval _ (rename _ q) = 0 at h0
  rw [aeval_rename] at h0
  change rename _ q = 0
  rw [(injective_iff_map_eq_zero _).mp hT q h0, map_zero]

/-- **Step A.** If `W` is obtained from `V` by adding an index and `S(V)` holds, then the `u_i` and
the exponents of `W` are linearly independent over `ℚ`. -/
theorem linIndep_index {V W : World} {s : ℕ} {u : Fin s → ℂ} {r : ℝ} (h : CritHyp u r) {l : ℕ}
    (hstep : IndexStep V W l) (hV : V.S u r) :
    LinearIndependent ℚ (Sum.elim u (fun v : W.expIdx ↦ (expVal r v.1 : ℂ))) := by
  classical
  have hr := h.pos
  have hnp := hV.noPure hr h.transcendental
  haveI : Fintype W.expIdx := W.expIdx_finite.fintype
  obtain ⟨hlV, hL, hR⟩ := hstep
  -- the variables of the `q_j`, `j ∈ L_W`, lie in `V`
  have hqV : ∀ v ∈ W.expIdx, ∀ j ∈ (qexp v).support, j ∈ V.leftIdx := by
    rintro v hv j hj
    rcases hv with ⟨k, hk, rfl⟩ | ⟨ρ, hρ, rfl⟩
    · have hjv : j ∈ (expo k).vars := by
        rw [expo_eq_M, vars_monomial one_ne_zero]; exact hj
      by_cases j0 : j = 0
      · exact Or.inl j0
      right
      have hjW := W.closed k hk j (Finset.mem_union_right _ hjv) j0
      rw [hL, Finset.mem_insert] at hjW
      rcases hjW with hjl | hjV
      · exfalso
        have hjk := vars_expo_lt (W.L_pos k hk) hjv
        have hk' : k ∈ insert l V.L := hL ▸ hk
        rcases Finset.mem_insert.mp hk' with hkl | hkV
        · omega
        · exact hlV (hjl ▸ V.closed k hkV j (Finset.mem_union_right _ hjv) j0)
      · exact hjV
    · simp [qexp] at hj
  have hbV : ∀ v ∈ W.expIdx, baseOf v ∈ V.R := by
    rintro v (⟨k, hk, rfl⟩ | ⟨ρ, hρ, rfl⟩)
    · exact hR ▸ W.base_mem k hk
    · exact hR ▸ hρ
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fintype.sum_sum_type] at hg
  simp only [Sum.elim_inl, Sum.elim_inr] at hg
  set a : Fin s → ℚ := fun i ↦ g (Sum.inl i) with hadef
  set d : W.expIdx → ℚ := fun v ↦ g (Sum.inr v) with hddef
  change ∑ i, a i • u i + ∑ v, d v • ((expVal r v.1 : ℝ) : ℂ) = 0 at hg
  set c : ℂ := ∑ i, a i • u i with hc
  have hcK : c ∈ K0 u r := sum_mem fun i _ ↦ by
    rw [Algebra.smul_def]
    exact mul_mem ((K0 u r).algebraMap_mem _) (u_mem_K0 u r i)
  -- the formal relation
  set D : MvPolynomial GVar ℚ := ∑ v, d v • formalExp v.1 with hD
  have hDy : ∀ y : GVar → ℂ, aeval y D = ∑ v, d v • aeval y (formalExp v.1) := by
    intro y; simp only [hD, map_sum, map_smul]
  have hDsupp : D ∈ supported ℚ V.genVars := by
    refine Subalgebra.sum_mem _ fun v _ ↦ Subalgebra.smul_mem _ ?_ _
    rw [formalExp_eq, mem_supported, vars_monomial one_ne_zero]
    intro x hx
    rw [Finset.mem_coe, Finsupp.mem_support_iff, mexp_eq] at hx
    cases x with
    | inl j =>
      have : j ∈ (qexp v.1).support := by
        rw [Finsupp.mem_support_iff]
        simpa [Finsupp.mapDomain_apply Sum.inl_injective] using hx
      rcases hqV v.1 v.2 j this with h0 | h0
      · rw [h0]; exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr ⟨j, h0, rfl⟩)
    | inr ρ =>
      have : baseOf v.1 = ρ := by
        by_contra hne
        simp [mapDomain_inl_apply_inr, hne] at hx
      exact Or.inr ⟨ρ, this ▸ hbV v.1 v.2, rfl⟩
  have hDev : aeval (fun v ↦ (genVal r v : ℂ)) D = ∑ v, d v • ((expVal r v.1 : ℝ) : ℂ) := by
    rw [hDy]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    congr 1
    exact (MvPolynomial.comp_aeval_apply (f := genVal r) ofRealQ (formalExp v.1)).symm
  -- specialization
  have hspec : ∀ y : GVar → ℂ, y (Sum.inl 0) = r → y (Sum.inr (X 0)) = (Real.log r : ℂ) →
      c + aeval y D = 0 := by
    intro y y0 y1
    have hmap : ∀ y : GVar → ℂ, aeval y (C (⟨c, hcK⟩ : K0 u r) +
        map (algebraMap ℚ (K0 u r)) D) = c + aeval y D := by
      intro y
      rw [map_add, aeval_C, aeval_map_algebraMap]; rfl
    rw [← hmap]
    refine hV.spec hr ?_ ?_ y y0 y1
    · refine Subalgebra.add_mem _ (Subalgebra.algebraMap_mem _ _) ?_
      rw [mem_supported] at hDsupp ⊢
      exact (Finset.coe_subset.mpr (vars_map _ _)).trans hDsupp
    · rw [hmap, hDev]; exact hg
  -- the coefficient of `Λ_σ`
  let Q : MvPolynomial ℕ ℤ → MvPolynomial ℕ ℚ := fun σ ↦
    ∑ v, if baseOf v.1 = σ then monomial (qexp v.1) (d v) else 0
  have hQsupp : ∀ σ, Q σ ∈ supported ℚ V.leftIdx := by
    intro σ
    refine Subalgebra.sum_mem _ fun v _ ↦ ?_
    split_ifs
    · rw [mem_supported]
      intro j hj
      by_cases hd : d v = 0
      · rw [hd, monomial_zero] at hj; simp at hj
      · rw [vars_monomial hd] at hj; exact hqV v.1 v.2 j hj
    · exact Subalgebra.zero_mem _
  have hmon : ∀ (t : ℕ → ℂ) (v : W.expIdx), aeval t (monomial (qexp v.1) (d v)) =
      d v • aeval t (monomial (qexp v.1) (1 : ℚ)) := by
    intro t v
    rw [← map_smul, smul_monomial, smul_eq_mul, mul_one]
  have hQy : ∀ (t : ℕ → ℂ) (σ), aeval t (Q σ) =
      ∑ v : W.expIdx, if baseOf v.1 = σ then d v • aeval t (monomial (qexp v.1) (1 : ℚ)) else 0 := by
    intro t σ
    simp only [Q, map_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs
    · exact hmon t v
    · exact map_zero _
  -- only `Λ_0`
  have hy0 : ∀ t : ℕ → ℂ, t 0 = r → c + aeval t (Q (X 0)) * (Real.log r : ℂ) = 0 := by
    intro t t0
    have := hspec (Sum.elim t (fun σ ↦ if σ = X 0 then (Real.log r : ℂ) else 0)) t0 (by simp)
    rw [hDy] at this
    rw [hQy, Finset.sum_mul]
    refine Eq.trans ?_ this
    congr 1
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [aeval_formalExp]
    simp only [Sum.elim_inl, Sum.elim_inr]
    split_ifs
    · rw [smul_mul_assoc]
    · rw [mul_zero, smul_zero, zero_mul]
  have hyσ : ∀ σ, σ ≠ X 0 → aeval (fun j ↦ (tau j r : ℂ)) (Q σ) = 0 := by
    intro σ hσ
    have t0 : (fun j ↦ (tau j r : ℂ)) 0 = r := by simp [tau_zero hr]
    have h1 := hy0 (fun j ↦ (tau j r : ℂ)) t0
    have h2 := hspec (Sum.elim (fun j ↦ (tau j r : ℂ))
      (fun σ' ↦ if σ' = X 0 then (Real.log r : ℂ) else if σ' = σ then 1 else 0)) t0 (by simp)
    rw [hDy] at h2
    have h3 : ∑ v : W.expIdx, d v • aeval (Sum.elim (fun j ↦ (tau j r : ℂ))
        (fun σ' ↦ if σ' = X 0 then (Real.log r : ℂ) else if σ' = σ then 1 else 0)) (formalExp v.1) =
        aeval (fun j ↦ (tau j r : ℂ)) (Q (X 0)) * (Real.log r : ℂ) +
          aeval (fun j ↦ (tau j r : ℂ)) (Q σ) := by
      rw [hQy, hQy, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [aeval_formalExp]
      simp only [Sum.elim_inl, Sum.elim_inr]
      by_cases hv0 : baseOf v.1 = X 0
      · have : baseOf v.1 ≠ σ := fun h ↦ hσ (h ▸ hv0)
        rw [if_pos hv0, if_pos hv0, if_neg this, smul_mul_assoc, add_zero]
      · by_cases hvσ : baseOf v.1 = σ
        · rw [if_neg hv0, if_neg hv0, if_pos hvσ, if_pos hvσ, mul_one, zero_mul, zero_add]
        · rw [if_neg hv0, if_neg hv0, if_neg hvσ, if_neg hvσ, mul_zero, smul_zero, zero_mul,
            zero_add]
    rw [h3] at h2
    linear_combination h2 - h1
  -- (H2)
  have ha : ∀ i, a i = 0 := by
    apply h.eq_zero_of_H2 a (aeval (fun j ↦ if j = 0 then Polynomial.X else 0) (Q (X 0)))
    have h1 := hy0 (fun j ↦ if j = 0 then (r : ℂ) else 0) (by simp)
    rw [← h1, hc]
    congr 2
    rw [MvPolynomial.comp_aeval_apply]
    congr 2
    funext j
    split_ifs <;> simp
  have hc0 : c = 0 := by rw [hc]; simp [ha]
  have hQ : ∀ σ, Q σ = 0 := by
    intro σ
    refine eq_zero_of_noPureQ hnp (hQsupp σ) ?_
    by_cases hσ : σ = X 0
    · have h1 := hy0 (fun j ↦ (tau j r : ℂ)) (by simp [tau_zero hr])
      rw [hc0, zero_add] at h1
      rw [hσ]
      exact (mul_eq_zero.mp h1).resolve_right (by exact_mod_cast h.log_ne_zero)
    · exact hyσ σ hσ
  have hd : ∀ v, d v = 0 := by
    intro v
    have h1 := congrArg (coeff (qexp v.1)) (hQ (baseOf v.1))
    simp only [Q, coeff_sum, coeff_zero] at h1
    rw [Finset.sum_eq_single v] at h1
    · simpa using h1
    · intro w _ hwv
      split_ifs with hb
      · rw [coeff_monomial, if_neg]
        intro hq
        apply hwv
        apply Subtype.ext
        apply mexp_inj (expIdx_pos w.2) (expIdx_pos v.2)
        rw [mexp_eq, mexp_eq, hb, hq]
      · exact coeff_zero _
    · intro hv; exact absurd (Finset.mem_univ _) hv
  rintro (i | v)
  · exact ha i
  · exact hd v

/-! ## Step B: a base step -/

theorem expPoly_prime {W : World} {v : GVar} (hv : v ∈ W.expIdx) : Prime (expPoly v) := by
  rcases hv with ⟨j, -, rfl⟩ | ⟨σ, hσ, rfl⟩
  · exact X_prime
  · rcases W.R_isBase σ hσ with h0 | hA
    · rw [expPoly, h0]; exact X_prime
    · exact prime_of_inA hA

theorem expPoly_positive {W : World} {v : GVar} (hv : v ∈ W.expIdx) :
    PositiveOnOrthant (expPoly v) := by
  rcases hv with ⟨j, -, rfl⟩ | ⟨σ, hσ, rfl⟩
  · intro a ha; simpa [expPoly] using ha j
  · rcases W.R_isBase σ hσ with h0 | hA
    · intro a ha; simpa [expPoly, h0] using ha 0
    · exact hA.1

theorem expPoly_inj {W : World} {v w : GVar} (hv : v ∈ W.expIdx) (hw : w ∈ W.expIdx)
    (h : expPoly v = expPoly w) : v = w := by
  have aux : ∀ j ∈ W.L, ∀ σ ∈ W.R, (X j : MvPolynomial ℕ ℤ) ≠ σ := by
    intro j hj σ hσ he
    rcases W.R_isBase σ hσ with h0 | hA
    · have := X_injective (R := ℤ) (he.trans h0)
      have := W.L_pos j hj
      omega
    · exact hA.2.2.2 j he.symm
  rcases hv with ⟨j, hj, rfl⟩ | ⟨σ, hσ, rfl⟩ <;> rcases hw with ⟨k, hk, rfl⟩ | ⟨ρ, hρ, rfl⟩
  · exact congrArg _ (X_injective (R := ℤ) h)
  · exact absurd h (aux j hj ρ hρ)
  · exact absurd h.symm (aux k hk σ hσ)
  · exact congrArg _ h

theorem vars_subset_of_dvd {p q : MvPolynomial ℕ ℤ} (hq : q ≠ 0) (h : p ∣ q) : p.vars ⊆ q.vars := by
  obtain ⟨g, rfl⟩ := h
  have hp0 := left_ne_zero_of_mul hq
  have hg0 := right_ne_zero_of_mul hq
  intro j hj
  by_contra hn
  have h1 : degreeOf j (p * g) = 0 := degreeOf_eq_zero_of_notMem hn
  rw [degreeOf_mul_eq hp0 hg0] at h1
  have := degreeOf_pos_of_mem hj
  omega

/-- A prime with a variable `X_j`, `j ≥ 1`, dividing `β P` with `β ≠ 0` in `ℤ[X_0]` and `P` a product
of powers of the `expPoly w`, is one of the `expPoly w`. -/
theorem exists_of_dvd {W : World} [Fintype W.expIdx] {v : W.expIdx} {β : MvPolynomial ℕ ℤ}
    (hβ : β ≠ 0) (hβv : β.vars ⊆ {0}) (hv : ¬ (expPoly v.1).vars ⊆ {0}) (e : W.expIdx → ℕ)
    (hdvd : expPoly v.1 ∣ β * ∏ w, expPoly w.1 ^ e w) : e v ≠ 0 := by
  have hp := expPoly_prime v.2
  rcases hp.dvd_or_dvd hdvd with h1 | h1
  · exact absurd ((vars_subset_of_dvd hβ h1).trans hβv) hv
  · obtain ⟨w, -, hw⟩ := (hp.dvd_finsetProd_iff _).mp h1
    have he : expPoly v.1 = expPoly w.1 :=
      eq_of_dvd_pos hp (expPoly_positive v.2) (expPoly_prime w.2).irreducible
        (expPoly_positive w.2 _ fun _ ↦ one_pos) (hp.dvd_of_dvd_pow hw)
    have : v = w := Subtype.ext (expPoly_inj v.2 w.2 he)
    subst this
    intro h0
    rw [h0, pow_zero] at hw
    exact hp.not_unit (isUnit_of_dvd_one hw)

/-- `X_0 ↦ X_0`, `X_j ↦ 1` for `j ≥ 1`. -/
def toX0 : MvPolynomial ℕ ℤ →ₐ[ℤ] MvPolynomial ℕ ℤ := aeval (fun j ↦ if j = 0 then X 0 else 1)

theorem toX0_vars (p : MvPolynomial ℕ ℤ) : (toX0 p).vars ⊆ {0} := by
  have : toX0 p ∈ supported ℤ ({0} : Set ℕ) := by
    induction p using MvPolynomial.induction_on with
    | C a => rw [toX0, aeval_C]; exact Subalgebra.algebraMap_mem _ _
    | add p q hp hq => rw [map_add]; exact Subalgebra.add_mem _ hp hq
    | mul_X p j hp =>
      rw [map_mul]
      refine Subalgebra.mul_mem _ hp ?_
      rw [toX0, aeval_X]
      split_ifs
      · exact X_mem_supported.mpr rfl
      · exact Subalgebra.one_mem _
  rw [mem_supported] at this
  intro j hj
  simpa using this hj

theorem evalAt_toX0 (p : MvPolynomial ℕ ℤ) {r : ℝ} (hr : 0 < r) :
    evalAt (toX0 p) r = aeval (fun j ↦ if j = 0 then r else 1) p := by
  rw [evalAt, toX0, MvPolynomial.comp_aeval_apply]
  congr 2
  funext j
  split_ifs <;> simp [tau_zero hr]

/-- (H3) in terms of the exponents of a world that only involve `r`. -/
theorem H3_world {W : World} {s : ℕ} {u : Fin s → ℂ} {r : ℝ} (h : CritHyp u r) :
    LinearIndependent ℤ (Sum.elim u
      (fun v : {v : W.expIdx // (expPoly v.1).vars ⊆ {0}} ↦ (expVal r v.1.1 : ℂ))) := by
  classical
  have hex : ∀ v : {v : W.expIdx // (expPoly v.1).vars ⊆ {0}},
      ∃ σ ∈ W.R, v.1.1 = Sum.inr σ ∧ σ.vars ⊆ {0} := by
    rintro ⟨⟨v, ⟨j, hj, rfl⟩ | ⟨σ, hσ, rfl⟩⟩, hv⟩
    · exfalso
      simp only [expPoly, vars_X, Finset.singleton_subset_iff, Finset.mem_singleton] at hv
      have := W.L_pos j hj
      omega
    · exact ⟨σ, hσ, rfl, hv⟩
  choose σ hσR hσ hσv using hex
  let j : {v : W.expIdx // (expPoly v.1).vars ⊆ {0}} → Unit ⊕ {ρ // InA0 ρ} := fun v ↦
    if h0 : σ v = X 0 then Sum.inl () else
      Sum.inr ⟨σ v, (W.R_isBase _ (hσR v)).resolve_left h0, hσv v⟩
  have hj : Function.Injective j := by
    intro v w hvw
    have : σ v = σ w := by
      simp only [j] at hvw
      split_ifs at hvw with h1 h2 h2
      · rw [h1, h2]
      · exact congrArg Subtype.val (Sum.inr_injective hvw)
    apply Subtype.ext; apply Subtype.ext
    rw [hσ v, hσ w, this]
  have h1 := h.H3.comp (Sum.map id j) (Function.Injective.sumMap Function.injective_id hj)
  have h2 := h1.restrict_scalars (R := ℤ) (K := ℚ) (by
    intro a b hab
    simpa using hab)
  convert h2 using 1
  funext x
  rcases x with i | v
  · rfl
  · simp only [Function.comp, Sum.map_inr, Sum.elim_inr, j]
    rw [hσ v]
    split_ifs with h0
    · rw [h0]; simp only [Sum.elim_inl]
      rw [expVal, formalExp, ev_X, genVal_X0 h.pos]
    · simp only [Sum.elim_inr]
      rw [expVal, formalExp, ev_X]; rfl

/-- **Step B.** If `W` has the same indices as `V` and `S(V)` holds, then the `u_i` and the exponents
of `W` are linearly independent over `ℚ`. -/
theorem linIndep_base {V W : World} {s : ℕ} {u : Fin s → ℂ} {r : ℝ} (h : CritHyp u r)
    (hL : W.L = V.L) (hV : V.S u r) :
    LinearIndependent ℚ (Sum.elim u (fun v : W.expIdx ↦ (expVal r v.1 : ℂ))) := by
  classical
  have hr := h.pos
  have hnp := hV.noPure hr h.transcendental
  haveI : Fintype W.expIdx := W.expIdx_finite.fintype
  have hleft : W.leftIdx = V.leftIdx := by ext j; simp [leftIdx, hL]
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ, Fintype.linearIndependent_iff]
  intro g hg
  have hg' := hg
  rw [Fintype.sum_sum_type] at hg
  simp only [Sum.elim_inl, Sum.elim_inr, zsmul_eq_mul] at hg
  set c : W.expIdx → ℤ := fun v ↦ g (Sum.inr v) with hcdef
  have hppos : ∀ v : W.expIdx, 0 < evalAt (expPoly v.1) r := fun v ↦
    expPoly_positive v.2 _ fun j ↦ tau_pos j hr
  set P1 : MvPolynomial ℕ ℤ := ∏ v : W.expIdx, expPoly v.1 ^ (-c v).toNat with hP1
  set P2 : MvPolynomial ℕ ℤ := ∏ v : W.expIdx, expPoly v.1 ^ (c v).toNat with hP2
  set κ : ℂ := ∏ i, Complex.exp (u i) ^ g (Sum.inl i) with hκ
  have hκK : κ ∈ K0 u r := prod_mem fun i _ ↦ zpow_mem (exp_u_mem_K0 u r i) _
  -- exponentiate
  have hexp : κ * (evalAt P2 r : ℂ) = (evalAt P1 r : ℂ) := by
    have h1 := congrArg Complex.exp hg
    rw [Complex.exp_zero, Complex.exp_add, Complex.exp_sum, Complex.exp_sum] at h1
    have h2 : ∏ i, Complex.exp ((g (Sum.inl i) : ℂ) * u i) = κ :=
      Finset.prod_congr rfl fun i _ ↦ Complex.exp_int_mul _ _
    have h3 : ∏ v : W.expIdx, Complex.exp ((g (Sum.inr v) : ℂ) * (expVal r v.1 : ℂ)) =
        ((evalAt P2 r / evalAt P1 r : ℝ) : ℂ) := by
      have : evalAt P2 r / evalAt P1 r =
          ∏ v : W.expIdx, Real.exp ((c v : ℝ) * expVal r v.1) := by
        have e1 : evalAt P2 r = ∏ v : W.expIdx, evalAt (expPoly v.1) r ^ (c v).toNat := by
          simp only [hP2, evalAt, map_prod, map_pow]
        have e2 : evalAt P1 r = ∏ v : W.expIdx, evalAt (expPoly v.1) r ^ (-c v).toNat := by
          simp only [hP1, evalAt, map_prod, map_pow]
        rw [e1, e2, ← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun v _ ↦ ?_
        rw [exp_int_mul', exp_expVal_eq v.2 hr, zpow_split (hppos v)]
      rw [this]; push_cast; rfl
    rw [h2, h3] at h1
    have hne : (evalAt P1 r : ℂ) ≠ 0 := by
      have : evalAt P1 r ≠ 0 := by
        simp only [hP1, evalAt, map_prod, map_pow]
        exact Finset.prod_ne_zero_iff.mpr fun v _ ↦ pow_ne_zero _ (hppos v).ne'
      exact_mod_cast this
    push_cast at h1
    rw [← mul_div_assoc, div_eq_iff hne, one_mul] at h1
    exact h1
  have hsupp : ∀ e : W.expIdx → ℕ, ∏ v : W.expIdx, expPoly v.1 ^ e v ∈ supported ℤ V.leftIdx :=
    fun e ↦ Subalgebra.prod_mem _ fun v _ ↦ Subalgebra.pow_mem _ (hleft ▸ expPoly_mem v.2) _
  -- specialize the `t_j` to `1`
  let ψ : MvPolynomial ℕ ℤ →ₐ[ℤ] MvPolynomial GVar (K0 u r) := aeval (fun j ↦ X (Sum.inl j))
  have hψ : ∀ (y : GVar → ℂ) (p : MvPolynomial ℕ ℤ),
      aeval y (ψ p) = aeval (fun j ↦ y (Sum.inl j)) p := by
    intro y p
    change ((aeval y : MvPolynomial GVar (K0 u r) →ₐ[K0 u r] ℂ).restrictScalars ℤ) (ψ p) = _
    rw [MvPolynomial.comp_aeval_apply]
    congr 2
    funext j
    exact aeval_X _ _
  have hψs : ∀ p ∈ supported ℤ V.leftIdx, ψ p ∈ supported (K0 u r) V.genVars := by
    intro p hp
    have hle : supported ℤ V.leftIdx ≤
        ((supported (K0 u r) V.genVars).restrictScalars ℤ).comap ψ := by
      rw [supported, Algebra.adjoin_le_iff]
      rintro _ ⟨j, hj, rfl⟩
      change ψ (X j) ∈ supported (K0 u r) V.genVars
      simp only [ψ, aeval_X]
      refine X_mem_supported.mpr ?_
      rcases hj with h0 | h0
      · rw [h0]; exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr ⟨j, h0, rfl⟩)
    exact hle hp
  have hsp : κ * (evalAt (toX0 P2) r : ℂ) = (evalAt (toX0 P1) r : ℂ) := by
    have hG : ∀ y : GVar → ℂ, aeval y (C (⟨κ, hκK⟩ : K0 u r) * ψ P2 - ψ P1) =
        κ * aeval (fun j ↦ y (Sum.inl j)) P2 - aeval (fun j ↦ y (Sum.inl j)) P1 := by
      intro y
      rw [map_sub, map_mul, aeval_C, hψ, hψ]; rfl
    have hof : ∀ (t : ℕ → ℝ) (p : MvPolynomial ℕ ℤ),
        aeval (fun j ↦ (t j : ℂ)) p = ((aeval t p : ℝ) : ℂ) := by
      intro t p
      exact (MvPolynomial.comp_aeval_apply (f := t) (ofRealQ.restrictScalars ℤ) p).symm
    have := hV.spec hr (G := C (⟨κ, hκK⟩ : K0 u r) * ψ P2 - ψ P1)
      (Subalgebra.sub_mem _ (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
        (hψs _ (hsupp _))) (hψs _ (hsupp _)))
      (by
        rw [hG]
        have e : ∀ p : MvPolynomial ℕ ℤ,
            aeval (fun j ↦ ((genVal r (Sum.inl j) : ℝ) : ℂ)) p = (evalAt p r : ℂ) :=
          fun p ↦ hof (fun j ↦ tau j r) p
        rw [e, e, hexp, sub_self])
      (Sum.elim (fun j ↦ ((if j = 0 then r else 1 : ℝ) : ℂ)) (fun _ ↦ (Real.log r : ℂ)))
      (by simp) rfl
    rw [hG] at this
    simp only [Sum.elim_inl] at this
    rw [hof, hof, ← evalAt_toX0 _ hr, ← evalAt_toX0 _ hr] at this
    exact sub_eq_zero.mp this
  have hX0pos : ∀ e : W.expIdx → ℕ, 0 < evalAt (toX0 (∏ v : W.expIdx, expPoly v.1 ^ e v)) r := by
    intro e
    rw [evalAt_toX0 _ hr, map_prod]
    refine Finset.prod_pos fun v _ ↦ ?_
    rw [map_pow]
    refine pow_pos (expPoly_positive v.2 _ fun j ↦ ?_) _
    split_ifs
    · exact hr
    · exact one_pos
  have hne : ∀ e : W.expIdx → ℕ, toX0 (∏ v : W.expIdx, expPoly v.1 ^ e v) ≠ 0 := by
    intro e h0
    have := hX0pos e
    rw [h0] at this
    simp [evalAt] at this
  have hX0supp : ∀ p, toX0 p ∈ supported ℤ V.leftIdx := by
    intro p
    rw [mem_supported]
    intro j hj
    left
    simpa using toX0_vars p hj
  -- the polynomial identity
  have hid : toX0 P2 * P1 = toX0 P1 * P2 := by
    rw [← sub_eq_zero]
    refine eq_zero_of_noPure hnp (Subalgebra.sub_mem _ (Subalgebra.mul_mem _ (hX0supp _) (hsupp _))
      (Subalgebra.mul_mem _ (hX0supp _) (hsupp _))) ?_
    have e : evalAt (toX0 P2 * P1 - toX0 P1 * P2) r =
        evalAt (toX0 P2) r * evalAt P1 r - evalAt (toX0 P1) r * evalAt P2 r := by
      simp only [evalAt, map_sub, map_mul]
    rw [e]
    have : ((evalAt (toX0 P2) r * evalAt P1 r - evalAt (toX0 P1) r * evalAt P2 r : ℝ) : ℂ) = 0 := by
      push_cast
      rw [← hexp, ← hsp]; ring
    exact_mod_cast this
  -- unique factorization
  have hcT : ∀ v : W.expIdx, ¬ (expPoly v.1).vars ⊆ {0} → c v = 0 := by
    intro v hv
    rcases lt_trichotomy (c v) 0 with hlt | h0 | hgt
    · exfalso
      have hd : expPoly v.1 ∣ toX0 P1 * P2 := by
        rw [← hid]
        refine dvd_mul_of_dvd_right ((dvd_pow_self _ ?_).trans
          (Finset.dvd_prod_of_mem (fun v : W.expIdx ↦ expPoly v.1 ^ (-c v).toNat) (Finset.mem_univ v))) _
        omega
      exact exists_of_dvd (hne _) (toX0_vars _) hv (fun w ↦ (c w).toNat) hd (by omega)
    · exact h0
    · exfalso
      have hd : expPoly v.1 ∣ toX0 P2 * P1 := by
        rw [hid]
        refine dvd_mul_of_dvd_right ((dvd_pow_self _ ?_).trans
          (Finset.dvd_prod_of_mem (fun v : W.expIdx ↦ expPoly v.1 ^ (c v).toNat) (Finset.mem_univ v))) _
        omega
      exact exists_of_dvd (hne _) (toX0_vars _) hv (fun w ↦ (-c w).toNat) hd (by omega)
  -- (H3)
  have hfilter : ∑ v : {v : W.expIdx // (expPoly v.1).vars ⊆ {0}},
      c v.1 • ((expVal r v.1.1 : ℝ) : ℂ) = ∑ v : W.expIdx, c v • ((expVal r v.1 : ℝ) : ℂ) := by
    rw [← Finset.sum_subtype (p := fun v : W.expIdx ↦ (expPoly v.1).vars ⊆ {0})
      (Finset.univ.filter (fun v : W.expIdx ↦ (expPoly v.1).vars ⊆ {0})) (by simp)
      (fun v ↦ c v • ((expVal r v.1 : ℝ) : ℂ))]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun v _ hv ↦ ?_
    rw [hcT v (by simpa using hv), zero_smul]
  have h3 := Fintype.linearIndependent_iff.mp (H3_world (W := W) h)
    (Sum.elim (fun i ↦ g (Sum.inl i)) (fun v ↦ c v.1)) (by
      rw [Fintype.sum_sum_type] at hg' ⊢
      rw [← hg']
      simp only [Sum.elim_inl, Sum.elim_inr]
      congr 1)
  rintro (i | v)
  · exact h3 (Sum.inl i)
  · by_cases hv : (expPoly v.1).vars ⊆ {0}
    · exact h3 (Sum.inr ⟨v, hv⟩)
    · exact hcT v hv

end World

/-! ## Schanuel's conjecture and (H1) -/

/-- A finite family generating an extension of transcendence degree at least its cardinality is
algebraically independent. -/
theorem indep_of_card_le_trdeg {K : IntermediateField ℚ ℂ} {ι : Type} [Finite ι] (f : ι → ℂ)
    (h : Cardinal.mk ι ≤ Algebra.trdeg K (IntermediateField.adjoin K (Set.range f))) :
    AlgebraicIndependent K f := by
  set F := IntermediateField.adjoin K (Set.range f)
  let x : ι → F := fun i ↦ ⟨f i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
  haveI : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range x)) F := by
    refine ⟨fun y ↦ ?_⟩
    obtain ⟨y, hy⟩ := y
    induction hy using IntermediateField.adjoin_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      exact isAlgebraic_algebraMap
        (⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin K (Set.range x))
    | algebraMap k =>
      exact isAlgebraic_algebraMap (algebraMap K (Algebra.adjoin K (Set.range x)) k)
    | add a b ha hb iha ihb => exact iha.add ihb
    | inv a ha iha => exact iha.inv
    | mul a b ha hb iha ihb => exact iha.mul ihb
  haveI : FaithfulSMul K F :=
    (faithfulSMul_iff_algebraMap_injective K F).mpr (algebraMap K F).injective
  have hb := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite K x h
  exact hb.1.map' (f := F.val) F.val.injective

namespace World

/-- Schanuel's conjecture and (H1): if the `u_i` and the exponents of `W` are linearly independent
over `ℚ`, then `S(W)` holds. -/
theorem S_of_linIndep (hSC : SchanuelConjecture) {W : World} {s : ℕ} {u : Fin s → ℂ} {r : ℝ}
    (h : CritHyp u r)
    (hli : LinearIndependent ℚ (Sum.elim u (fun v : W.expIdx ↦ (expVal r v.1 : ℂ)))) :
    W.S u r := by
  classical
  have hr := h.pos
  haveI : Fintype W.newVars := W.newVars_finite.fintype
  haveI : Fintype W.expIdx := W.expIdx_finite.fintype
  have hcard : Fintype.card W.expIdx = Fintype.card W.newVars + 1 := by
    have h1 : (Sum.inr (X 0) : GVar) ∉ W.newVars := fun h ↦ h.2.2 rfl
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
      Nat.card_coe_set_eq, W.expIdx_eq_insert, Set.ncard_insert_of_notMem h1 W.newVars_finite]
  apply indep_of_card_le_trdeg
  set F := IntermediateField.adjoin (K0 u r) (Set.range fun v : W.newVars ↦ (genVal r v.1 : ℂ))
    with hF
  have hK0F : ∀ x ∈ K0 u r, x ∈ F := fun x hx ↦ F.algebraMap_mem (⟨x, hx⟩ : K0 u r)
  -- `K_W ⊆ F`
  have hKW : ∀ x ∈ W.K r, (x : ℂ) ∈ F := by
    have : W.K r ≤ (F.restrictScalars ℚ).comap ofRealQ := by
      rw [World.K, IntermediateField.adjoin_le_iff]
      rintro _ ⟨v, hv, rfl⟩
      change ((genVal r v : ℝ) : ℂ) ∈ F
      by_cases h0 : v = Sum.inl 0
      · rw [h0, genVal_inl0 hr]; exact hK0F _ (r_mem_K0 u r)
      by_cases h1 : v = Sum.inr (X 0)
      · rw [h1, genVal_X0 hr]; exact hK0F _ (log_mem_K0 u r)
      exact IntermediateField.subset_adjoin _ _ ⟨⟨v, hv, h0, h1⟩, rfl⟩
    exact fun x hx ↦ this hx
  let e : Fin (Fintype.card (Fin s ⊕ W.expIdx)) ≃ Fin s ⊕ W.expIdx := (Fintype.equivFin _).symm
  have hsc := hSC _ _ (hli.comp e e.injective)
  have hle : IntermediateField.adjoin ℚ
      (Set.range (Sum.elim u (fun v : W.expIdx ↦ (expVal r v.1 : ℂ)) ∘ e) ∪
        Set.range (fun i ↦ Complex.exp
          ((Sum.elim u (fun v : W.expIdx ↦ (expVal r v.1 : ℂ)) ∘ e) i))) ≤
      F.restrictScalars ℚ := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> simp only [Function.comp] <;> rcases e i with j | v
    · exact hK0F _ (u_mem_K0 u r j)
    · exact hKW _ (W.expVal_mem_K v.2)
    · exact hK0F _ (exp_u_mem_K0 u r j)
    · change Complex.exp (expVal r v.1 : ℂ) ∈ F
      rw [← Complex.ofReal_exp]
      exact hKW _ (W.exp_expVal_mem_K hr v.2)
  have hmono := trdeg_le_of_injective (R := ℚ) (IntermediateField.inclusion hle)
    (IntermediateField.inclusion hle).injective
  haveI : FaithfulSMul (K0 u r) F :=
    (faithfulSMul_iff_algebraMap_injective (K0 u r) F).mpr (algebraMap (K0 u r) F).injective
  have hadd : Algebra.trdeg ℚ (K0 u r) + Algebra.trdeg (K0 u r) F =
      Algebra.trdeg ℚ (F.restrictScalars ℚ) := trdeg_add_eq ℚ (K0 u r) (A := F)
  have htot := (hsc.trans hmono).trans (hadd.symm.le.trans (add_le_add h.H1 le_rfl))
  rw [Fintype.card_sum, Fintype.card_fin, hcard] at htot
  rw [Cardinal.mk_fintype]
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨k, hk⟩ := Cardinal.lt_aleph0.mp (hlt.trans (Cardinal.natCast_lt_aleph0))
  rw [hk] at hlt htot
  have h1 : k < Fintype.card W.newVars := by exact_mod_cast hlt
  have h2 : s + (Fintype.card W.newVars + 1) ≤ s + 1 + k := by exact_mod_cast htot
  omega

/-! ## The induction -/

theorem S_start {s : ℕ} (u : Fin s → ℂ) (r : ℝ) : start.S u r := by
  haveI : IsEmpty start.newVars := by
    refine ⟨fun v ↦ ?_⟩
    obtain ⟨v, hv, h0, h1⟩ := v
    rw [start_genVars] at hv
    rcases hv with rfl | rfl
    · exact h0 rfl
    · exact h1 rfl
  exact algebraicIndependent_empty_type_iff.mpr (algebraMap (K0 u r) ℂ).injective

/-- Under the hypotheses of the criterion, `S(W)` holds for every world `W`. -/
theorem S_all (hSC : SchanuelConjecture) {s : ℕ} {u : Fin s → ℂ} {r : ℝ} (h : CritHyp u r)
    (W : World) : W.S u r := by
  suffices H : ∀ n (V : World), W.Sub V → (W.L \ V.L).card + (W.R \ V.R).card = n → V.S u r →
      W.S u r from
    H _ start ⟨by simp [start], by simp only [start, Finset.singleton_subset_iff]; exact W.X0_mem⟩
      rfl (S_start u r)
  intro n
  induction n with
  | zero =>
    intro V hsub hn hV
    have h1 : W.L \ V.L = ∅ := Finset.card_eq_zero.mp (by omega)
    have h2 : W.R \ V.R = ∅ := Finset.card_eq_zero.mp (by omega)
    have : V = W := ext' (Finset.Subset.antisymm hsub.1 (Finset.sdiff_eq_empty_iff_subset.mp h1))
      (Finset.Subset.antisymm hsub.2 (Finset.sdiff_eq_empty_iff_subset.mp h2))
    exact this ▸ hV
  | succ n ih =>
    intro V hsub hn hV
    have hne : (W.L \ V.L).Nonempty ∨ (W.R \ V.R).Nonempty := by
      rw [← Finset.card_pos, ← Finset.card_pos]; omega
    obtain ⟨V', hWV', -, hstep, hcard⟩ := exists_next hsub hne
    refine ih V' hWV' (by omega) (S_of_linIndep hSC h ?_)
    rcases hstep with ⟨l, hl⟩ | ⟨ρ, hρ⟩
    · exact linIndep_index h hl hV
    · exact linIndep_base h hρ.2.1 hV

open Classical in
/-- The world with indices `1, …, m` and bases `X_0`, the `p_l` (`l ≤ m`) and `R ⊆ A_m`. -/
def level (m : ℕ) (R : Finset (MvPolynomial ℕ ℤ)) (hA : ∀ ρ ∈ R, InA ρ)
    (hv : ∀ ρ ∈ R, ∀ j ∈ ρ.vars, j ≤ m) : World where
  L := Finset.Icc 1 m
  R := insert (X 0) ((Finset.Icc 1 m).image base ∪ R)
  L_pos := fun l hl ↦ (Finset.mem_Icc.mp hl).1
  closed := by
    intro l hl j hj j0
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hl
    have : j < l := by
      rcases Finset.mem_union.mp hj with hj | hj
      · exact vars_base_lt h1 hj
      · exact vars_expo_lt h1 hj
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  X0_mem := Finset.mem_insert_self _ _
  base_mem := fun l hl ↦ Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hl))
  R_isBase := by
    intro ρ hρ
    rcases Finset.mem_insert.mp hρ with h | h
    · exact Or.inl h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp h
      exact isBase_base l
    · exact Or.inr (hA ρ h)
  R_vars := by
    intro ρ hρ j hj j0
    refine Finset.mem_Icc.mpr ⟨by omega, ?_⟩
    rcases Finset.mem_insert.mp hρ with h | h
    · rw [h, vars_X] at hj; exact absurd (Finset.mem_singleton.mp hj) j0
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hl
      have := vars_base_lt h1 hj
      omega
    · exact hv ρ h j hj

end World

/-! ## The criterion -/

/-- **Theorem** (`sp:thm:crit`, independence over `K₀`). Assume Schanuel's conjecture and (H1)–(H3).
For every `m` and every finite `R ⊆ A_m`, the numbers `t_1, …, t_m` and `λ_ρ` (`ρ ∈ R`) are
algebraically independent over `K₀`. -/
theorem criterion_indep (hSC : SchanuelConjecture) {s : ℕ} {u : Fin s → ℂ} {r : ℝ}
    (h : CritHyp u r) (m : ℕ) (R : Finset (MvPolynomial ℕ ℤ)) (hA : ∀ ρ ∈ R, InA ρ)
    (hv : ∀ ρ ∈ R, ∀ j ∈ ρ.vars, j ≤ m) :
    AlgebraicIndependent (K0 u r) (Sum.elim (fun l : Fin m ↦ ((tau (l + 1) r : ℝ) : ℂ))
      (fun ρ : R ↦ ((Real.log (evalAt ρ.1 r) : ℝ) : ℂ))) := by
  classical
  have hS := World.S_all hSC h (World.level m R hA hv)
  have h1 : ∀ l : Fin m, (Sum.inl (l.1 + 1) : GVar) ∈ (World.level m R hA hv).newVars := fun l ↦
    ⟨Or.inl (Or.inr ⟨l.1 + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, l.2⟩), rfl⟩),
      by simp, by simp⟩
  have h2 : ∀ ρ : R, (Sum.inr ρ.1 : GVar) ∈ (World.level m R hA hv).newVars := fun ρ ↦
    ⟨Or.inr ⟨ρ.1, Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_union_right _ ρ.2)),
      rfl⟩, by simp, fun h ↦ (hA ρ.1 ρ.2).2.2.2 0 (Sum.inr_injective h)⟩
  let ι : Fin m ⊕ R → (World.level m R hA hv).newVars :=
    Sum.elim (fun l ↦ ⟨_, h1 l⟩) (fun ρ ↦ ⟨_, h2 ρ⟩)
  have hι : Function.Injective ι := by
    rintro (a | a) (b | b) hab <;> have h' := congrArg Subtype.val hab <;>
      simp only [ι, Sum.elim_inl, Sum.elim_inr] at h'
    · have := Sum.inl_injective h'
      exact congrArg _ (Fin.ext (by omega))
    · cases h'
    · cases h'
    · exact congrArg _ (Subtype.ext (Sum.inr_injective h'))
  convert AlgebraicIndependent.comp hS ι hι using 1
  funext x
  rcases x with l | ρ <;> rfl

/-- Under the hypotheses of the criterion, `r` is transcendental. -/
theorem criterion_transcendental {s : ℕ} {u : Fin s → ℂ} {r : ℝ} (h : CritHyp u r) :
    Transcendental ℚ r := fun hr ↦ h.transcendental (hr.algHom ofRealQ)

/-- Under the hypotheses of the criterion, the `t_l = τ_l(r)`, `l ≥ 0`, are algebraically
independent over `ℚ`. -/
theorem criterion_tau_indep (hSC : SchanuelConjecture) {s : ℕ} {u : Fin s → ℂ} {r : ℝ}
    (h : CritHyp u r) : AlgebraicIndependent ℚ (fun l ↦ tau l r) := by
  rw [AlgebraicIndependent, injective_iff_map_eq_zero]
  intro p hp
  have hS := World.S_all hSC h (World.level (p.vars.sup id) ∅ (by simp) (by simp))
  refine World.eq_zero_of_noPureQ (hS.noPure h.pos h.transcendental) (p := p) ?_ ?_
  · rw [mem_supported]
    intro j hj
    by_cases j0 : j = 0
    · exact Or.inl j0
    · exact Or.inr (Finset.mem_Icc.mpr ⟨by omega, Finset.le_sup (f := id) hj⟩)
  · have := MvPolynomial.comp_aeval_apply (f := fun l ↦ tau l r) ofRealQ p
    rw [hp, map_zero] at this
    exact this.symm

/-- **Theorem** (`sp:thm:crit`). Under Schanuel's conjecture and (H1)–(H3), `r` lies in no
spectrum. -/
theorem criterion (hSC : SchanuelConjecture) {s : ℕ} {u : Fin s → ℂ} {r : ℝ}
    (h : CritHyp u r) (f : NatFun) : r ∉ Sp f :=
  not_mem_Sp_of_algebraicIndependent h.pos (criterion_tau_indep hSC h) f

end

end SEANAT
