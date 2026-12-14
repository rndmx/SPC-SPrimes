import SEANAT.Interface
import SEANAT.Schanuel

/-!
# Worlds, generators, exponents, freeness, the SC count (Section 14.1.5 of the paper)

A generator variable is `Sum.inl l` (the coordinate `T_l`, with `T_0 = X_0`) or `Sum.inr ρ` (the logarithm
`Λ_ρ` of a base `ρ`). `P_W` is the subalgebra of `ℚ[GVar]` supported on the generator variables of `W`.
-/

namespace SEANAT

open MvPolynomial

noncomputable section

/-- Variables of the rings `P_W`. -/
abbrev GVar := ℕ ⊕ MvPolynomial ℕ ℤ

/-- A world: a finite closed set `L` of indices `l ≥ 1` and a finite set `R` of bases. -/
structure World where
  L : Finset ℕ
  R : Finset (MvPolynomial ℕ ℤ)
  L_pos : ∀ l ∈ L, 1 ≤ l
  closed : ∀ l ∈ L, ∀ j ∈ (base l).vars ∪ (expo l).vars, j ≠ 0 → j ∈ L
  X0_mem : (X 0 : MvPolynomial ℕ ℤ) ∈ R
  base_mem : ∀ l ∈ L, base l ∈ R
  R_isBase : ∀ ρ ∈ R, IsBase ρ
  R_vars : ∀ ρ ∈ R, ∀ j ∈ ρ.vars, j ≠ 0 → j ∈ L

namespace World

variable (W : World)

/-- Generator variables: `X_0`, `T_l` (`l ∈ L`), `Λ_ρ` (`ρ ∈ R`). -/
def genVars : Set GVar := {Sum.inl 0} ∪ Sum.inl '' (W.L : Set ℕ) ∪ Sum.inr '' (W.R : Set (MvPolynomial ℕ ℤ))

/-- Exponent indices: `T_l` stands for `z_l`, `Λ_ρ` for `λ_ρ`. -/
def expIdx : Set GVar := Sum.inl '' (W.L : Set ℕ) ∪ Sum.inr '' (W.R : Set (MvPolynomial ℕ ℤ))

/-- `G(W) = |R| + |L|`. -/
def G : ℕ := W.L.card + W.R.card

/-- Containment of worlds. -/
def Sub (V : World) : Prop := V.L ⊆ W.L ∧ V.R ⊆ W.R

end World

/-- Value of a generator variable at `r`: `T_l ↦ t_l`, `Λ_ρ ↦ ln ρ(t)`. -/
def genVal (r : ℝ) : GVar → ℝ
  | Sum.inl l => tau l r
  | Sum.inr ρ => Real.log (evalAt ρ r)

/-- The evaluation `ev : ℚ[GVar] → ℝ`. -/
def ev (r : ℝ) : MvPolynomial GVar ℚ →ₐ[ℚ] ℝ := aeval (genVal r)

/-- The formal exponent of an exponent index: `Λ_ρ`, or `q_l(T) Λ_(p_l)`. -/
def formalExp : GVar → MvPolynomial GVar ℚ
  | Sum.inl l => (rename Sum.inl (map (Int.castRingHom ℚ) (expo l))) * X (Sum.inr (base l))
  | Sum.inr ρ => X (Sum.inr ρ)

/-- The exponents `z_l = q_l(t) λ_(p_l)` and `λ_ρ`. -/
def expVal (r : ℝ) (v : GVar) : ℝ := ev r (formalExp v)

theorem ev_rename_expo (r : ℝ) (q : MvPolynomial ℕ ℤ) :
    ev r (rename Sum.inl (map (Int.castRingHom ℚ) q)) = evalAt q r := by
  rw [ev, aeval_rename, show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl, aeval_map_algebraMap]
  rfl

theorem ev_X (r : ℝ) (v : GVar) : ev r (X v) = genVal r v := by
  rw [ev, aeval_X]

theorem evalAt_mem (K : IntermediateField ℚ ℝ) (r : ℝ) (p : MvPolynomial ℕ ℤ)
    (h : ∀ j ∈ p.vars, tau j r ∈ K) : evalAt p r ∈ K := by
  rw [evalAt, aeval_def, eval₂_eq]
  refine sum_mem fun d hd => mul_mem ?_ (prod_mem fun i hi => pow_mem (h i ?_) _)
  · rw [algebraMap_int_real]; exact intCast_mem K _
  · exact (mem_vars_iff_mem_support i).2 ⟨d, hd, hi⟩

theorem trdeg_mono {E F : IntermediateField ℚ ℝ} (h : E ≤ F) :
    Algebra.trdeg ℚ E ≤ Algebra.trdeg ℚ F := by
  have := lift_trdeg_le_of_injective (R := ℚ) (IntermediateField.inclusion h)
    (IntermediateField.inclusion h).injective
  rw [Cardinal.lift_id, Cardinal.lift_id] at this
  convert this using 1 <;> congr 1

namespace World

variable (W : World)

/-- `W` is free at `r`: its generators are algebraically independent over `ℚ`. -/
def Free (r : ℝ) : Prop := AlgebraicIndependent ℚ (fun v : W.genVars ↦ genVal r v.1)

/-- `K_W = ℚ(generators)`. -/
def K (r : ℝ) : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ (genVal r '' W.genVars)

/-- The span of the exponents of `W`. -/
def expSpan (r : ℝ) : Submodule ℚ ℝ := Submodule.span ℚ (expVal r '' W.expIdx)

theorem genVal_mem_K {r : ℝ} {v : GVar} (hv : v ∈ W.genVars) : genVal r v ∈ W.K r :=
  IntermediateField.subset_adjoin _ _ ⟨v, hv, rfl⟩

theorem tau_mem_K {r : ℝ} {j : ℕ} (hj : j ≠ 0 → j ∈ W.L) : tau j r ∈ W.K r := by
  by_cases h0 : j = 0
  · subst h0
    exact W.genVal_mem_K (v := Sum.inl 0) (Or.inl (Or.inl rfl))
  · exact W.genVal_mem_K (v := Sum.inl j) (Or.inl (Or.inr ⟨j, hj h0, rfl⟩))

theorem expIdx_finite : W.expIdx.Finite :=
  (W.L.finite_toSet.image _).union (W.R.finite_toSet.image _)

theorem expVal_mem_K {r : ℝ} {v : GVar} (hv : v ∈ W.expIdx) : expVal r v ∈ W.K r := by
  rcases hv with ⟨l, hl, rfl⟩ | ⟨ρ, hρ, rfl⟩
  · simp only [expVal, formalExp, map_mul, ev_rename_expo, ev_X]
    refine mul_mem (evalAt_mem _ _ _ fun j hj => W.tau_mem_K
      (W.closed l hl j (Finset.mem_union_right _ hj))) ?_
    exact W.genVal_mem_K (Or.inr ⟨base l, W.base_mem l hl, rfl⟩)
  · simp only [expVal, formalExp, ev_X]
    exact W.genVal_mem_K (Or.inr ⟨ρ, hρ, rfl⟩)

theorem exp_expVal_mem_K {r : ℝ} (hr : 0 < r) {v : GVar} (hv : v ∈ W.expIdx) :
    Real.exp (expVal r v) ∈ W.K r := by
  rcases hv with ⟨l, hl, rfl⟩ | ⟨ρ, hρ, rfl⟩
  · simp only [expVal, formalExp, map_mul, ev_rename_expo, ev_X, genVal]
    have hpos := evalAt_base_pos (isBase_base l) hr
    rw [mul_comm, ← Real.rpow_def_of_pos hpos, ← tau_rec (W.L_pos l hl) hr]
    exact W.tau_mem_K fun _ => hl
  · simp only [expVal, formalExp, ev_X, genVal]
    rw [Real.exp_log (evalAt_base_pos (W.R_isBase ρ hρ) hr)]
    exact evalAt_mem _ _ _ fun j hj => W.tau_mem_K (W.R_vars ρ hρ j hj)

/-- SC count: `trdeg K_W ≥ dim span(exponents of W)`. -/
theorem sc_count (hSC : SchanuelConjecture) {r : ℝ} (hr : 1 < r) :
    Module.rank ℚ (W.expSpan r) ≤ Algebra.trdeg ℚ (W.K r) := by
  classical
  obtain ⟨b, hbS, hspan, hli⟩ := exists_linearIndependent ℚ (expVal r '' W.expIdx)
  have hbfin : b.Finite := (W.expIdx_finite.image _).subset hbS
  have hrank : Module.rank ℚ (W.expSpan r) = Cardinal.mk b := by
    rw [expSpan, ← hspan]; exact rank_span_set hli
  haveI := hbfin.fintype
  let e : Fin (Fintype.card b) ≃ b := (Fintype.equivFin b).symm
  let z : Fin (Fintype.card b) → ℝ := fun i => (e i : ℝ)
  have hz : LinearIndependent ℚ z := hli.comp e e.injective
  have h1 := hSC.real _ z hz
  rw [hrank, Cardinal.mk_fintype]
  refine h1.trans (trdeg_mono ?_)
  rw [IntermediateField.adjoin_le_iff]
  rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · obtain ⟨v, hv, hx⟩ := hbS (e i).2
    show (e i : ℝ) ∈ W.K r
    rw [← hx]; exact W.expVal_mem_K hv
  · obtain ⟨v, hv, hx⟩ := hbS (e i).2
    show Real.exp (e i : ℝ) ∈ W.K r
    rw [← hx]; exact W.exp_expVal_mem_K (by linarith) hv

/-- `P_W`: polynomials in the generator variables of `W`. -/
def PW : Subalgebra ℚ (MvPolynomial GVar ℚ) := MvPolynomial.supported ℚ W.genVars

/-- The kernel `J_W` of `ev` on `P_W`. -/
def J (r : ℝ) : Set (MvPolynomial GVar ℚ) := {p | p ∈ W.PW ∧ ev r p = 0}

end World

end

end SEANAT
