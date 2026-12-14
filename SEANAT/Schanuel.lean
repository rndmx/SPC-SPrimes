import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Schanuel's conjecture, as an explicit hypothesis

Stated word for word as the right-hand side of PaperLib's `Complex.schanuelConjecture_iff_trdeg`
(google-deepmind/formal-papers, rev 73c76b4, `PaperLib/NumberTheory/Transcendental/ExponentialMatrix/Schanuel.lean`).
It is a `Prop`, used as a hypothesis; it is never assumed as an axiom.
-/

namespace SEANAT

noncomputable section

/-- Schanuel's conjecture: if `z_1, ..., z_n ∈ ℂ` are `ℚ`-linearly independent, then
`ℚ(z_1, ..., z_n, e^(z_1), ..., e^(z_n))` has transcendence degree at least `n`. -/
def SchanuelConjecture : Prop :=
  ∀ (n : ℕ) (z : Fin n → ℂ), LinearIndependent ℚ z →
    (n : Cardinal) ≤
      Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (fun i ↦ Complex.exp (z i))))

/-- The real form used throughout (Section 14 of the paper): for `ℚ`-linearly independent reals. -/
theorem SchanuelConjecture.real (hSC : SchanuelConjecture) (n : ℕ) (z : Fin n → ℝ)
    (hz : LinearIndependent ℚ z) :
    (n : Cardinal) ≤
      Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (fun i ↦ Real.exp (z i)))) := by
  -- Transport along the ℚ-algebra embedding `ℝ → ℂ`.
  let f : ℝ →ₐ[ℚ] ℂ := Complex.ofRealAm.restrictScalars ℚ
  have hf : ∀ x, f x = (x : ℂ) := fun x => rfl
  have hlin : LinearIndependent ℚ (fun i => ((z i : ℝ) : ℂ)) := by
    have := hz.map' f.toLinearMap (by
      rw [LinearMap.ker_eq_bot]
      intro a b h
      exact Complex.ofReal_injective h)
    exact this
  have h := hSC n _ hlin
  have e := (IntermediateField.equivMap
    (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (fun i ↦ Real.exp (z i)))) f).trdeg_eq
  rw [IntermediateField.adjoin_map] at e
  have hS : f '' (Set.range z ∪ Set.range (fun i ↦ Real.exp (z i))) =
      (Set.range fun i => ((z i : ℝ) : ℂ)) ∪ Set.range fun i => Complex.exp ↑(z i) := by
    rw [Set.image_union, ← Set.range_comp, ← Set.range_comp]
    congr 1
    congr 1
    funext i
    simp [hf, Complex.ofReal_exp]
  rw [hS] at e
  exact e ▸ h

end

end SEANAT
