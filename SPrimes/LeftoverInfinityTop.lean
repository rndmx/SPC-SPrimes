import SPrimes.InfinityLimit

/-!
# Section 10 (after Proposition 10.8): in `I ⊔ Ẑ`, `I` is open and discrete and `Ẑ` is closed

The projective limit `ProjLim` of the finite quotients of `I` (`InfinityLimit.lean`) carries the
projective limit topology: the coarsest topology for which every projection `c ↦ c d` to the
(discrete, finite) quotient of index `d` is continuous.

* `isOpen_singleton_I`: every point `n ∈ I` is isolated (so `I` is discrete);
* `isOpen_I`: `I` is open;
* `isClosed_Zhat`: `Ẑ` is closed.
-/

namespace SPrimes

open Topology

/-- The projective limit of the finite quotients of `I`. -/
def ProjLim : Type := {c : QPair → Set ℕ+ // IsCompatFamily c}

/-- The projective limit topology (each quotient is discrete). -/
instance : TopologicalSpace ProjLim :=
  ⨅ d : QPair, TopologicalSpace.induced (fun c : ProjLim => c.1 d) ⊥

/-- The projections to the quotients are continuous (into the discrete quotient). -/
lemma isOpen_proj (d : QPair) (s : Set (Set ℕ+)) : IsOpen {c : ProjLim | c.1 d ∈ s} := by
  letI : TopologicalSpace (Set ℕ+) := ⊥
  haveI : DiscreteTopology (Set ℕ+) := ⟨rfl⟩
  have h : IsOpen[TopologicalSpace.induced (fun c : ProjLim => c.1 d) ⊥]
      {c : ProjLim | c.1 d ∈ s} :=
    isOpen_induced_iff.mpr ⟨s, isOpen_discrete s, rfl⟩
  exact TopologicalSpace.le_def.mp (iInf_le _ d) _ h

/-- The point `n ∈ I` of the projective limit. -/
def ptI (n : ℕ+) : ProjLim := famOf (.inl n)

/-- The point `μ ∈ Ẑ` of the projective limit. -/
def ptZ (μ : Zhat) : ProjLim := famOf (.inr μ)

/-- Every point of `I` is isolated: `I` is discrete. -/
theorem isOpen_singleton_I (n : ℕ+) : IsOpen ({ptI n} : Set ProjLim) := by
  let d := QPair.ofI ⟨n + 1, by omega⟩
  have hd : (d.i₀ : ℕ) = n + 1 := rfl
  have : ({ptI n} : Set ProjLim) = {c : ProjLim | c.1 d ∈ ({qclass d n} : Set (Set ℕ+))} := by
    ext x
    simp only [Set.mem_singleton_iff, Set.mem_setOf_eq]
    constructor
    · intro h; rw [h]; rfl
    · intro h
      have hn : n ∈ x.1 d := by rw [h]; exact mem_qclass_self d n
      rcases compat_dichotomy x.2 with ⟨m, hm⟩ | ⟨μ, hμ⟩
      · rw [hm] at hn
        rcases hn with h1 | ⟨-, h1, -⟩
        · exact Subtype.ext (by rw [hm, h1]; rfl)
        · exfalso; rw [hd] at h1; omega
      · exfalso
        rw [hμ] at hn
        have h1 : (d.i₀ : ℕ) ≤ n := hn.1
        rw [hd] at h1; omega
  rw [this]
  exact isOpen_proj d _

lemma range_I_eq : Set.range ptI = ⋃ n, ({ptI n} : Set ProjLim) := by
  ext; simp [eq_comm]

/-- `I` is open in `I ⊔ Ẑ`. -/
theorem isOpen_I : IsOpen (Set.range ptI) := by
  rw [range_I_eq]; exact isOpen_iUnion fun n => isOpen_singleton_I n

lemma compl_range_Z : (Set.range ptZ)ᶜ = Set.range ptI := by
  ext x
  simp only [Set.mem_compl_iff, Set.mem_range]
  constructor
  · intro h
    rcases compat_dichotomy x.2 with ⟨m, hm⟩ | ⟨μ, hμ⟩
    · exact ⟨m, Subtype.ext hm.symm⟩
    · exact absurd ⟨μ, Subtype.ext hμ.symm⟩ h
  · rintro ⟨n, hn⟩ ⟨μ, hμ⟩
    have := hn.trans hμ.symm
    exact famI_ne_famZ n μ (congrArg Subtype.val this)

/-- `Ẑ` is closed in `I ⊔ Ẑ`. -/
theorem isClosed_Zhat : IsClosed (Set.range ptZ) := by
  rw [← isOpen_compl_iff, compl_range_Z]; exact isOpen_I

/-- The sentence after Proposition 10.8: in `I ⊔ Ẑ`, `I` is open and discrete and `Ẑ` is closed. -/
theorem I_open_discrete_Zhat_closed :
    IsOpen (Set.range ptI) ∧ (∀ n, IsOpen ({ptI n} : Set ProjLim)) ∧ IsClosed (Set.range ptZ) ∧
      Function.Bijective (Sum.elim ptI ptZ) := by
  refine ⟨isOpen_I, isOpen_singleton_I, isClosed_Zhat, ?_⟩
  have : Sum.elim ptI ptZ = famOf := by funext x; cases x <;> rfl
  rw [this]; exact famOf_bijective

end SPrimes

#print axioms SPrimes.I_open_discrete_Zhat_closed
