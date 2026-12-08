import SPrimes.InfinityBoundary

/-!
# Section 10.3 (paper v65): the projective limit `I ⊔ Ẑ`

The quotients of `I` by the relations of Proposition 10.8 form a projective system over the directed
set `QPair` of pairs `(i₀, P)` with `λ(P) ∣ P` and `i₀ ≥ max_q v_q(P)` (ordered by refinement:
`(i₀, P) ≤ (i₀', P')` iff `i₀ ≤ i₀'` and `P ∣ P'`). A point of the projective limit is a compatible
family of classes (`IsCompatFamily`).

* `QPair.join`: the directed set (relation of `(max, lcm)`, see `pairRel_inf`).
* `compat_dichotomy`: a compatible family either is the family of classes of some `n ∈ I`, or
  consists of the classes `{n ≥ i₀ : n ≡ μ (mod P)}` of some `μ ∈ Ẑ`.
* `projLimitEquiv`: the projective limit is `I ⊔ Ẑ`.
-/

namespace SPrimes

open SPCL ArithmeticFunction

/-- The index set of the projective system: pairs `(i₀, P)` as in Proposition 10.8. -/
structure QPair where
  i₀ : ℕ+
  P : ℕ+
  hP : carmichael (P : ℕ) ∣ P
  hi : maxv P ≤ i₀

namespace QPair

/-- A common refinement `(max(i₀, i₀'), lcm(P, P'))` of two pairs. -/
def join (d d' : QPair) : QPair where
  i₀ := max d.i₀ d'.i₀
  P := ⟨Nat.lcm d.P d'.P, Nat.lcm_pos d.P.pos d'.P.pos⟩
  hP := by
    show carmichael (Nat.lcm d.P d'.P) ∣ Nat.lcm d.P d'.P
    rw [carmichael_lcm]
    exact Nat.lcm_dvd (d.hP.trans (Nat.dvd_lcm_left _ _)) (d'.hP.trans (Nat.dvd_lcm_right _ _))
  hi := by
    show maxv (Nat.lcm d.P d'.P) ≤ ((max d.i₀ d'.i₀ : ℕ+) : ℕ)
    rw [maxv_lcm d.P.ne_zero d'.P.ne_zero]
    have h1 := d.hi; have h2 := d'.hi
    rcases le_total d.i₀ d'.i₀ with h | h
    · rw [max_eq_right h]; have : (d.i₀ : ℕ) ≤ d'.i₀ := h; omega
    · rw [max_eq_left h]; have : (d'.i₀ : ℕ) ≤ d.i₀ := h; omega

lemma le_join_left (d d' : QPair) : d.i₀ ≤ (join d d').i₀ ∧ (d.P : ℕ) ∣ (join d d').P :=
  ⟨le_max_left _ _, Nat.dvd_lcm_left _ _⟩

lemma le_join_right (d d' : QPair) : d'.i₀ ≤ (join d d').i₀ ∧ (d'.P : ℕ) ∣ (join d d').P :=
  ⟨le_max_right _ _, Nat.dvd_lcm_right _ _⟩

/-- The pair `(ι(M) + 1, Π(M))`. -/
def ofMod (M : ℕ+) : QPair where
  i₀ := ⟨iota M + 1, by omega⟩
  P := perP M
  hP := carmichael_period_dvd M.pos
  hi := by show maxv (period M) ≤ iota M + 1; rw [← iota_eq_maxv_period M.pos]; omega

/-- The pair `(i, 1)`. -/
def ofI (i : ℕ+) : QPair where
  i₀ := i
  P := 1
  hP := by show carmichael 1 ∣ 1; rw [carmichael_one]
  hi := by show maxv 1 ≤ (i : ℕ); simp

end QPair

/-- The class of `n` for the relation of `d`. -/
def qclass (d : QPair) (n : ℕ+) : Set ℕ+ := {n' | PairRel d.i₀ d.P n n'}

/-- A point of the projective limit: a compatible family of classes. -/
structure IsCompatFamily (c : QPair → Set ℕ+) : Prop where
  cls : ∀ d, ∃ n, c d = qclass d n
  mono : ∀ d d' : QPair, d.i₀ ≤ d'.i₀ → (d.P : ℕ) ∣ d'.P → c d' ⊆ c d

lemma pairRel_equiv (d : QPair) : Equivalence (PairRel d.i₀ d.P) :=
  (prop_quot_converse d.i₀ d.P d.hP d.hi).1.equiv

lemma mem_qclass_self (d : QPair) (n : ℕ+) : n ∈ qclass d n := Or.inl rfl

lemma qclass_eq_of_mem {d : QPair} {n m : ℕ+} (h : m ∈ qclass d n) : qclass d m = qclass d n := by
  ext x
  simp only [qclass, Set.mem_setOf_eq]
  exact ⟨fun hx => (pairRel_equiv d).trans h hx,
    fun hx => (pairRel_equiv d).trans ((pairRel_equiv d).symm h) hx⟩

/-- The family of classes of `n ∈ I`. -/
def famI (n : ℕ+) : QPair → Set ℕ+ := fun d => qclass d n

/-- The family of classes `{n ≥ i₀ : n ≡ μ (mod P)}` of `μ ∈ Ẑ`. -/
def famZ (μ : Zhat) : QPair → Set ℕ+ :=
  fun d => {n | (d.i₀ : ℕ) ≤ n ∧ (((n : ℕ) : ZMod d.P) = μ.1 d.P)}

lemma famI_compat (n : ℕ+) : IsCompatFamily (famI n) :=
  ⟨fun _ => ⟨n, rfl⟩, fun _ d' hi hP x hx =>
    ((pairRel_refines_iff d'.i₀.pos d'.P.pos).mpr ⟨hi, hP⟩) n x hx⟩

lemma famZ_eq_qclass (μ : Zhat) (d : QPair) : famZ μ d = qclass d (rep μ d.P d.i₀) := by
  have h1 := lt_rep μ d.P d.i₀
  have h2 := rep_cast μ d.P d.i₀
  ext x
  simp only [famZ, qclass, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hx1, hx2⟩
    exact Or.inr ⟨h1.le, hx1, natCast_eq_iff_modEq.mp (h2.trans hx2.symm)⟩
  · rintro (rfl | ⟨-, hx1, hx2⟩)
    · exact ⟨h1.le, h2⟩
    · exact ⟨hx1, (natCast_eq_iff_modEq.mpr hx2).symm.trans h2⟩

lemma famZ_compat (μ : Zhat) : IsCompatFamily (famZ μ) := by
  refine ⟨fun d => ⟨_, famZ_eq_qclass μ d⟩, fun d d' hi hP x hx => ?_⟩
  obtain ⟨hx1, hx2⟩ := hx
  refine ⟨le_trans hi hx1, ?_⟩
  rw [← μ.compat hP, ← hx2, map_natCast]

/-- The dichotomy for compatible families. -/
theorem compat_dichotomy {c : QPair → Set ℕ+} (hc : IsCompatFamily c) :
    (∃ n, c = famI n) ∨ (∃ μ, c = famZ μ) := by
  classical
  by_cases hA : ∃ d n, c d = qclass d n ∧ (n : ℕ) < d.i₀
  · -- a singleton class
    left
    obtain ⟨d, n, hdn, hlt⟩ := hA
    refine ⟨n, funext fun d' => ?_⟩
    let e := QPair.join d d'
    obtain ⟨m, hm⟩ := hc.cls e
    have hme : m ∈ c e := hm ▸ mem_qclass_self e m
    have hmd : m ∈ c d := hc.mono d e (QPair.le_join_left d d').1 (QPair.le_join_left d d').2 hme
    rw [hdn] at hmd
    have hmn : m = n := by
      rcases hmd with h | ⟨h, -, -⟩
      · exact h.symm
      · exact absurd h (by omega)
    subst hmn
    have hmd' : m ∈ c d' := hc.mono d' e (QPair.le_join_right d d').1 (QPair.le_join_right d d').2 hme
    obtain ⟨m', hm'⟩ := hc.cls d'
    rw [hm'] at hmd' ⊢
    exact (qclass_eq_of_mem hmd').symm
  · right
    push Not at hA
    -- representatives
    have hrep : ∀ d, ∃ n, c d = qclass d n := hc.cls
    choose r hr using hrep
    have hge : ∀ d, (d.i₀ : ℕ) ≤ r d := fun d => hA d (r d) (hr d)
    -- the element `μ`
    let x : ∀ M : ℕ+, ZMod M := fun M => ((r (QPair.ofMod M) : ℕ) : ZMod M)
    have hx : x ∈ zhatSubring := by
      intro d M hdM
      show ZMod.castHom hdM (ZMod d) ((r (QPair.ofMod M) : ℕ) : ZMod M) = ((r (QPair.ofMod d) : ℕ) : ZMod d)
      rw [map_natCast]
      have hsub : c (QPair.ofMod M) ⊆ c (QPair.ofMod d) :=
        hc.mono _ _ (by show iota d + 1 ≤ iota M + 1; have := iota_le_of_dvd M.pos hdM; omega)
          (period_dvd_of_dvd M.pos hdM)
      have hmem := hsub (by rw [hr]; exact mem_qclass_self _ _)
      rw [hr] at hmem
      exact natCast_eq_iff_modEq.mpr ((hmem.modEq.of_dvd (dvd_period_self d.pos)).symm)
    let μ : Zhat := ⟨x, hx⟩
    refine ⟨μ, funext fun d => ?_⟩
    -- `r d ≡ μ (mod P)`
    have hres : ((r d : ℕ) : ZMod d.P) = μ.1 d.P := by
      show ((r d : ℕ) : ZMod d.P) = ((r (QPair.ofMod d.P) : ℕ) : ZMod d.P)
      let e := QPair.join d (QPair.ofMod d.P)
      obtain ⟨m, hm⟩ := hc.cls e
      have hme : m ∈ c e := hm ▸ mem_qclass_self e m
      have h1 := hc.mono d e (QPair.le_join_left _ _).1 (QPair.le_join_left _ _).2 hme
      have h2 := hc.mono _ e (QPair.le_join_right _ _).1 (QPair.le_join_right _ _).2 hme
      rw [hr] at h1 h2
      have a1 : (r d : ℕ) ≡ m [MOD d.P] := h1.modEq
      have a2 : (r (QPair.ofMod d.P) : ℕ) ≡ m [MOD d.P] :=
        h2.modEq.of_dvd (dvd_period_self d.P.pos)
      exact natCast_eq_iff_modEq.mpr (a1.trans a2.symm)
    rw [hr]
    ext y
    simp only [qclass, famZ, Set.mem_setOf_eq]
    constructor
    · rintro (rfl | ⟨-, h1, h2⟩)
      · exact ⟨hge d, hres⟩
      · exact ⟨h1, (natCast_eq_iff_modEq.mpr h2).symm.trans hres⟩
    · rintro ⟨h1, h2⟩
      exact Or.inr ⟨hge d, h1, natCast_eq_iff_modEq.mp (hres.trans h2.symm)⟩

lemma famI_injective : Function.Injective famI := by
  intro n n' h
  let d := QPair.ofI ⟨n + n' + 1, by omega⟩
  have : n' ∈ famI n d := by rw [h]; exact mem_qclass_self d n'
  rcases this with h1 | ⟨h1, -, -⟩
  · exact h1
  · exfalso; have : (n : ℕ) + n' + 1 ≤ n := h1; omega

lemma famZ_injective : Function.Injective famZ := by
  intro μ μ' h
  refine Zhat.ext' fun M => ?_
  let d := QPair.ofMod M
  have hmem : rep μ d.P d.i₀ ∈ famZ μ' d := by
    rw [← h]; rw [famZ_eq_qclass]; exact mem_qclass_self _ _
  have e : μ.1 d.P = μ'.1 d.P := (rep_cast μ d.P d.i₀).symm.trans hmem.2
  have hM : (M : ℕ) ∣ d.P := dvd_period_self M.pos
  rw [← μ.compat hM, ← μ'.compat hM, e]

lemma famI_ne_famZ (n : ℕ+) (μ : Zhat) : famI n ≠ famZ μ := by
  intro h
  let d := QPair.ofI ⟨n + 1, by omega⟩
  have : n ∈ famZ μ d := by rw [← h]; exact mem_qclass_self d n
  have h1 : (n : ℕ) + 1 ≤ n := this.1
  omega

/-- The family attached to an element of `I ⊔ Ẑ`. -/
def famOf : ℕ+ ⊕ Zhat → {c : QPair → Set ℕ+ // IsCompatFamily c}
  | .inl n => ⟨famI n, famI_compat n⟩
  | .inr μ => ⟨famZ μ, famZ_compat μ⟩

theorem famOf_bijective : Function.Bijective famOf := by
  constructor
  · rintro (n | μ) (n' | μ') h <;> simp only [famOf, Subtype.mk.injEq] at h
    · rw [famI_injective h]
    · exact absurd h (famI_ne_famZ n μ')
    · exact absurd h.symm (famI_ne_famZ n' μ)
    · rw [famZ_injective h]
  · rintro ⟨c, hc⟩
    rcases compat_dichotomy hc with ⟨n, rfl⟩ | ⟨μ, rfl⟩
    · exact ⟨.inl n, rfl⟩
    · exact ⟨.inr μ, rfl⟩

/-- The projective limit of the finite quotients of `(I, +, ×, ∧)` is `I ⊔ Ẑ`. -/
noncomputable def projLimitEquiv : {c : QPair → Set ℕ+ // IsCompatFamily c} ≃ ℕ+ ⊕ Zhat :=
  (Equiv.ofBijective famOf famOf_bijective).symm

/-- The pairs `(i₀, P)` with `λ(P) ∣ P` are cofinal: every `m ∈ I` divides such a `P`, namely `Π(m)`. -/
theorem qpair_cofinal (d : QPair) (m : ℕ+) :
    ∃ e : QPair, d.i₀ ≤ e.i₀ ∧ (d.P : ℕ) ∣ e.P ∧ (m : ℕ) ∣ e.P :=
  ⟨QPair.join d (QPair.ofMod m), (QPair.le_join_left _ _).1, (QPair.le_join_left _ _).2,
    (dvd_period_self m.pos).trans (QPair.le_join_right _ _).2⟩

end SPrimes

#print axioms SPrimes.compat_dichotomy
#print axioms SPrimes.famOf_bijective
#print axioms SPrimes.projLimitEquiv
#print axioms SPrimes.qpair_cofinal
