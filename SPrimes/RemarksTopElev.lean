import SPrimes.LeftoverInfinityTop

/-!
# Remark 10.10 (`rem:topelev`): topological elevation structures

* `IsTopElevation`: an elevation structure (Def. 1.1 of [Ma25], `SPCL.ElevationStructure`) with
  `(a × b) ∧ c = (a ∧ c) × (b ∧ c)` and a Hausdorff topology for which `+`, `×`, `∧` are continuous.
* `IsTopElevation.elev_left`, `IsTopElevation.elev_right`: `y ↦ a ∧ y` is a continuous homomorphism
  `(E, +) → (E, ×)`, and `a ↦ a ∧ c` a continuous endomorphism of `(E, ×)`.
* `RPos`, `ROne`: `ℝ_{>0}` and `[1, ∞)` with `a ∧ b = exp(b log a)`; `rPos_isTopElevation`,
  `rOne_isTopElevation`, and both are connected.
* `ProjLim` (`I ⊔ Ẑ`): the operations of the finite quotients pass to the projective limit
  (`projLim_add_apply`, ...), the identities of `I` pass to it (`projLim_isTopElevation`), it is
  compact and totally disconnected, and the operations extend those of `I` (`ptI_add`, ...).
-/

namespace SPrimes

open SPCL Topology
open scoped ElevationStructure

/-- A topological elevation structure. -/
structure IsTopElevation (E : Type*) [ElevationStructure E] [TopologicalSpace E] : Prop where
  mul_elev : ∀ a b c : E, (a *ₑ b) ^ₑ c = (a ^ₑ c) *ₑ (b ^ₑ c)
  t2 : T2Space E
  cont_add : Continuous fun p : E × E => p.1 +ₑ p.2
  cont_mul : Continuous fun p : E × E => p.1 *ₑ p.2
  cont_elev : Continuous fun p : E × E => p.1 ^ₑ p.2

namespace IsTopElevation

variable {E : Type*} [ElevationStructure E] [TopologicalSpace E] (h : IsTopElevation E)
include h

/-- `y ↦ a ∧ y` is a continuous homomorphism `(E, +) → (E, ×)`. -/
theorem elev_left (a : E) :
    (∀ y z : E, a ^ₑ (y +ₑ z) = (a ^ₑ y) *ₑ (a ^ₑ z)) ∧ Continuous fun y : E => a ^ₑ y :=
  ⟨fun y z => (ElevationStructure.elev_add a y z).symm,
    h.cont_elev.comp (continuous_const.prodMk continuous_id)⟩

/-- `a ↦ a ∧ c` is a continuous endomorphism of `(E, ×)`. -/
theorem elev_right (c : E) :
    (∀ a b : E, (a *ₑ b) ^ₑ c = (a ^ₑ c) *ₑ (b ^ₑ c)) ∧ Continuous fun a : E => a ^ₑ c :=
  ⟨fun a b => h.mul_elev a b c, h.cont_elev.comp (continuous_id.prodMk continuous_const)⟩

end IsTopElevation

/-! ### `ℝ_{>0}` and `[1, ∞)` -/

/-- `a ∧ b = exp(b log a)`. -/
noncomputable def relev (a b : ℝ) : ℝ := Real.exp (b * Real.log a)

lemma relev_add (a b c : ℝ) : relev a b * relev a c = relev a (b + c) := by
  simp only [relev, ← Real.exp_add, add_mul]

lemma relev_relev {a : ℝ} (b c : ℝ) : relev (relev a b) c = relev a (b * c) := by
  simp only [relev, Real.log_exp]; ring_nf

lemma relev_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c : ℝ) :
    relev (a * b) c = relev a c * relev b c := by
  simp only [relev, Real.log_mul ha.ne' hb.ne', mul_add, Real.exp_add]

lemma continuous_relev {X : Type*} [TopologicalSpace X] {f g : X → ℝ} (hf : Continuous f)
    (hg : Continuous g) (h0 : ∀ x, f x ≠ 0) : Continuous fun x => relev (f x) (g x) :=
  Real.continuous_exp.comp (hg.mul (hf.log h0))

/-- `ℝ_{>0}`. -/
abbrev RPos := ↥(Set.Ioi (0 : ℝ))

noncomputable instance : ElevationStructure RPos where
  add a b := ⟨a.1 + b.1, Set.mem_Ioi.mpr (add_pos a.2 b.2)⟩
  mul a b := ⟨a.1 * b.1, Set.mem_Ioi.mpr (mul_pos a.2 b.2)⟩
  elev a b := ⟨relev a.1 b.1, Real.exp_pos _⟩
  add_comm _ _ := Subtype.ext (add_comm _ _)
  add_assoc _ _ _ := Subtype.ext (add_assoc _ _ _).symm
  mul_comm _ _ := Subtype.ext (mul_comm _ _)
  mul_assoc _ _ _ := Subtype.ext (mul_assoc _ _ _).symm
  mul_add _ _ _ := Subtype.ext (mul_add _ _ _)
  elev_add _ _ _ := Subtype.ext (relev_add _ _ _)
  elev_mul _ _ _ := Subtype.ext (relev_relev _ _)

theorem rPos_isTopElevation : IsTopElevation RPos where
  mul_elev a b c := Subtype.ext (by
    show relev (a.1 * b.1) c.1 = relev a.1 c.1 * relev b.1 c.1
    exact relev_mul a.2 b.2 c.1)
  t2 := inferInstance
  cont_add := (continuous_fst.subtype_val.add continuous_snd.subtype_val).subtype_mk _
  cont_mul := (continuous_fst.subtype_val.mul continuous_snd.subtype_val).subtype_mk _
  cont_elev := continuous_induced_rng.mpr (by
    show Continuous fun p : RPos × RPos => relev p.1.1 p.2.1
    exact continuous_relev continuous_fst.subtype_val continuous_snd.subtype_val
      fun p => (Set.mem_Ioi.mp p.1.2).ne')

theorem rPos_connected : ConnectedSpace RPos :=
  isConnected_iff_connectedSpace.mp isConnected_Ioi

/-- `[1, ∞)`. -/
abbrev ROne := ↥(Set.Ici (1 : ℝ))

lemma one_le_relev {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) : 1 ≤ relev a b :=
  Real.one_le_exp (mul_nonneg (by linarith) (Real.log_nonneg ha))

noncomputable instance : ElevationStructure ROne where
  add a b := ⟨a.1 + b.1, by have := a.2; have := b.2; simp only [Set.mem_Ici] at *; linarith⟩
  mul a b := ⟨a.1 * b.1, Set.mem_Ici.mpr (one_le_mul_of_one_le_of_one_le a.2 b.2)⟩
  elev a b := ⟨relev a.1 b.1, one_le_relev a.2 b.2⟩
  add_comm _ _ := Subtype.ext (add_comm _ _)
  add_assoc _ _ _ := Subtype.ext (add_assoc _ _ _).symm
  mul_comm _ _ := Subtype.ext (mul_comm _ _)
  mul_assoc _ _ _ := Subtype.ext (mul_assoc _ _ _).symm
  mul_add _ _ _ := Subtype.ext (mul_add _ _ _)
  elev_add _ _ _ := Subtype.ext (relev_add _ _ _)
  elev_mul _ _ _ := Subtype.ext (relev_relev _ _)

theorem rOne_isTopElevation : IsTopElevation ROne where
  mul_elev a b c := Subtype.ext (by
    show relev (a.1 * b.1) c.1 = relev a.1 c.1 * relev b.1 c.1
    have ha : (1 : ℝ) ≤ a.1 := a.2
    have hb : (1 : ℝ) ≤ b.1 := b.2
    exact relev_mul (by linarith) (by linarith) c.1)
  t2 := inferInstance
  cont_add := (continuous_fst.subtype_val.add continuous_snd.subtype_val).subtype_mk _
  cont_mul := (continuous_fst.subtype_val.mul continuous_snd.subtype_val).subtype_mk _
  cont_elev := continuous_induced_rng.mpr (by
    show Continuous fun p : ROne × ROne => relev p.1.1 p.2.1
    exact continuous_relev continuous_fst.subtype_val continuous_snd.subtype_val
      fun p => by have h : (1 : ℝ) ≤ p.1.1 := p.1.2; positivity)

theorem rOne_connected : ConnectedSpace ROne :=
  isConnected_iff_connectedSpace.mp isConnected_Ici

/-! ### The projective limit `I ⊔ Ẑ` -/

/-- The classes, with the discrete topology. -/
def Cls := Set ℕ+

instance : TopologicalSpace Cls := ⊥
instance : DiscreteTopology Cls := ⟨rfl⟩

/-- A class as a set. -/
def Cls.toSet (s : Cls) : Set ℕ+ := s

/-- A point of `ProjLim` as a point of the product of the discrete quotients. -/
def projVal (c : ProjLim) : QPair → Cls := c.1

theorem projVal_isEmbedding : IsEmbedding projVal := by
  refine ⟨⟨?_⟩, fun a b h => Subtype.ext h⟩
  show (⨅ d : QPair, TopologicalSpace.induced (fun c : ProjLim => c.1 d) ⊥) =
    TopologicalSpace.induced projVal (⨅ d, TopologicalSpace.induced (fun f : QPair → Cls => f d) ⊥)
  rw [induced_iInf]
  simp_rw [induced_compose]
  rfl

lemma pairRel_isCongr (d : QPair) : IsCongr (PairRel d.i₀ d.P) :=
  (prop_quot_converse d.i₀ d.P d.hP d.hi).1

lemma finite_classes (d : QPair) : (Set.range (qclass d)).Finite := by
  haveI := (prop_quot_converse d.i₀ d.P d.hP d.hi).2
  have : Set.range (qclass d) = Set.range (Quot.lift (r := PairRel d.i₀ d.P) (qclass d)
      fun a b h => (qclass_eq_of_mem h).symm) := by
    ext s; constructor
    · rintro ⟨n, rfl⟩; exact ⟨Quot.mk _ n, rfl⟩
    · rintro ⟨q, rfl⟩; induction q using Quot.ind with | mk n => exact ⟨n, rfl⟩
  rw [this]; exact Set.finite_range _

theorem projLim_compact : CompactSpace ProjLim := by
  refine ⟨projVal_isEmbedding.isInducing.isCompact_iff.mpr ?_⟩
  rw [Set.image_univ]
  have hK : IsCompact (Set.univ.pi fun d : QPair => (Set.range (qclass d) : Set Cls) :
      Set (QPair → Cls)) :=
    isCompact_univ_pi fun d => @Set.Finite.isCompact Cls _ _ (finite_classes d)
  have hrange : Set.range projVal = (⋂ d : QPair, {c : QPair → Cls | c d ∈ Set.range (qclass d)}) ∩
      ⋂ d : QPair, ⋂ d' : QPair, {c : QPair → Cls |
        d.i₀ ≤ d'.i₀ → (d.P : ℕ) ∣ d'.P → (c d').toSet ⊆ (c d).toSet} := by
    ext c; simp only [Set.mem_range, Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨fun d => by obtain ⟨n, hn⟩ := x.2.cls d; exact ⟨n, hn.symm⟩,
        fun d d' => x.2.mono d d'⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨c, ⟨fun d => by obtain ⟨n, hn⟩ := h1 d; exact ⟨n, hn.symm⟩, h2⟩⟩, rfl⟩
  have hclosed : IsClosed (Set.range projVal) := by
    rw [hrange]
    refine (isClosed_iInter fun d => ?_).inter (isClosed_iInter fun d => isClosed_iInter fun d' => ?_)
    · exact (isClosed_discrete _).preimage (continuous_apply d)
    · have hc : Continuous fun c : QPair → Cls => (c d, c d') :=
        (continuous_apply d).prodMk (continuous_apply d')
      have hcl : IsClosed {p : Cls × Cls | d.i₀ ≤ d'.i₀ → (d.P : ℕ) ∣ d'.P →
          p.2.toSet ⊆ p.1.toSet} := isClosed_discrete _
      exact hcl.preimage hc
  refine hK.of_isClosed_subset hclosed ?_
  rintro _ ⟨x, rfl⟩ d -
  obtain ⟨n, hn⟩ := x.2.cls d
  exact ⟨n, hn.symm⟩

theorem projLim_t2 : T2Space ProjLim := projVal_isEmbedding.t2Space

theorem projLim_totallyDisconnected : TotallyDisconnectedSpace ProjLim :=
  projVal_isEmbedding.isTotallyDisconnected_range.mp (isTotallyDisconnected_of_totallyDisconnectedSpace _)

/-! #### The operations -/

/-- A representative of the class of `c` at `d`. -/
noncomputable def pRep (c : ProjLim) (d : QPair) : ℕ+ := (c.2.cls d).choose

lemma pRep_spec (c : ProjLim) (d : QPair) : c.1 d = qclass d (pRep c d) := (c.2.cls d).choose_spec

lemma pRep_mem (c : ProjLim) (d : QPair) : pRep c d ∈ c.1 d := by
  rw [pRep_spec]; exact mem_qclass_self d _

lemma eq_qclass_of_mem {c : ProjLim} {d : QPair} {n : ℕ+} (hn : n ∈ c.1 d) : c.1 d = qclass d n := by
  rw [pRep_spec] at hn ⊢; exact (qclass_eq_of_mem hn).symm

lemma pairRel_of_mem {c : ProjLim} {d : QPair} {n m : ℕ+} (hn : n ∈ c.1 d) (hm : m ∈ c.1 d) :
    PairRel d.i₀ d.P n m := by
  rw [eq_qclass_of_mem hn] at hm; exact hm

/-- Two points sharing an element in every class are equal. -/
lemma projLim_ext {c c' : ProjLim} (h : ∀ d, ∃ x, x ∈ c.1 d ∧ x ∈ c'.1 d) : c = c' := by
  apply Subtype.ext; funext d
  obtain ⟨x, h1, h2⟩ := h d
  rw [eq_qclass_of_mem h1, eq_qclass_of_mem h2]

/-- A binary operation of `I` compatible with every relation of the system. -/
def CompatOp (op : ℕ+ → ℕ+ → ℕ+) : Prop :=
  ∀ d : QPair, ∀ {a a' b b'}, PairRel d.i₀ d.P a a' → PairRel d.i₀ d.P b b' →
    PairRel d.i₀ d.P (op a b) (op a' b')

/-- The operation on the projective limit, class by class. -/
noncomputable def pop (op : ℕ+ → ℕ+ → ℕ+) (hop : CompatOp op) (c c' : ProjLim) : ProjLim :=
  ⟨fun d => qclass d (op (pRep c d) (pRep c' d)),
    ⟨fun d => ⟨_, rfl⟩, fun d d' hi hP x hx => by
      have hc : pRep c d' ∈ c.1 d := c.2.mono d d' hi hP (pRep_mem c d')
      have hc' : pRep c' d' ∈ c'.1 d := c'.2.mono d d' hi hP (pRep_mem c' d')
      have h1 := hop d (pairRel_of_mem (pRep_mem c d) hc) (pairRel_of_mem (pRep_mem c' d) hc')
      have h2 : PairRel d.i₀ d.P (op (pRep c d') (pRep c' d')) x :=
        ((pairRel_refines_iff d'.i₀.pos d'.P.pos).mpr ⟨hi, hP⟩) _ x hx
      exact (pairRel_equiv d).trans h1 h2⟩⟩

lemma mem_pop {op : ℕ+ → ℕ+ → ℕ+} (hop : CompatOp op) {c c' : ProjLim} {d : QPair} {n m : ℕ+}
    (hn : n ∈ c.1 d) (hm : m ∈ c'.1 d) : op n m ∈ (pop op hop c c').1 d :=
  hop d (pairRel_of_mem (pRep_mem c d) hn) (pairRel_of_mem (pRep_mem c' d) hm)

lemma pop_apply {op : ℕ+ → ℕ+ → ℕ+} (hop : CompatOp op) {c c' : ProjLim} {d : QPair} {n m : ℕ+}
    (hn : n ∈ c.1 d) (hm : m ∈ c'.1 d) : (pop op hop c c').1 d = qclass d (op n m) :=
  eq_qclass_of_mem (mem_pop hop hn hm)

lemma compat_add : CompatOp (· + ·) := fun d _ _ _ _ ha hb => (pairRel_isCongr d).add ha hb
lemma compat_mul : CompatOp (· * ·) := fun d _ _ _ _ ha hb => (pairRel_isCongr d).mul ha hb
lemma compat_elev : CompatOp (fun a b => a ^ (b : ℕ)) :=
  fun d _ _ _ _ ha hb => (pairRel_isCongr d).pow ha hb

/-- The continuity of an operation of the projective limit. -/
lemma continuous_pop {op : ℕ+ → ℕ+ → ℕ+} (hop : CompatOp op) :
    Continuous fun p : ProjLim × ProjLim => pop op hop p.1 p.2 := by
  classical
  rw [projVal_isEmbedding.continuous_iff]
  refine continuous_pi fun d => ?_
  let F : Cls × Cls → Cls := fun s =>
    if h : (∃ n, n ∈ s.1.toSet) ∧ (∃ m, m ∈ s.2.toSet) then
      qclass d (op h.1.choose h.2.choose) else (∅ : Set ℕ+)
  have hF : (fun p : ProjLim × ProjLim => projVal (pop op hop p.1 p.2) d) =
      F ∘ fun p => (projVal p.1 d, projVal p.2 d) := by
    funext p
    have h : (∃ n, n ∈ (projVal p.1 d).toSet) ∧ (∃ m, m ∈ (projVal p.2 d).toSet) :=
      ⟨⟨_, pRep_mem p.1 d⟩, ⟨_, pRep_mem p.2 d⟩⟩
    simp only [Function.comp_apply, F, dif_pos h]
    exact pop_apply hop h.1.choose_spec h.2.choose_spec
  show Continuous (fun p : ProjLim × ProjLim => projVal (pop op hop p.1 p.2) d)
  rw [hF]
  exact continuous_of_discreteTopology.comp
    (((continuous_apply d).comp (projVal_isEmbedding.continuous.comp continuous_fst)).prodMk
      ((continuous_apply d).comp (projVal_isEmbedding.continuous.comp continuous_snd)))

/-- The elevation structure of `I ⊔ Ẑ`: the identities of `I` pass to the projective limit. -/
noncomputable instance : ElevationStructure ProjLim where
  add := pop (· + ·) compat_add
  mul := pop (· * ·) compat_mul
  elev := pop (fun a b => a ^ (b : ℕ)) compat_elev
  add_comm a b := projLim_ext fun d => ⟨_, mem_pop compat_add (pRep_mem a d) (pRep_mem b d), by
    rw [add_comm]; exact mem_pop compat_add (pRep_mem b d) (pRep_mem a d)⟩
  add_assoc a b c := projLim_ext fun d => ⟨_, mem_pop compat_add (pRep_mem a d)
    (mem_pop compat_add (pRep_mem b d) (pRep_mem c d)), by
      rw [← add_assoc]
      exact mem_pop compat_add (mem_pop compat_add (pRep_mem a d) (pRep_mem b d)) (pRep_mem c d)⟩
  mul_comm a b := projLim_ext fun d => ⟨_, mem_pop compat_mul (pRep_mem a d) (pRep_mem b d), by
    rw [mul_comm]; exact mem_pop compat_mul (pRep_mem b d) (pRep_mem a d)⟩
  mul_assoc a b c := projLim_ext fun d => ⟨_, mem_pop compat_mul (pRep_mem a d)
    (mem_pop compat_mul (pRep_mem b d) (pRep_mem c d)), by
      rw [← mul_assoc]
      exact mem_pop compat_mul (mem_pop compat_mul (pRep_mem a d) (pRep_mem b d)) (pRep_mem c d)⟩
  mul_add a b c := projLim_ext fun d => ⟨_, mem_pop compat_mul (pRep_mem a d)
    (mem_pop compat_add (pRep_mem b d) (pRep_mem c d)), by
      rw [mul_add]
      exact mem_pop compat_add (mem_pop compat_mul (pRep_mem a d) (pRep_mem b d))
        (mem_pop compat_mul (pRep_mem a d) (pRep_mem c d))⟩
  elev_add a b c := projLim_ext fun d => ⟨_, mem_pop compat_mul
    (mem_pop compat_elev (pRep_mem a d) (pRep_mem b d))
    (mem_pop compat_elev (pRep_mem a d) (pRep_mem c d)), by
      have : pRep a d ^ (pRep b d : ℕ) * pRep a d ^ (pRep c d : ℕ) =
          pRep a d ^ ((pRep b d + pRep c d : ℕ+) : ℕ) := by rw [PNat.add_coe, pow_add]
      rw [this]
      exact mem_pop compat_elev (pRep_mem a d) (mem_pop compat_add (pRep_mem b d) (pRep_mem c d))⟩
  elev_mul a b c := projLim_ext fun d => ⟨_, mem_pop compat_elev
    (mem_pop compat_elev (pRep_mem a d) (pRep_mem b d)) (pRep_mem c d), by
      have : (pRep a d ^ (pRep b d : ℕ)) ^ (pRep c d : ℕ) =
          pRep a d ^ ((pRep b d * pRep c d : ℕ+) : ℕ) := by rw [PNat.mul_coe, pow_mul]
      rw [this]
      exact mem_pop compat_elev (pRep_mem a d) (mem_pop compat_mul (pRep_mem b d) (pRep_mem c d))⟩

/-- `I ⊔ Ẑ` is a compact, totally disconnected topological elevation structure. -/
theorem projLim_isTopElevation :
    IsTopElevation ProjLim ∧ CompactSpace ProjLim ∧ TotallyDisconnectedSpace ProjLim := by
  refine ⟨⟨fun a b c => projLim_ext fun d => ⟨_, mem_pop compat_elev
    (mem_pop compat_mul (pRep_mem a d) (pRep_mem b d)) (pRep_mem c d), ?_⟩, projLim_t2,
    continuous_pop compat_add, continuous_pop compat_mul, continuous_pop compat_elev⟩,
    projLim_compact, projLim_totallyDisconnected⟩
  show (pRep a d * pRep b d) ^ (pRep c d : ℕ) ∈ _
  rw [mul_pow]
  exact mem_pop compat_mul (mem_pop compat_elev (pRep_mem a d) (pRep_mem c d))
    (mem_pop compat_elev (pRep_mem b d) (pRep_mem c d))

/-- The operations of `I ⊔ Ẑ` extend those of `I`. -/
theorem ptI_add (n m : ℕ+) : ptI n +ₑ ptI m = ptI (n + m) :=
  projLim_ext fun d => ⟨n + m, mem_pop compat_add (mem_qclass_self d n) (mem_qclass_self d m),
    mem_qclass_self d _⟩

theorem ptI_mul (n m : ℕ+) : ptI n *ₑ ptI m = ptI (n * m) :=
  projLim_ext fun d => ⟨n * m, mem_pop compat_mul (mem_qclass_self d n) (mem_qclass_self d m),
    mem_qclass_self d _⟩

theorem ptI_elev (n m : ℕ+) : ptI n ^ₑ ptI m = ptI (n ^ (m : ℕ)) :=
  projLim_ext fun d => ⟨n ^ (m : ℕ), mem_pop compat_elev (mem_qclass_self d n)
    (mem_qclass_self d m), mem_qclass_self d _⟩

end SPrimes
