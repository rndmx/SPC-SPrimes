import SEANAT.Steps
import SEANAT.Spectrum
import SEANAT.FT

/-!
# The tower `V_j` and the tower skeleton TC, NT, TS (Section 14.3 of the paper)
-/

namespace SEANAT

open MvPolynomial

noncomputable section

/-- `V_0 = x`, `V_(j+1) = x^(V_j)`. -/
abbrev V (j : ℕ) : NatFun := towerOn input j

theorem idx_spec {β μ : MvPolynomial ℕ ℤ} (hβ : IsBase β) (hμ : IsExpMonomial μ) :
    1 ≤ idx β μ ∧ base (idx β μ) = β ∧ expo (idx β μ) = μ := by
  have h : IsBase β ∧ IsExpMonomial μ := ⟨hβ, hμ⟩
  rw [idx, dif_pos h]
  exact Classical.choose_spec (existsUnique_index hβ hμ).exists

theorem isExpMonomial_X (l : ℕ) : IsExpMonomial (X l : MvPolynomial ℕ ℤ) :=
  ⟨Finsupp.single l 1, by simp, rfl⟩

theorem P_V_succ_of {j l : ℕ} (hl : P (V j) = X l) :
    P (V (j + 1)) = X (idx (X 0) (X l)) := by
  apply eq_of_evalAt_eq
  intro r hr
  rw [← value_eq_evalAt _ hr]
  show value (input ^ V j) r = _
  rw [value_pow _ _ hr, value_input hr, value_eq_evalAt _ hr, hl]
  have := tau_idx (β := X 0) (μ := X l) (Or.inl rfl) (isExpMonomial_X l) hr
  simp only [evalAt, aeval_X] at this ⊢
  rw [this, tau_zero hr]

theorem P_V_aux (j : ℕ) : ∃ l, (1 ≤ j → 1 ≤ l) ∧ P (V j) = X l := by
  induction j with
  | zero => exact ⟨0, by omega, P_input⟩
  | succ j ih =>
    obtain ⟨l, -, hl⟩ := ih
    exact ⟨_, fun _ ↦ (idx_spec (Or.inl rfl) (isExpMonomial_X l)).1, P_V_succ_of hl⟩

/-- `P(V_j)` is a single variable for `j ≥ 1` ([MS] Lemma 4.2). -/
theorem P_V_var (j : ℕ) (hj : 1 ≤ j) : ∃ l, 1 ≤ l ∧ P (V j) = X l := by
  obtain ⟨l, h1, h2⟩ := P_V_aux j
  exact ⟨l, h1 hj, h2⟩

/-- The index `Y_j` of the variable `P(V_j)` (`j ≥ 1`); `Y_0` stands for `X_0`. -/
def Y (j : ℕ) : ℕ := if h : 1 ≤ j then Classical.choose (P_V_var j h) else 0

theorem Y_zero : Y 0 = 0 := rfl

theorem P_V_Y (j : ℕ) : P (V j) = X (Y j) := by
  rcases Nat.lt_or_ge j 1 with hj | hj
  · obtain rfl : j = 0 := by omega
    exact P_input
  · rw [Y, dif_pos hj]; exact (Classical.choose_spec (P_V_var j hj)).2

theorem Y_succ (j : ℕ) : Y (j + 1) = idx (X 0) (X (Y j)) := by
  have h := (P_V_Y (j + 1)).symm.trans (P_V_succ_of (P_V_Y j))
  exact X_injective h

theorem Y_succ_spec (j : ℕ) :
    1 ≤ Y (j + 1) ∧ base (Y (j + 1)) = X 0 ∧ expo (Y (j + 1)) = X (Y j) := by
  rw [Y_succ]; exact idx_spec (Or.inl rfl) (isExpMonomial_X _)

theorem Y_lt_succ (j : ℕ) : Y j < Y (j + 1) := by
  obtain ⟨h1, -, h3⟩ := Y_succ_spec j
  apply vars_expo_lt h1
  rw [h3, vars_X]; exact Finset.mem_singleton_self _

theorem Y_strictMono : StrictMono Y := strictMono_nat_of_lt_succ Y_lt_succ

theorem Y_pos {j : ℕ} (hj : 1 ≤ j) : 1 ≤ Y j := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  exact (Y_succ_spec i).1

theorem value_V_succ {r : ℝ} (hr : 0 < r) (j : ℕ) : value (V (j + 1)) r = r ^ value (V j) r := by
  show value (input ^ V j) r = _
  rw [value_pow _ _ hr, value_input hr]

theorem value_V_eq_tau {r : ℝ} (hr : 0 < r) (j : ℕ) : value (V j) r = tau (Y j) r := by
  rw [value_eq_evalAt _ hr, P_V_Y]; simp [evalAt]

/-! ## Transcendence degree helpers -/

open Algebra in
theorem trdeg_adjoin_insert_aux (S : Set ℝ) (g : ℝ) :
    trdeg ℚ (IntermediateField.adjoin ℚ (insert g S)) =
      trdeg ℚ (IntermediateField.adjoin ℚ S) +
        trdeg (IntermediateField.adjoin ℚ S)
          (IntermediateField.adjoin (IntermediateField.adjoin ℚ S) {g}) := by
  set E := IntermediateField.adjoin ℚ S
  haveI : FaithfulSMul E (IntermediateField.adjoin E {g}) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap E _).injective
  rw [trdeg_add_eq ℚ E]
  have h := IntermediateField.adjoin_adjoin_left ℚ S {g}
  rw [Set.union_singleton] at h
  rw [← h]
  rfl

open Algebra in
theorem trdeg_adjoin_simple_le (E : IntermediateField ℚ ℝ) (g : ℝ) :
    trdeg E (IntermediateField.adjoin E {g}) ≤ 1 := by
  set F := IntermediateField.adjoin E {g}
  let u : F := ⟨g, IntermediateField.mem_adjoin_simple_self E g⟩
  haveI : FaithfulSMul E F :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap E _).injective
  haveI : Algebra.IsAlgebraic (Algebra.adjoin E {u}) F := by
    constructor
    intro x
    obtain ⟨p, q, hpq⟩ := (IntermediateField.mem_adjoin_simple_iff E x.1).mp x.2
    have hval : ∀ p : Polynomial E, ((Polynomial.aeval u p : F) : ℝ) = Polynomial.aeval g p := by
      intro p
      exact (Polynomial.aeval_algHom_apply F.val u p).symm
    set a : Algebra.adjoin E {u} := ⟨Polynomial.aeval u p, Polynomial.aeval_mem_adjoin_singleton E u⟩
    set b : Algebra.adjoin E {u} := ⟨Polynomial.aeval u q, Polynomial.aeval_mem_adjoin_singleton E u⟩
    by_cases hb : b = 0
    · have hq : Polynomial.aeval g q = 0 := by
        rw [← hval]; have := congrArg Subtype.val hb; simpa [b] using this
      have hx : x = 0 := by
        apply Subtype.ext; rw [hpq, hq, div_zero]; rfl
      rw [hx]; exact isAlgebraic_zero
    · refine ⟨Polynomial.C b * Polynomial.X - Polynomial.C a, ?_, ?_⟩
      · intro h0
        have := congrArg (Polynomial.coeff · 1) h0
        simp at this
        exact hb this
      · have hbx : (x : ℝ) * Polynomial.aeval g q = Polynomial.aeval g p := by
          have hq : Polynomial.aeval g q ≠ 0 := by
            intro hq; apply hb; apply Subtype.ext; apply Subtype.ext
            simp only [b]; rw [hval]; simpa using hq
          rw [hpq, div_mul_cancel₀ _ hq]
        apply Subtype.ext
        simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
        show ((b : F) : ℝ) * x - ((a : F) : ℝ) = 0
        simp only [b, a, hval]
        rw [mul_comm, hbx, sub_self]
  obtain ⟨t, ht, hb⟩ := exists_isTranscendenceBasis_subset (R := E) ({u} : Set F)
  have := hb.lift_cardinalMk_eq_trdeg
  rw [Cardinal.lift_id, Cardinal.lift_id] at this
  rw [← this]
  calc Cardinal.mk t ≤ Cardinal.mk ({u} : Set F) := Cardinal.mk_le_mk_of_subset ht
    _ = 1 := Cardinal.mk_singleton u

open Algebra in
theorem trdeg_adjoin_simple_alg (E : IntermediateField ℚ ℝ) {g : ℝ} (hg : IsAlgebraic E g) :
    trdeg E (IntermediateField.adjoin E {g}) = 0 := by
  rw [trdeg_eq_zero_iff]
  have := IntermediateField.isAlgebraic_adjoin_simple hg.isIntegral
  exact this

open Algebra in
theorem trdeg_adjoin_empty : trdeg ℚ (IntermediateField.adjoin ℚ (∅ : Set ℝ)) = 0 := by
  rw [trdeg_eq_zero_iff, IntermediateField.adjoin_empty]
  constructor
  intro x
  obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp x.2
  have : x = algebraMap ℚ _ q := Subtype.ext hq.symm
  rw [this]; exact isAlgebraic_algebraMap q

open Algebra in
theorem trdeg_insert_le (S : Set ℝ) (g : ℝ) :
    trdeg ℚ (IntermediateField.adjoin ℚ (insert g S)) ≤
      trdeg ℚ (IntermediateField.adjoin ℚ S) + 1 := by
  rw [trdeg_adjoin_insert_aux]
  exact add_le_add le_rfl (trdeg_adjoin_simple_le _ _)

open Algebra in
theorem trdeg_insert_alg (S : Set ℝ) {g : ℝ} (hg : IsAlgebraic (IntermediateField.adjoin ℚ S) g) :
    trdeg ℚ (IntermediateField.adjoin ℚ (insert g S)) = trdeg ℚ (IntermediateField.adjoin ℚ S) := by
  rw [trdeg_adjoin_insert_aux, trdeg_adjoin_simple_alg _ hg, add_zero]

/-- If all `exp e`, `e ∈ T`, lie in `K`, then some power of `exp z` lies in `K` for `z ∈ span_ℚ T`. -/
theorem exp_pow_mem_of_mem_span (K : IntermediateField ℚ ℝ) (T : Set ℝ)
    (hT : ∀ e ∈ T, Real.exp e ∈ K) {z : ℝ} (hz : z ∈ Submodule.span ℚ T) :
    ∃ n : ℕ, 0 < n ∧ Real.exp z ^ n ∈ K := by
  induction hz using Submodule.span_induction with
  | mem x hx => exact ⟨1, one_pos, by simpa using hT x hx⟩
  | zero => exact ⟨1, one_pos, by simp [one_mem]⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, hn, hxn⟩ := hx
    obtain ⟨m, hm, hym⟩ := hy
    refine ⟨n * m, Nat.mul_pos hn hm, ?_⟩
    rw [Real.exp_add, mul_pow, pow_mul, mul_comm n m, pow_mul]
    exact mul_mem (pow_mem hxn m) (pow_mem hym n)
  | smul q x _ hx =>
    obtain ⟨n, hn, hxn⟩ := hx
    refine ⟨q.den * n, Nat.mul_pos q.den_pos hn, ?_⟩
    have hq : (q : ℝ) * (q.den : ℝ) = (q.num : ℝ) := by exact_mod_cast Rat.mul_den_eq_num q
    have : Real.exp (q • x) ^ (q.den * n) = (Real.exp x ^ n) ^ q.num := by
      rw [Rat.smul_def, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← exp_int_mul']
      congr 1
      push_cast
      rw [← hq]; ring
    rw [this]
    exact zpow_mem hxn _

theorem isAlgebraic_exp_of_mem_span (K : IntermediateField ℚ ℝ) (T : Set ℝ)
    (hT : ∀ e ∈ T, Real.exp e ∈ K) {z : ℝ} (hz : z ∈ Submodule.span ℚ T) :
    IsAlgebraic K (Real.exp z) := by
  obtain ⟨n, hn, h⟩ := exp_pow_mem_of_mem_span K T hT hz
  refine IsAlgebraic.of_pow hn ?_
  exact isAlgebraic_algebraMap (⟨_, h⟩ : K)

/-! ## Steps between worlds: `e = trdeg - dim span` -/

instance World.expSpan_fd (W : World) (r : ℝ) : FiniteDimensional ℚ (W.expSpan r) :=
  FiniteDimensional.span_of_finite ℚ (W.expIdx_finite.image _)

/-- `dim span(exponents of W)`. -/
def World.sN (W : World) (r : ℝ) : ℕ := Module.finrank ℚ (W.expSpan r)

theorem World.rank_expSpan (W : World) (r : ℝ) : Module.rank ℚ (W.expSpan r) = W.sN r := by
  rw [World.sN, Module.finrank_eq_rank]

theorem World.sN_le_G (W : World) (r : ℝ) : W.sN r ≤ W.G := by
  classical
  let F : Finset ℝ := W.L.image (fun l ↦ expVal r (Sum.inl l)) ∪
    W.R.image (fun ρ ↦ expVal r (Sum.inr ρ))
  have hF : expVal r '' W.expIdx = (F : Set ℝ) := by
    rw [World.expIdx, Set.image_union, Set.image_image, Set.image_image]
    simp [F]
  have h := finrank_span_finset_le_card (R := ℚ) F
  unfold World.sN World.expSpan
  rw [hF]
  calc Set.finrank ℚ (F : Set ℝ) ≤ F.card := h
    _ ≤ (W.L.image _).card + (W.R.image _).card := Finset.card_union_le _ _
    _ ≤ W.L.card + W.R.card := add_le_add Finset.card_image_le Finset.card_image_le

/-- One step `A → B` adding the generator variable `v` and the exponent index `w`. -/
structure StepRel (A B : World) (v w : GVar) (r : ℝ) : Prop where
  gen : B.genVars = insert v A.genVars
  exp : B.expIdx = insert w A.expIdx
  nd : expVal r w ∈ A.expSpan r → IsAlgebraic (A.K r) (genVal r v)

namespace StepRel

variable {A B : World} {v w : GVar} {r : ℝ}

theorem K_eq (h : StepRel A B v w r) :
    B.K r = IntermediateField.adjoin ℚ (insert (genVal r v) (genVal r '' A.genVars)) := by
  rw [World.K, h.gen, Set.image_insert_eq]

theorem expSpan_eq (h : StepRel A B v w r) :
    B.expSpan r = Submodule.span ℚ (insert (expVal r w) (expVal r '' A.expIdx)) := by
  rw [World.expSpan, h.exp, Set.image_insert_eq]

theorem trdeg_le (h : StepRel A B v w r) :
    Algebra.trdeg ℚ (B.K r) ≤ Algebra.trdeg ℚ (A.K r) + 1 := by
  rw [h.K_eq]; exact trdeg_insert_le _ _

theorem trdeg_ge (h : StepRel A B v w r) :
    Algebra.trdeg ℚ (A.K r) ≤ Algebra.trdeg ℚ (B.K r) := by
  apply trdeg_mono
  rw [h.K_eq, World.K]
  exact IntermediateField.adjoin.mono _ _ _ (Set.subset_insert _ _)

theorem trdeg_eq_of_alg (h : StepRel A B v w r) (hg : IsAlgebraic (A.K r) (genVal r v)) :
    Algebra.trdeg ℚ (B.K r) = Algebra.trdeg ℚ (A.K r) := by
  rw [h.K_eq]; exact trdeg_insert_alg _ hg

theorem expSpan_le (h : StepRel A B v w r) : A.expSpan r ≤ B.expSpan r := by
  rw [h.expSpan_eq, World.expSpan]; exact Submodule.span_mono (Set.subset_insert _ _)

theorem sN_le (h : StepRel A B v w r) : A.sN r ≤ B.sN r := Submodule.finrank_mono h.expSpan_le

theorem sN_le_succ (h : StepRel A B v w r) : B.sN r ≤ A.sN r + 1 := by
  unfold World.sN
  rw [h.expSpan_eq, Submodule.span_insert]
  have h1 := Submodule.finrank_add_le_finrank_add_finrank (ℚ ∙ expVal r w) (A.expSpan r)
  have h2 : Module.finrank ℚ (ℚ ∙ expVal r w) ≤ 1 := by
    have := finrank_span_le_card (R := ℚ) ({expVal r w} : Set ℝ)
    simpa using this
  have h3 : Module.finrank ℚ (A.expSpan r) =
      Module.finrank ℚ (Submodule.span ℚ (expVal r '' A.expIdx)) := rfl
  rw [World.expSpan] at h1
  omega

theorem mem_of_sN_eq (h : StepRel A B v w r) (he : B.sN r = A.sN r) : expVal r w ∈ A.expSpan r := by
  have := Submodule.eq_of_le_of_finrank_eq h.expSpan_le he.symm
  rw [this, h.expSpan_eq]; exact Submodule.subset_span (Set.mem_insert _ _)

theorem bound (h : StepRel A B v w r)
    (hA : Algebra.trdeg ℚ (A.K r) ≤ (A.sN r : Cardinal) + 1) :
    Algebra.trdeg ℚ (B.K r) ≤ (B.sN r : Cardinal) + 1 := by
  by_cases he : B.sN r = A.sN r
  · rw [h.trdeg_eq_of_alg (h.nd (h.mem_of_sN_eq he)), he]; exact hA
  · have hs : B.sN r = A.sN r + 1 := by have := h.sN_le; have := h.sN_le_succ; omega
    calc Algebra.trdeg ℚ (B.K r) ≤ Algebra.trdeg ℚ (A.K r) + 1 := h.trdeg_le
      _ ≤ ((A.sN r : Cardinal) + 1) + 1 := add_le_add hA le_rfl
      _ = (B.sN r : Cardinal) + 1 := by rw [hs, Nat.cast_add, Nat.cast_one]

end StepRel

theorem stepRel_index {A B : World} {l : ℕ} (hL : B.L = insert l A.L) (hR : B.R = A.R) (hl : 1 ≤ l)
    {r : ℝ} (hr : 0 < r) : StepRel A B (Sum.inl l) (Sum.inl l) r where
  gen := by
    simp only [World.genVars, hL, hR, Finset.coe_insert, Set.image_insert_eq, Set.union_insert,
      Set.insert_union]
  exp := by
    simp only [World.expIdx, hL, hR, Finset.coe_insert, Set.image_insert_eq, Set.insert_union]
  nd := by
    intro hmem
    rw [show genVal r (Sum.inl l) = Real.exp (expVal r (Sum.inl l)) from (exp_expVal_inl hl hr).symm]
    refine isAlgebraic_exp_of_mem_span _ _ ?_ hmem
    rintro _ ⟨u, hu, rfl⟩
    exact A.exp_expVal_mem_K hr hu

theorem stepRel_base {A B : World} {ρ : MvPolynomial ℕ ℤ} (hL : B.L = A.L) (hR : B.R = insert ρ A.R)
    {r : ℝ} : StepRel A B (Sum.inr ρ) (Sum.inr ρ) r where
  gen := by
    simp only [World.genVars, hL, hR, Finset.coe_insert, Set.image_insert_eq, Set.union_insert]
  exp := by
    simp only [World.expIdx, hL, hR, Finset.coe_insert, Set.image_insert_eq, Set.union_insert]
  nd := by
    intro hmem
    have hK := A.expSpan_le_K r hmem
    have he : expVal r (Sum.inr ρ) = genVal r (Sum.inr ρ) := by simp [expVal, formalExp, ev, genVal]
    rw [← he]
    exact isAlgebraic_algebraMap (⟨_, hK⟩ : A.K r)

theorem chain_all {α : Type*} (R : α → α → Prop) (P : α → Prop) (hR : ∀ a b, R a b → P a → P b) :
    ∀ (c : List α) (a : α), c.head? = some a → c.IsChain R → P a → ∀ b ∈ c, P b := by
  intro c
  induction c with
  | nil => intro a h; simp at h
  | cons x c ih =>
    intro a ha hc hPa b hb
    simp only [List.head?_cons, Option.some.injEq] at ha
    subst ha
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hPa
    · cases c with
      | nil => simp at hb
      | cons y c' =>
        rw [List.isChain_cons_cons] at hc
        exact ih y rfl hc.2 (hR _ _ hc.1 hPa) b hb

theorem start_genVars : World.start.genVars = insert (Sum.inl 0) (insert (Sum.inr (X 0)) ∅) := by
  ext v; simp [World.genVars, World.start]; tauto

theorem start_bound {r : ℝ} (hr : 1 < r) :
    Algebra.trdeg ℚ (World.start.K r) ≤ (World.start.sN r : Cardinal) + 1 := by
  have h2 : Algebra.trdeg ℚ (World.start.K r) ≤ 2 := by
    rw [World.K, start_genVars, Set.image_insert_eq, Set.image_insert_eq, Set.image_empty]
    refine (trdeg_insert_le _ _).trans ?_
    have := trdeg_insert_le (∅ : Set ℝ) (genVal r (Sum.inr (X 0)))
    rw [trdeg_adjoin_empty, zero_add] at this
    calc _ ≤ (1 : Cardinal) + 1 := add_le_add this le_rfl
      _ = 2 := one_add_one_eq_two
  have h1 : 1 ≤ World.start.sN r := by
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
  calc Algebra.trdeg ℚ (World.start.K r) ≤ 2 := h2
    _ = (1 : ℕ) + 1 := by norm_num
    _ ≤ (World.start.sN r : Cardinal) + 1 := add_le_add (by exact_mod_cast h1) le_rfl

/-- `e(W) ≤ 1` for every world (no SC): along a construction from the start world, `e` never
increases (no TD step), and `e(start) ≤ 1`. -/
theorem World.trdeg_le_sN_succ (W : World) {r : ℝ} (hr : 1 < r) :
    Algebra.trdeg ℚ (W.K r) ≤ (W.sN r : Cardinal) + 1 := by
  have hr0 : (0 : ℝ) < r := by linarith
  obtain ⟨c, hhead, hlast, hc, -⟩ :=
    World.exists_construction (V := World.start) (W := W)
      ⟨by simp [World.start], by simp [World.start, W.X0_mem]⟩
  refine chain_all _ (fun W ↦ Algebra.trdeg ℚ (W.K r) ≤ (W.sN r : Cardinal) + 1) ?_ c _ hhead hc
    (start_bound hr) W (List.mem_of_getLast? hlast)
  rintro A B (⟨l, -, hL, hR⟩ | ⟨ρ, -, hL, hR⟩) hA
  · have hl : 1 ≤ l := B.L_pos l (by rw [hL]; exact Finset.mem_insert_self _ _)
    exact (stepRel_index hL hR hl hr0).bound hA
  · exact (stepRel_base hL hR).bound hA

/-- `j_0(W)`: the largest `j` with `Y_j ∈ L_W` (0 if none). -/
def World.j0 (W : World) : ℕ := sSup {j | j = 0 ∨ Y j ∈ W.L}

/-- (0.b) and the bound `g ≥ j_0 + 1`. -/
theorem World.j0_spec (W : World) :
    (∀ j, Y j ∈ W.L → j ≤ W.j0) ∧ (∀ i, 1 ≤ i → i ≤ W.j0 → Y i ∈ W.L) ∧ W.j0 + 1 ≤ W.G := by
  have hcl : ∀ j, 1 ≤ j → Y (j + 1) ∈ W.L → Y j ∈ W.L := by
    intro j hj h
    refine W.closed _ h (Y j) (Finset.mem_union_right _ ?_) (by have := Y_pos hj; omega)
    rw [(Y_succ_spec j).2.2, vars_X]; exact Finset.mem_singleton_self _
  have hdown : ∀ n i, 1 ≤ i → Y (i + n) ∈ W.L → Y i ∈ W.L := by
    intro n
    induction n with
    | zero => intro i _ h; simpa using h
    | succ n ih => intro i hi h; exact ih i hi (hcl _ (by omega) h)
  have hbdd : BddAbove {j | j = 0 ∨ Y j ∈ W.L} := by
    refine ⟨W.L.sup id, ?_⟩
    rintro j (rfl | hj)
    · exact Nat.zero_le _
    · exact (Y_strictMono.id_le j).trans (Finset.le_sup (f := id) hj)
  have hmem : W.j0 ∈ {j | j = 0 ∨ Y j ∈ W.L} := Nat.sSup_mem ⟨0, Or.inl rfl⟩ hbdd
  have hmax : ∀ j, Y j ∈ W.L → j ≤ W.j0 := fun j hj ↦ le_csSup hbdd (Or.inr hj)
  have hY : ∀ i, 1 ≤ i → i ≤ W.j0 → Y i ∈ W.L := by
    intro i hi hij
    rcases hmem with h0 | h
    · omega
    · exact hdown (W.j0 - i) i hi (by rw [Nat.add_sub_cancel' hij]; exact h)
  refine ⟨hmax, hY, ?_⟩
  have hsub : (Finset.Icc 1 W.j0).image Y ⊆ W.L := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_Icc] at hi
    exact hY i hi.1 hi.2
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ Y_strictMono.injective, Nat.card_Icc] at hcard
  have hR : 1 ≤ W.R.card := Finset.card_pos.mpr ⟨_, W.X0_mem⟩
  unfold World.G
  omega

/-- `U_j = W_1` plus the fresh levels `Y_(j_0+1), ..., Y_j` (same bases). -/
def IsLevelExtension (W₁ U : World) (j : ℕ) : Prop :=
  U.R = W₁.R ∧ U.L = W₁.L ∪ (Finset.Icc 1 j).image Y

/-- Lemma TS (2.3). Assume SC, `r ∈ (1,2)`, `k ≥ G(W_1) + 2`, and the level step `Y_k` algebraic over
`K_(U_(k-1))`. Then `r` is transcendental, `W_1` is free, and there is `a` with `j_0 + 2 ≤ a ≤ k`,
`U_(a-1)` free, `Y_a` AI and `Y_(a+1), ..., Y_k` AD. -/
theorem towerSkeleton (hSC : SchanuelConjecture) {r : ℝ} (hr : 1 < r) (hr2 : r < 2)
    (W₁ : World) (U : ℕ → World) (hU : ∀ j, IsLevelExtension W₁ (U j) j)
    {k : ℕ} (hk : W₁.G + 2 ≤ k)
    (hA : IsAlgebraic ((U (k - 1)).K r) (tau (Y k) r)) :
    Transcendental ℚ r ∧ W₁.Free r ∧
      ∃ a, W₁.j0 + 2 ≤ a ∧ a ≤ k ∧ (U (a - 1)).Free r ∧
        ∀ i, a < i → i ≤ k → value (V (i - 1)) r * Real.log r ∈ (U (i - 1)).expSpan r := by
  classical
  have hr0 : (0 : ℝ) < r := by linarith
  have hlog : Real.log r ≠ 0 := (Real.log_pos hr).ne'
  obtain ⟨-, hj0Y, hj0G⟩ := W₁.j0_spec
  set j0 := W₁.j0 with hj0
  have hUR : ∀ j, (U j).R = W₁.R := fun j ↦ (hU j).1
  have hUL : ∀ j, (U j).L = W₁.L ∪ (Finset.Icc 1 j).image Y := fun j ↦ (hU j).2
  have hstep : ∀ j, StepRel (U j) (U (j + 1)) (Sum.inl (Y (j + 1))) (Sum.inl (Y (j + 1))) r := by
    intro j
    refine stepRel_index ?_ (by rw [hUR, hUR]) (Y_succ_spec j).1 hr0
    have hI : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hUL, hUL, hI, Finset.image_insert, Finset.union_insert]
  have hlogK : ∀ j, Real.log r ∈ (U j).K r := by
    intro j
    have := (U j).genVal_mem_K (r := r) (v := Sum.inr (X 0)) (Or.inr ⟨X 0, (U j).X0_mem, rfl⟩)
    simpa [genVal, evalAt, tau_zero hr0] using this
  have hexp : ∀ j, expVal r (Sum.inl (Y (j + 1))) = value (V j) r * Real.log r := by
    intro j
    obtain ⟨-, hb, he⟩ := Y_succ_spec j
    simp only [expVal, formalExp, map_mul, ev_rename_expo, ev_X, genVal, hb, he]
    rw [value_V_eq_tau hr0]
    simp [evalAt, tau_zero hr0]
  -- natural-number transcendence degrees
  have hfin : ∀ W : World, Algebra.trdeg ℚ (W.K r) < Cardinal.aleph0 := fun W ↦
    lt_of_le_of_lt (W.trdeg_le_sN_succ hr)
      (by rw [← Nat.cast_succ]; exact Cardinal.natCast_lt_aleph0)
  obtain ⟨t, ht⟩ : ∃ t : World → ℕ, ∀ W, (t W : Cardinal) = Algebra.trdeg ℚ (W.K r) :=
    ⟨fun W ↦ (Algebra.trdeg ℚ (W.K r)).toNat, fun W ↦ Cardinal.cast_toNat_of_lt_aleph0 (hfin W)⟩
  have hE1 : ∀ W : World, t W ≤ W.sN r + 1 := by
    intro W; have := W.trdeg_le_sN_succ hr; rw [← ht] at this; exact_mod_cast this
  have hE0 : ∀ W : World, W.sN r ≤ t W := by
    intro W; have := W.sc_count hSC hr; rw [W.rank_expSpan, ← ht] at this; exact_mod_cast this
  have hT1 : ∀ j, t (U (j + 1)) ≤ t (U j) + 1 := by
    intro j; have := (hstep j).trdeg_le; rw [← ht, ← ht] at this; exact_mod_cast this
  have hT0 : ∀ j, t (U j) ≤ t (U (j + 1)) := by
    intro j; have := (hstep j).trdeg_ge; rw [← ht, ← ht] at this; exact_mod_cast this
  have hTalg : ∀ j, IsAlgebraic ((U j).K r) (tau (Y (j + 1)) r) → t (U (j + 1)) = t (U j) := by
    intro j h; have := (hstep j).trdeg_eq_of_alg h; rw [← ht, ← ht] at this; exact_mod_cast this
  have hS0 : ∀ j, (U j).sN r ≤ (U (j + 1)).sN r := fun j ↦ (hstep j).sN_le
  have hS1 : ∀ j, (U (j + 1)).sN r ≤ (U j).sN r + 1 := fun j ↦ (hstep j).sN_le_succ
  have hD : ∀ j, (U (j + 1)).sN r = (U j).sN r →
      value (V j) r * Real.log r ∈ (U j).expSpan r := by
    intro j h; rw [← hexp]; exact (hstep j).mem_of_sN_eq h
  have hNTD : ∀ j, t (U (j + 1)) = t (U j) + 1 → (U (j + 1)).sN r = (U j).sN r + 1 := by
    intro j h
    by_contra hne
    have hs : (U (j + 1)).sN r = (U j).sN r := by have := hS0 j; have := hS1 j; omega
    have := hTalg j ((hstep j).nd ((hstep j).mem_of_sN_eq hs))
    omega
  -- Lemma NT
  have hNT : ∀ m, t (U (m + 1)) = t (U m) + 1 → (U (m + 2)).sN r = (U (m + 1)).sN r + 1 := by
    intro m h
    by_contra hne
    have a1 : (U (m + 1)).sN r ≤ (U (m + 2)).sN r := hS0 (m + 1)
    have a2 : (U (m + 2)).sN r ≤ (U (m + 1)).sN r + 1 := hS1 (m + 1)
    have hs : (U (m + 2)).sN r = (U (m + 1)).sN r := by omega
    have hmem := hD (m + 1) hs
    have hle : ∀ x ∈ (U (m + 1)).expSpan r, x ∈ (U m).K r := by
      intro x hx
      rw [(hstep m).expSpan_eq] at hx
      have : Submodule.span ℚ (insert (expVal r (Sum.inl (Y (m + 1)))) (expVal r '' (U m).expIdx)) ≤
          Subalgebra.toSubmodule ((U m).K r).toSubalgebra := by
        rw [Submodule.span_le]
        rintro _ (rfl | ⟨v, hv, rfl⟩)
        · show expVal r (Sum.inl (Y (m + 1))) ∈ (U m).K r
          rw [hexp, value_V_eq_tau hr0]
          refine mul_mem ((U m).tau_mem_K ?_) (hlogK m)
          intro hY0
          have hm : 1 ≤ m := by
            rcases Nat.eq_zero_or_pos m with h0 | h0
            · subst h0; exact absurd Y_zero hY0
            · exact h0
          rw [hUL]
          exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm, le_rfl⟩, rfl⟩)
        · exact (U m).expVal_mem_K hv
      exact this hx
    have h1 := hle _ hmem
    have h2 : tau (Y (m + 1)) r ∈ (U m).K r := by
      have := div_mem h1 (hlogK m)
      rwa [mul_div_cancel_right₀ _ hlog, value_V_eq_tau hr0] at this
    have := hTalg m (isAlgebraic_algebraMap (⟨_, h2⟩ : (U m).K r))
    omega
  -- the step `Y_k` is A
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hA
  have hAk : t (U (k' + 1)) = t (U k') := hTalg k' hA
  -- Lemma TC
  have hy : ∀ i, ytow 1 r i = value (V i) r := by
    intro i
    induction i with
    | zero => show r ^ (1 : ℕ) = value input r; rw [pow_one, value_input hr0]
    | succ i ih => show r ^ ytow 1 r i = _; rw [ih, value_V_succ hr0]
  have hTC : k' + 1 ≤ (U (k' + 1)).sN r := by
    have hFT := FT_one hSC hr hr2 k'
    let f : ℝ →ₗ[ℚ] ℝ := LinearMap.mulLeft ℚ (Real.log r)
    have hf : Function.Injective f := fun a b h ↦ mul_left_cancel₀ hlog h
    have hmap : (Sj 1 r k').map f ≤ (U (k' + 1)).expSpan r := by
      rw [Sj, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨y, hy', rfl⟩
      rcases hy' with rfl | ⟨i, hi, rfl⟩
      · apply Submodule.subset_span
        refine ⟨Sum.inr (X 0), Or.inr ⟨X 0, by rw [hUR]; exact W₁.X0_mem, rfl⟩, ?_⟩
        simp [f, expVal, formalExp, ev, genVal, evalAt, tau_zero hr0]
      · apply Submodule.subset_span
        have hi' : i ≤ k' := Set.mem_Iic.mp hi
        refine ⟨Sum.inl (Y (i + 1)), Or.inl ⟨Y (i + 1), ?_, rfl⟩, ?_⟩
        · rw [hUL]
          exact Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩)
        · rw [hexp, hy]; simp [f, mul_comm]
    have h1 := (Submodule.equivMapOfInjective f hf (Sj 1 r k')).rank_eq
    have h2 := Submodule.rank_mono hmap
    rw [(U (k' + 1)).rank_expSpan] at h2
    have : ((k' + 1 : ℕ) : Cardinal) ≤ (U (k' + 1)).sN r := hFT.trans (h1.le.trans h2)
    exact_mod_cast this
  -- `U_(j_0) = W_1`
  have hUj0 : U j0 = W₁ := by
    refine World.ext' ?_ (hUR j0)
    rw [hUL]
    apply Finset.union_eq_left.mpr
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_Icc] at hi
    exact hj0Y i hi.1 hi.2
  have hSW : (U j0).sN r ≤ W₁.G := by rw [hUj0]; exact W₁.sN_le_G r
  -- `e` is non-increasing along the level steps
  have hmono : ∀ j n, t (U (j + n)) + (U j).sN r ≤ t (U j) + (U (j + n)).sN r := by
    intro j n
    induction n with
    | zero => simp
    | succ n ih =>
      have a1 : t (U (j + n + 1)) ≤ t (U (j + n)) + 1 := hT1 (j + n)
      have a2 : t (U (j + n)) ≤ t (U (j + n + 1)) := hT0 (j + n)
      have a4 : (U (j + n)).sN r ≤ (U (j + n + 1)).sN r := hS0 (j + n)
      show t (U (j + n + 1)) + _ ≤ _ + (U (j + n + 1)).sN r
      by_cases hc : t (U (j + n + 1)) = t (U (j + n)) + 1
      · have a3 : (U (j + n + 1)).sN r = (U (j + n)).sN r + 1 := hNTD (j + n) hc
        omega
      · omega
  -- the last transcendental level `c`
  let Pp : ℕ → Prop := fun i ↦ j0 + 1 ≤ i ∧ t (U i) = t (U (i - 1)) + 1
  have hex : ∃ i, i ≤ k' + 1 ∧ Pp i := by
    by_contra hne
    have hconst : ∀ n, j0 + n ≤ k' + 1 → t (U (j0 + n)) = t (U j0) := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ n ih =>
        intro hn
        have hnp : ¬ Pp (j0 + n + 1) := fun h ↦ hne ⟨_, hn, h⟩
        have a1 : t (U (j0 + n + 1)) ≤ t (U (j0 + n)) + 1 := hT1 (j0 + n)
        have a2 : t (U (j0 + n)) ≤ t (U (j0 + n + 1)) := hT0 (j0 + n)
        have e1 : j0 + n + 1 - 1 = j0 + n := by omega
        simp only [Pp, e1] at hnp
        show t (U (j0 + n + 1)) = _
        have := ih (by omega)
        omega
    have h1 := hconst (k' + 1 - j0) (by omega)
    rw [Nat.add_sub_cancel' (by omega : j0 ≤ k' + 1)] at h1
    have := hE0 (U (k' + 1)); have := hE1 (U j0)
    omega
  obtain ⟨i0, hi0k, hi0⟩ := hex
  set c := Nat.findGreatest Pp (k' + 1) with hcdef
  have hc : Pp c := Nat.findGreatest_spec hi0k hi0
  have hck : c ≤ k' + 1 := Nat.findGreatest_le _
  have hgt : ∀ i, c < i → i ≤ k' + 1 → ¬ Pp i := fun i h1 h2 ↦ Nat.findGreatest_is_greatest h1 h2
  obtain ⟨hc1, hc2⟩ := hc
  have hck' : c ≠ k' + 1 := by
    intro h; rw [h] at hc2; simp at hc2; omega
  obtain ⟨c', hc'⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  have hTc : t (U (c' + 1)) = t (U c') + 1 := by rw [hc'] at hc2; simpa using hc2
  have hSa : (U (c' + 2)).sN r = (U (c' + 1)).sN r + 1 := hNT c' hTc
  have hTa : t (U (c' + 2)) = t (U (c' + 1)) := by
    have hnp := hgt (c' + 2) (by omega) (by omega)
    have e1 : c' + 2 - 1 = c' + 1 := by omega
    simp only [Pp, e1] at hnp
    have a1 : t (U (c' + 2)) ≤ t (U (c' + 1)) + 1 := hT1 (c' + 1)
    have a2 : t (U (c' + 1)) ≤ t (U (c' + 2)) := hT0 (c' + 1)
    omega
  have he_c : t (U (c' + 1)) = (U (c' + 1)).sN r + 1 := by
    have := hE0 (U (c' + 2)); have := hE1 (U (c' + 1)); omega
  have hfreeU : (U (c' + 1)).Free r :=
    World.free_of_trdeg _ hr (by rw [← ht, World.rank_expSpan, he_c, Nat.cast_add, Nat.cast_one])
  have hW1e : t (U j0) = (U j0).sN r + 1 := by
    have := hmono j0 (c' + 1 - j0)
    rw [Nat.add_sub_cancel' (by omega : j0 ≤ c' + 1)] at this
    have := hE1 (U j0)
    omega
  have hW1free : W₁.Free r := by
    rw [← hUj0]
    exact World.free_of_trdeg _ hr (by rw [← ht, World.rank_expSpan, hW1e, Nat.cast_add, Nat.cast_one])
  refine ⟨hW1free.transcendental, hW1free, c' + 2, by omega, by omega, ?_, ?_⟩
  · have e : c' + 2 - 1 = c' + 1 := by omega
    rw [e]; exact hfreeU
  · intro i hi1 hi2
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    have hnp := hgt (m + 1) (by omega) hi2
    have e1 : m + 1 - 1 = m := by omega
    simp only [Pp, e1] at hnp
    have a1 : t (U (m + 1)) ≤ t (U m) + 1 := hT1 m
    have a2 := hT0 m
    have hm := hmono (c' + 2) (m - (c' + 2))
    rw [Nat.add_sub_cancel' (by omega : c' + 2 ≤ m)] at hm
    have := hE0 (U (c' + 2)); have := hE0 (U (m + 1)); have := hS0 m
    apply hD m
    omega

end

end SEANAT
