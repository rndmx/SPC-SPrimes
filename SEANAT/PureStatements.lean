import SEANAT.PureGeneral

/-!
# The statements of the section "`G` pure and non-constant"

Lemma 14.26 (b) (`lemma0_mono`, `lemma0_WG`), Theorem H (`theoremH`), Proposition S (i), (ii)
(`propositionS_i`, `propositionS_ii`) and Proposition H3 (`propositionH3`), in the form of the paper.
-/

namespace SEANAT
open MvPolynomial
noncomputable section

/-- A pure monomial: every index of its closed world is pure. -/
def IsPureMono (m : ℕ →₀ ℕ) : Prop := ∀ l ∈ closureL m.support, PureBase (base l)

theorem closureL_union {A B : Finset ℕ} {l : ℕ} (hl : l ∈ closureL (A ∪ B)) :
    l ∈ closureL A ∨ l ∈ closureL B := by
  obtain ⟨hl0, s, hs, hs0, hr⟩ := mem_closureL.mp hl
  rcases Finset.mem_union.mp hs with hs' | hs'
  · exact Or.inl (mem_closureL.mpr ⟨hl0, s, hs', hs0, hr⟩)
  · exact Or.inr (mem_closureL.mpr ⟨hl0, s, hs', hs0, hr⟩)

theorem one_lt_tau_of_pureBase {r : ℝ} (hr : 1 < r) {l : ℕ} (hl : 1 ≤ l) (hb : PureBase (base l)) :
    1 < tau l r := by
  have hr0 : 0 < r := by linarith
  rw [tau_rec hl hr0]
  apply Real.one_lt_rpow _ (evalAt_expo_pos l hr0)
  rcases hb with hb | ⟨p, hp, hb⟩
  · rw [hb, evalAt_X0 hr0]; exact hr
  · rw [hb, show evalAt (C (p : ℤ) : MvPolynomial ℕ ℤ) r = p by simp [evalAt]]
    exact_mod_cast hp.one_lt

theorem one_le_tau_of_pure {r : ℝ} (hr : 1 < r) {S : Finset ℕ}
    (hS : ∀ l ∈ closureL S, PureBase (base l)) {j : ℕ} (hj : j ≠ 0 → j ∈ closureL S) :
    1 ≤ tau j r := by
  have hr0 : 0 < r := by linarith
  by_cases h0 : j = 0
  · rw [h0, tau_zero hr0]; exact hr.le
  · exact (one_lt_tau_of_pureBase hr (Nat.one_le_iff_ne_zero.mpr h0) (hS j (hj h0))).le

/-- The indices of the closed world of a pure monomial `A` have value `≤ A(r)`. -/
theorem tau_le_of_mem_closure {r : ℝ} (hrθ : Real.exp (Real.exp (-1)) < r) {m : ℕ →₀ ℕ}
    (hm : IsPureMono m) {l : ℕ} (hl : l ∈ closureL m.support) :
    tau l r ≤ evalAt (monomial m (1 : ℚ)) r := by
  have hr := one_lt_of_gt_theta hrθ
  obtain ⟨hl0, s, hs, hs0, hreach⟩ := mem_closureL.mp hl
  suffices ∀ c, Relation.ReflTransGen ChildIdx s c →
      c ∈ closureL m.support ∧ tau c r ≤ evalAt (monomial m (1 : ℚ)) r from (this l hreach).2
  intro c hc
  induction hc with
  | refl =>
    refine ⟨subset_closureL _ hs hs0, hs_tau_le_mono (fun j hj => ?_) hs⟩
    exact one_le_tau_of_pure hr hm (fun _ => subset_closureL _ hj ‹j ≠ 0›)
  | @tail b c hb' hbc ih =>
    obtain ⟨hbL, hb⟩ := ih
    have hcmem := closureL_reach hbL (Relation.ReflTransGen.single hbc)
    obtain ⟨hb1, hc0, hcv⟩ := hbc
    refine ⟨hcmem, ?_⟩
    rcases Finset.mem_union.mp hcv with hcv | hcv
    · exact absurd (PureBase.vars (hm b hbL) hcv) hc0
    · rw [← hs_expoM_support] at hcv
      have h2 : tau c r ≤ evalAt (monomial (expoM b) (1 : ℤ)) r := by
        refine hs_tau_le_mono (fun j hj => ?_) hcv
        rw [hs_expoM_support] at hj
        refine one_le_tau_of_pure hr hm (fun h0 => closureL_reach hbL
          (Relation.ReflTransGen.single ⟨hb1, h0, Finset.mem_union_right _ hj⟩))
      rw [← expo_eq_M] at h2
      exact h2.trans ((lemma0_b hrθ hb1 (hm b hbL)).le.trans hb)

/-- Lemma 14.26 (b), first part: if `A` is a pure monomial with `A(r) < q`, every index of its closed
world has value `< q` and none has base `q`. -/
theorem lemma0_mono {r : ℝ} (hrθ : Real.exp (Real.exp (-1)) < r) {q : ℕ} (hq : q.Prime)
    {m : ℕ →₀ ℕ} (hm : IsPureMono m) (hmq : evalAt (monomial m (1 : ℚ)) r < q) :
    ∀ l ∈ closureL m.support, tau l r < q ∧ base l ≠ C (q : ℤ) := by
  intro l hl
  have hr := one_lt_of_gt_theta hrθ
  have hr0 : 0 < r := by linarith
  have hlt : tau l r < q := (tau_le_of_mem_closure hrθ hm hl).trans_lt hmq
  refine ⟨hlt, fun hb => ?_⟩
  have hl1 : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr (mem_closureL.mp hl).1
  have hexp : 1 ≤ evalAt (expo l) r := by
    rw [expo_eq_M]
    refine hs_one_le_mono fun j hj => ?_
    rw [hs_expoM_support] at hj
    exact one_le_tau_of_pure hr hm (fun h0 => closureL_reach hl
      (Relation.ReflTransGen.single ⟨hl1, h0, Finset.mem_union_right _ hj⟩))
  rw [tau_rec hl1 hr0, hb, show evalAt (C (q : ℤ) : MvPolynomial ℕ ℤ) r = q by simp [evalAt]] at hlt
  have : (q : ℝ) ≤ (q : ℝ) ^ evalAt (expo l) r := by
    conv_lhs => rw [← Real.rpow_one (q : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq.one_lt.le) hexp
  linarith

/-- The monomials of `nf(G)` are pure for `G` pure. -/
theorem isPureMono_of_mem_support {G : NatFun} (hG : IsPure G) {m : ℕ →₀ ℕ}
    (hm : m ∈ (P G).support) : IsPureMono m := by
  intro l hl
  obtain ⟨hl0, s, hs, hs0, hr⟩ := mem_closureL.mp hl
  refine (isPure_iff G).mp hG l (mem_closureL.mpr ⟨hl0, s, ?_, hs0, hr⟩)
  exact (mem_vars_iff_mem_support s).mpr ⟨m, hm, hs⟩

/-- Lemma 14.26 (b), second part: the indices of `W(G)` have value `≤ G(r)`. -/
theorem lemma0_WG {G : NatFun} (hG : IsPure G) {r : ℝ} (hrθ : Real.exp (Real.exp (-1)) < r) :
    ∀ l ∈ closureL (P G).vars, tau l r ≤ value G r := by
  intro l hl
  obtain ⟨hl0, s, hs, hs0, hreach⟩ := mem_closureL.mp hl
  obtain ⟨m, hm, hsm⟩ := (mem_vars_iff_mem_support s).mp hs
  have hp : IsPureMono m := isPureMono_of_mem_support hG hm
  refine (tau_le_of_mem_closure hrθ hp (mem_closureL.mpr ⟨hl0, s, hsm, hs0, hreach⟩)).trans ?_
  have e : evalAt (monomial m (1 : ℚ)) r = evalAt (monomial m (1 : ℕ)) r := by
    rw [hs_evalAt_monomial, hs_evalAt_monomial]; simp
  rw [e]; exact evalAt_monomial_le_value G hm (one_lt_of_gt_theta hrθ)

/-- Lemma 14.26 (b) for the world of `G`: its indices have value `< q` and none has base `q`. -/
theorem lemma0_WG_lt {G : NatFun} (hG : IsPure G) {q : ℕ} (hq : q.Prime) {r : ℝ}
    (hrθ : Real.exp (Real.exp (-1)) < r) (hcross : r ^ value G r = q) :
    ∀ l ∈ closureL (P G).vars, tau l r < q ∧ base l ≠ C (q : ℤ) := by
  intro l hl
  obtain ⟨hl0, s, hs, hs0, hreach⟩ := mem_closureL.mp hl
  obtain ⟨m, hm, hsm⟩ := (mem_vars_iff_mem_support s).mp hs
  have hr := one_lt_of_gt_theta hrθ
  have e : evalAt (monomial m (1 : ℚ)) r = evalAt (monomial m (1 : ℕ)) r := by
    rw [hs_evalAt_monomial, hs_evalAt_monomial]; simp
  have hmq : evalAt (monomial m (1 : ℚ)) r < q := by
    rw [e]
    exact (evalAt_monomial_le_value G hm hr).trans_lt (lemma0_d hrθ hcross)
  exact lemma0_mono hrθ hq (isPureMono_of_mem_support hG hm)
    hmq l (mem_closureL.mpr ⟨hl0, s, hsm, hs0, hreach⟩)

/-! ## Theorem H -/

theorem pcCl_subset_closureL (S : Finset ℕ) : pcCl S ⊆ closureL S := fun _ hl =>
  (mem_pcCl.1 hl).2.2 (closureWorld S) (fun j hj hj0 => subset_closureL S hj hj0)

theorem evalAt_monomial_coeff (m : ℕ →₀ ℕ) (c : ℚ) (r : ℝ) :
    evalAt (monomial m c) r = (c : ℝ) * evalAt (monomial m (1 : ℚ)) r := by
  rw [hs_evalAt_monomial, hs_evalAt_monomial]; simp

/-- Theorem H (SC): the values at `r` of distinct pure monomials of value `< q` are
`ℚ`-linearly independent. -/
theorem theoremH (hSC : SchanuelConjecture) {G : NatFun} (hG : IsPure G) {q : ℕ} (hq : q.Prime)
    {r : ℝ} (hrθ : Real.exp (Real.exp (-1)) < r) (hcross : r ^ value G r = q)
    {ι : Type} [Fintype ι] (A : ι → (ℕ →₀ ℕ)) (hinj : Function.Injective A)
    (hpure : ∀ i, IsPureMono (A i)) (hval : ∀ i, evalAt (monomial (A i) (1 : ℚ)) r < q) :
    LinearIndependent ℚ (fun i => evalAt (monomial (A i) (1 : ℚ)) r) := by
  classical
  set S : Finset ℕ := Finset.univ.biUnion (fun i => (A i).support) ∪ (P G).vars with hS
  set W : World := pcMkWorld (pcCl S) (fun _ hl => (mem_pcCl.1 hl).2.1) (pcCl_closed _) with hW
  have hWL : W.L = pcCl S := rfl
  have hsub : ∀ l ∈ W.L, l ∈ closureL S := fun l hl => pcCl_subset_closureL S (hWL ▸ hl)
  have hbi : ∀ l ∈ closureL S, (∃ i, l ∈ closureL (A i).support) ∨ l ∈ closureL (P G).vars := by
    intro l hl
    rcases closureL_union hl with hl' | hl'
    · obtain ⟨hl0, s, hs, hs0, hr'⟩ := mem_closureL.mp hl'
      obtain ⟨i, -, hsi⟩ := Finset.mem_biUnion.mp hs
      exact Or.inl ⟨i, mem_closureL.mpr ⟨hl0, s, hsi, hs0, hr'⟩⟩
    · exact Or.inr hl'
  have hpb : ∀ l ∈ closureL S, PureBase (base l) := by
    intro l hl
    rcases hbi l hl with ⟨i, hi⟩ | hi
    · exact hpure i l hi
    · exact (isPure_iff G).mp hG l hi
  have hnq : ∀ l ∈ closureL S, base l ≠ C (q : ℤ) := by
    intro l hl
    rcases hbi l hl with ⟨i, hi⟩ | hi
    · exact (lemma0_mono hrθ hq (hpure i) (hval i) l hi).2
    · exact (lemma0_WG_lt hG hq hrθ hcross l hi).2
  have hctx : GCtx G W q r :=
    ⟨fun l hl => hpb l (hsub l hl),
      fun j hj hj0 => subset_pcCl S j (Finset.mem_union_right _ hj) hj0,
      fun l hl => hnq l (hsub l hl), hq, hrθ, hcross⟩
  obtain ⟨κ, _, σ, hσ, hind, htr⟩ := hs_exists_basis (insert 0 W.L) (fun j => tau j r)
  have htr' : Algebra.trdeg ℚ (hsEP W r) = Fintype.card κ := htr
  rw [Fintype.linearIndependent_iff]
  intro g hg
  set F : MvPolynomial ℕ ℚ := ∑ i, monomial (A i) (g i) with hF
  have hcoeff : ∀ m, coeff m F = ∑ i, if A i = m then g i else 0 := by
    intro m
    rw [hF, coeff_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [coeff_monomial]
  have hcA : ∀ i, coeff (A i) F = g i := by
    intro i
    rw [hcoeff, Finset.sum_eq_single i]
    · rw [if_pos rfl]
    · intro j _ hji; rw [if_neg fun he => hji (hinj he)]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hmem : ∀ m ∈ F.support, ∃ i, A i = m := by
    intro m hm
    by_contra hc
    push Not at hc
    refine mem_support_iff.mp hm ?_
    rw [hcoeff, Finset.sum_eq_zero]
    intro i _
    rw [if_neg (hc i)]
  set N : ℕ := (insert 0 W.L).sup id + 1 with hN
  have hgood : ∀ m ∈ F.support, HGood W q r N m := by
    intro m hm
    obtain ⟨i, rfl⟩ := hmem m hm
    refine ⟨fun j hj => ?_, hval i⟩
    have hj' : j ∈ insert 0 W.L := by
      by_cases h0 : j = 0
      · rw [h0]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (subset_pcCl S j
          (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hj⟩)) h0)
    refine ⟨hj', ?_⟩
    have : j ≤ (insert 0 W.L).sup id := Finset.le_sup (f := id) hj'
    omega
  have hev : evalAt F r = 0 := by
    rw [hF, evalAt, map_sum]
    rw [← hg]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := evalAt_monomial_coeff (A i) (g i) r
    rw [evalAt] at this
    rw [this, Rat.smul_def]
  have hF0 := hctx.hstar hSC σ hσ hind htr' N F hgood hev
  intro i
  rw [← hcA i, hF0, coeff_zero]

/-! ## Proposition S (i) -/

/-- Proposition S (i) (SC). `W` is a closed set of pure indices containing `L(G)`, with no index of
base `q`. For a vector `v = A - A'` of `Λ` (`A`, `A'` the positive and negative parts, so that
`u^v = A(t)/A'(t) = c ∈ ℚ`): `E_x(v) = b G(r)` and `E_p(v) = b_p` for every prime `p ≠ q`, where
`b = v_q(c)` and `b_p = v_p(c)` are the exponents of `q` and `p` in `c`. -/
theorem propositionS_i (hSC : SchanuelConjecture) {G : NatFun} {W : World} {q : ℕ} {r : ℝ}
    (h : GCtx G W q r) {A A' : ℕ →₀ ℕ} (hA : ∀ j ∈ A.support, j ∈ insert 0 W.L)
    (hA' : ∀ j ∈ A'.support, j ∈ insert 0 W.L) {c : ℚ}
    (hc : evalAt (monomial A (1 : ℚ)) r = c * evalAt (monomial A' (1 : ℚ)) r) :
    hsEx W r A - hsEx W r A' = (padicValRat q c : ℤ) * value G r ∧
      ∀ p : ℕ, p.Prime → p ≠ q → hsEp W r p A - hsEp W r p A' = (padicValRat p c : ℤ) := by
  obtain ⟨κ, _, σ, hσ, hind, htr⟩ := hs_exists_basis (insert 0 W.L) (fun j => tau j r)
  exact h.propS_val hSC σ hσ hind htr hA hA' hc

/-! ## Proposition H3 -/

/-- Proposition H3 (SC). `G` pure and non-constant, `m*` a non-constant monomial of `nf(G)`,
`X* = X_(ν(X_0, m*))`. If `V` is a closed set of indices containing `L(G)`, not containing `X*`,
with no index of base `q`, then `r` and the `t_l` (`l ∈ V`) are algebraically independent.
(The hypothesis `X* ∉ L(G)` of the paper follows from `X* ∉ V` and `L(G) ⊆ V`.) -/
theorem propositionH3 (hSC : SchanuelConjecture) {G : NatFun} (hG : IsPure G)
    (hnc : ¬ ∃ c : ℕ, ∀ s, 0 < s → value G s = c) {q : ℕ} (hq : q.Prime) {r : ℝ}
    (hrθ : Real.exp (Real.exp (-1)) < r) (hcross : r ^ value G r = q)
    {mst : ℕ →₀ ℕ} (hmS : mst ∈ (P G).support) (hm0 : mst ≠ 0) (V : World)
    (hVG : ∀ j ∈ (P G).vars, j ≠ 0 → j ∈ V.L)
    (hVX : idx (X 0) (monomial mst (1 : ℤ)) ∉ V.L)
    (hVq : ∀ l ∈ V.L, base l ≠ C (q : ℤ)) :
    AlgebraicIndependent ℚ (fun j : ↥(insert 0 V.L) => tau j.1 r) := by
  classical
  set W := pcMkWorld (pcCl (P G).vars) (fun _ hl => (mem_pcCl.1 hl).2.1) (pcCl_closed _) with hWdef
  have hW : IsPure.IsWorldOf' G W := ⟨subset_pcCl _, fun W' hW' _ hl => (mem_pcCl.1 hl).2.2 W' hW'⟩
  have h : HCtx G W q r := ⟨hG, hW, hq, hrθ, hcross⟩
  have hR : ∀ ρ ∈ W.R, ρ = X 0 ∨ ∃ l ∈ W.L, base l = ρ := by
    intro ρ hρ
    rcases Finset.mem_insert.mp hρ with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Finset.mem_image.mp h1)
  have hWV : W.L ⊆ V.L := hW.2 V hVG
  have hm : coeff mst (P G) ≠ 0 := mem_support_iff.mp hmS
  have hmstar : IsExpMonomial (monomial mst (1 : ℤ)) := ⟨mst, hm0, rfl⟩
  have hidx := idx_spec (Or.inl rfl : IsBase (X 0)) hmstar
  have hsub : (World.union V (pcWm W hq)).Sub (pcWm W hq) :=
    ⟨Finset.subset_union_right, Finset.subset_union_right⟩
  have hnoq : ∀ l ∈ (World.union V (pcWm W hq)).L, base l ≠ C (q : ℤ) := by
    intro l hl
    rcases Finset.mem_union.mp hl with hl | hl
    · exact hVq l hl
    · exact h.no_base_q hl
  have hnot : ∀ l ∈ (World.union V (pcWm W hq)).L, base l = X 0 → expo l ≠ monomial mst 1 := by
    intro l hl hb he
    have := index_eq ((World.union V (pcWm W hq)).L_pos l hl) hidx.1
      (hb.trans hidx.2.1.symm) (he.trans hidx.2.2.symm)
    rw [this] at hl
    rcases Finset.mem_union.mp hl with hl | hl
    · exact hVX hl
    · exact hVX (hWV hl)
  have hadm := h.pc_admissible hm hm0 hsub hnoq hnot
  have hyp := h.pc_hyp hSC hnc hR hm hm0
  have hNP := ((pcData W G h.prime mst hm hm0 (fun j hj => h.varsG hj)).lemmaW hSC h.r1 hyp hadm).2.2
  have hmem : ∀ j : ↥(insert 0 V.L),
      (Sum.inl j.1 : GVar) ∈ (World.union V (pcWm W hq)).genVars ∧ (Sum.inl j.1 : GVar).isLeft := by
    rintro ⟨j, hj⟩
    refine ⟨?_, rfl⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr ⟨j, Finset.mem_union_left _ hj, rfl⟩)
  let e : ↥(insert 0 V.L) → {v : GVar // v ∈ (World.union V (pcWm W hq)).genVars ∧ v.isLeft} :=
    fun j => ⟨Sum.inl j.1, hmem j⟩
  have he : Function.Injective e := by
    intro a b hab
    have := congrArg Subtype.val hab
    simp only [e, Sum.inl.injEq] at this
    exact Subtype.ext this
  have := hNP.comp e he
  convert this using 1
  funext j
  rfl

/-! ## Proposition S (ii) -/

/-- `Λ = {v ∈ ℤ^(n+1) : u^v ∈ ℚ}` for `u = (r, t_l)_(l ∈ W)`. -/
def relLattice (W : World) (r : ℝ) (hr : 0 < r) : Submodule ℤ (↥(insert 0 W.L) → ℤ) where
  carrier := {v | ∃ c : ℚ, ∏ j, tau j.1 r ^ v j = (c : ℝ)}
  zero_mem' := ⟨1, by simp⟩
  add_mem' := by
    rintro v w ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a * b, ?_⟩
    rw [Rat.cast_mul, ← ha, ← hb, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => zpow_add₀ (tau_pos _ hr).ne' _ _
  smul_mem' := by
    rintro n v ⟨a, ha⟩
    refine ⟨a ^ n, ?_⟩
    rw [Rat.cast_zpow, ← ha, ← Finset.prod_zpow]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, mul_comm, zpow_mul]

theorem zpow_finset_sum {a : ℝ} (ha : a ≠ 0) {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ f i := by
  classical
  refine Finset.induction_on s (by simp) ?_
  intro i s hi ih
  rw [Finset.sum_insert hi, Finset.prod_insert hi, zpow_add₀ ha, ih]

theorem smul_injective_int {M : Type*} [AddCommGroup M] [NoZeroSMulDivisors ℤ M] {d : ℤ}
    (hd : d ≠ 0) : Function.Injective (fun x : M => d • x) :=
  smul_right_injective M hd

/-- Proposition S (ii) (SC). `W` is a closed set of pure indices containing `L(G)`, with no index of
base `q`, `u = (r, t_l)_(l ∈ W)` (`n + 1 = |{0} ∪ W|` coordinates) and `Λ = {v : u^v ∈ ℚ}`. Then
`trdeg ℚ(u) + rank Λ = n + 1`, that is, `trdeg ℚ(u) = n + 1 - rank Λ`. -/
theorem propositionS_ii (hSC : SchanuelConjecture) {G : NatFun} {W : World} {q : ℕ} {r : ℝ}
    (h : GCtx G W q r) :
    Algebra.trdeg ℚ (hsEP W r) + Module.rank ℤ (relLattice W r h.r0) = (insert 0 W.L).card := by
  classical
  obtain ⟨κ, _, σ, hσ, hind, htr⟩ := hs_exists_basis (insert 0 W.L) (fun j => tau j r)
  have htr' : Algebra.trdeg ℚ (hsEP W r) = Fintype.card κ := htr
  set R : κ → ℝ := fun k => tau (σ k) r with hRdef
  have hRpos : ∀ k, 0 < R k := fun k => tau_pos _ h.r0
  have hR0 : ∀ k, R k ≠ 0 := fun k => (hRpos k).ne'
  have hdec : ∀ j : ↥(insert 0 W.L), hsInM R (tau j.1 r) :=
    fun j => h.dec hSC σ hσ hind htr' j.2
  obtain ⟨d, hd, c, γ, hγ⟩ := hsInM_common hdec
  have hd0 : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  have hc0 : ∀ j, (c j : ℝ) ≠ 0 := by
    intro j hcj
    have := hγ j
    rw [hcj, zero_mul] at this
    exact (pow_pos (tau_pos _ h.r0) d).ne' this
  have hindep : ∀ (w : κ → ℤ) (a : ℚ), ∏ k, R k ^ w k = (a : ℝ) → w = 0 :=
    fun w a ha => hs_zpow_indep R hRpos hind w a ha
  let φ : (↥(insert 0 W.L) → ℤ) →ₗ[ℤ] (κ → ℤ) :=
    { toFun := fun v k => ∑ j, v j * γ j k
      map_add' := fun v w => by funext k; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun n v => by funext k; simp [Finset.mul_sum, mul_assoc] }
  have hφ : ∀ v k, φ v k = ∑ j, v j * γ j k := fun _ _ => rfl
  have hkey : ∀ v : ↥(insert 0 W.L) → ℤ, (∏ j, tau j.1 r ^ v j) ^ d =
      ((∏ j, c j ^ v j : ℚ) : ℝ) * ∏ k, R k ^ φ v k := by
    intro v
    have e1 : ∀ j : ↥(insert 0 W.L), (tau j.1 r ^ v j) ^ d =
        (c j : ℝ) ^ v j * ∏ k, R k ^ (v j * γ j k) := by
      intro j
      rw [← zpow_natCast, ← zpow_mul, mul_comm (v j) (d : ℤ), zpow_mul, zpow_natCast, hγ j,
        mul_zpow, ← Finset.prod_zpow]
      congr 1
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [← zpow_mul, mul_comm]
    rw [← Finset.prod_pow, Finset.prod_congr rfl (fun j _ => e1 j), Finset.prod_mul_distrib]
    congr 1
    · push_cast; rfl
    · rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [hφ, zpow_finset_sum (hR0 k)]
  have hker : relLattice W r h.r0 ≤ LinearMap.ker φ := by
    rintro v ⟨a, ha⟩
    rw [LinearMap.mem_ker]
    have := hkey v
    rw [ha] at this
    have hC : ((∏ j, c j ^ v j : ℚ) : ℝ) ≠ 0 := by
      push_cast
      exact Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (hc0 j)
    apply hindep (φ v) (a ^ d / ∏ j, c j ^ v j)
    rw [Rat.cast_div, Rat.cast_pow, this]
    field_simp
  have hker_d : ∀ v ∈ LinearMap.ker φ, (d : ℤ) • v ∈ relLattice W r h.r0 := by
    intro v hv
    rw [LinearMap.mem_ker] at hv
    refine ⟨∏ j, c j ^ v j, ?_⟩
    have := hkey v
    rw [hv] at this
    simp only [Pi.zero_apply, zpow_zero, Finset.prod_const_one, mul_one] at this
    rw [← this, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, mul_comm, zpow_mul, zpow_natCast]
  let σ' : κ → ↥(insert 0 W.L) := fun k => ⟨σ k, hσ k⟩
  have hsingle : ∀ k, φ (Pi.single (σ' k) 1) = (d : ℤ) • Pi.single k 1 := by
    intro k
    have hφs : φ (Pi.single (σ' k) 1) = γ (σ' k) := by
      funext k'
      rw [hφ, Finset.sum_eq_single (σ' k)]
      · simp
      · intro j _ hj; simp [hj]
      · intro hk; exact absurd (Finset.mem_univ _) hk
    rw [hφs]
    have h1 : ∏ k', R k' ^ (γ (σ' k) k' - ((d : ℤ) • (Pi.single k (1 : ℤ) : κ → ℤ)) k') =
        (∏ k', R k' ^ γ (σ' k) k') / R k ^ d := by
      rw [Finset.prod_congr rfl (fun k' _ => zpow_sub₀ (hR0 k') _ _), Finset.prod_div_distrib]
      congr 1
      rw [Finset.prod_eq_single k]
      · simp
      · intro k' _ hk'; simp [hk']
      · intro hk; exact absurd (Finset.mem_univ _) hk
    have h3 : ∏ k', R k' ^ γ (σ' k) k' = R k ^ d / (c (σ' k) : ℝ) := by
      rw [eq_div_iff (hc0 _), mul_comm]
      exact (hγ (σ' k)).symm
    have h4 : ∏ k', R k' ^ (γ (σ' k) k' - ((d : ℤ) • (Pi.single k (1 : ℤ) : κ → ℤ)) k') =
        (((c (σ' k))⁻¹ : ℚ) : ℝ) := by
      rw [h1, h3]
      have : R k ^ d ≠ 0 := pow_ne_zero _ (hR0 k)
      push_cast
      field_simp
    have := hindep _ _ h4
    funext k'
    have := congrFun this k'
    simp only [Pi.zero_apply] at this
    omega
  -- ranks
  have hrk1 : Module.rank ℤ (relLattice W r h.r0) = Module.rank ℤ (LinearMap.ker φ) := by
    apply le_antisymm
    · exact LinearMap.rank_le_of_injective (Submodule.inclusion hker)
        (Submodule.inclusion_injective hker)
    · let f : LinearMap.ker φ →ₗ[ℤ] relLattice W r h.r0 :=
        LinearMap.codRestrict _ ((d : ℤ) • (LinearMap.ker φ).subtype) (fun x => hker_d x.1 x.2)
      refine LinearMap.rank_le_of_injective f ?_
      intro x y hxy
      have := congrArg Subtype.val hxy
      simp only [f, LinearMap.codRestrict_apply, LinearMap.smul_apply, Submodule.subtype_apply] at this
      exact Subtype.ext (smul_injective_int hd0 this)
  have hrk2 : Module.rank ℤ (LinearMap.range φ) = Fintype.card κ := by
    apply le_antisymm
    · calc Module.rank ℤ (LinearMap.range φ) ≤ Module.rank ℤ (κ → ℤ) :=
            LinearMap.rank_le_of_injective (LinearMap.range φ).subtype Subtype.val_injective
        _ = Fintype.card κ := rank_fun'
    · have hmem : ∀ x : κ → ℤ, (d : ℤ) • x ∈ LinearMap.range φ := by
        intro x
        refine ⟨∑ k, x k • Pi.single (σ' k) 1, ?_⟩
        rw [map_sum]
        simp only [map_zsmul, hsingle]
        funext k'
        simp [Finset.sum_apply, Pi.single_apply, mul_comm, mul_left_comm]
      let f : (κ → ℤ) →ₗ[ℤ] LinearMap.range φ :=
        LinearMap.codRestrict _ ((d : ℤ) • LinearMap.id) hmem
      calc (Fintype.card κ : Cardinal) = Module.rank ℤ (κ → ℤ) := rank_fun'.symm
        _ ≤ _ := by
          refine LinearMap.rank_le_of_injective f ?_
          intro x y hxy
          have := congrArg Subtype.val hxy
          simp only [f, LinearMap.codRestrict_apply, LinearMap.smul_apply, LinearMap.id_apply] at this
          exact smul_injective_int hd0 this
  have hrn := LinearMap.rank_range_add_rank_ker φ
  rw [rank_fun'] at hrn
  rw [htr', hrk1, ← hrk2, hrn, Fintype.card_coe]

end
end SEANAT
