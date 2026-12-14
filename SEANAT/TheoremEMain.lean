import SEANAT.LemmaP
import SEANAT.PropEb

/-!
# Theorem E: `separation` (Corollary 14.17), Lemma P (Lemma 14.18), Theorem D' (Theorem 14.19),
Theorem E' (Theorem 14.20)
-/

namespace SEANAT

open MvPolynomial

noncomputable section

-- Structure: the separation is obtained from Prop E (b) (`separation_of_propE_b`): Lemma W with
-- `W⁻ = U_k`, `D* = Y_k Λ_0 - L(f')`, `W = W_g ∪ W_h ∪ U_k` (the hypotheses are `hypE`, `admissibleE`,
-- `tFree_unionE`), then `eq_of_noPure_of_vars`. Prop E (b) is proved in `PropEb.lean`.
/-- Separation (Corollary 14.17) at a crossing (via Prop E (c) and Lemma W): two `T`-free natural functions with the same value
at `r` are equal. -/
theorem separation (hSC : SchanuelConjecture) {f' : NatFun} (hf' : 2 ≤ value f' 1) {W₀ : World}
    (hW₀ : IsWorldOf f' W₀) {k : ℕ} (hk : W₀.G + 2 ≤ k) {r : ℝ} (hr : 1 < r) (hr2 : r < 2)
    (hcross : value (input ^ V k) r = value f' r) {g h : NatFun} (hg : TFree k g) (hh : TFree k h)
    (heq : value g r = value h r) : g = h := by
  refine separation_of_propE_b hSC hf' hW₀ hk hr hcross ?_ hg hh heq
  -- Prop E (b), through Lemma TS (as in `propE_a`)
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
  rcases eq_or_lt_of_le hak with rfl | hlt
  · -- 3.2.3: `a = k`
    exact expIndep_levelWorld_of_free hk1 hYk hr hfree
  · -- 3.3: the case `j_0 + 2 ≤ a < k` is impossible (not formalized)
    exfalso
    exact PropEb.propE_b_lt hf' hW₀ hr hcross ha hlt hfree hAD

/-- The hypotheses of `lemmaP` hold at `r = 0` (all values are `0` there), while its conclusion fails for
`u = v = x`: it would give `0 = 0 ^ 0 = 1`. -/
theorem lemmaP_fails_at_zero (k : ℕ) :
    2 ≤ value (1 + 1) 1 ∧ value (input ^ V k) 0 = value (1 + 1) 0 ∧ input ≠ 1 ∧ TFree k input ∧
    ¬ ∃ w, TFree k w ∧ value w 0 = value input 0 ^ value input 0 ∧
      (w = input ^ input ∨ SubExpr (1 + 1) w) := by
  refine ⟨by rw [value_add _ _ one_pos, value_one' one_pos]; norm_num,
    by rw [value_nonpos le_rfl, value_nonpos le_rfl], input_ne_one, tFree_input k, ?_⟩
  rintro ⟨w, -, hw, -⟩
  rw [value_nonpos le_rfl, value_nonpos le_rfl, Real.rpow_zero] at hw
  exact zero_ne_one hw

-- Lemma P is proved in `LemmaP.lean` (`lemmaP_proof`). The hypothesis `hTf'` (`f'` is `T`-free) is
-- the one used in the paper's proof; `theoremE` derives it from `k ≥ G_0 + 2`.
/-- Lemma P (Lemma 14.18). -/
theorem lemmaP (hSC : SchanuelConjecture) {f' : NatFun} (hf' : 2 ≤ value f' 1) {k : ℕ} {r : ℝ}
    (hr : 1 < r) (hTf' : TFree k f')
    (hcross : value (input ^ V k) r = value f' r) {u v : NatFun} (hu : u ≠ 1) (hTu : TFree k u)
    (hTv : TFree k v) :
    ∃ w, TFree k w ∧ value w r = value u r ^ value v r ∧ (w = u ^ v ∨ SubExpr f' w) :=
  lemmaP_proof hSC hf' hr hTf' hcross hu hTu hTv

/-- Theorem D' (Theorem 14.19). -/
theorem theoremD' (hSC : SchanuelConjecture) {f' : NatFun} (hf' : 2 ≤ value f' 1) {k : ℕ} {r : ℝ}
    (hr : 1 < r) (hTf' : TFree k f') (hcross : value (input ^ V k) r = value f' r) (h : NatFun) :
    ∃ w, TFree k w ∧ value w r = value h r ∧ (TFree k h → w = h) ∧ (¬ TFree k h → SubExpr f' w) := by
  have hr0 : (0 : ℝ) < r := by linarith
  -- the statement for one `h`, reduced to the non-free case
  have red : ∀ h : NatFun, (¬ TFree k h → ∃ w, TFree k w ∧ value w r = value h r ∧ SubExpr f' w) →
      ∃ w, TFree k w ∧ value w r = value h r ∧ (TFree k h → w = h) ∧
        (¬ TFree k h → SubExpr f' w) := by
    intro h H
    by_cases hT : TFree k h
    · exact ⟨h, hT, rfl, fun _ => rfl, fun h' => absurd hT h'⟩
    · obtain ⟨w, hw, hv, hs⟩ := H hT
      exact ⟨w, hw, hv, fun h' => absurd h' hT, fun _ => hs⟩
  rw [← Natfunbasis.NormalForm.ofExpr_representative h]
  generalize Natfunbasis.NormalForm.representative h = e
  induction e with
  | one => exact red _ fun hT => absurd (tFree_one k) hT
  | var x => exact red _ fun hT => absurd (tFree_input k) hT
  | add a b ha hb =>
    rw [Natfunbasis.NaturalFunction.ofExpr_add]
    refine red _ fun hT => ?_
    obtain ⟨wa, hwa, hva, hta, hsa⟩ := ha
    obtain ⟨wb, hwb, hvb, htb, hsb⟩ := hb
    refine ⟨wa + wb, tFree_add hwa hwb, by rw [value_add _ _ hr0, value_add _ _ hr0, hva, hvb], ?_⟩
    by_cases hA : TFree k (Natfunbasis.NaturalFunction.ofExpr a)
    · by_cases hB : TFree k (Natfunbasis.NaturalFunction.ofExpr b)
      · exact absurd (tFree_add hA hB) hT
      · rw [add_comm]; exact (hsb hB).trans (SubExpr.add _ _)
    · exact (hsa hA).trans (SubExpr.add _ _)
  | mul a b ha hb =>
    rw [Natfunbasis.NaturalFunction.ofExpr_mul]
    refine red _ fun hT => ?_
    obtain ⟨wa, hwa, hva, hta, hsa⟩ := ha
    obtain ⟨wb, hwb, hvb, htb, hsb⟩ := hb
    refine ⟨wa * wb, tFree_mul hwa hwb, by rw [value_mul _ _ hr0, value_mul _ _ hr0, hva, hvb], ?_⟩
    by_cases hA : TFree k (Natfunbasis.NaturalFunction.ofExpr a)
    · by_cases hB : TFree k (Natfunbasis.NaturalFunction.ofExpr b)
      · exact absurd (tFree_mul hA hB) hT
      · rw [mul_comm]; exact (hsb hB).trans (SubExpr.mul _ _)
    · exact (hsa hA).trans (SubExpr.mul _ _)
  | pow a b ha hb =>
    rw [Natfunbasis.NaturalFunction.ofExpr_pow]
    refine red _ fun hT => ?_
    obtain ⟨wa, hwa, hva, hta, hsa⟩ := ha
    obtain ⟨wb, hwb, hvb, htb, hsb⟩ := hb
    set A := Natfunbasis.NaturalFunction.ofExpr a
    set B := Natfunbasis.NaturalFunction.ofExpr b
    have hA1 : A ≠ 1 := by
      intro h1
      apply hT
      have : A ^ B = 1 := by
        rw [h1]
        exact eq_of_value_eq fun s hs => by rw [value_pow _ _ hs, value_one' hs, Real.one_rpow]
      rw [this]; exact tFree_one k
    have hwa1 : wa ≠ 1 := by
      intro h1
      have := one_lt_value_of_ne_one hA1 hr
      rw [← hva, h1, value_one' hr0] at this
      exact lt_irrefl _ this
    obtain ⟨w, hw, hv, hor⟩ := lemmaP hSC hf' hr hTf' hcross hwa1 hwa hwb
    refine ⟨w, hw, by rw [hv, value_pow _ _ hr0, hva, hvb], ?_⟩
    rcases hor with rfl | hs
    · by_cases hAT : TFree k A
      · by_cases hBT : TFree k B
        · rw [hta hAT, htb hBT] at hw
          exact absurd hw hT
        · exact (hsb hBT).trans (SubExpr.powExp _ _ hwa1)
      · exact (hsa hAT).trans (SubExpr.powBase _ _)
    · exact hs

/-- Theorem E' (Theorem 14.20). Assume SC. If `f'(1) ≥ 2` and `f'` is not a sub-expression of `f`,
then `Sp(f') ⊄ Sp(f)`. -/
theorem theoremE (hSC : SchanuelConjecture) {f f' : NatFun} (hf' : 2 ≤ value f' 1)
    (hsub : ¬ SubExpr f' f) : ¬ Sp f' ⊆ Sp f := by
  intro hsp
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = (worldOf f').G + 2 + ⌈value f' 2⌉₊ +
      (clWorld (P f).vars).j0 + 1 := ⟨_, rfl⟩
  have hk2 : value f' 2 ≤ k := by
    have h1 := Nat.le_ceil (value f' 2)
    have h2 : ⌈value f' 2⌉₊ ≤ k := by omega
    have h3 : ((⌈value f' 2⌉₊ : ℕ) : ℝ) ≤ k := by exact_mod_cast h2
    linarith
  obtain ⟨r, hr1, hr2, hcross⟩ := crossing_exists hf' hk2
  have hrSp : r ∈ Sp f' := by
    refine ⟨by linarith, input ^ V k, fun he => ?_, hcross⟩
    have := value_T_one k
    rw [he] at this
    linarith
  obtain ⟨-, h, hne, hval⟩ := hsp hrSp
  have hTf : TFree k f := tFree_of_j0_lt (by omega)
  have hTf' : TFree k f' := tFree_of_j0_lt (by
    have := (worldOf f').j0_spec.2.2
    change (worldOf f').j0 < k
    omega)
  obtain ⟨w, hw, hwv, ht, hs⟩ := theoremD' hSC hf' hr1 hTf' hcross h
  have hwf : w = f := separation hSC hf' (isWorldOf_worldOf f') (by omega) hr1 hr2 hcross hw hTf
    (hwv.trans hval)
  by_cases hT : TFree k h
  · exact hne ((ht hT).symm.trans hwf)
  · exact hsub (hwf ▸ hs hT)

end

end SEANAT
