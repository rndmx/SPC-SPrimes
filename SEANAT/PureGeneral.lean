import SEANAT.PureCase

/-!
# The pure case for an arbitrary closed set of pure indices

The lemmas leading to Proposition S and Theorem H, for a world `W` that is any closed set of pure
indices containing `L(G)` with no index of base `q` (`PureCase.lean` treats `W = W_G` only). The
statements of the paper built on them are in `PureStatements.lean`.
-/

namespace SEANAT
open MvPolynomial
noncomputable section

/-- The setting of Proposition S: `W` is a closed set of pure indices containing `L(G)`, with no
index of base `q`; `q` is a prime, `r > θ` and `r^(G(r)) = q`. -/
structure GCtx (G : NatFun) (W : World) (q : ℕ) (r : ℝ) : Prop where
  pureL : ∀ ⦃l : ℕ⦄, l ∈ W.L → PureBase (base l)
  varsG0 : ∀ j ∈ (P G).vars, j ≠ 0 → j ∈ W.L
  no_base_q : ∀ ⦃l : ℕ⦄, l ∈ W.L → base l ≠ C (q : ℤ)
  prime : q.Prime
  theta : Real.exp (Real.exp (-1)) < r
  cross : r ^ value G r = q

set_option linter.unusedSectionVars false

namespace GCtx

variable {G : NatFun} {W : World} {q : ℕ} {r : ℝ} (h : GCtx G W q r)
include h

theorem r1 : 1 < r := one_lt_of_gt_theta h.theta
theorem r0 : 0 < r := by linarith [h.r1]

theorem one_lt_tau {l : ℕ} (hl : l ∈ W.L) : 1 < tau l r := by
  rw [tau_rec (W.L_pos l hl) h.r0]
  apply Real.one_lt_rpow _ (evalAt_expo_pos l h.r0)
  rcases h.pureL hl with hb | ⟨p, hp, hb⟩
  · rw [hb, evalAt_X0 h.r0]; exact h.r1
  · rw [hb, show evalAt (C (p : ℤ) : MvPolynomial ℕ ℤ) r = p by simp [evalAt]]
    exact_mod_cast hp.one_lt

theorem one_le_tau0 {j : ℕ} (hj : j ∈ insert 0 W.L) : 1 ≤ tau j r := by
  rcases Finset.mem_insert.mp hj with rfl | hj
  · rw [tau_zero h.r0]; exact h.r1.le
  · exact (h.one_lt_tau hj).le

theorem expo_vars {l : ℕ} (hl : l ∈ W.L) {j : ℕ} (hj : j ∈ (expoM l).support) :
    j ∈ insert 0 W.L ∧ j < l := by
  rw [hs_expoM_support] at hj
  refine ⟨?_, vars_expo_lt (W.L_pos l hl) hj⟩
  by_cases h0 : j = 0
  · rw [h0]; exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (W.closed l hl j (Finset.mem_union_right _ hj) h0)

theorem varsG {j : ℕ} (hj : j ∈ (P G).vars) : j ∈ insert 0 W.L := by
  by_cases h0 : j = 0
  · rw [h0]; exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (h.varsG0 j hj h0)

theorem evalAt_expo_eq (l : ℕ) : evalAt (monomial (expoM l) (1 : ℤ)) r = evalAt (expo l) r := by
  rw [expo_eq_M]

theorem G_lt_q : value G r < q := lemma0_d h.theta h.cross

theorem one_le_expo {l : ℕ} (hl : l ∈ W.L) : 1 ≤ evalAt (expo l) r := by
  rw [← h.evalAt_expo_eq]
  exact hs_one_le_mono fun j hj => h.one_le_tau0 (h.expo_vars hl hj).1

theorem expo_lt_q {l : ℕ} (hl : l ∈ W.L) (hlq : tau l r < q) : evalAt (expo l) r < q :=
  (lemma0_b h.theta (W.L_pos l hl) (h.pureL hl)).trans hlq

theorem base_C {l : ℕ} (hl : l ∈ W.L) (hx : base l ≠ X 0) :
    (hsBP l).Prime ∧ base l = C (hsBP l : ℤ) := by
  rcases h.pureL hl with hb | ⟨p, hp, hb⟩
  · exact absurd hb hx
  · rw [hs_BP_C l p hb]; exact ⟨hp, hb⟩

theorem fiber_iff {l : ℕ} (hl : l ∈ W.L) (p : ℕ) :
    (base l ≠ X 0 ∧ hsBP l = p) ↔ base l = C (p : ℤ) := by
  constructor
  · rintro ⟨hx, rfl⟩; exact (h.base_C hl hx).2
  · intro hb
    exact ⟨by rw [hb]; exact (hs_X0_ne_C _).symm, hs_BP_C l p hb⟩

theorem prime_of_PB {p : ℕ} (hp : p ∈ hsPB W) : p.Prime := by
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hp
  have hl' := Finset.mem_filter.mp hl
  exact (h.base_C hl'.1 hl'.2).1

theorem hsLp_empty {p : ℕ} (hp : p ∉ hsPB W) : hsLp W p = ∅ := by
  ext l
  simp only [hsLp, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
  intro hl hb
  apply hp
  refine Finset.mem_image.mpr ⟨l, Finset.mem_filter.mpr ⟨hl, ?_⟩, hs_BP_C l p hb⟩
  rw [hb]; exact (hs_X0_ne_C _).symm

theorem hsLp_q : hsLp W q = ∅ := by
  ext l
  simp only [hsLp, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
  exact fun hl => h.no_base_q hl

/-- `log A(t) = E_x(A) ln r + Σ_p E_p(A) ln p`. -/
theorem log_mono (A : ℕ →₀ ℕ) (hA : ∀ j ∈ A.support, j ∈ insert 0 W.L) (Ps : Finset ℕ)
    (hPs : hsPB W ⊆ Ps) :
    Real.log (evalAt (monomial A (1 : ℚ)) r) =
      hsEx W r A * Real.log r + ∑ p ∈ Ps, hsEp W r p A * Real.log p := by
  classical
  have hpos : ∀ j, 0 < tau j r := fun j => tau_pos j h.r0
  rw [hs_evalAt_monomial, map_one, one_mul, Finsupp.prod,
    Real.log_prod (fun j _ => (pow_pos (hpos j) _).ne')]
  simp only [Real.log_pow]
  rw [Finset.sum_subset hA (fun j _ hj => by rw [Finsupp.notMem_support_iff.mp hj]; simp)]
  have h0 : (0 : ℕ) ∉ W.L := fun h0 => by have := W.L_pos 0 h0; omega
  rw [Finset.sum_insert h0, tau_zero h.r0]
  have hlog : ∀ l ∈ W.L, Real.log (tau l r) = evalAt (expo l) r * Real.log (evalAt (base l) r) := by
    intro l hl
    rw [tau_rec (W.L_pos l hl) h.r0, Real.log_rpow (evalAt_base_pos (isBase_base l) h.r0)]
  rw [Finset.sum_congr rfl (fun l hl => by rw [hlog l hl]),
    ← Finset.sum_filter_add_sum_filter_not W.L (fun l => base l = X 0)]
  have hx : ∑ l ∈ W.L with base l = X 0,
      (A l : ℝ) * (evalAt (expo l) r * Real.log (evalAt (base l) r)) =
      (∑ l ∈ hsLx W, (A l : ℝ) * evalAt (expo l) r) * Real.log r := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [(Finset.mem_filter.mp hl).2, evalAt_X0 h.r0]; ring
  have hp : ∑ l ∈ W.L with ¬ base l = X 0,
      (A l : ℝ) * (evalAt (expo l) r * Real.log (evalAt (base l) r)) =
      ∑ p ∈ Ps, hsEp W r p A * Real.log p := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := hsBP) (t := Ps) (fun l hl => hPs
      (Finset.mem_image.mpr ⟨l, hl, rfl⟩))]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hsEp, Finset.sum_mul, Finset.filter_filter]
    apply Finset.sum_congr
    · ext l
      simp only [hsLp, Finset.mem_filter]
      constructor
      · rintro ⟨hl, hx, hb⟩; exact ⟨hl, (h.fiber_iff hl p).mp ⟨hx, hb⟩⟩
      · rintro ⟨hl, hb⟩; exact ⟨hl, (h.fiber_iff hl p).mpr hb⟩
    · intro l hl
      rw [(Finset.mem_filter.mp hl).2, show evalAt (C (p : ℤ) : MvPolynomial ℕ ℤ) r = p by
        simp [evalAt]]
      ring
  rw [hx, hp, hsEx]; ring




theorem tau_mem_EP {j : ℕ} (hj : j ∈ insert 0 W.L) : tau j r ∈ hsEP W r :=
  IntermediateField.subset_adjoin _ _ ⟨j, hj, rfl⟩

theorem EP_le (Ps : Finset ℕ) : hsEP W r ≤ hsEPs W r Ps :=
  IntermediateField.adjoin.mono _ _ _ Set.subset_union_left

theorem expo_mem_EP {l : ℕ} (hl : l ∈ W.L) : evalAt (expo l) r ∈ hsEP W r :=
  evalAt_mem _ _ _ fun j hj => h.tau_mem_EP (h.expo_vars hl (by rwa [hs_expoM_support])).1

theorem G_mem_EP : value G r ∈ hsEP W r := by
  rw [value_eq_evalAt G h.r0]
  exact evalAt_nat_mem _ _ _ fun j hj => h.tau_mem_EP (h.varsG hj)

theorem logr_mem (Ps : Finset ℕ) : Real.log r ∈ hsEPs W r Ps :=
  IntermediateField.subset_adjoin _ _ (Or.inr (Finset.mem_insert_self _ _))

theorem logp_mem {Ps : Finset ℕ} {p : ℕ} (hp : p ∈ Ps) : Real.log p ∈ hsEPs W r Ps :=
  IntermediateField.subset_adjoin _ _
    (Or.inr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hp)))

theorem logq : Real.log q = value G r * Real.log r := by
  rw [← h.cross, Real.log_rpow h.r0]

theorem logtau_mem {Ps : Finset ℕ} (hPB : hsPB W ⊆ Ps) {j : ℕ} (hj : j ∈ insert 0 W.L) :
    Real.log (tau j r) ∈ hsEPs W r Ps := by
  rcases Finset.mem_insert.mp hj with rfl | hl
  · rw [tau_zero h.r0]; exact h.logr_mem Ps
  · rw [tau_rec (W.L_pos j hl) h.r0, Real.log_rpow (evalAt_base_pos (isBase_base j) h.r0)]
    refine mul_mem (h.EP_le Ps (h.expo_mem_EP hl)) ?_
    by_cases hx : base j = X 0
    · rw [hx, evalAt_X0 h.r0]; exact h.logr_mem Ps
    · rw [(h.base_C hl hx).2, show evalAt (C ((hsBP j : ℕ) : ℤ) : MvPolynomial ℕ ℤ) r = hsBP j by
        simp [evalAt]]
      exact h.logp_mem (hPB (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hl, hx⟩, rfl⟩))

/-- Upper bound for `trdeg` through a generating set. -/
theorem trdeg_le_of_le {Ps : Finset ℕ} {Y : Finset ℝ}
    (hY : hsEPs W r Ps ≤ IntermediateField.adjoin ℚ ((fun j => tau j r) '' ↑(insert 0 W.L) ∪ ↑Y)) :
    Algebra.trdeg ℚ (hsEPs W r Ps) ≤ Algebra.trdeg ℚ (hsEP W r) + Y.card :=
  (trdeg_mono hY).trans (hs_trdeg_union_le _ _)

theorem mem_adj_B {Y : Finset ℝ} {x : ℝ} (hx : x ∈ hsEP W r) :
    x ∈ IntermediateField.adjoin ℚ ((fun j => tau j r) '' ↑(insert 0 W.L) ∪ ↑Y) :=
  (IntermediateField.adjoin.mono _ _ _ Set.subset_union_left) hx

theorem mem_adj_Y {Y : Finset ℝ} {x : ℝ} (hx : x ∈ Y) :
    x ∈ IntermediateField.adjoin ℚ ((fun j => tau j r) '' ↑(insert 0 W.L) ∪ ↑Y) :=
  IntermediateField.subset_adjoin _ _ (Or.inr hx)

/-- The count without relation: `trdeg ℚ(P)(logs) ≤ trdeg ℚ(P) + |Ps|` (`ln q = G(r) ln r`). -/
theorem trdeg_EPs_le {Ps : Finset ℕ} (hq : q ∈ Ps) :
    Algebra.trdeg ℚ (hsEPs W r Ps) ≤ Algebra.trdeg ℚ (hsEP W r) + Ps.card := by
  classical
  set Y : Finset ℝ := insert (Real.log r) ((Ps.erase q).image (fun p : ℕ => Real.log p))
  have hY : Y.card ≤ Ps.card := by
    calc Y.card ≤ ((Ps.erase q).image (fun p : ℕ => Real.log p)).card + 1 := Finset.card_insert_le _ _
      _ ≤ (Ps.erase q).card + 1 := by gcongr; exact Finset.card_image_le
      _ = Ps.card := Finset.card_erase_add_one hq
  have hlr : Real.log r ∈ IntermediateField.adjoin ℚ
      ((fun j => tau j r) '' ↑(insert 0 W.L) ∪ ↑Y) := h.mem_adj_Y (Finset.mem_insert_self _ _)
  refine (h.trdeg_le_of_le (Y := Y) ?_).trans (by gcongr)
  rw [hsEPs, IntermediateField.adjoin_le_iff]
  rintro x (hx | hx)
  · exact IntermediateField.subset_adjoin _ _ (Or.inl hx)
  · rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hlr
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      by_cases hpq : p = q
      · rw [hpq, h.logq]; exact mul_mem (h.mem_adj_B h.G_mem_EP) hlr
      · exact h.mem_adj_Y (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hpq, hp⟩)))

/-- The SC lower bound: `trdeg ℚ(P) + |Ps| ≤ trdeg ℚ(P)(logs)`. -/
theorem sc_lower (hSC : SchanuelConjecture) {κ : Type} [Fintype κ] (σ : κ → ℕ)
    (hσ : ∀ k, σ k ∈ insert 0 W.L) (hind : AlgebraicIndependent ℚ (fun k => tau (σ k) r))
    {Ps : Finset ℕ} (hPs : ∀ p ∈ Ps, p.Prime) (hPB : hsPB W ⊆ Ps) :
    ((Fintype.card κ + Ps.card : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ (hsEPs W r Ps) := by
  have hz := hs_log_indep (fun k => tau (σ k) r) (fun k => tau_pos _ h.r0)
    (hs_zpow_indep _ (fun k => tau_pos _ h.r0) hind) (Subtype.val : Ps → ℕ)
    Subtype.val_injective (fun p => hPs p.1 p.2)
  have := hs_sc_card_le hSC _ hz (hsEPs W r Ps) ?_ ?_
  · rwa [Fintype.card_sum, Fintype.card_coe] at this
  · rintro (k | p)
    · exact h.logtau_mem hPB (hσ k)
    · exact h.logp_mem p.2
  · rintro (k | p)
    · simp only [Sum.elim_inl]
      rw [Real.exp_log (tau_pos _ h.r0)]
      exact h.EP_le Ps (h.tau_mem_EP (hσ k))
    · simp only [Sum.elim_inr]
      rw [Real.exp_log (by exact_mod_cast (hPs p.1 p.2).pos)]
      exact natCast_mem _ _




/-- Key step (Proposition 14.30): under SC, `ln r` and the `ln p` (`p ≠ q`) are linearly
independent over `ℚ(P)` (the only relation among the logarithms is `ln q = G(r) ln r`). -/
theorem key (hSC : SchanuelConjecture) {κ : Type} [Fintype κ] (σ : κ → ℕ)
    (hσ : ∀ k, σ k ∈ insert 0 W.L) (hind : AlgebraicIndependent ℚ (fun k => tau (σ k) r))
    (htr : Algebra.trdeg ℚ (hsEP W r) = Fintype.card κ)
    {Ps : Finset ℕ} (hPs : ∀ p ∈ Ps, p.Prime) (hq : q ∈ Ps) (hPB : hsPB W ⊆ Ps)
    {a : ℝ} {b : ℕ → ℝ} (ha : a ∈ hsEP W r) (hb : ∀ p, b p ∈ hsEP W r)
    (hrel : a * Real.log r + ∑ p ∈ Ps.erase q, b p * Real.log p = 0) :
    a = 0 ∧ ∀ p ∈ Ps.erase q, b p = 0 := by
  classical
  by_contra hne
  obtain ⟨Y, hYc, hY⟩ : ∃ Y : Finset ℝ, Y.card + 1 ≤ Ps.card ∧ hsEPs W r Ps ≤
      IntermediateField.adjoin ℚ ((fun j => tau j r) '' ↑(insert 0 W.L) ∪ ↑Y) := by
    have hgen : ∀ Y : Finset ℝ, Real.log r ∈ IntermediateField.adjoin ℚ
          ((fun j => tau j r) '' ↑(insert 0 W.L) ∪ ↑Y) →
        (∀ p ∈ Ps.erase q, Real.log p ∈ IntermediateField.adjoin ℚ
          ((fun j => tau j r) '' ↑(insert 0 W.L) ∪ ↑Y)) →
        hsEPs W r Ps ≤ IntermediateField.adjoin ℚ ((fun j => tau j r) '' ↑(insert 0 W.L) ∪ ↑Y) := by
      intro Y hr hP
      rw [hsEPs, IntermediateField.adjoin_le_iff]
      rintro x (hx | hx)
      · exact IntermediateField.subset_adjoin _ _ (Or.inl hx)
      · rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hr
        · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
          by_cases hpq : p = q
          · rw [hpq, h.logq]; exact mul_mem (h.mem_adj_B h.G_mem_EP) hr
          · exact hP p (Finset.mem_erase.mpr ⟨hpq, hp⟩)
    have hcq := Finset.card_erase_add_one hq
    by_cases ha0 : a = 0
    · have : ∃ p0 ∈ Ps.erase q, b p0 ≠ 0 := by
        by_contra hc; push Not at hc; exact hne ⟨ha0, hc⟩
      obtain ⟨p0, hp0, hb0⟩ := this
      have hcp := Finset.card_erase_add_one hp0
      refine ⟨insert (Real.log r) (((Ps.erase q).erase p0).image (fun p : ℕ => Real.log p)), ?_, ?_⟩
      · calc _ ≤ (((Ps.erase q).erase p0).image (fun p : ℕ => Real.log p)).card + 1 + 1 := by
              gcongr; exact Finset.card_insert_le _ _
          _ ≤ ((Ps.erase q).erase p0).card + 1 + 1 := by gcongr; exact Finset.card_image_le
          _ = Ps.card := by omega
      · have hr := h.mem_adj_Y (Finset.mem_insert_self (Real.log r)
          (((Ps.erase q).erase p0).image (fun p : ℕ => Real.log p)))
        refine hgen _ hr fun p hp => ?_
        by_cases hpp : p = p0
        · subst hpp
          rw [ha0, zero_mul, zero_add, ← Finset.add_sum_erase _ _ hp0] at hrel
          have : Real.log p = -(∑ x ∈ (Ps.erase q).erase p, b x * Real.log x) / b p := by
            field_simp; linarith
          rw [this]
          refine div_mem (neg_mem (sum_mem fun x hx => mul_mem (h.mem_adj_B (hb x))
            (h.mem_adj_Y (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx))))) (h.mem_adj_B (hb p))
        · exact h.mem_adj_Y (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
            (Finset.mem_erase.mpr ⟨hpp, hp⟩)))
    · refine ⟨(Ps.erase q).image (fun p : ℕ => Real.log p), ?_, ?_⟩
      · calc _ ≤ (Ps.erase q).card + 1 := by gcongr; exact Finset.card_image_le
          _ = Ps.card := hcq
      · have hp : ∀ p ∈ Ps.erase q, Real.log p ∈ IntermediateField.adjoin ℚ
            ((fun j => tau j r) '' ↑(insert 0 W.L) ∪
              ↑((Ps.erase q).image (fun p : ℕ => Real.log p))) :=
          fun p hp => h.mem_adj_Y (Finset.mem_image_of_mem _ hp)
        refine hgen _ ?_ hp
        have : Real.log r = -(∑ p ∈ Ps.erase q, b p * Real.log p) / a := by
          field_simp; linarith
        rw [this]
        exact div_mem (neg_mem (sum_mem fun p hp' => mul_mem (h.mem_adj_B (hb p)) (hp p hp')))
          (h.mem_adj_B ha)
  have hup := h.trdeg_le_of_le hY
  have hlow := h.sc_lower hSC σ hσ hind hPs hPB
  rw [htr] at hup
  refine hs_card_contra hlow ?_
  calc Algebra.trdeg ℚ (hsEPs W r Ps) + 1 ≤ (Fintype.card κ : Cardinal) + Y.card + 1 := by gcongr
    _ ≤ ((Fintype.card κ + Ps.card : ℕ) : Cardinal) := by
      exact_mod_cast (show Fintype.card κ + Y.card + 1 ≤ Fintype.card κ + Ps.card by omega)

/-- DEC (Lemma T setup, from SC): every coordinate has a power equal to a rational times a
Laurent monomial in a transcendence basis. -/
theorem dec (hSC : SchanuelConjecture) {κ : Type} [Fintype κ] (σ : κ → ℕ)
    (hσ : ∀ k, σ k ∈ insert 0 W.L) (hind : AlgebraicIndependent ℚ (fun k => tau (σ k) r))
    (htr : Algebra.trdeg ℚ (hsEP W r) = Fintype.card κ) {j : ℕ} (hj : j ∈ insert 0 W.L) :
    ∃ D : ℕ, 0 < D ∧ ∃ c : ℚ, ∃ w : κ → ℤ, tau j r ^ D = c * ∏ k, tau (σ k) r ^ w k := by
  classical
  set Ps := insert q (hsPB W) with hPsdef
  have hPs : ∀ p ∈ Ps, p.Prime := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact h.prime
    · exact h.prime_of_PB hp
  have hPB : hsPB W ⊆ Ps := Finset.subset_insert _ _
  have hz := hs_log_indep (fun k => tau (σ k) r) (fun k => tau_pos _ h.r0)
    (hs_zpow_indep _ (fun k => tau_pos _ h.r0) hind) (Subtype.val : Ps → ℕ)
    Subtype.val_injective (fun p => hPs p.1 p.2)
  set z : κ ⊕ Ps → ℝ := Sum.elim (fun k => Real.log (tau (σ k) r))
    (fun p => Real.log ((p : ℕ) : ℝ)) with hzdef
  have hmem : Real.log (tau j r) ∈ Submodule.span ℚ (Set.range z) := by
    by_contra hns
    have hli := linearIndependent_option'.mpr ⟨hz, hns⟩
    have := hs_sc_card_le hSC _ hli (hsEPs W r Ps) ?_ ?_
    · rw [Fintype.card_option, Fintype.card_sum, Fintype.card_coe] at this
      have hup := h.trdeg_EPs_le (Finset.mem_insert_self q _ : q ∈ Ps)
      rw [htr] at hup
      exact hs_card_contra' this (by exact_mod_cast hup)
    · rintro (_ | (k | p))
      · exact h.logtau_mem hPB hj
      · exact h.logtau_mem hPB (hσ k)
      · exact h.logp_mem p.2
    · rintro (_ | (k | p))
      · show Real.exp (Real.log (tau j r)) ∈ _
        rw [Real.exp_log (tau_pos _ h.r0)]
        exact h.EP_le Ps (h.tau_mem_EP hj)
      · show Real.exp (Real.log (tau (σ k) r)) ∈ _
        rw [Real.exp_log (tau_pos _ h.r0)]
        exact h.EP_le Ps (h.tau_mem_EP (hσ k))
      · show Real.exp (Real.log ((p : ℕ) : ℝ)) ∈ _
        rw [Real.exp_log (by exact_mod_cast (hPs p.1 p.2).pos)]
        exact natCast_mem _ _
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hmem
  obtain ⟨D, hD, hn⟩ := hs_common_den c
  choose n hn using hn
  refine ⟨D, hD, ∏ p : Ps, ((p : ℕ) : ℚ) ^ n (Sum.inr p), fun k => n (Sum.inl k), ?_⟩
  have h1 : ((D : ℤ) : ℝ) * Real.log (tau j r) = ∑ i, (n i : ℝ) * z i := by
    rw [← hc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := congrArg (fun x : ℚ => (x : ℝ)) (hn i)
    push_cast at this
    rw [Rat.smul_def, ← this]; push_cast; ring
  have h2 := congrArg Real.exp h1
  rw [Real.exp_sum, Fintype.prod_sum_type, hs_exp_zmul_log (tau_pos _ h.r0), zpow_natCast] at h2
  rw [h2]
  simp only [hzdef, Sum.elim_inl, Sum.elim_inr]
  rw [Finset.prod_congr rfl (fun k _ => hs_exp_zmul_log (tau_pos (σ k) h.r0) (n (Sum.inl k))),
    Finset.prod_congr rfl (fun (p : Ps) _ => hs_exp_zmul_log
      (by exact_mod_cast (hPs p.1 p.2).pos : (0:ℝ) < ((p : ℕ) : ℝ)) (n (Sum.inr p)))]
  push_cast
  ring




theorem mono_pos (A : ℕ →₀ ℕ) : 0 < evalAt (monomial A (1 : ℚ)) r := by
  rw [hs_evalAt_monomial, map_one, one_mul, Finsupp.prod]
  exact Finset.prod_pos fun j _ => pow_pos (tau_pos j h.r0) _

theorem hsEx_mem (A : ℕ →₀ ℕ) : hsEx W r A ∈ hsEP W r := by
  refine add_mem (natCast_mem _ _) (sum_mem fun l hl => mul_mem (natCast_mem _ _) ?_)
  exact h.expo_mem_EP (Finset.mem_filter.mp hl).1

theorem hsEp_mem (p : ℕ) (A : ℕ →₀ ℕ) : hsEp W r p A ∈ hsEP W r :=
  sum_mem fun l hl => mul_mem (natCast_mem _ _) (h.expo_mem_EP (Finset.mem_filter.mp hl).1)

theorem hsEp_q (A : ℕ →₀ ℕ) : hsEp W r q A = 0 := by
  rw [hsEp, h.hsLp_q, Finset.sum_empty]

/-- Proposition S (i), in terms of a quotient of two monomials (SC): if `A(t)/A'(t) = c ∈ ℚ`, then
`E_x(A) - E_x(A') = b G(r)` with `b ∈ ℤ`, and `E_p(A) - E_p(A') ∈ ℤ` for `p ≠ q`. -/
theorem propS_val (hSC : SchanuelConjecture) {κ : Type} [Fintype κ] (σ : κ → ℕ)
    (hσ : ∀ k, σ k ∈ insert 0 W.L) (hind : AlgebraicIndependent ℚ (fun k => tau (σ k) r))
    (htr : Algebra.trdeg ℚ (hsEP W r) = Fintype.card κ) {A A' : ℕ →₀ ℕ}
    (hA : ∀ j ∈ A.support, j ∈ insert 0 W.L) (hA' : ∀ j ∈ A'.support, j ∈ insert 0 W.L)
    {c : ℚ} (hc : evalAt (monomial A (1 : ℚ)) r = c * evalAt (monomial A' (1 : ℚ)) r) :
    hsEx W r A - hsEx W r A' = (padicValRat q c : ℤ) * value G r ∧
      ∀ p : ℕ, p.Prime → p ≠ q → hsEp W r p A - hsEp W r p A' = (padicValRat p c : ℤ) := by
  classical
  have hA0 := h.mono_pos A
  have hA'0 := h.mono_pos A'
  have hc0 : (0 : ℝ) < c := by
    have : (c : ℝ) = evalAt (monomial A (1 : ℚ)) r / evalAt (monomial A' (1 : ℚ)) r := by
      rw [hc, mul_div_assoc, div_self hA'0.ne', mul_one]
    rw [this]; exact div_pos hA0 hA'0
  have hcq : 0 < c := by exact_mod_cast hc0
  set Ps := insert q (hsPB W ∪ c.num.natAbs.primeFactors ∪ c.den.primeFactors) with hPsdef
  have hPs : ∀ p ∈ Ps, p.Prime := by
    intro p hp
    simp only [hPsdef, Finset.mem_insert, Finset.mem_union] at hp
    rcases hp with rfl | (hp | hp) | hp
    · exact h.prime
    · exact h.prime_of_PB hp
    · exact Nat.prime_of_mem_primeFactors hp
    · exact Nat.prime_of_mem_primeFactors hp
  have hq : q ∈ Ps := Finset.mem_insert_self _ _
  have hPB : hsPB W ⊆ Ps := fun p hp => by simp [hPsdef, hp]
  set v : ℕ → ℤ := fun p => (c.num.natAbs.factorization p : ℤ) - (c.den.factorization p : ℤ)
  have hlogc : Real.log c = ∑ p ∈ Ps, (v p : ℝ) * Real.log p := by
    have hnum : c.num.natAbs ≠ 0 := by
      rw [Int.natAbs_ne_zero]; exact (Rat.num_pos.mpr hcq).ne'
    have hcc : (c : ℝ) = (c.num.natAbs : ℝ) / (c.den : ℝ) := by
      have e : ((c.num.natAbs : ℕ) : ℝ) = (c.num : ℝ) := by
        rw [Nat.cast_natAbs, Int.cast_abs, abs_of_pos (by exact_mod_cast Rat.num_pos.mpr hcq)]
      rw [e, Rat.cast_def]
    rw [hcc, Real.log_div (by exact_mod_cast hnum) (by exact_mod_cast c.den_ne_zero),
      hs_log_nat hnum Ps (fun p hp => by simp [hPsdef, hp]),
      hs_log_nat c.den_ne_zero Ps (fun p hp => by simp [hPsdef, hp]), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [v]; push_cast; ring
  have hmain : Real.log (evalAt (monomial A (1 : ℚ)) r) - Real.log (evalAt (monomial A' (1 : ℚ)) r) =
      Real.log c := by
    rw [hc, Real.log_mul hc0.ne' hA'0.ne']; ring
  rw [h.log_mono A hA Ps hPB, h.log_mono A' hA' Ps hPB, hlogc,
    ← Finset.add_sum_erase _ _ hq, ← Finset.add_sum_erase _ _ hq, ← Finset.add_sum_erase _ _ hq,
    h.hsEp_q, h.hsEp_q, h.logq] at hmain
  have hrel : (hsEx W r A - hsEx W r A' - (v q : ℝ) * value G r) * Real.log r +
      ∑ p ∈ Ps.erase q, (hsEp W r p A - hsEp W r p A' - v p) * Real.log p = 0 := by
    have e1 : ∑ p ∈ Ps.erase q, (hsEp W r p A - hsEp W r p A' - v p) * Real.log p =
        ∑ p ∈ Ps.erase q, hsEp W r p A * Real.log p - ∑ p ∈ Ps.erase q, hsEp W r p A' * Real.log p -
          ∑ p ∈ Ps.erase q, (v p : ℝ) * Real.log p := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_; ring
    rw [e1]; linarith
  obtain ⟨ha, hb⟩ := h.key hSC σ hσ hind htr hPs hq hPB
    (sub_mem (sub_mem (h.hsEx_mem A) (h.hsEx_mem A')) (mul_mem (intCast_mem _ _) h.G_mem_EP))
    (fun p => sub_mem (sub_mem (h.hsEp_mem p A) (h.hsEp_mem p A')) (intCast_mem _ _)) hrel
  have hv : ∀ p, p.Prime → padicValRat p c = v p := by
    intro p hp
    simp only [v, padicValRat, padicValInt, Nat.factorization_def _ hp]
  refine ⟨by rw [hv q h.prime]; linarith, fun p hpp hpq => ?_⟩
  rw [hv p hpp]
  by_cases hp : p ∈ Ps
  · linarith [hb p (Finset.mem_erase.mpr ⟨hpq, hp⟩)]
  · have hpb : p ∉ hsPB W := fun h' => hp (hPB h')
    have h1 : c.num.natAbs.factorization p = 0 := by
      rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
      exact fun h' => hp (by simp only [hPsdef, Finset.mem_insert, Finset.mem_union]; tauto)
    have h2 : c.den.factorization p = 0 := by
      rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
      exact fun h' => hp (by simp only [hPsdef, Finset.mem_insert, Finset.mem_union]; tauto)
    simp [hsEp, h.hsLp_empty hpb, v, h1, h2]

/-- The integrality consequence of `propS_val`, for all `p ≠ q`. -/
theorem propS (hSC : SchanuelConjecture) {κ : Type} [Fintype κ] (σ : κ → ℕ)
    (hσ : ∀ k, σ k ∈ insert 0 W.L) (hind : AlgebraicIndependent ℚ (fun k => tau (σ k) r))
    (htr : Algebra.trdeg ℚ (hsEP W r) = Fintype.card κ) {A A' : ℕ →₀ ℕ}
    (hA : ∀ j ∈ A.support, j ∈ insert 0 W.L) (hA' : ∀ j ∈ A'.support, j ∈ insert 0 W.L)
    {c : ℚ} (hc : evalAt (monomial A (1 : ℚ)) r = c * evalAt (monomial A' (1 : ℚ)) r) :
    ∃ b : ℤ, hsEx W r A - hsEx W r A' = b * value G r ∧
      ∀ p : ℕ, p ≠ q → ∃ k : ℤ, hsEp W r p A - hsEp W r p A' = k := by
  obtain ⟨h1, h2⟩ := h.propS_val hSC σ hσ hind htr hA hA' hc
  refine ⟨_, h1, fun p hpq => ?_⟩
  by_cases hp : p.Prime
  · exact ⟨_, h2 p hp hpq⟩
  · refine ⟨0, ?_⟩
    have : p ∉ hsPB W := fun h' => hp (h.prime_of_PB h')
    simp [hsEp, h.hsLp_empty this]

theorem hsLx_sub : hsLx W ⊆ W.L := Finset.filter_subset _ _
theorem hsLp_sub (p : ℕ) : hsLp W p ⊆ W.L := Finset.filter_subset _ _

/-- Step of the proof of Theorem H: if the relations of the bases are trivial identities, `A = A'`. -/
theorem reduce {A A' : ℕ →₀ ℕ} (hA : ∀ j ∈ A.support, j ∈ insert 0 W.L)
    (hA' : ∀ j ∈ A'.support, j ∈ insert 0 W.L) (hx : hsFx W G A A' 0 = 0)
    (k : ℕ → ℚ) (hp : ∀ p, hsFp W A A' p (k p) = 0) : A = A' := by
  classical
  have hd : ∀ j, hsDl A A' j = 0 → A j = A' j := by
    intro j hj; simp only [hsDl, sub_eq_zero] at hj; exact_mod_cast hj
  ext j
  by_cases hj : j ∈ insert 0 W.L
  · apply hd
    rcases Finset.mem_insert.mp hj with rfl | hl
    · have := congrArg (coeff 0) hx
      rw [hsFx, coeff_sub, coeff_add, coeff_C, if_pos rfl, hs_coeff_sum_expoM,
        Finset.sum_eq_zero (fun l _ => if_neg (expoM_ne_zero l)), C_0, zero_mul, coeff_zero] at this
      simpa using this
    · by_cases hx0 : base j = X 0
      · have hjx : j ∈ hsLx W := Finset.mem_filter.mpr ⟨hl, hx0⟩
        have := congrArg (coeff (expoM j)) hx
        rw [hsFx, coeff_sub, coeff_add, coeff_C, if_neg (expoM_ne_zero j).symm,
          hs_coeff_sum_single W h.hsLx_sub (fun l hl => (Finset.mem_filter.mp hl).2) _ hjx,
          C_0, zero_mul, coeff_zero] at this
        simpa using this
      · have hb := (h.base_C hl hx0).2
        have hjp : j ∈ hsLp W (hsBP j) := Finset.mem_filter.mpr ⟨hl, hb⟩
        have := congrArg (coeff (expoM j)) (hp (hsBP j))
        rw [hsFp, coeff_sub, coeff_C, if_neg (expoM_ne_zero j).symm,
          hs_coeff_sum_single W (h.hsLp_sub _) (fun l hl => (Finset.mem_filter.mp hl).2) _ hjp,
          coeff_zero] at this
        simpa using this
  · rw [Finsupp.notMem_support_iff.mp (fun h' => hj (hA j h')),
      Finsupp.notMem_support_iff.mp (fun h' => hj (hA' j h'))]




theorem good_zero (N : ℕ) : HGood W q r N 0 := by
  refine ⟨by simp, ?_⟩
  rw [hs_evalAt_monomial]; simp; exact_mod_cast h.prime.one_lt

theorem good_expoM {l N : ℕ} (hl : l ∈ W.L) (hlq : tau l r < q) (hlN : l ≤ N) : HGood W q r N (expoM l) := by
  refine ⟨fun j hj => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := h.expo_vars hl hj; exact ⟨h1, by omega⟩
  · have := hs_aeval_expoM l 1 r
    rw [Rat.cast_one, one_mul] at this
    rw [evalAt, this]; exact h.expo_lt_q hl hlq

theorem monoInM {κ : Type} [Fintype κ] (σ : κ → ℕ) (hdec : ∀ j ∈ insert 0 W.L,
      ∃ D : ℕ, 0 < D ∧ ∃ c : ℚ, ∃ w : κ → ℤ, tau j r ^ D = c * ∏ k, tau (σ k) r ^ w k)
    {A : ℕ →₀ ℕ} (hA : ∀ j ∈ A.support, j ∈ insert 0 W.L) :
    hsInM (fun k => tau (σ k) r) (evalAt (monomial A (1 : ℚ)) r) := by
  rw [hs_evalAt_monomial, map_one, one_mul, Finsupp.prod]
  have hR : ∀ k, tau (σ k) r ≠ 0 := fun k => (tau_pos _ h.r0).ne'
  refine Finset.prod_induction _ _ (fun a b ha hb => hsInM_mul hR ha hb) (hsInM_one _) ?_
  intro j hj
  exact hsInM_pow hR (hdec j (hA j hj)) _

/-- Step of the proof of Theorem H: `0 ≤ E_A(r) < G(r)` when `A(t) < q`. -/
theorem ex_bounds {A : ℕ →₀ ℕ} (hA : ∀ j ∈ A.support, j ∈ insert 0 W.L)
    (hq : evalAt (monomial A (1 : ℚ)) r < q) : 0 ≤ hsEx W r A ∧ hsEx W r A < value G r := by
  have hexp : ∀ l ∈ W.L, 0 ≤ evalAt (expo l) r := fun l _ => (evalAt_expo_pos l h.r0).le
  refine ⟨add_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun l hl =>
    mul_nonneg (Nat.cast_nonneg _) (hexp l (Finset.mem_filter.mp hl).1)), ?_⟩
  have h1 := h.log_mono A hA (hsPB W) le_rfl
  have h2 : 0 ≤ ∑ p ∈ hsPB W, hsEp W r p A * Real.log p :=
    Finset.sum_nonneg fun p _ => mul_nonneg (Finset.sum_nonneg fun l hl =>
      mul_nonneg (Nat.cast_nonneg _) (hexp l (Finset.mem_filter.mp hl).1))
        (Real.log_natCast_nonneg p)
  have h3 : Real.log (evalAt (monomial A (1 : ℚ)) r) < Real.log q :=
    Real.log_lt_log (h.mono_pos A) hq
  rw [h.logq] at h3
  have hlr : 0 < Real.log r := Real.log_pos h.r1
  have : hsEx W r A * Real.log r < value G r * Real.log r := by linarith
  exact lt_of_mul_lt_mul_right this hlr.le

theorem b_zero_of_bounds {A A' : ℕ →₀ ℕ} {b : ℤ}
    (hA : 0 ≤ hsEx W r A ∧ hsEx W r A < value G r) (hA' : 0 ≤ hsEx W r A' ∧ hsEx W r A' < value G r)
    (hb : hsEx W r A - hsEx W r A' = b * value G r) : b = 0 := by
  have hG := value_pos G h.r0
  have h1 : (b : ℝ) * value G r < 1 * value G r := by linarith
  have h2 : (-1 : ℝ) * value G r < b * value G r := by linarith
  have h1' := lt_of_mul_lt_mul_right h1 hG.le
  have h2' := lt_of_mul_lt_mul_right h2 hG.le
  have : (b : ℝ) < 1 := h1'
  have : (-1 : ℝ) < b := h2'
  have hb1 : b < 1 := by exact_mod_cast ‹(b : ℝ) < 1›
  have hb2 : -1 < b := by exact_mod_cast ‹(-1 : ℝ) < b›
  omega

/-- The prime parts `b_p` as a total function (`0` off the primes `≠ q` given by `propS`). -/
theorem exists_k {A A' : ℕ →₀ ℕ}
    (hk : ∀ p : ℕ, p ≠ q → ∃ k : ℤ, hsEp W r p A - hsEp W r p A' = k) :
    ∃ k : ℕ → ℚ, ∀ p, evalAt (hsFp W A A' p (k p)) r = 0 := by
  classical
  refine ⟨fun p => if hp : p = q then 0 else ((hk p hp).choose : ℚ), fun p => ?_⟩
  rw [hs_evalAt_Fp]
  by_cases hp : p = q
  · subst hp; simp [h.hsEp_q]
  · simp only [dif_neg hp]
    have e := (hk p hp).choose_spec
    push_cast; linarith

set_option maxHeartbeats 1000000 in
theorem hstar_step (hSC : SchanuelConjecture) {κ : Type} [Fintype κ] (σ : κ → ℕ)
    (hσ : ∀ k, σ k ∈ insert 0 W.L) (hind : AlgebraicIndependent ℚ (fun k => tau (σ k) r))
    (htr : Algebra.trdeg ℚ (hsEP W r) = Fintype.card κ) (N : ℕ)
    (ih : ∀ n, N = n + 1 → ∀ F : MvPolynomial ℕ ℚ, (∀ m ∈ F.support, HGood W q r n m) →
      evalAt F r = 0 → F = 0)
    (F : MvPolynomial ℕ ℚ) (hgood : ∀ m ∈ F.support, HGood W q r N m) (hev : evalAt F r = 0) :
    F = 0 := by
  classical
  by_contra hF
  obtain ⟨m0, hm0⟩ := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hF)
  haveI : Nonempty {m // m ∈ F.support} := ⟨⟨m0, hm0⟩⟩
  have hsupp : ∀ m : {m // m ∈ F.support}, ∀ j ∈ m.1.support, j ∈ insert 0 W.L :=
    fun m j hj => ((hgood m.1 m.2).1 j hj).1
  obtain ⟨d, hd, cc, γ, hdec⟩ := hsInM_common (R := fun k => tau (σ k) r)
    (x := fun m : {m // m ∈ F.support} => evalAt (monomial m.1 (1 : ℚ)) r)
    (fun m => h.monoInM σ (fun j hj => h.dec hSC σ hσ hind htr hj) (hsupp m))
  have hrel : ∑ m : {m // m ∈ F.support}, coeff m.1 F * evalAt (monomial m.1 (1 : ℚ)) r = 0 := by
    rw [← hev, hs_evalAt_eq_sum, ← Finset.sum_coe_sort F.support]
    simp
  obtain ⟨i, j, hij, c, hc⟩ := exists_rat_ratio_of_rel
    (fun m : {m // m ∈ F.support} => evalAt (monomial m.1 (1 : ℚ)) r) (fun m => h.mono_pos m.1)
    (fun k => tau (σ k) r) (fun k => tau_pos _ h.r0) hind d hd cc γ hdec
    (fun m => coeff m.1 F) (fun m => mem_support_iff.mp m.2) hrel
  have hc' : evalAt (monomial i.1 (1 : ℚ)) r = c * evalAt (monomial j.1 (1 : ℚ)) r := by
    rw [← hc, div_mul_cancel₀ _ (h.mono_pos j.1).ne']
  apply hij
  apply Subtype.ext
  rcases N with _ | n
  · ext x
    by_cases hx : x ∈ i.1.support
    · exact absurd ((hgood i.1 i.2).1 x hx).2 (Nat.not_lt_zero _)
    · by_cases hx' : x ∈ j.1.support
      · exact absurd ((hgood j.1 j.2).1 x hx').2 (Nat.not_lt_zero _)
      · rw [Finsupp.notMem_support_iff.mp hx, Finsupp.notMem_support_iff.mp hx']
  · obtain ⟨b, hb, hk⟩ := h.propS hSC σ hσ hind htr (hsupp i) (hsupp j) hc'
    have hb0 : b = 0 := h.b_zero_of_bounds (h.ex_bounds (hsupp i) (hgood i.1 i.2).2)
      (h.ex_bounds (hsupp j) (hgood j.1 j.2).2) hb
    obtain ⟨k, hkev⟩ := h.exists_k hk
    have hlt : ∀ l, hsDl i.1 j.1 l ≠ 0 → l ≤ n := by
      intro l hl
      rcases hs_dl_mem hl with hl | hl
      · have := ((hgood i.1 i.2).1 l hl).2; omega
      · have := ((hgood j.1 j.2).1 l hl).2; omega
    have htq : ∀ l, hsDl i.1 j.1 l ≠ 0 → tau l r < q := by
      intro l hl
      rcases hs_dl_mem hl with hl | hl
      · exact (hs_tau_le_mono (R := ℚ) (fun x hx => h.one_le_tau0 (hsupp i x hx)) hl).trans_lt
          (hgood i.1 i.2).2
      · exact (hs_tau_le_mono (R := ℚ) (fun x hx => h.one_le_tau0 (hsupp j x hx)) hl).trans_lt
          (hgood j.1 j.2).2
    refine h.reduce (hsupp i) (hsupp j) (ih n rfl _ ?_ ?_) k (fun p => ih n rfl _ ?_ (hkev p))
    · intro m hm
      rcases hs_supp_Fx hm with rfl | ⟨l, hl, hd, rfl⟩ | ⟨hb', -⟩
      · exact h.good_zero n
      · exact h.good_expoM (h.hsLx_sub hl) (htq l hd) (hlt l hd)
      · exact absurd rfl hb'
    · rw [hs_evalAt_Fx _ _ _ _ _ h.r0, hb, hb0]; simp
    · intro m hm
      rcases hs_supp_Fp hm with rfl | ⟨l, hl, hd, rfl⟩
      · exact h.good_zero n
      · exact h.good_expoM (h.hsLp_sub p hl) (htq l hd) (hlt l hd)

/-- Theorem H (Theorem 14.31), for the monomials of `W_G`: under SC the values at `r` of distinct
monomials of `W_G` of value `< q` are `ℚ`-linearly independent. Induction on a bound `N` of the
indices (in place of the height of 2.4: the indices of `q_l` are `< l`). -/
theorem hstar (hSC : SchanuelConjecture) {κ : Type} [Fintype κ] (σ : κ → ℕ)
    (hσ : ∀ k, σ k ∈ insert 0 W.L) (hind : AlgebraicIndependent ℚ (fun k => tau (σ k) r))
    (htr : Algebra.trdeg ℚ (hsEP W r) = Fintype.card κ) (N : ℕ) :
    ∀ F : MvPolynomial ℕ ℚ, (∀ m ∈ F.support, HGood W q r N m) → evalAt F r = 0 → F = 0 := by
  induction N with
  | zero => exact h.hstar_step hSC σ hσ hind htr 0 (fun n hn => absurd hn (by omega))
  | succ n ih => exact h.hstar_step hSC σ hσ hind htr (n + 1) (fun m hm => by
      rw [show m = n by omega]; exact ih)

end GCtx

end
end SEANAT
