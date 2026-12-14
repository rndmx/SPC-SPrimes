import SEANAT.TW61

/-!
# Lemma P (Lemma 14.18 of the paper)
-/

namespace SEANAT

open MvPolynomial

noncomputable section

-- Route of the proof. The induction is on
-- `n ≥ deg_{Y_k} P(v)` (as in the paper), but `v` is split into its basis terms (`exists_basisSum`,
-- products of towers, `P` = a monomial) instead of `v = Σ V_k^i v_i` (Cor. Y): for a basis term `t`
-- with `Y_k ∣ P(t)`, Lemma X gives `t = V_k t₁` directly, and `u^t = u''^t · f'^(β t₁)` at `r`.
-- Lemma X is proved for all natural functions by induction on expressions (`lemmaX`, TW61.lean),
-- Cor. X by induction on the total degree (`corX`). Schanuel's conjecture is not used.
theorem lemmaP_main {f' : NatFun} (hf' : 2 ≤ value f' 1) {k : ℕ} {r : ℝ} (hr : 1 < r)
    (hTf' : TFree k f') (hcross : value (input ^ V k) r = value f' r) :
    ∀ n : ℕ, ∀ v : NatFun, degreeOf (Y k) (P v) ≤ n → TFree k v → ∀ u : NatFun, u ≠ 1 →
      TFree k u →
      ∃ w, TFree k w ∧ value w r = value u r ^ value v r ∧ (w = u ^ v ∨ SubExpr f' w) := by
  have hr0 : (0 : ℝ) < r := by linarith
  have hf'1 : f' ≠ 1 := by
    intro h
    rw [h, value_one' one_pos] at hf'
    norm_num at hf'
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  -- one basis term
  have atom : ∀ t : NatFun, Natfunbasis.IsBasis t → degreeOf (Y k) (P t) ≤ n → TFree k t →
      ∀ u : NatFun, u ≠ 1 → TFree k u →
      ∃ w, TFree k w ∧ value w r = value u r ^ value t r ∧ (w = u ^ t ∨ SubExpr f' w) := by
    intro t ht hdeg hTt u hu hTu
    have hPt := Natfunbasis.NormalForm.nf_basisExponent
      Natfunbasis.Main.faithfulNormalFormPackage.toNormalFormPackage ⟨t, ht⟩
    change P t = _ at hPt
    generalize Natfunbasis.NormalForm.basisExponent
      Natfunbasis.Main.faithfulNormalFormPackage.toNormalFormPackage ⟨t, ht⟩ = d at hPt
    by_cases hd : d (Y k) = 0
    · have hY : Y k ∉ (P t).vars := by
        rw [hPt, vars_monomial one_ne_zero, Finsupp.mem_support_iff]
        exact fun h => h hd
      exact ⟨u ^ t, tFree_pow hTu hTt (Or.inr hY), value_pow _ _ hr0, Or.inl rfl⟩
    have hdvd : X (Y k) ∣ P t := by
      rw [hPt, X_dvd_monomial]
      exact Or.inr hd
    obtain ⟨b, t1, hbP, -, htt⟩ := lemmaX t (Y k) (x0Based_Y k) hdvd
    have hbV : input ^ b = V k := P_injective (hbP.trans (P_V_Y k).symm)
    rw [hbV] at htt
    subst htt
    have hPt' : P (V k * t1) = P t1 * X (Y k) := by rw [P_mul, P_V_Y, mul_comm]
    have hdeg1 : degreeOf (Y k) (P t1) < n := by
      have := (degreeOf_mul_X_eq_degreeOf_add_one_iff (Y k) (P t1)).2 (P_ne_zero t1)
      rw [← hPt'] at this
      omega
    have hTt1 : TFree k t1 :=
      tFree_of_vars_subset hTt hTt ((vars_P_subset_of_dvd ⟨X (Y k), hPt'⟩).trans
        Finset.subset_union_left)
    obtain ⟨u'', hNo, hvars'', hcases⟩ := corX u
    rcases hcases with hu'' | ⟨β, hβ, hβok⟩
    · subst hu''
      exact ⟨u ^ (V k * t1), tFree_pow hTu hTt (Or.inl hNo), value_pow _ _ hr0, Or.inl rfl⟩
    have hTu'' : TFree k u'' := tFree_of_vars_subset hTu hTu (hvars''.trans Finset.subset_union_left)
    have hTu' := (tFree_iff k u).1 hTu
    have hYβ : Y k ∉ (P β).vars := by
      intro hi
      obtain ⟨m, hm, hm1, hmb, hi⟩ := hβok _ hi
      apply hTu' m (subset_cl _ m hm (by omega)) hmb
      obtain ⟨s, -, hs⟩ := isExpMonomial_expo m
      rw [hs] at hi ⊢
      rw [X_dvd_monomial]
      rw [vars_monomial one_ne_zero] at hi
      exact Or.inr (Finsupp.mem_support_iff.1 hi)
    have hTβ : TFree k β := by
      rw [tFree_iff]
      intro l hl
      have hsub : cl (P β).vars ⊆ cl (P u).vars :=
        cl_subset_of_world (clWorld (P u).vars) (fun j hj hj0 => by
          obtain ⟨m, hm, hm1, -, hjm⟩ := hβok j hj
          exact cl_closed _ m (subset_cl _ m hm (by omega)) j (Finset.mem_union_right _ hjm) hj0)
      exact hTu' l (hsub hl)
    have hdegβ : degreeOf (Y k) (P (β * t1)) < n := by
      rw [P_mul]
      have h1 := degreeOf_mul_le (Y k) (P β) (P t1)
      have h2 : degreeOf (Y k) (P β) = 0 := degreeOf_eq_zero_of_notMem hYβ
      omega
    obtain ⟨w', hTw', hvw', hsw'⟩ := ih _ hdegβ (β * t1) le_rfl (tFree_mul hTβ hTt1) f' hf'1 hTf'
    have hsub : SubExpr f' w' := by
      rcases hsw' with rfl | h
      · exact SubExpr.powBase _ _
      · exact h
    refine ⟨u'' ^ (V k * t1) * w', tFree_mul (tFree_pow hTu'' hTt (Or.inl hNo)) hTw', ?_, Or.inr ?_⟩
    · rw [value_mul _ _ hr0, hvw', hβ, ← hcross]
      simp only [value_mul _ _ hr0, value_pow _ _ hr0, value_input hr0]
      have ha := value_pos u'' hr0
      rw [Real.mul_rpow (Real.rpow_pos_of_pos hr0 _).le ha.le, ← Real.rpow_mul hr0.le,
        ← Real.rpow_mul hr0.le, mul_comm]
      ring_nf
    · rw [mul_comm]
      exact hsub.trans (SubExpr.mul _ _)
  -- a sum of basis terms
  have sum : ∀ s : Natfunbasis.BasisSum, s.Valid → degreeOf (Y k) (P s.value) ≤ n →
      TFree k s.value → ∀ u : NatFun, u ≠ 1 → TFree k u →
      ∃ w, TFree k w ∧ value w r = value u r ^ value s.value r ∧
        (w = u ^ s.value ∨ SubExpr f' w) := by
    intro s
    induction s with
    | single t => exact atom t
    | cons t rest ihs =>
      intro hs hdeg hT u hu hTu
      change degreeOf (Y k) (P (t + rest.value)) ≤ n at hdeg
      change TFree k (t + rest.value) at hT
      change ∃ w, TFree k w ∧ value w r = value u r ^ value (t + rest.value) r ∧
        (w = u ^ (t + rest.value) ∨ SubExpr f' w)
      rw [P_add] at hdeg
      have hd1 := degreeOf_le_add_left (Y k) (P t) (P rest.value)
      have hd2 := degreeOf_le_add_left (Y k) (P rest.value) (P t)
      rw [add_comm] at hd2
      have hT1 : TFree k t := tFree_of_vars_subset hT hT (by
        rw [P_add]; exact (vars_subset_add_left _ _).trans Finset.subset_union_left)
      have hT2 : TFree k rest.value := tFree_of_vars_subset hT hT (by
        rw [P_add, add_comm]; exact (vars_subset_add_left _ _).trans Finset.subset_union_left)
      obtain ⟨w1, hw1, hv1, hs1⟩ := atom t hs.1 (hd1.trans hdeg) hT1 u hu hTu
      obtain ⟨w2, hw2, hv2, hs2⟩ := ihs hs.2 (hd2.trans hdeg) hT2 u hu hTu
      refine ⟨w1 * w2, tFree_mul hw1 hw2, ?_, ?_⟩
      · rw [value_mul _ _ hr0, hv1, hv2, value_add _ _ hr0,
          Real.rpow_add (value_pos u hr0)]
      · rcases hs1 with rfl | hs1
        · rcases hs2 with rfl | hs2
          · exact Or.inl (Natfunbasis.NaturalFunction.pow_add_function _ _ _).symm
          · right; rw [mul_comm]; exact hs2.trans (SubExpr.mul _ _)
        · exact Or.inr (hs1.trans (SubExpr.mul _ _))
  intro v hv hTv u hu hTu
  obtain ⟨s, hs, rfl⟩ := Natfunbasis.exists_basisSum v
  exact sum s hs hv hTv u hu hTu

/-- Lemma P (Lemma 14.18). -/
theorem lemmaP_proof (hSC : SchanuelConjecture) {f' : NatFun} (hf' : 2 ≤ value f' 1) {k : ℕ} {r : ℝ}
    (hr : 1 < r) (hTf' : TFree k f')
    (hcross : value (input ^ V k) r = value f' r) {u v : NatFun} (hu : u ≠ 1) (hTu : TFree k u)
    (hTv : TFree k v) :
    ∃ w, TFree k w ∧ value w r = value u r ^ value v r ∧ (w = u ^ v ∨ SubExpr f' w) :=
  lemmaP_main hf' hr hTf' hcross _ v le_rfl hTv u hu hTu

end

end SEANAT
