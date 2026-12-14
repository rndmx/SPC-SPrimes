import SEANAT.LemmaW
import SEANAT.Tower

/-!
# Theorem E with `N = 1`: base (Prop E), ending (separation, Lemma P, Theorem D'), Theorem E'
(Section 14.4 of the paper)
-/

namespace SEANAT

open MvPolynomial

noncomputable section

/-- The world of a natural function: the smallest closed set containing the variables of `P(h)`, with
`X_0`, the `p_l` and the factors in `A` of `P(h)` as bases. -/
def IsWorldOf (h : NatFun) (W : World) : Prop :=
  (∀ j ∈ (P h).vars, j ≠ 0 → j ∈ W.L) ∧
  (∀ W' : World, (∀ j ∈ (P h).vars, j ≠ 0 → j ∈ W'.L) → W.L ⊆ W'.L) ∧
  (∀ ρ, ρ ∈ W.R ↔ (ρ = X 0 ∨ (∃ l ∈ W.L, base l = ρ) ∨ (InA ρ ∧ ρ ∣ map (Nat.castRingHom ℤ) (P h))))

/-- `h` is `T`-free for `T = x^(V_k)`: no index `l` of its world has `p_l = X_0` and `Y_k ∣ q_l`. -/
def TFree (k : ℕ) (h : NatFun) : Prop :=
  ∀ W, IsWorldOf h W → ∀ l ∈ W.L, base l = X 0 → ¬ (X (Y k) : MvPolynomial ℕ ℤ) ∣ expo l

/-! ### Helpers: the closure of a set of indices, the world of a natural function, `T`-freeness -/

/-- The world with a given closed set of indices and the minimal set of bases. -/
def mkWorld (L : Finset ℕ) (hpos : ∀ l ∈ L, 1 ≤ l)
    (hcl : ∀ l ∈ L, ∀ j ∈ (base l).vars ∪ (expo l).vars, j ≠ 0 → j ∈ L) : World where
  L := L
  R := insert (X 0) (L.image base)
  L_pos := hpos
  closed := hcl
  X0_mem := Finset.mem_insert_self _ _
  base_mem := fun _ hl => Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hl)
  R_isBase := by
    intro ρ hρ
    rcases Finset.mem_insert.mp hρ with rfl | hρ
    · exact Or.inl rfl
    · obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hρ
      exact isBase_base l
  R_vars := by
    intro ρ hρ j hj hj0
    rcases Finset.mem_insert.mp hρ with rfl | hρ
    · rw [vars_X] at hj
      exact absurd (Finset.mem_singleton.mp hj) hj0
    · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hρ
      exact hcl l hl j (Finset.mem_union_left _ hj) hj0

open Classical in
/-- The closure of a finite set of indices: the indices lying in every world containing it. -/
def cl (S : Finset ℕ) : Finset ℕ :=
  (Finset.range (S.sup id + 1)).filter
    (fun l => 1 ≤ l ∧ ∀ W' : World, (∀ j ∈ S, j ≠ 0 → j ∈ W'.L) → l ∈ W'.L)

theorem mem_cl {S : Finset ℕ} {l : ℕ} :
    l ∈ cl S ↔ l < S.sup id + 1 ∧ 1 ≤ l ∧ ∀ W' : World, (∀ j ∈ S, j ≠ 0 → j ∈ W'.L) → l ∈ W'.L := by
  classical
  simp [cl]

theorem cl_pos (S : Finset ℕ) : ∀ l ∈ cl S, 1 ≤ l := fun _ hl => (mem_cl.1 hl).2.1

theorem cl_closed (S : Finset ℕ) :
    ∀ l ∈ cl S, ∀ j ∈ (base l).vars ∪ (expo l).vars, j ≠ 0 → j ∈ cl S := by
  intro l hl j hj hj0
  obtain ⟨h1, h2, h3⟩ := mem_cl.1 hl
  have hjl : j < l := by
    rcases Finset.mem_union.1 hj with hj | hj
    · exact vars_base_lt h2 hj
    · exact vars_expo_lt h2 hj
  refine mem_cl.2 ⟨by omega, by omega, fun W' hW' => W'.closed l (h3 W' hW') j hj hj0⟩

theorem subset_cl (S : Finset ℕ) : ∀ j ∈ S, j ≠ 0 → j ∈ cl S := by
  intro j hj hj0
  refine mem_cl.2 ⟨?_, by omega, fun W' hW' => hW' j hj hj0⟩
  have := Finset.le_sup (f := id) hj
  simp at this; omega

/-- The world `(cl S, {X_0} ∪ {p_l})`. -/
def clWorld (S : Finset ℕ) : World := mkWorld (cl S) (cl_pos S) (cl_closed S)

theorem cl_subset_of_world {S : Finset ℕ} (W : World) (hW : ∀ j ∈ S, j ≠ 0 → j ∈ W.L) :
    cl S ⊆ W.L := fun _ hl => (mem_cl.1 hl).2.2 W hW

/-! ### Helpers: the factors in `A` of `P(h)`, and a world of `h` containing them -/

theorem vars_subset_of_dvd {ρ q : MvPolynomial ℕ ℤ} (hq : q ≠ 0) (h : ρ ∣ q) : ρ.vars ⊆ q.vars := by
  obtain ⟨c, rfl⟩ := h
  have hρ : ρ ≠ 0 := left_ne_zero_of_mul hq
  have hc : c ≠ 0 := right_ne_zero_of_mul hq
  intro j hj
  by_contra hn
  have h1 := degreeOf_pos_of_mem hj
  have h2 := degreeOf_eq_zero_of_notMem hn
  rw [degreeOf_mul_eq hρ hc] at h2
  omega

theorem eq_or_eq_neg_of_associated {ρ q : MvPolynomial ℕ ℤ} (h : Associated ρ q) :
    q = ρ ∨ q = -ρ := by
  obtain ⟨u, rfl⟩ := h
  obtain ⟨c, hc, hu⟩ := isUnit_iff_eq_C_of_isReduced.1 u.isUnit
  rw [hu]
  rcases Int.isUnit_iff.1 hc with rfl | rfl
  · left; simp
  · right; simp

open Classical in
/-- The factors in `A` of a polynomial (a finite set: they are `±` the irreducible factors). -/
def factorsA (p : MvPolynomial ℕ ℤ) : Finset (MvPolynomial ℕ ℤ) :=
  ((UniqueFactorizationMonoid.factors p).toFinset ∪
    (UniqueFactorizationMonoid.factors p).toFinset.image (fun x => -x)).filter
    (fun ρ => InA ρ ∧ ρ ∣ p)

theorem mem_factorsA {p : MvPolynomial ℕ ℤ} (hp : p ≠ 0) {ρ : MvPolynomial ℕ ℤ} :
    ρ ∈ factorsA p ↔ InA ρ ∧ ρ ∣ p := by
  classical
  unfold factorsA
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  obtain ⟨q, hq, hassoc⟩ := UniqueFactorizationMonoid.exists_mem_factors_of_dvd hp h.1.2.1 h.2
  rcases eq_or_eq_neg_of_associated hassoc with rfl | rfl
  · exact Finset.mem_union_left _ (Multiset.mem_toFinset.2 hq)
  · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨-ρ, Multiset.mem_toFinset.2 hq, neg_neg ρ⟩)

theorem map_P_ne_zero (h : NatFun) : map (Nat.castRingHom ℤ) (P h) ≠ 0 := by
  intro h0
  apply P_ne_zero h
  apply map_injective (Nat.castRingHom ℤ) Nat.cast_injective
  rw [h0, map_zero]

theorem vars_map_P (h : NatFun) : (map (Nat.castRingHom ℤ) (P h)).vars = (P h).vars :=
  vars_map_of_injective _ (f := Nat.castRingHom ℤ) Nat.cast_injective

open Classical in
/-- The world of a natural function: `L = cl(vars P(h))`,
`R = {X_0} ∪ {p_l : l ∈ L} ∪ {factors in A of P(h)}`. -/
def worldOf (h : NatFun) : World where
  L := cl (P h).vars
  R := insert (X 0) ((cl (P h).vars).image base ∪ factorsA (map (Nat.castRingHom ℤ) (P h)))
  L_pos := cl_pos _
  closed := cl_closed _
  X0_mem := Finset.mem_insert_self _ _
  base_mem := fun _ hl => Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hl))
  R_isBase := by
    intro ρ hρ
    rcases Finset.mem_insert.mp hρ with rfl | hρ
    · exact Or.inl rfl
    rcases Finset.mem_union.mp hρ with hρ | hρ
    · obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hρ
      exact isBase_base l
    · exact Or.inr ((mem_factorsA (map_P_ne_zero h)).1 hρ).1
  R_vars := by
    intro ρ hρ j hj hj0
    rcases Finset.mem_insert.mp hρ with rfl | hρ
    · rw [vars_X] at hj
      exact absurd (Finset.mem_singleton.mp hj) hj0
    rcases Finset.mem_union.mp hρ with hρ | hρ
    · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hρ
      exact cl_closed _ l hl j (Finset.mem_union_left _ hj) hj0
    · have h2 := ((mem_factorsA (map_P_ne_zero h)).1 hρ).2
      have := vars_subset_of_dvd (map_P_ne_zero h) h2 hj
      rw [vars_map_P] at this
      exact subset_cl _ j this hj0

/-- Every natural function has a world. -/
theorem isWorldOf_worldOf (h : NatFun) : IsWorldOf h (worldOf h) := by
  classical
  refine ⟨subset_cl _, fun W' hW' => cl_subset_of_world W' hW', fun ρ => ?_⟩
  simp only [worldOf, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    mem_factorsA (map_P_ne_zero h)]

theorem IsWorldOf.L_eq {h : NatFun} {W : World} (hW : IsWorldOf h W) : W.L = cl (P h).vars :=
  Finset.Subset.antisymm (hW.2.1 (clWorld _) (subset_cl _)) (cl_subset_of_world W hW.1)

theorem tFree_iff (k : ℕ) (h : NatFun) :
    TFree k h ↔ ∀ l ∈ cl (P h).vars, base l = X 0 → ¬ (X (Y k) : MvPolynomial ℕ ℤ) ∣ expo l := by
  constructor
  · intro H; exact H _ (isWorldOf_worldOf h)
  · intro H W hW; rw [hW.L_eq]; exact H

theorem cl_mono {S T : Finset ℕ} (hST : S ⊆ T) : cl S ⊆ cl T := by
  intro l hl
  obtain ⟨h1, h2, h3⟩ := mem_cl.1 hl
  refine mem_cl.2 ⟨?_, h2, fun W' hW' => h3 W' fun j hj hj0 => hW' j (hST hj) hj0⟩
  have := Finset.sup_mono (f := id) hST
  omega

theorem cl_union (S T : Finset ℕ) : cl (S ∪ T) ⊆ cl S ∪ cl T := by
  classical
  have hpos : ∀ l ∈ cl S ∪ cl T, 1 ≤ l := by
    intro l hl
    rcases Finset.mem_union.1 hl with h | h
    · exact cl_pos S l h
    · exact cl_pos T l h
  have hcl : ∀ l ∈ cl S ∪ cl T, ∀ j ∈ (base l).vars ∪ (expo l).vars, j ≠ 0 → j ∈ cl S ∪ cl T := by
    intro l hl j hj hj0
    rcases Finset.mem_union.1 hl with h | h
    · exact Finset.mem_union_left _ (cl_closed S l h j hj hj0)
    · exact Finset.mem_union_right _ (cl_closed T l h j hj hj0)
  exact cl_subset_of_world (S := S ∪ T) (mkWorld _ hpos hcl) (by
    intro j hj hj0
    rcases Finset.mem_union.1 hj with h | h
    · exact Finset.mem_union_left _ (subset_cl S j h hj0)
    · exact Finset.mem_union_right _ (subset_cl T j h hj0))

theorem tFree_of_vars_subset {k : ℕ} {a b c : NatFun} (ha : TFree k a) (hb : TFree k b)
    (hc : (P c).vars ⊆ (P a).vars ∪ (P b).vars) : TFree k c := by
  classical
  rw [tFree_iff] at *
  intro l hl
  rcases Finset.mem_union.1 (cl_union _ _ (cl_mono hc hl)) with h | h
  · exact ha l h
  · exact hb l h

theorem tFree_add {k : ℕ} {a b : NatFun} (ha : TFree k a) (hb : TFree k b) : TFree k (a + b) := by
  classical
  exact tFree_of_vars_subset ha hb (by rw [P_add]; exact vars_add_subset _ _)

theorem tFree_mul {k : ℕ} {a b : NatFun} (ha : TFree k a) (hb : TFree k b) : TFree k (a * b) := by
  classical
  exact tFree_of_vars_subset ha hb (by rw [P_mul]; exact vars_mul _ _)

theorem tFree_one (k : ℕ) : TFree k 1 := by
  rw [tFree_iff]
  intro l hl
  rw [P_one] at hl
  have := (mem_cl.1 hl)
  simp at this
  omega

theorem tFree_input (k : ℕ) : TFree k input := by
  rw [tFree_iff]
  intro l hl
  rw [P_input] at hl
  have := (mem_cl.1 hl)
  simp at this
  omega

/-- 3.1: if `k > j_0(L(f))`, then `f` is `T`-free (an index of `T`-type would put `Y_k` in `L(f)`). -/
theorem tFree_of_j0_lt {k : ℕ} {f : NatFun} (hk : (clWorld (P f).vars).j0 < k) : TFree k f := by
  rw [tFree_iff]
  intro l hl _ hdvd
  obtain ⟨m, -, hm⟩ := isExpMonomial_expo l
  rw [hm, X_dvd_monomial] at hdvd
  have hm' : m (Y k) ≠ 0 := hdvd.resolve_left one_ne_zero
  have hk1 : 1 ≤ k := by omega
  have hY : Y k ∈ (expo l).vars := by
    rw [hm, vars_monomial one_ne_zero, Finsupp.mem_support_iff]; exact hm'
  have hmem := cl_closed _ l hl (Y k) (Finset.mem_union_right _ hY) (by have := Y_pos hk1; omega)
  have := (clWorld (P f).vars).j0_spec.1 k hmem
  omega

/-! ### Helpers: values, the crossing (3.5) -/

theorem value_nonpos {f : NatFun} {r : ℝ} (hr : r ≤ 0) : value f r = 0 := by
  rw [value, dif_neg (not_lt.2 hr)]

theorem continuousOn_value (f : NatFun) : ContinuousOn (fun s => value f s) (Set.Icc 1 2) := by
  obtain ⟨F, hF, hFe⟩ := value_analytic f
  refine (hF.continuousOn.mono ?_).congr ?_
  · intro s hs; exact lt_of_lt_of_le one_pos hs.1
  · intro s hs; exact hFe s (lt_of_lt_of_le one_pos hs.1)

theorem value_V_two_ge (j : ℕ) : (j : ℝ) + 1 ≤ value (V j) 2 := by
  induction j with
  | zero => simp [V, towerOn, value_input (show (0:ℝ) < 2 by norm_num)]
  | succ j ih =>
    rw [value_V_succ (by norm_num)]
    have h1 : (2:ℝ) ^ ((j:ℝ) + 1) ≤ (2:ℝ) ^ value (V j) 2 :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) ih
    have h2 : ((j + 1 : ℕ) : ℝ) + 1 ≤ (2:ℝ) ^ ((j:ℝ) + 1) := by
      rw [show ((j:ℝ) + 1) = ((j + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
      exact_mod_cast Nat.lt_two_pow_self
    push_cast at h2 ⊢
    linarith

theorem value_T_one (k : ℕ) : value (input ^ V k) 1 = 1 := by
  rw [value_pow _ _ one_pos, value_input one_pos, Real.one_rpow]

/-- 3.5: existence of the crossing `x^(V_k)(r) = f'(r)` in `(1,2)` for `f'(1) ≥ 2`, `k ≥ f'(2)`. -/
theorem crossing_exists {f' : NatFun} (hf' : 2 ≤ value f' 1) {k : ℕ} (hk : value f' 2 ≤ k) :
    ∃ r, 1 < r ∧ r < 2 ∧ value (input ^ V k) r = value f' r := by
  have hcont : ContinuousOn (fun s => value (input ^ V k) s - value f' s) (Set.Icc 1 2) :=
    (continuousOn_value _).sub (continuousOn_value _)
  have h1 : value (input ^ V k) 1 - value f' 1 < 0 := by rw [value_T_one]; linarith
  have h2 : 0 < value (input ^ V k) 2 - value f' 2 := by
    rw [value_pow _ _ (by norm_num), value_input (by norm_num)]
    have := lt_two_rpow (value (V k) 2)
    have := value_V_two_ge k
    linarith
  obtain ⟨r, ⟨hr1, hr2⟩, hr⟩ := intermediate_value_Ioo (by norm_num : (1:ℝ) ≤ 2) hcont ⟨h1, h2⟩
  exact ⟨r, hr1, hr2, by simp only at hr; linarith⟩

/-! ### Helpers for Prop E (a): the level extensions `U_j`, and `ln f'(r) ∈ K_(W_0)` (3.2.1) -/

/-- `U_j`: `W` plus the levels `Y_1, ..., Y_j` (same bases). -/
def levelWorld (W : World) (j : ℕ) : World where
  L := W.L ∪ (Finset.Icc 1 j).image Y
  R := W.R
  L_pos := by
    intro l hl
    rcases Finset.mem_union.1 hl with h | h
    · exact W.L_pos l h
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h
      exact Y_pos (Finset.mem_Icc.1 hi).1
  closed := by
    intro l hl i hi hi0
    rcases Finset.mem_union.1 hl with h | h
    · exact Finset.mem_union_left _ (W.closed l h i hi hi0)
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 h
      obtain ⟨m1, m2⟩ := Finset.mem_Icc.1 hm
      obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      obtain ⟨-, hb, he⟩ := Y_succ_spec n
      rw [hb, he, vars_X, vars_X] at hi
      rcases Finset.mem_union.1 hi with hi | hi
      · exact absurd (Finset.mem_singleton.1 hi) hi0
      · rw [Finset.mem_singleton] at hi
        subst hi
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · exact absurd Y_zero hi0
        · exact Finset.mem_union_right _
            (Finset.mem_image.2 ⟨n, Finset.mem_Icc.2 ⟨hn, by omega⟩, rfl⟩)
  X0_mem := W.X0_mem
  base_mem := by
    intro l hl
    rcases Finset.mem_union.1 hl with h | h
    · exact W.base_mem l h
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 h
      obtain ⟨m1, -⟩ := Finset.mem_Icc.1 hm
      obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      rw [(Y_succ_spec n).2.1]; exact W.X0_mem
  R_isBase := W.R_isBase
  R_vars := fun ρ hρ i hi hi0 => Finset.mem_union_left _ (W.R_vars ρ hρ i hi hi0)

theorem isLevelExtension_levelWorld (W : World) (j : ℕ) :
    IsLevelExtension W (levelWorld W j) j := ⟨rfl, rfl⟩

theorem K_le_levelWorld (W : World) (j : ℕ) (r : ℝ) : W.K r ≤ (levelWorld W j).K r := by
  apply IntermediateField.adjoin.mono
  apply Set.image_mono
  rintro v ((h | ⟨l, hl, rfl⟩) | ⟨ρ, hρ, rfl⟩)
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr ⟨l, Finset.mem_union_left _ hl, rfl⟩)
  · exact Or.inr ⟨ρ, hρ, rfl⟩

theorem log_r_mem_K (W : World) {r : ℝ} (hr : 0 < r) : Real.log r ∈ W.K r := by
  have := W.genVal_mem_K (r := r) (v := Sum.inr (X 0)) (Or.inr ⟨X 0, W.X0_mem, rfl⟩)
  simpa [genVal, evalAt, tau_zero hr] using this

theorem log_multiset_prod_mem (K : IntermediateField ℚ ℝ) (F : Multiset ℝ)
    (hF : ∀ x ∈ F, 0 < x ∧ Real.log x ∈ K) : Real.log F.prod ∈ K := by
  induction F using Multiset.induction_on with
  | empty => simp
  | cons a F ih =>
    have ha := hF a (Multiset.mem_cons_self a F)
    have hF' : ∀ x ∈ F, 0 < x ∧ Real.log x ∈ K := fun x hx => hF x (Multiset.mem_cons_of_mem hx)
    have hpos : 0 < F.prod := Multiset.prod_pos fun x hx => (hF' x hx).1
    rw [Multiset.prod_cons, Real.log_mul ha.1.ne' hpos.ne']
    exact add_mem ha.2 (ih hF')

/-- `ln h(r) ∈ K_W` for a world `W` of `h`: the logarithms of the prime factors of `P(h)` are
`ln r`, `z_l = q_l(t) λ_(p_l)` (`l ∈ L_W`) or `λ_ρ` (`ρ ∈ R_W`). -/
theorem log_value_mem_K {h : NatFun} {W : World} (hW : IsWorldOf h W) {r : ℝ} (hr : 0 < r) :
    Real.log (value h r) ∈ W.K r := by
  classical
  set A := P h with hAdef
  have hA : A ≠ 0 := P_ne_zero h
  set F := UniqueFactorizationMonoid.factors (map (algebraMap ℕ ℤ) A) with hF
  have hmapeq : map (algebraMap ℕ ℤ) A = map (Nat.castRingHom ℤ) A := by
    congr 1
  have hA' : map (algebraMap ℕ ℤ) A ≠ 0 := by
    intro h0; apply hA; apply map_injective (algebraMap ℕ ℤ) (by intro a b h; simpa using h)
    rw [h0, map_zero]
  have hApos : 0 < evalAt A r := aeval_nat_pos hA (fun l ↦ tau_pos l hr)
  have hprod : (F.map (fun π ↦ evalAt (normSign π) r)).prod = evalAt A r := by
    obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hA'
    rw [← abs_multiset_prod F (fun π ↦ evalAt π r) _ (fun π hπ ↦ (evalAt_normSign hA hπ hr).symm)]
    have h2 : (F.map (fun π ↦ evalAt π r)).prod = evalAt F.prod r := by
      simp [evalAt, map_multiset_prod]
    have h3 := congrArg (fun p ↦ |evalAt p r|) hu
    simp only [evalAt, map_mul, abs_mul, abs_aeval_unit u.isUnit, mul_one,
      aeval_map_algebraMap] at h3
    rw [h2, evalAt, h3]
    exact abs_of_pos hApos
  rw [value_eq_evalAt _ hr, ← hprod]
  apply log_multiset_prod_mem
  intro x hx
  obtain ⟨π, hπ, rfl⟩ := Multiset.mem_map.1 hx
  obtain ⟨hirr, hpos⟩ := factor_props hA hπ
  refine ⟨hpos _ (fun l ↦ tau_pos l hr), ?_⟩
  set σ := normSign π with hσ
  have hσdvd : σ ∣ map (Nat.castRingHom ℤ) A := by
    rw [← hmapeq]
    have hd := UniqueFactorizationMonoid.dvd_of_mem_factors hπ
    rw [hσ, normSign]
    split_ifs
    · exact hd
    · exact (neg_dvd).2 hd
  by_cases hX : ∃ i, σ = X i
  · obtain ⟨i, hi⟩ := hX
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · have := W.genVal_mem_K (r := r) (v := Sum.inr (X 0)) (Or.inr ⟨X 0, W.X0_mem, rfl⟩)
      rw [hi]; simpa [genVal] using this
    · have hiv : i ∈ A.vars := by
        have := vars_subset_of_dvd (by rw [← hmapeq]; exact hA') hσdvd
        rw [vars_map_of_injective _ (f := Nat.castRingHom ℤ) Nat.cast_injective] at this
        apply this; rw [hi, vars_X]; exact Finset.mem_singleton_self _
      have hiL : i ∈ W.L := hW.1 i hiv (by omega)
      have hmem := W.expVal_mem_K (r := r) (v := Sum.inl i) (Or.inl ⟨i, hiL, rfl⟩)
      have hb := evalAt_base_pos (isBase_base i) hr
      have he : Real.log (evalAt σ r) = expVal r (Sum.inl i) := by
        simp only [expVal, formalExp, map_mul, ev_rename_expo, ev_X, genVal]
        rw [hi, show evalAt (X i : MvPolynomial ℕ ℤ) r = tau i r by simp [evalAt],
          tau_rec hi0 hr, Real.log_rpow hb]
      rw [he]; exact hmem
  · push Not at hX
    have hInA : InA σ := ⟨hpos, hirr, fun h1 ↦ hirr.not_isUnit (h1 ▸ isUnit_one), hX⟩
    have hR : σ ∈ W.R := (hW.2.2 σ).2 (Or.inr (Or.inr ⟨hInA, hσdvd⟩))
    have := W.genVal_mem_K (r := r) (v := Sum.inr σ) (Or.inr ⟨σ, hR, rfl⟩)
    simpa [genVal] using this

/-- At the crossing, `y_k = ln f'(r) / ln r`. -/
theorem tau_Y_crossing {f' : NatFun} {k : ℕ} {r : ℝ} (hr : 1 < r)
    (hcross : value (input ^ V k) r = value f' r) :
    tau (Y k) r = Real.log (value f' r) / Real.log r := by
  have hr0 : (0:ℝ) < r := by linarith
  have hlog : Real.log r ≠ 0 := (Real.log_pos hr).ne'
  rw [← value_V_eq_tau hr0, ← hcross, value_pow _ _ hr0, value_input hr0, Real.log_rpow hr0,
    mul_div_cancel_right₀ _ hlog]

/-- Prop E (a): at a crossing `x^(V_k)(r) = f'(r)` in `(1,2)`, with `f'(1) ≥ 2` and `k ≥ G_0 + 2`, `r` is
transcendental and the world of `f'` is free. Proof: the step `Y_k` is
`A` since `y_k = ln f'(r)/ln r ∈ K_(W_0) ⊆ K_(U_(k-1))`; then Lemma TS (`towerSkeleton`). -/
theorem propE_a (hSC : SchanuelConjecture) {f' : NatFun} (hf' : 2 ≤ value f' 1) {W₀ : World}
    (hW₀ : IsWorldOf f' W₀) {k : ℕ} (hk : W₀.G + 2 ≤ k) {r : ℝ} (hr : 1 < r) (hr2 : r < 2)
    (hcross : value (input ^ V k) r = value f' r) :
    Transcendental ℚ r ∧ W₀.Free r := by
  have hr0 : (0:ℝ) < r := by linarith
  have hy : tau (Y k) r ∈ W₀.K r := by
    rw [tau_Y_crossing hr hcross]
    exact div_mem (log_value_mem_K hW₀ hr0) (log_r_mem_K W₀ hr0)
  have hA : IsAlgebraic ((levelWorld W₀ (k - 1)).K r) (tau (Y k) r) :=
    isAlgebraic_algebraMap (⟨_, K_le_levelWorld W₀ (k - 1) r hy⟩ : (levelWorld W₀ (k - 1)).K r)
  obtain ⟨h1, h2, -⟩ := towerSkeleton hSC hr hr2 W₀ (levelWorld W₀)
    (isLevelExtension_levelWorld W₀) hk hA
  exact ⟨h1, h2⟩

/-! ### Helpers for Prop E (b): the case `a = k` -/

/-- The fresh level `Y_k` (`k > j_0`) is an index step `U_(k-1) → U_k`. -/
theorem indexStep_levelWorld (W₀ : World) {k : ℕ} (hk : 1 ≤ k) (hYk : Y k ∉ W₀.L) :
    World.IndexStep (levelWorld W₀ (k - 1)) (levelWorld W₀ k) (Y k) := by
  have hI : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  refine ⟨?_, ?_, rfl⟩
  · intro h
    rcases Finset.mem_union.1 h with h | h
    · exact hYk h
    · obtain ⟨i, hi, he⟩ := Finset.mem_image.1 h
      have := Y_strictMono.injective he
      rw [Finset.mem_Icc] at hi
      omega
  · show W₀.L ∪ (Finset.Icc 1 k).image Y = insert (Y k) (W₀.L ∪ (Finset.Icc 1 (k - 1)).image Y)
    rw [hI, Finset.image_insert, Finset.union_insert]

/-- 3.2.3: if `U_(k-1)` is free (the case `a = k` of Lemma TS), the exponents of `U_k` are independent
(free worlds have independent exponents, and an index step from a free world is `I` by the edge
lemma). -/
theorem expIndep_levelWorld_of_free {W₀ : World} {k : ℕ} (hk : 1 ≤ k) (hYk : Y k ∉ W₀.L) {r : ℝ}
    (hr : 1 < r) (hF : (levelWorld W₀ (k - 1)).Free r) :
    LinearIndependent ℚ (fun v : (levelWorld W₀ k).expIdx ↦ expVal r v.1) := by
  have hs := indexStep_levelWorld W₀ hk hYk
  show LinearIndepOn ℚ (expVal r) (levelWorld W₀ k).expIdx
  rw [World.expIdx_index hs, linearIndepOn_insert]
  · refine ⟨hF.expIndep, fun hmem ↦ ?_⟩
    obtain ⟨F, hFJ, hF0, -⟩ := World.edge_index hs hr hF.noPure hmem
    exact hF0 (World.ev_eq_zero_of_free hF hFJ.1 hFJ.2)
  · rintro (⟨j, hj, hjl⟩ | ⟨ρ, -, h1⟩)
    · cases hjl; exact hs.1 hj
    · cases h1

/-! ### Helpers for Prop E (b), case `a < k`: the AD elements -/

theorem levelWorld_L_succ (W : World) (i : ℕ) :
    (levelWorld W (i + 1)).L = insert (Y (i + 1)) (levelWorld W i).L := by
  have hI : Finset.Icc 1 (i + 1) = insert (i + 1) (Finset.Icc 1 i) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  show W.L ∪ (Finset.Icc 1 (i + 1)).image Y = insert (Y (i + 1)) (W.L ∪ (Finset.Icc 1 i).image Y)
  rw [hI, Finset.image_insert, Finset.union_insert]

theorem expIdx_levelWorld_succ (W : World) (i : ℕ) :
    (levelWorld W (i + 1)).expIdx = insert (Sum.inl (Y (i + 1))) (levelWorld W i).expIdx := by
  ext x
  simp only [World.expIdx, levelWorld_L_succ, Finset.coe_insert, Set.image_insert_eq]
  simp only [levelWorld, Set.mem_union, Set.mem_insert_iff]
  tauto

/-- The exponent of the level `Y_(i+1)` is `y_i λ_0`. -/
theorem expVal_Y_succ {r : ℝ} (hr0 : 0 < r) (i : ℕ) :
    expVal r (Sum.inl (Y (i + 1))) = value (V i) r * Real.log r := by
  obtain ⟨-, hb, he⟩ := Y_succ_spec i
  simp only [expVal, formalExp, map_mul, ev_rename_expo, ev_X, genVal, hb, he]
  rw [value_V_eq_tau hr0]
  simp [evalAt, tau_zero hr0]

theorem expSpan_levelWorld_succ (W : World) {r : ℝ} (hr0 : 0 < r) (i : ℕ) :
    (levelWorld W (i + 1)).expSpan r =
      Submodule.span ℚ (insert (value (V i) r * Real.log r)
        (expVal r '' (levelWorld W i).expIdx)) := by
  rw [World.expSpan, expIdx_levelWorld_succ, Set.image_insert_eq, expVal_Y_succ hr0]

/-- 3.3 (AD elements): if the level steps `Y_(a+1), ..., Y_k` are D, the span of the exponents is
constant from `U_a` to `U_k`. -/
theorem expSpan_levelWorld_stable (W : World) {r : ℝ} (hr0 : 0 < r) {a k : ℕ}
    (hAD : ∀ i, a < i → i ≤ k → value (V (i - 1)) r * Real.log r ∈ (levelWorld W (i - 1)).expSpan r) :
    ∀ n, a + n ≤ k → (levelWorld W (a + n)).expSpan r = (levelWorld W a).expSpan r := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hn
    have h1 := hAD (a + n + 1) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at h1
    rw [← add_assoc, expSpan_levelWorld_succ W hr0, Submodule.span_insert_eq_span]
    · exact ih (by omega)
    · exact h1

/-- 3.3 (AD elements): for `a ≤ i ≤ k - 1` there is `u_i` in the span of the formal exponents of `U_a`
with `ev(u_i) = y_i λ_0`. -/
theorem exists_AD_element (W : World) {r : ℝ} (hr0 : 0 < r) {a k : ℕ}
    (hAD : ∀ i, a < i → i ≤ k → value (V (i - 1)) r * Real.log r ∈ (levelWorld W (i - 1)).expSpan r)
    {i : ℕ} (hai : a ≤ i) (hik : i < k) :
    ∃ u ∈ Submodule.span ℚ (formalExp '' (levelWorld W a).expIdx),
      ev r u = value (V i) r * Real.log r := by
  have h1 := hAD (i + 1) (by omega) (by omega)
  simp only [Nat.add_sub_cancel] at h1
  obtain ⟨n, rfl⟩ : ∃ n, i = a + n := ⟨i - a, by omega⟩
  rw [expSpan_levelWorld_stable W hr0 hAD n (by omega), World.expSpan_eq_map] at h1
  obtain ⟨u, hu, hev⟩ := h1
  exact ⟨u, hu, hev⟩

/-! ### Helpers for 3.3: radical monomials and the relations (R_i) -/

/-- The polynomial whose value is the exponential of an exponent: `T_l` for `z_l`, `ρ(T)` for `λ_ρ`. -/
def expPolyG : GVar → MvPolynomial GVar ℚ
  | Sum.inl l => X (Sum.inl l)
  | Sum.inr ρ => rename Sum.inl (map (Int.castRingHom ℚ) ρ)

theorem exp_expVal_eq_ev_expPolyG {W : World} {r : ℝ} (hr : 0 < r) {v : GVar}
    (hv : v ∈ W.expIdx) : Real.exp (expVal r v) = ev r (expPolyG v) := by
  rcases hv with ⟨l, hl, rfl⟩ | ⟨ρ, hρ, rfl⟩
  · rw [exp_expVal_inl (W.L_pos l hl) hr, expPolyG, ev_X]; rfl
  · rw [exp_expVal_inr (W.R_isBase ρ hρ) hr, expPolyG, ev_rename_expo]

/-- Radical monomials (3.3): for `u` in the span of the formal exponents of `s`, some power
`exp(ev u)^n` is a quotient `B / A` of two products of the `expPolyG v`, `v ∈ s`. -/
theorem exp_ev_span_radical {r : ℝ} {s : Set GVar}
    (hs : ∀ v ∈ s, Real.exp (expVal r v) = ev r (expPolyG v)) {u : MvPolynomial GVar ℚ}
    (hu : u ∈ Submodule.span ℚ (formalExp '' s)) :
    ∃ n : ℕ, 0 < n ∧ ∃ A ∈ Submonoid.closure (expPolyG '' s),
      ∃ B ∈ Submonoid.closure (expPolyG '' s), Real.exp (n * ev r u) * ev r A = ev r B := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, hv, rfl⟩ := hx
    refine ⟨1, one_pos, 1, Submonoid.one_mem _, expPolyG v,
      Submonoid.subset_closure ⟨v, hv, rfl⟩, ?_⟩
    rw [map_one, mul_one, Nat.cast_one, one_mul, ← hs v hv]; rfl
  | zero => exact ⟨1, one_pos, 1, Submonoid.one_mem _, 1, Submonoid.one_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, A, hA, B, hB, hxa⟩ := hx
    obtain ⟨b, hb, A', hA', B', hB', hyb⟩ := hy
    refine ⟨a * b, Nat.mul_pos ha hb, A ^ b * A' ^ a,
      Submonoid.mul_mem _ (Submonoid.pow_mem _ hA _) (Submonoid.pow_mem _ hA' _),
      B ^ b * B' ^ a, Submonoid.mul_mem _ (Submonoid.pow_mem _ hB _) (Submonoid.pow_mem _ hB' _), ?_⟩
    have : Real.exp (((a * b : ℕ) : ℝ) * ev r (x + y)) =
        Real.exp (a * ev r x) ^ b * Real.exp (b * ev r y) ^ a := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, map_add]; congr 1; push_cast; ring
    rw [this, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, ← hxa, ← hyb]
    ring
  | smul c x _ hx =>
    obtain ⟨a, ha, A, hA, B, hB, hxa⟩ := hx
    have hE : Real.exp (((a * c.den : ℕ) : ℝ) * ev r (c • x)) = Real.exp (a * ev r x) ^ c.num := by
      rw [← exp_int_mul', map_smul]
      congr 1
      rw [Rat.smul_def]
      have : ((c.den : ℝ) * (c : ℝ)) = (c.num : ℝ) := by exact_mod_cast Rat.den_mul_eq_num c
      push_cast
      linear_combination (a * ev r x) * this
    have hpos : Real.exp (a * ev r x) ≠ 0 := (Real.exp_pos _).ne'
    obtain ⟨m, hm | hm⟩ := Int.eq_nat_or_neg c.num
    · refine ⟨a * c.den, Nat.mul_pos ha c.den_pos, A ^ m, Submonoid.pow_mem _ hA _, B ^ m,
        Submonoid.pow_mem _ hB _, ?_⟩
      rw [hE, hm, zpow_natCast, map_pow, map_pow, ← hxa]; ring
    · refine ⟨a * c.den, Nat.mul_pos ha c.den_pos, B ^ m, Submonoid.pow_mem _ hB _, A ^ m,
        Submonoid.pow_mem _ hA _, ?_⟩
      rw [hE, hm, zpow_neg, zpow_natCast, map_pow, map_pow, ← hxa]
      field_simp
      ring

/-- Real form of (R_i): from `y₁ = y_a^c · m` and `m^n · a = b`, clear the rational exponent `c`. -/
theorem rel_real {y1 ya m lam : ℝ} (hya : 0 < ya) {c : ℚ}
    (hrel : y1 = ya ^ (c : ℝ) * m) {n : ℕ} (hn : 0 < n) {a b : ℝ} (hab : m ^ n * a = b) :
    let N := n * c.den
    let p := (n : ℤ) * c.num
    0 < N ∧ (N : ℚ) * c = p ∧
      (0 ≤ p → (y1 * lam) ^ N * a ^ c.den * lam ^ p.toNat =
        (ya * lam) ^ p.toNat * b ^ c.den * lam ^ N) ∧
      (p < 0 → (y1 * lam) ^ N * (ya * lam) ^ (-p).toNat * a ^ c.den =
        b ^ c.den * lam ^ (N + (-p).toNat)) := by
  intro N p
  have hN : 0 < N := Nat.mul_pos hn c.den_pos
  have hNc : (N : ℚ) * c = p := by
    simp only [N, p]; push_cast
    rw [mul_assoc, Rat.den_mul_eq_num]
  have hNcR : (N : ℝ) * (c : ℝ) = (p : ℝ) := by exact_mod_cast hNc
  have hy1 : y1 ^ N = ya ^ p * m ^ N := by
    rw [hrel, mul_pow, ← Real.rpow_natCast (ya ^ (c:ℝ)), ← Real.rpow_mul hya.le, mul_comm (c:ℝ),
      hNcR, Real.rpow_intCast]
  have hmN : m ^ N * a ^ c.den = b ^ c.den := by
    simp only [N]; rw [pow_mul, ← mul_pow, hab]
  refine ⟨hN, hNc, fun hp ↦ ?_, fun hp ↦ ?_⟩
  · have hp' : ya ^ p = ya ^ p.toNat := by
      rw [← zpow_natCast, Int.toNat_of_nonneg hp]
    rw [mul_pow, hy1, hp', mul_pow, ← hmN]; ring
  · have hp' : ya ^ p * ya ^ (-p).toNat = 1 := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_add₀ hya.ne']; simp
    rw [mul_pow, hy1, mul_pow, ← hmN, pow_add]
    linear_combination (lam ^ N * lam ^ (-p).toNat * m ^ N * a ^ c.den) * hp'

/-! ### Helpers for 3.3: Lemma R, the `Λ`-degree-1 primes -/

theorem lamGrade_of_lamFree {a : MvPolynomial GVar ℚ} (ha : a ∈ supported ℚ (Set.range Sum.inl)) :
    lamGrade a = Polynomial.C a :=
  lamGrade_of_mem (S := Set.univ) (by rwa [Set.image_univ])

theorem not_isUnit_of_lamGrade {p : MvPolynomial GVar ℚ} (hp0 : p ≠ 0)
    (hp : lamGrade p = Polynomial.C p * Polynomial.X) : ¬ IsUnit p := by
  intro hu
  obtain ⟨c, -, hc⟩ := isUnit_iff_eq_C_of_isReduced.1 hu
  have h1 : lamGrade p = Polynomial.C p := by
    rw [hc]; exact lamGrade_of_mem (S := ∅) (Subalgebra.algebraMap_mem _ c)
  rw [h1] at hp
  have := congrArg Polynomial.natDegree hp
  rw [Polynomial.natDegree_C, Polynomial.natDegree_C_mul_X _ hp0] at this
  exact absurd this (by norm_num)

/-- Lemma R (2), integral form: a `Λ`-homogeneous element of degree 1 whose `Λ`-free divisors are
units is irreducible. -/
theorem irreducible_of_lamGrade {p : MvPolynomial GVar ℚ} (hp0 : p ≠ 0)
    (hp : lamGrade p = Polynomial.C p * Polynomial.X)
    (hprim : ∀ a ∈ supported ℚ (Set.range Sum.inl), a ∣ p → IsUnit a) : Irreducible p := by
  rw [irreducible_iff]
  refine ⟨not_isUnit_of_lamGrade hp0 hp, fun a b hab ↦ ?_⟩
  have hg : lamGrade (a * b) = Polynomial.C p * Polynomial.X := by rw [← hab]; exact hp
  rcases factor_lamFree hp0 hg with ha | hb
  · left; exact hprim a ha ⟨b, hab⟩
  · right; exact hprim b hb ⟨a, by rw [hab, mul_comm]⟩

/-- Every non-zero `Λ`-homogeneous element of degree 1 is a `Λ`-free element times an irreducible
`Λ`-homogeneous element of degree 1. -/
theorem exists_irreducible_lamFactor : ∀ n : ℕ, ∀ u : MvPolynomial GVar ℚ, u.totalDegree = n →
    u ≠ 0 → lamGrade u = Polynomial.C u * Polynomial.X →
    ∃ g π : MvPolynomial GVar ℚ, g ∈ supported ℚ (Set.range Sum.inl) ∧ Irreducible π ∧
      lamGrade π = Polynomial.C π * Polynomial.X ∧ u = g * π := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro u hn hu0 hu
  by_cases hirr : Irreducible u
  · exact ⟨1, u, Subalgebra.one_mem _, hirr, hu, (one_mul u).symm⟩
  have hnu := not_isUnit_of_lamGrade hu0 hu
  rw [irreducible_iff] at hirr
  push Not at hirr
  obtain ⟨a, b, hab, ha, hb⟩ := hirr hnu
  have hg : lamGrade (a * b) = Polynomial.C u * Polynomial.X := by rw [← hab]; exact hu
  have key : ∀ a b : MvPolynomial GVar ℚ, u = a * b → ¬ IsUnit a →
      a ∈ supported ℚ (Set.range Sum.inl) → ∃ g π : MvPolynomial GVar ℚ,
        g ∈ supported ℚ (Set.range Sum.inl) ∧ Irreducible π ∧
        lamGrade π = Polynomial.C π * Polynomial.X ∧ u = g * π := by
    intro a b hab ha haf
    have a0 : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hu0)
    have b0 : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hu0)
    have hb : lamGrade b = Polynomial.C b * Polynomial.X := by
      have h1 : lamGrade (a * b) = Polynomial.C a * (Polynomial.C b * Polynomial.X) := by
        rw [← hab, hu, hab, Polynomial.C_mul, mul_assoc]
      rw [map_mul, lamGrade_of_lamFree haf] at h1
      exact mul_left_cancel₀ (Polynomial.C_ne_zero.mpr a0) h1
    have hdeg : b.totalDegree < n := by
      rw [← hn, hab, totalDegree_mul_of_isDomain a0 b0]
      have : a.totalDegree ≠ 0 := by
        intro h0
        rw [totalDegree_eq_zero_iff_eq_C] at h0
        apply ha
        rw [h0]
        have : coeff 0 a ≠ 0 := by intro hc; apply a0; rw [h0, hc, map_zero]
        exact (IsUnit.mk0 _ this).map C
      omega
    obtain ⟨g, π, hgf, hπ, hπg, hbe⟩ := ih _ hdeg b rfl b0 hb
    exact ⟨a * g, π, Subalgebra.mul_mem _ haf hgf, hπ, hπg, by rw [hab, hbe, mul_assoc]⟩
  rcases factor_lamFree hu0 hg with haf | hbf
  · exact key a b hab ha haf
  · exact key b a (by rw [hab, mul_comm]) hb hbf

/-- A `Λ`-homogeneous element of degree 1 divides no non-zero `Λ`-free element. -/
theorem not_dvd_lamFree {π f : MvPolynomial GVar ℚ} (hπ0 : π ≠ 0)
    (hπ : lamGrade π = Polynomial.C π * Polynomial.X) (hf : f ∈ supported ℚ (Set.range Sum.inl))
    (hf0 : f ≠ 0) : ¬ π ∣ f := by
  rintro ⟨b, rfl⟩
  have b0 : b ≠ 0 := right_ne_zero_of_mul hf0
  have hb : lamGrade b ≠ 0 := by
    intro h; apply b0; rw [← eval_one_lamGrade b, h, Polynomial.eval_zero]
  have h1 := lamGrade_of_lamFree hf
  rw [map_mul, hπ] at h1
  have := congrArg Polynomial.natDegree h1
  rw [Polynomial.natDegree_C, Polynomial.natDegree_mul (mul_ne_zero
    (Polynomial.C_ne_zero.mpr hπ0) Polynomial.X_ne_zero) hb, Polynomial.natDegree_C_mul_X _ hπ0] at this
  omega

theorem isUnit_lamFree {u : MvPolynomial GVar ℚ} (hu : IsUnit u) :
    u ∈ supported ℚ (Set.range Sum.inl) := by
  obtain ⟨c, -, rfl⟩ := isUnit_iff_eq_C_of_isReduced.1 hu
  exact Subalgebra.algebraMap_mem _ c

/-- Unique factorization for the `Λ`-degree-1 primes (Lemma R): if `∏ S₁ · F₁ = ∏ S₂ · F₂` with
`S₁`, `S₂` irreducible `Λ`-homogeneous elements of degree 1 and `F₁`, `F₂` non-zero and `Λ`-free, then
`S₁` and `S₂` agree up to associates. -/
theorem lamPrimes_unique : ∀ (S₁ S₂ : Multiset (MvPolynomial GVar ℚ)) (F₁ F₂ : MvPolynomial GVar ℚ),
    (∀ x ∈ S₁, Irreducible x ∧ lamGrade x = Polynomial.C x * Polynomial.X) →
    (∀ x ∈ S₂, Irreducible x ∧ lamGrade x = Polynomial.C x * Polynomial.X) →
    F₁ ∈ supported ℚ (Set.range Sum.inl) → F₂ ∈ supported ℚ (Set.range Sum.inl) →
    F₁ ≠ 0 → F₂ ≠ 0 → S₁.prod * F₁ = S₂.prod * F₂ →
    S₁.map Associates.mk = S₂.map Associates.mk := by
  intro S₁
  induction S₁ using Multiset.induction_on with
  | empty =>
    intro S₂ F₁ F₂ _ h2 hF₁ _ hF₁0 _ he
    rcases Multiset.empty_or_exists_mem S₂ with h | ⟨x, hx⟩
    · rw [h]
    · exfalso
      apply not_dvd_lamFree (h2 x hx).1.ne_zero (h2 x hx).2 hF₁ hF₁0
      have h' : F₁ = S₂.prod * F₂ := by simpa using he
      exact h' ▸ dvd_mul_of_dvd_left (Multiset.dvd_prod hx) _
  | cons π S₁ ih =>
    intro S₂ F₁ F₂ h1 h2 hF₁ hF₂ hF₁0 hF₂0 he
    have hπ : Irreducible π ∧ lamGrade π = Polynomial.C π * Polynomial.X :=
      h1 π (Multiset.mem_cons_self _ _)
    have hπp : Prime π := hπ.1.prime
    have hdvd : π ∣ S₂.prod * F₂ := by
      rw [← he, Multiset.prod_cons, mul_assoc]; exact dvd_mul_right _ _
    rcases hπp.dvd_or_dvd hdvd with hS | hF
    · obtain ⟨x, hx, hπx⟩ := hπp.exists_mem_multiset_dvd hS
      have hass : Associated π x := hπ.1.associated_of_dvd (h2 x hx).1 hπx
      obtain ⟨u, hu⟩ := id hass
      obtain ⟨S₂', rfl⟩ := Multiset.exists_cons_of_mem hx
      have he' : S₁.prod * F₁ = S₂'.prod * ((u : MvPolynomial GVar ℚ) * F₂) := by
        apply mul_left_cancel₀ hπp.ne_zero
        rw [Multiset.prod_cons, mul_assoc] at he
        rw [he, Multiset.prod_cons, ← hu]; ring
      have hrec := ih S₂' F₁ ((u : MvPolynomial GVar ℚ) * F₂)
        (fun y hy ↦ h1 y (Multiset.mem_cons_of_mem hy))
        (fun y hy ↦ h2 y (Multiset.mem_cons_of_mem hy)) hF₁
        (Subalgebra.mul_mem _ (isUnit_lamFree u.isUnit) hF₂) hF₁0
        (mul_ne_zero u.ne_zero hF₂0) he'
      have hmk : Associates.mk π = Associates.mk x := Associates.mk_eq_mk_iff_associated.mpr hass
      rw [Multiset.map_cons, Multiset.map_cons, hrec, hmk]
    · exact absurd hF (not_dvd_lamFree hπp.ne_zero hπ.2 hF₂ hF₂0)

/-! ### Helpers for the separation (Corollary 14.17): the end of the argument (`r` and the `t_l` free ⇒ `g = h`) -/

/-- Separation, last step: if `r` and the `t_l` (`l ∈ L_V`) are algebraically independent and `V`
contains the variables of `P(g)` and `P(h)`, then `g(r) = h(r)` forces `g = h`. -/
theorem eq_of_noPure_of_vars {V : World} {r : ℝ} (hr : 0 < r) (hV : World.NoPureRelation V r)
    {g h : NatFun} (hg : ∀ j ∈ (P g).vars, j ≠ 0 → j ∈ V.L) (hh : ∀ j ∈ (P h).vars, j ≠ 0 → j ∈ V.L)
    (heq : value g r = value h r) : g = h := by
  classical
  set p : MvPolynomial ℕ ℤ := map (Nat.castRingHom ℤ) (P g) - map (Nat.castRingHom ℤ) (P h) with hp
  have hsupp : p ∈ supported ℤ V.leftIdx := by
    rw [mem_supported]
    intro j hj
    have hj' := vars_sub_subset _ (Finset.mem_coe.1 hj)
    rw [Finset.mem_union, vars_map_P, vars_map_P] at hj'
    by_cases h0 : j = 0
    · exact Or.inl h0
    · rcases hj' with hj' | hj'
      · exact Or.inr (hg j hj' h0)
      · exact Or.inr (hh j hj' h0)
  have hev : ∀ f : NatFun, evalAt (map (Nat.castRingHom ℤ) (P f)) r = value f r := by
    intro f
    rw [value_eq_evalAt _ hr, evalAt, evalAt]
    exact aeval_map_algebraMap ℤ _ _
  have h0 : evalAt p r = 0 := by
    rw [hp, evalAt, map_sub]
    have h1 := hev g; have h2 := hev h
    rw [evalAt] at h1 h2
    rw [h1, h2, heq, sub_self]
  have := World.eq_zero_of_noPure hV hsupp h0
  rw [hp, sub_eq_zero] at this
  exact P_injective (map_injective _ Nat.cast_injective this)

/-- The union of two worlds. -/
def unionWorld (W₁ W₂ : World) : World where
  L := W₁.L ∪ W₂.L
  R := W₁.R ∪ W₂.R
  L_pos := by
    intro l hl
    rcases Finset.mem_union.1 hl with h | h
    · exact W₁.L_pos l h
    · exact W₂.L_pos l h
  closed := by
    intro l hl j hj hj0
    rcases Finset.mem_union.1 hl with h | h
    · exact Finset.mem_union_left _ (W₁.closed l h j hj hj0)
    · exact Finset.mem_union_right _ (W₂.closed l h j hj hj0)
  X0_mem := Finset.mem_union_left _ W₁.X0_mem
  base_mem := by
    intro l hl
    rcases Finset.mem_union.1 hl with h | h
    · exact Finset.mem_union_left _ (W₁.base_mem l h)
    · exact Finset.mem_union_right _ (W₂.base_mem l h)
  R_isBase := by
    intro ρ hρ
    rcases Finset.mem_union.1 hρ with h | h
    · exact W₁.R_isBase ρ h
    · exact W₂.R_isBase ρ h
  R_vars := by
    intro ρ hρ j hj hj0
    rcases Finset.mem_union.1 hρ with h | h
    · exact Finset.mem_union_left _ (W₁.R_vars ρ h j hj hj0)
    · exact Finset.mem_union_right _ (W₂.R_vars ρ h j hj hj0)

/-! ### Helpers: the formal logarithm `L' = L(f')` (Section 14.1.5, Lemma 14.5) -/

open Classical in
/-- The formal logarithm of a positive prime factor `σ`: `q_i Λ_(p_i)` if `σ = X_i` (`i ≥ 1`), else `Λ_σ`. -/
def logForm (σ : MvPolynomial ℕ ℤ) : MvPolynomial GVar ℚ :=
  if h : ∃ i, 1 ≤ i ∧ σ = X i then formalExp (Sum.inl (Classical.choose h)) else X (Sum.inr σ)

theorem ev_logForm (σ : MvPolynomial ℕ ℤ) {s : ℝ} (hs : 0 < s) :
    ev s (logForm σ) = Real.log (evalAt σ s) := by
  classical
  unfold logForm
  split_ifs with h
  · obtain ⟨h1, h2⟩ := Classical.choose_spec h
    set i := Classical.choose h
    rw [h2]
    simp only [formalExp, map_mul, ev_rename_expo, ev_X, genVal]
    rw [show evalAt (X i : MvPolynomial ℕ ℤ) s = tau i s by simp [evalAt],
      tau_rec h1 hs, Real.log_rpow (evalAt_base_pos (isBase_base i) hs)]
  · rw [ev_X]; rfl

/-- The prime factors of `P(f)` (over `ℤ`). -/
def factorsP (f : NatFun) : Multiset (MvPolynomial ℕ ℤ) :=
  UniqueFactorizationMonoid.factors (map (algebraMap ℕ ℤ) (P f))

theorem prod_normSign_factorsP (f : NatFun) {r : ℝ} (hr : 0 < r) :
    ((factorsP f).map (fun π ↦ evalAt (normSign π) r)).prod = value f r := by
  classical
  set A := P f with hAdef
  have hA : A ≠ 0 := P_ne_zero f
  set F := factorsP f with hF
  have hA' : map (algebraMap ℕ ℤ) A ≠ 0 := by
    intro h0; apply hA; apply map_injective (algebraMap ℕ ℤ) (by intro a b h; simpa using h)
    rw [h0, map_zero]
  have hApos : 0 < evalAt A r := aeval_nat_pos hA (fun l ↦ tau_pos l hr)
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hA'
  rw [← abs_multiset_prod F (fun π ↦ evalAt π r) _ (fun π hπ ↦ (evalAt_normSign hA hπ hr).symm)]
  have h2 : (F.map (fun π ↦ evalAt π r)).prod = evalAt F.prod r := by
    simp [evalAt, map_multiset_prod]
  have h3 := congrArg (fun p ↦ |evalAt p r|) hu
  simp only [evalAt, map_mul, abs_mul, abs_aeval_unit u.isUnit, mul_one,
    aeval_map_algebraMap] at h3
  rw [h2, evalAt, hF, factorsP, h3, value_eq_evalAt _ hr]
  exact abs_of_pos hApos

theorem log_multiset_prod_eq (F : Multiset ℝ) (hF : ∀ x ∈ F, 0 < x) :
    Real.log F.prod = (F.map Real.log).sum := by
  induction F using Multiset.induction_on with
  | empty => simp
  | cons a F ih =>
    have ha := hF a (Multiset.mem_cons_self a F)
    have hF' : ∀ x ∈ F, 0 < x := fun x hx => hF x (Multiset.mem_cons_of_mem hx)
    have hpos : 0 < F.prod := Multiset.prod_pos hF'
    rw [Multiset.prod_cons, Real.log_mul ha.ne' hpos.ne', ih hF', Multiset.map_cons,
      Multiset.sum_cons]

/-- The formal logarithm `L(f) = Σ_π logForm(π)` over the prime factors of `P(f)`. -/
def Lf (f : NatFun) : MvPolynomial GVar ℚ :=
  ((factorsP f).map (fun π ↦ logForm (normSign π))).sum

/-- `ev_s(L(f)) = ln f(s)` for every `s > 0`. -/
theorem ev_Lf (f : NatFun) {s : ℝ} (hs : 0 < s) : ev s (Lf f) = Real.log (value f s) := by
  classical
  have hA : P f ≠ 0 := P_ne_zero f
  rw [Lf, map_multiset_sum, Multiset.map_map, ← prod_normSign_factorsP f hs,
    log_multiset_prod_eq _ ?_, Multiset.map_map]
  · congr 1
    apply Multiset.map_congr rfl
    intro π _
    simp only [Function.comp, ev_logForm _ hs]
  · intro x hx
    obtain ⟨π, hπ, rfl⟩ := Multiset.mem_map.1 hx
    exact (factor_props hA hπ).2 _ (fun l ↦ tau_pos l hs)

/-- `p = Σ_(σ ∈ R_W) c_σ Λ_σ` with coefficients in `ℚ[X_0, T]_W`. -/
def LinForm (W : World) (p : MvPolynomial GVar ℚ) : Prop :=
  ∃ c : MvPolynomial ℕ ℤ → MvPolynomial GVar ℚ, (∀ σ, c σ ∈ W.coordRing) ∧
    p = ∑ σ ∈ W.R, c σ * X (Sum.inr σ)

theorem linForm_zero (W : World) : LinForm W 0 :=
  ⟨fun _ ↦ 0, fun _ ↦ Subalgebra.zero_mem _, by simp⟩

theorem linForm_add {W : World} {p q : MvPolynomial GVar ℚ} (hp : LinForm W p) (hq : LinForm W q) :
    LinForm W (p + q) := by
  obtain ⟨c, hc, rfl⟩ := hp
  obtain ⟨d, hd, rfl⟩ := hq
  exact ⟨c + d, fun σ ↦ Subalgebra.add_mem _ (hc σ) (hd σ), by
    rw [← Finset.sum_add_distrib]; simp [add_mul]⟩

theorem linForm_single {W : World} {a : MvPolynomial GVar ℚ} (ha : a ∈ W.coordRing)
    {σ : MvPolynomial ℕ ℤ} (hσ : σ ∈ W.R) : LinForm W (a * X (Sum.inr σ)) := by
  classical
  refine ⟨fun τ ↦ if τ = σ then a else 0, fun τ ↦ ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact ha
    · exact Subalgebra.zero_mem _
  · simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq' W.R σ, if_pos hσ]

theorem linForm_multiset_sum {W : World} (F : Multiset (MvPolynomial GVar ℚ))
    (hF : ∀ p ∈ F, LinForm W p) : LinForm W F.sum := by
  induction F using Multiset.induction_on with
  | empty => simpa using linForm_zero W
  | cons a F ih =>
    rw [Multiset.sum_cons]
    exact linForm_add (hF a (Multiset.mem_cons_self a F))
      (ih fun p hp ↦ hF p (Multiset.mem_cons_of_mem hp))

theorem normSign_dvd {f : NatFun} {π : MvPolynomial ℕ ℤ} (hπ : π ∈ factorsP f) :
    normSign π ∣ map (Nat.castRingHom ℤ) (P f) := by
  have hmapeq : map (algebraMap ℕ ℤ) (P f) = map (Nat.castRingHom ℤ) (P f) := by
    congr 1
  rw [← hmapeq]
  have hd := UniqueFactorizationMonoid.dvd_of_mem_factors hπ
  rw [normSign]
  split_ifs
  · exact hd
  · exact (neg_dvd).2 hd

theorem expoQ_mem_coordRing {W : World} {i : ℕ} (hi : i ∈ W.L) :
    (rename Sum.inl (map (Int.castRingHom ℚ) (expo i)) : MvPolynomial GVar ℚ) ∈ W.coordRing := by
  show _ ∈ supported ℚ _
  rw [mem_supported]
  intro v hv
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (vars_rename _ _ hv)
  have hj' := vars_map _ _ hj
  refine ⟨j, ?_, rfl⟩
  by_cases h0 : j = 0
  · exact Or.inl h0
  · exact Or.inr (W.closed i hi j (Finset.mem_union_right _ hj') h0)

theorem linForm_logForm {f : NatFun} {W : World} (hW : IsWorldOf f W) {π : MvPolynomial ℕ ℤ}
    (hπ : π ∈ factorsP f) : LinForm W (logForm (normSign π)) := by
  classical
  have hA : P f ≠ 0 := P_ne_zero f
  obtain ⟨hirr, hpos⟩ := factor_props hA hπ
  have hσdvd := normSign_dvd hπ
  set σ := normSign π with hσ
  unfold logForm
  split_ifs with h
  · obtain ⟨h1, h2⟩ := Classical.choose_spec h
    set i := Classical.choose h
    have hiv : i ∈ (P f).vars := by
      have := vars_subset_of_dvd (map_P_ne_zero f) hσdvd
      rw [vars_map_P] at this
      apply this; rw [h2, vars_X]; exact Finset.mem_singleton_self _
    have hiL : i ∈ W.L := hW.1 i hiv (by omega)
    exact linForm_single (expoQ_mem_coordRing hiL) (W.base_mem i hiL)
  · rw [← one_mul (X (Sum.inr σ))]
    refine linForm_single (Subalgebra.one_mem _) ?_
    by_cases hX0 : σ = X 0
    · rw [hX0]; exact W.X0_mem
    · have hX : ∀ i, σ ≠ X i := by
        intro i hi
        rcases Nat.eq_zero_or_pos i with rfl | hi0
        · exact hX0 hi
        · exact h ⟨i, hi0, hi⟩
      have hInA : InA σ := ⟨hpos, hirr, fun h1 ↦ hirr.not_isUnit (h1 ▸ isUnit_one), hX⟩
      exact (hW.2.2 σ).2 (Or.inr (Or.inr ⟨hInA, hσdvd⟩))

/-- `L(f)` is a linear form in the `Λ_σ` (`σ ∈ R_W`) with coefficients in `ℚ[X_0, T]_W`. -/
theorem linForm_Lf {f : NatFun} {W : World} (hW : IsWorldOf f W) : LinForm W (Lf f) := by
  apply linForm_multiset_sum
  intro p hp
  obtain ⟨π, hπ, rfl⟩ := Multiset.mem_map.1 hp
  exact linForm_logForm hW hπ

theorem lamCoeff_linForm {W : World} {c : MvPolynomial ℕ ℤ → MvPolynomial GVar ℚ}
    (hc : ∀ σ, c σ ∈ W.coordRing) (σ : MvPolynomial ℕ ℤ) :
    lamCoeff (∑ τ ∈ W.R, c τ * X (Sum.inr τ)) σ = if σ ∈ W.R then c σ else 0 := by
  classical
  rw [lamCoeff, map_sum]
  have : ∀ τ ∈ W.R, pderiv (Sum.inr σ) (c τ * X (Sum.inr τ)) = if σ = τ then c σ else 0 := by
    intro τ _
    rw [Derivation.leibniz, pderiv_inr_eq_zero_of_mem (hc τ) σ, smul_zero, add_zero, smul_eq_mul]
    by_cases he : σ = τ
    · subst he; rw [pderiv_X_self, mul_one, if_pos rfl]
    · rw [pderiv_X_of_ne (fun h' ↦ he (Sum.inr_injective h').symm), mul_zero, if_neg he]
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq]

theorem lamCoeff_mem_of_linForm {W : World} {p : MvPolynomial GVar ℚ} (hp : LinForm W p)
    (σ : MvPolynomial ℕ ℤ) : lamCoeff p σ ∈ W.coordRing := by
  classical
  obtain ⟨c, hc, rfl⟩ := hp
  rw [lamCoeff_linForm hc]
  split_ifs
  · exact hc σ
  · exact Subalgebra.zero_mem _

theorem ev_one_X0 : genVal 1 (Sum.inr (X 0)) = 0 := by
  simp [genVal, evalAt, tau_zero one_pos]

/-- Lemma 14.5: if `f(1) ≥ 2`, then `L(f)` is not a multiple of `Λ_0` (evaluate at `s = 1`, where
`λ_0 = ln 1 = 0`). -/
theorem exists_lamCoeff_Lf_ne {f : NatFun} {W : World} (hW : IsWorldOf f W) (hf : 2 ≤ value f 1) :
    ∃ σ ∈ W.R, σ ≠ X 0 ∧ lamCoeff (Lf f) σ ≠ 0 := by
  classical
  obtain ⟨c, hc, hL⟩ := linForm_Lf hW
  by_contra H
  have hc0 : ∀ σ ∈ W.R, σ ≠ X 0 → c σ = 0 := by
    intro σ hσ hne
    by_contra h0
    apply H
    refine ⟨σ, hσ, hne, ?_⟩
    rwa [hL, lamCoeff_linForm hc, if_pos hσ]
  have hL1 : Lf f = c (X 0) * X (Sum.inr (X 0)) := by
    rw [hL, Finset.sum_eq_single (X 0)]
    · intro σ hσ hne; rw [hc0 σ hσ hne, zero_mul]
    · intro h; exact absurd W.X0_mem h
  have h1 := ev_Lf f (s := 1) one_pos
  rw [hL1, map_mul, ev_X, ev_one_X0, mul_zero] at h1
  have : 0 < Real.log (value f 1) := Real.log_pos (by linarith)
  linarith

/-! ### Helpers: the data (D) of Lemma W for Prop E (c), and its hypotheses -/

theorem Y_mem_levelWorld (W : World) {k : ℕ} (hk : 1 ≤ k) : Y k ∈ (levelWorld W k).L :=
  Finset.mem_union_right _ (Finset.mem_image.2 ⟨k, Finset.mem_Icc.2 ⟨hk, le_rfl⟩, rfl⟩)

/-- The data of Lemma W for Prop E (c): `W⁻ = U_k`, `M = Y_k`, `m* = Y_k`,
`L' = L(f')`, so that `D* = Y_k Λ_0 - L'`. -/
def wdataE (W₀ : World) {k : ℕ} (hk : 1 ≤ k) (f' : NatFun) : WData where
  Wm := levelWorld W₀ k
  M := X (Sum.inl (Y k))
  mstar := Finsupp.single (Sum.inl (Y k)) 1
  L' := Lf f'
  M_mem := X_mem_supported.mpr ⟨Y k, Or.inr (Finset.mem_coe.2 (Y_mem_levelWorld W₀ hk)), rfl⟩
  mstar_mem := by simp [support_X]
  mstar_coeff := by simp
  mstar_ne := Finsupp.single_ne_zero.mpr one_ne_zero

theorem notMem_vars_of_dvd {v : GVar} {a q : MvPolynomial GVar ℚ} (hq : q ≠ 0) (hqv : v ∉ q.vars)
    (haq : a ∣ q) : v ∉ a.vars := by
  obtain ⟨b, rfl⟩ := haq
  intro hv
  have a0 : a ≠ 0 := left_ne_zero_of_mul hq
  have b0 : b ≠ 0 := right_ne_zero_of_mul hq
  have h1 := degreeOf_pos_of_mem hv
  have h2 := degreeOf_eq_zero_of_notMem hqv
  rw [degreeOf_mul_eq a0 b0] at h2
  omega

/-- A common divisor of `q ≠ 0` (free of `v`) and of `X_v - e` (`e` free of `v`) is a unit. -/
theorem totalDegree_zero_of_dvd {v : GVar} {a e q : MvPolynomial GVar ℚ} (hq : q ≠ 0)
    (hqv : v ∉ q.vars) (haq : a ∣ q) (hev : v ∉ e.vars) (ha : a ∣ X v - e) : a.totalDegree = 0 := by
  have hav := notMem_vars_of_dvd hq hqv haq
  obtain ⟨c, hc⟩ := ha
  have h := congrArg (pderiv v) hc
  rw [map_sub, pderiv_X_self, pderiv_eq_zero_of_notMem_vars hev, sub_zero, Derivation.leibniz,
    pderiv_eq_zero_of_notMem_vars hav, smul_zero, add_zero, smul_eq_mul] at h
  have hu : IsUnit a := IsUnit.of_mul_eq_one _ h.symm
  obtain ⟨c', -, hc'⟩ := isUnit_iff_eq_C_of_isReduced.1 hu
  rw [hc', totalDegree_C]

theorem notMem_vars_of_coordRing {W : World} {p : MvPolynomial GVar ℚ} (hp : p ∈ W.coordRing)
    {i : ℕ} (hi0 : i ≠ 0) (hi : i ∉ W.L) : Sum.inl i ∉ p.vars := by
  intro hv
  obtain ⟨j, hj, hji⟩ := (mem_supported.mp hp) hv
  cases hji
  rcases hj with h | h
  · exact hi0 h
  · exact hi h

theorem coordRing_mono {V W : World} (h : V.L ⊆ W.L) : V.coordRing ≤ W.coordRing := by
  intro p hp
  refine supported_mono ?_ hp
  rintro _ ⟨i, hi, rfl⟩
  refine ⟨i, ?_, rfl⟩
  rcases hi with h0 | hi
  · exact Or.inl h0
  · exact Or.inr (h hi)

/-- The hypotheses (W1), (W3) and the form of `L'` hold for `wdataE`; (W2) is Prop E (b). -/
theorem hypE {f' : NatFun} (hf' : 2 ≤ value f' 1) {W₀ : World} (hW₀ : IsWorldOf f' W₀) {k : ℕ}
    (hk : 1 ≤ k) (hYk : Y k ∉ W₀.L) {r : ℝ} (hr : 1 < r)
    (hcross : value (input ^ V k) r = value f' r)
    (hW2 : LinearIndependent ℚ (fun v : (levelWorld W₀ k).expIdx ↦ expVal r v.1)) :
    (wdataE W₀ hk f').Hyp r := by
  classical
  have hr0 : (0:ℝ) < r := by linarith
  have hY0 : Y k ≠ 0 := by have := Y_pos hk; omega
  have hlin := linForm_Lf hW₀
  refine ⟨?_, ?_, hW2, ?_⟩
  · obtain ⟨c, hc, hL⟩ := hlin
    exact ⟨c, fun σ ↦ coordRing_mono (V := W₀) Finset.subset_union_left (hc σ), hL⟩
  · simp only [WData.Dstar, wdataE, map_sub, map_mul, ev_X, genVal]
    rw [ev_Lf _ hr0, tau_Y_crossing hr hcross]
    have : evalAt (X 0 : MvPolynomial ℕ ℤ) r = r := by simp [evalAt, tau_zero hr0]
    rw [this, div_mul_cancel₀ _ (Real.log_pos hr).ne', sub_self]
  · intro a _ hdiv
    obtain ⟨σ₁, hσ₁, hσ₁0, hne⟩ := exists_lamCoeff_Lf_ne hW₀ hf'
    have h1 := hdiv σ₁ hσ₁
    rw [WData.lamCoeff_Dstar, if_neg hσ₁0, zero_sub, dvd_neg] at h1
    have h0 := hdiv (X 0) W₀.X0_mem
    rw [WData.lamCoeff_Dstar, if_pos rfl] at h0
    exact totalDegree_zero_of_dvd hne
      (notMem_vars_of_coordRing (lamCoeff_mem_of_linForm hlin σ₁) hY0 hYk) h1
      (notMem_vars_of_coordRing (lamCoeff_mem_of_linForm hlin (X 0)) hY0 hYk) h0

theorem notMem_vars_Sspan {W : World} {i : ℕ}
    (hT : ∀ l ∈ W.L, base l = X 0 → i ∉ (expo l).vars) {p : MvPolynomial GVar ℚ}
    (hp : p ∈ W.Sspan (X 0)) : Sum.inl i ∉ p.vars := by
  classical
  intro hv
  obtain ⟨d, hd, hdv⟩ := (mem_vars_iff_mem_support (Sum.inl i)).1 hv
  have hc : coeff d p = 0 := by
    refine coeff_eq_zero_of_mem_span ?_ hp
    rintro g (rfl | ⟨l, ⟨hlL, hlb⟩, rfl⟩)
    · rw [coeff_one, if_neg]
      rintro rfl; simp at hdv
    · rw [expoQ_eq, coeff_monomial, if_neg]
      rintro rfl
      apply hT l hlL hlb
      rw [expo_eq_M, vars_monomial one_ne_zero]
      rw [Finsupp.mem_support_iff] at hdv ⊢
      rwa [Finsupp.mapDomain_apply Sum.inl_injective] at hdv
  exact (mem_support_iff.1 hd) hc

theorem mem_vars_mul_X_sub {v : GVar} {s e : MvPolynomial GVar ℚ} (hs : s ≠ 0) (hev : v ∉ e.vars) :
    v ∈ (s * (X v - e)).vars := by
  classical
  have hce : coeff (Finsupp.single v 1) e = 0 := by
    by_contra h
    apply hev
    exact (mem_vars_iff_mem_support v).2 ⟨_, mem_support_iff.2 h, by simp⟩
  have hc : coeff (Finsupp.single v 1) (X v - e) = 1 := by
    rw [coeff_sub, hce, sub_zero]; simp
  have hne : X v - e ≠ 0 := by
    intro h0; rw [h0, coeff_zero] at hc; exact zero_ne_one hc
  have hmem : v ∈ (X v - e).vars :=
    (mem_vars_iff_mem_support v).2 ⟨_, mem_support_iff.2 (by rw [hc]; exact one_ne_zero), by simp⟩
  by_contra h
  have h1 := degreeOf_eq_zero_of_notMem h
  rw [degreeOf_mul_eq hs hne] at h1
  have := degreeOf_pos_of_mem hmem
  omega

/-- (ADM) for a world `W ⊇ U_k` without index of `T`-type: `s D*_0` has
`Y_k`-degree `≥ 1`, while `S_(X_0)(W)` is free of `Y_k`. -/
theorem admissibleE {W₀ : World} {k : ℕ} (hk : 1 ≤ k) {f' : NatFun} (hW₀ : IsWorldOf f' W₀)
    (hYk : Y k ∉ W₀.L) {W : World} (hsub : W.Sub (levelWorld W₀ k))
    (hT : ∀ l ∈ W.L, base l = X 0 → Y k ∉ (expo l).vars) : (wdataE W₀ hk f').Admissible W := by
  refine ⟨hsub, fun s _ hs ↦ ⟨X 0, W.X0_mem, fun hmem ↦ ?_⟩⟩
  rw [WData.lamCoeff_Dstar, if_pos rfl] at hmem
  have hY0 : Y k ≠ 0 := by have := Y_pos hk; omega
  have hev := notMem_vars_of_coordRing (lamCoeff_mem_of_linForm (linForm_Lf hW₀) (X 0)) hY0 hYk
  exact notMem_vars_Sspan hT hmem (mem_vars_mul_X_sub hs hev)

theorem X_dvd_expo_of_mem {i l : ℕ} (h : i ∈ (expo l).vars) :
    (X i : MvPolynomial ℕ ℤ) ∣ expo l := by
  rw [expo_eq_M, vars_monomial one_ne_zero] at h
  rw [expo_eq_M, X_dvd_monomial]
  exact Or.inr (Finsupp.mem_support_iff.1 h)

/-- The world `W = W_g ∪ W_h ∪ U_k` has no index of `T`-type when `g`, `h` are `T`-free. -/
theorem tFree_unionE {W₀ : World} {k : ℕ} (hk : 1 ≤ k) (hYk : Y k ∉ W₀.L) {g h : NatFun}
    (hg : TFree k g) (hh : TFree k h) :
    ∀ l ∈ (unionWorld (unionWorld (worldOf g) (worldOf h)) (levelWorld W₀ k)).L,
      base l = X 0 → Y k ∉ (expo l).vars := by
  intro l hl hb hv
  have hY0 : Y k ≠ 0 := by have := Y_pos hk; omega
  rcases Finset.mem_union.1 hl with hl | hl
  · rcases Finset.mem_union.1 hl with hl | hl
    · exact (tFree_iff k g).1 hg l hl hb (X_dvd_expo_of_mem hv)
    · exact (tFree_iff k h).1 hh l hl hb (X_dvd_expo_of_mem hv)
  · rcases Finset.mem_union.1 hl with hl | hl
    · exact hYk (W₀.closed l hl (Y k) (Finset.mem_union_right _ hv) hY0)
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hl
      have h1 := vars_expo_lt (Y_pos (Finset.mem_Icc.1 hi).1) hv
      have h2 := Y_strictMono.monotone (Finset.mem_Icc.1 hi).2
      omega

/-- `Y_k` is fresh for `k ≥ G(W_0) + 2` (3.1). -/
theorem Y_notMem_of_G_le {W₀ : World} {k : ℕ} (hk : W₀.G + 2 ≤ k) : Y k ∉ W₀.L := by
  intro hm
  have h1 := W₀.j0_spec.1 k hm
  have h2 := W₀.j0_spec.2.2
  omega

/-- Separation (Corollary 14.17) from Prop E (b): given the
independence of the exponents of `U_k` at `r`, Lemma W (`WData.lemmaW`, with `W⁻ = U_k`,
`D* = Y_k Λ_0 - L(f')`) applied to `W = W_g ∪ W_h ∪ U_k` makes `r` and the `t_l` free, hence
`g(r) = h(r)` forces `g = h`. -/
theorem separation_of_propE_b (hSC : SchanuelConjecture) {f' : NatFun} (hf' : 2 ≤ value f' 1)
    {W₀ : World} (hW₀ : IsWorldOf f' W₀) {k : ℕ} (hk : W₀.G + 2 ≤ k) {r : ℝ} (hr : 1 < r)
    (hcross : value (input ^ V k) r = value f' r)
    (hW2 : LinearIndependent ℚ (fun v : (levelWorld W₀ k).expIdx ↦ expVal r v.1))
    {g h : NatFun} (hg : TFree k g) (hh : TFree k h) (heq : value g r = value h r) : g = h := by
  have hk1 : 1 ≤ k := by omega
  have hYk : Y k ∉ W₀.L := Y_notMem_of_G_le hk
  set W := unionWorld (unionWorld (worldOf g) (worldOf h)) (levelWorld W₀ k) with hWdef
  have hsub : W.Sub (levelWorld W₀ k) := ⟨Finset.subset_union_right, Finset.subset_union_right⟩
  have hadm := admissibleE hk1 hW₀ hYk hsub (tFree_unionE hk1 hYk hg hh)
  have hnp := ((wdataE W₀ hk1 f').lemmaW hSC hr (hypE hf' hW₀ hk1 hYk hr hcross hW2) hadm).2.2
  refine eq_of_noPure_of_vars (by linarith) hnp (fun j hj hj0 ↦ ?_) (fun j hj hj0 ↦ ?_) heq
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (subset_cl _ j hj hj0))
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (subset_cl _ j hj hj0))

end

end SEANAT
