import Mathlib

/-!
# Evaluation of restricted power series over `ℤ_[p]` (Section 10, `p`-adic expansions, stage 1)

A power series `S = ∑ sᵢ tⁱ` with `sᵢ ∈ ℤ_[p]` and `sᵢ → 0` (Mathlib: `PowerSeries.IsRestricted 1 S`)
converges at every `x ∈ ℤ_[p]`; we write `ev S x = ∑' i, sᵢ * x ^ i`. We prove that evaluation is
additive and multiplicative, `1`-Lipschitz in `x` (hence continuous), bounded by any bound on the
coefficients, and that a restricted series vanishing on `ℤ_[p]` is zero (the special case of
Strassmann's theorem used in the paper).
-/

namespace SPrimes.Padic

open PowerSeries Filter Topology

variable {p : ℕ} [hp : Fact p.Prime]

instance : NonarchimedeanRing ℤ_[p] := ⟨NonarchimedeanAddGroup.is_nonarchimedean⟩

/-- `S` has coefficients tending to `0`. -/
def IsRes (S : PowerSeries ℤ_[p]) : Prop := IsRestricted 1 S

lemma isRes_iff (S : PowerSeries ℤ_[p]) :
    IsRes S ↔ Tendsto (fun i => coeff i S) atTop (𝓝 0) := by
  simp [IsRes, IsRestricted, tendsto_zero_iff_norm_tendsto_zero]

lemma IsRes.add {S T : PowerSeries ℤ_[p]} (hS : IsRes S) (hT : IsRes T) : IsRes (S + T) :=
  IsRestricted.add 1 hS hT
lemma IsRes.mul {S T : PowerSeries ℤ_[p]} (hS : IsRes S) (hT : IsRes T) : IsRes (S * T) :=
  IsRestricted.mul 1 hS hT
lemma IsRes.neg {S : PowerSeries ℤ_[p]} (hS : IsRes S) : IsRes (-S) := IsRestricted.neg 1 hS
lemma IsRes.sub {S T : PowerSeries ℤ_[p]} (hS : IsRes S) (hT : IsRes T) : IsRes (S - T) := by
  rw [sub_eq_add_neg]; exact hS.add hT.neg
lemma isRes_C (a : ℤ_[p]) : IsRes (C a) := IsRestricted.C 1 a
lemma isRes_X : IsRes (X : PowerSeries ℤ_[p]) := by
  exact IsRestricted.monomial (R := ℤ_[p]) 1 1 1
lemma isRes_one : IsRes (1 : PowerSeries ℤ_[p]) := IsRestricted.one 1
lemma isRes_zero : IsRes (0 : PowerSeries ℤ_[p]) := IsRestricted.zero 1

/-- Evaluation of a power series at a point of `ℤ_[p]`. -/
noncomputable def ev (S : PowerSeries ℤ_[p]) (x : ℤ_[p]) : ℤ_[p] := ∑' i, coeff i S * x ^ i

lemma tendsto_terms {S : PowerSeries ℤ_[p]} (hS : IsRes S) (x : ℤ_[p]) :
    Tendsto (fun i => coeff i S * x ^ i) atTop (𝓝 0) := by
  rw [isRes_iff] at hS
  rw [tendsto_zero_iff_norm_tendsto_zero] at hS ⊢
  refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) hS
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) x.norm_le_one)

lemma summable_ev {S : PowerSeries ℤ_[p]} (hS : IsRes S) (x : ℤ_[p]) :
    Summable (fun i => coeff i S * x ^ i) :=
  NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    (by rw [Nat.cofinite_eq_atTop]; exact tendsto_terms hS x)

lemma ev_add {S T : PowerSeries ℤ_[p]} (hS : IsRes S) (hT : IsRes T) (x : ℤ_[p]) :
    ev (S + T) x = ev S x + ev T x := by
  simp only [ev, map_add, add_mul]
  exact (summable_ev hS x).tsum_add (summable_ev hT x)

lemma ev_neg {S : PowerSeries ℤ_[p]} (x : ℤ_[p]) : ev (-S) x = - ev S x := by
  simp only [ev, map_neg, neg_mul]; exact tsum_neg

lemma ev_sub {S T : PowerSeries ℤ_[p]} (hS : IsRes S) (hT : IsRes T) (x : ℤ_[p]) :
    ev (S - T) x = ev S x - ev T x := by
  rw [sub_eq_add_neg, ev_add hS hT.neg, ev_neg, sub_eq_add_neg]

lemma ev_C (a x : ℤ_[p]) : ev (C a) x = a := by
  rw [ev, tsum_eq_single 0]
  · simp
  · intro i hi; simp [coeff_C, hi]

lemma ev_zero_right (S : PowerSeries ℤ_[p]) : ev S 0 = coeff 0 S := by
  rw [ev, tsum_eq_single 0]
  · simp
  · intro i hi; simp [zero_pow hi]

lemma ev_X (x : ℤ_[p]) : ev X x = x := by
  rw [ev, tsum_eq_single 1]
  · simp
  · intro i hi; simp [coeff_X, hi]

lemma ev_mul {S T : PowerSeries ℤ_[p]} (hS : IsRes S) (hT : IsRes T) (x : ℤ_[p]) :
    ev (S * T) x = ev S x * ev T x := by
  have h1 := summable_ev hS x
  have h2 := summable_ev hT x
  have h12 := h1.mul_of_nonarchimedean h2
  rw [ev, ev, ev, h1.tsum_mul_tsum_eq_tsum_sum_antidiagonal h2 h12]
  refine tsum_congr fun n => ?_
  rw [coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun kl hkl => ?_
  obtain ⟨a, b⟩ := kl
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
  subst hkl
  rw [pow_add]; ring

lemma IsRes.pow {S : PowerSeries ℤ_[p]} (hS : IsRes S) (k : ℕ) : IsRes (S ^ k) := by
  induction k with
  | zero => simpa using isRes_one
  | succ j ihj => rw [pow_succ]; exact ihj.mul hS

lemma ev_pow {S : PowerSeries ℤ_[p]} (hS : IsRes S) (x : ℤ_[p]) (k : ℕ) :
    ev (S ^ k) x = ev S x ^ k := by
  induction k with
  | zero => simpa using ev_C 1 x
  | succ k ih =>
    rw [pow_succ, ev_mul (hS.pow k) hS, ih, pow_succ]

/-- The subring of restricted power series (the paper's series with coefficients tending to `0`). -/
def resSubring (p : ℕ) [Fact p.Prime] : Subring (PowerSeries ℤ_[p]) where
  carrier := {S | IsRes S}
  mul_mem' ha hb := IsRes.mul ha hb
  one_mem' := isRes_one
  add_mem' ha hb := IsRes.add ha hb
  zero_mem' := isRes_zero
  neg_mem' ha := IsRes.neg ha

/-- Evaluation at a point of `ℤ_[p]` is a ring homomorphism on restricted series. -/
noncomputable def evHom (x : ℤ_[p]) : resSubring p →+* ℤ_[p] where
  toFun S := ev S.1 x
  map_one' := by
    have := ev_C (1 : ℤ_[p]) x
    rw [map_one] at this
    exact this
  map_mul' S T := ev_mul S.2 T.2 x
  map_zero' := by
    have := ev_C (0 : ℤ_[p]) x
    rw [map_zero] at this
    exact this
  map_add' S T := ev_add S.2 T.2 x

@[simp] lemma evHom_apply (x : ℤ_[p]) (S : resSubring p) : evHom x S = ev S.1 x := rfl

/-- Coefficient bound gives value bound. -/
lemma norm_ev_le {S : PowerSeries ℤ_[p]} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, ‖coeff i S‖ ≤ c)
    (x : ℤ_[p]) : ‖ev S x‖ ≤ c := by
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hc fun i => ?_
  rw [norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) x.norm_le_one)).trans (h i)

/-- Evaluation is `1`-Lipschitz. -/
lemma norm_ev_sub_ev_le {S : PowerSeries ℤ_[p]} (hS : IsRes S) (x y : ℤ_[p]) :
    ‖ev S x - ev S y‖ ≤ ‖x - y‖ := by
  rw [ev, ev, ← (summable_ev hS x).tsum_sub (summable_ev hS y)]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i => ?_
  rw [← mul_sub]
  obtain ⟨q, hq⟩ := sub_dvd_pow_sub_pow x y i
  rw [hq, norm_mul, norm_mul]
  calc ‖coeff i S‖ * (‖x - y‖ * ‖q‖) ≤ 1 * (‖x - y‖ * 1) := by
        gcongr
        · exact (coeff i S).norm_le_one
        · exact q.norm_le_one
    _ = ‖x - y‖ := by ring

lemma continuous_ev {S : PowerSeries ℤ_[p]} (hS : IsRes S) : Continuous (ev S) :=
  LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun x y => by
    simpa [dist_eq_norm] using norm_ev_sub_ev_le hS x y)

/-- Special case of Strassmann's theorem: a restricted series vanishing on `ℤ_[p]` is zero. -/
theorem eq_zero_of_ev_eq_zero {S : PowerSeries ℤ_[p]} (hS : IsRes S) (h0 : ∀ x, ev S x = 0) :
    S = 0 := by
  have key : ∀ k, ∀ m < k, coeff m S = 0 := by
    intro k
    induction k with
    | zero => intro m hm; omega
    | succ k ih =>
      intro m hm
      rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
      · exact ih m hm
      obtain ⟨T, hT⟩ := X_pow_dvd_iff.2 ih
      have hTc : ∀ j, coeff j T = coeff (j + m) S := by
        intro j; rw [hT, coeff_X_pow_mul']; simp
      have hTres : IsRes T := by
        rw [isRes_iff] at hS ⊢
        simp_rw [hTc]
        exact hS.comp (tendsto_add_atTop_nat m)
      -- `ev T` vanishes at `p ^ (j+1)`
      have hz : ∀ j : ℕ, ev T ((p : ℤ_[p]) ^ (j + 1)) = 0 := by
        intro j
        have hX : IsRes ((X : PowerSeries ℤ_[p]) ^ m) := isRes_X.pow m
        have := h0 ((p : ℤ_[p]) ^ (j + 1))
        rw [hT, ev_mul hX hTres, ev_pow isRes_X, ev_X] at this
        rcases mul_eq_zero.1 this with h | h
        · exact absurd h (pow_ne_zero _ (pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)))
        · exact h
      have hlim : Tendsto (fun j : ℕ => (p : ℤ_[p]) ^ (j + 1)) atTop (𝓝 0) := by
        have : Tendsto (fun j : ℕ => (p : ℤ_[p]) ^ j) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by
            rw [PadicInt.norm_p]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt))
        exact this.comp (tendsto_add_atTop_nat 1)
      have := ((continuous_ev hTres).tendsto 0).comp hlim
      simp only [Function.comp_def, hz] at this
      have h00 := tendsto_nhds_unique this tendsto_const_nhds
      rw [ev_zero_right, hTc] at h00
      simpa using h00
  ext m
  simpa using key (m + 1) m (Nat.lt_succ_self m)

end SPrimes.Padic

#print axioms SPrimes.Padic.summable_ev
#print axioms SPrimes.Padic.evHom
#print axioms SPrimes.Padic.continuous_ev
#print axioms SPrimes.Padic.eq_zero_of_ev_eq_zero
