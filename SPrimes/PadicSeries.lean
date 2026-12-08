import SPrimes.PadicEval

/-!
# The ring `𝒯` and convergent sums of power series (Section 10, `p`-adic expansions)

`𝒯` is the set of series `S = ∑ sᵢ tⁱ` with `sᵢ ∈ ℤ_[p]`, `sᵢ → 0` and `sᵢ ∈ p̃ ℤ_[p]` for `i ≥ 1`,
where `p̃ = p` for `p` odd and `p̃ = 4` for `p = 2`.
-/

namespace SPrimes.Padic

open PowerSeries Filter Topology

variable {p : ℕ} [hp : Fact p.Prime]

lemma pow_dvd_iff_norm (x : ℤ_[p]) (n : ℕ) :
    (p : ℤ_[p]) ^ n ∣ x ↔ ‖x‖ ≤ (p : ℝ) ^ (-n : ℤ) := by
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]

lemma p_zpow_pos (n : ℕ) : (0 : ℝ) ≤ (p : ℝ) ^ (-n : ℤ) := by
  have : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  positivity

/-- A sum of terms all divisible by `p ^ n` is divisible by `p ^ n`. -/
lemma pow_dvd_tsum {ι : Type*} {f : ι → ℤ_[p]} {n : ℕ} (h : ∀ i, (p : ℤ_[p]) ^ n ∣ f i) :
    (p : ℤ_[p]) ^ n ∣ ∑' i, f i := by
  rw [pow_dvd_iff_norm]
  exact IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (p_zpow_pos n)
    fun i => (pow_dvd_iff_norm _ _).1 (h i)

lemma tendsto_zero_iff_dvd {ι : Type*} {l : Filter ι} (x : ι → ℤ_[p]) :
    Tendsto x l (𝓝 0) ↔ ∀ m : ℕ, ∀ᶠ k in l, (p : ℤ_[p]) ^ m ∣ x k := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  constructor
  · intro h m
    have hball : Metric.closedBall (0 : ℤ_[p]) ((p : ℝ) ^ (-m : ℤ)) ∈ 𝓝 (0 : ℤ_[p]) :=
      Metric.closedBall_mem_nhds _ (by positivity)
    filter_upwards [h hball] with k hk
    rw [pow_dvd_iff_norm]; simpa using hk
  · intro h
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hp1)
    filter_upwards [h m] with k hk
    rw [dist_zero_right]
    refine lt_of_le_of_lt ((pow_dvd_iff_norm _ _).1 hk) ?_
    simpa [zpow_neg, zpow_natCast, inv_pow] using hm

lemma tendsto_zero_of_dvd {x : ℕ → ℤ_[p]} {g : ℕ → ℕ} (hg : Tendsto g atTop atTop)
    (h : ∀ i, (p : ℤ_[p]) ^ g i ∣ x i) : Tendsto x atTop (𝓝 0) := by
  rw [tendsto_zero_iff_dvd]
  intro m
  filter_upwards [hg.eventually_ge_atTop m] with i hi
  exact (pow_dvd_pow _ hi).trans (h i)

lemma summable_of_dvd {x : ℕ → ℤ_[p]} {g : ℕ → ℕ} (hg : Tendsto g atTop atTop)
    (h : ∀ i, (p : ℤ_[p]) ^ g i ∣ x i) : Summable x :=
  NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    (by rw [Nat.cofinite_eq_atTop]; exact tendsto_zero_of_dvd hg h)

/-! ### `p̃` and the ring `𝒯` -/

/-- The exponent `a` with `p̃ = p ^ a`. -/
def pa (p : ℕ) : ℕ := if p = 2 then 2 else 1

/-- `p̃ = p` if `p` is odd, `p̃ = 4` if `p = 2`. -/
def ptil (p : ℕ) : ℕ := if p = 2 then 4 else p

lemma ptil_eq (p : ℕ) : ptil p = p ^ pa p := by
  unfold ptil pa; split_ifs with h <;> simp [h]

lemma one_le_pa (p : ℕ) : 1 ≤ pa p := by unfold pa; split_ifs <;> omega

lemma ptil_cast : ((ptil p : ℕ) : ℤ_[p]) = (p : ℤ_[p]) ^ pa p := by
  rw [ptil_eq]; push_cast; rfl

/-- The set `𝒯` of the paper. -/
def InT (S : PowerSeries ℤ_[p]) : Prop :=
  IsRes S ∧ ∀ i, 1 ≤ i → ((ptil p : ℕ) : ℤ_[p]) ∣ coeff i S

lemma InT.isRes {S : PowerSeries ℤ_[p]} (h : InT S) : IsRes S := h.1

lemma InT.dvd {S : PowerSeries ℤ_[p]} (h : InT S) {i : ℕ} (hi : 1 ≤ i) :
    (p : ℤ_[p]) ^ pa p ∣ coeff i S := by
  rw [← ptil_cast]; exact h.2 i hi

lemma inT_C (a : ℤ_[p]) : InT (C a) :=
  ⟨isRes_C a, fun i hi => by rw [coeff_C, if_neg (by omega)]; exact dvd_zero _⟩

lemma InT.add {S T : PowerSeries ℤ_[p]} (hS : InT S) (hT : InT T) : InT (S + T) :=
  ⟨hS.1.add hT.1, fun i hi => by rw [map_add]; exact dvd_add (hS.2 i hi) (hT.2 i hi)⟩

lemma InT.mul {S T : PowerSeries ℤ_[p]} (hS : InT S) (hT : InT T) : InT (S * T) := by
  refine ⟨hS.1.mul hT.1, fun i hi => ?_⟩
  rw [coeff_mul]
  refine Finset.dvd_sum fun kl hkl => ?_
  obtain ⟨a, b⟩ := kl
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
  rcases Nat.eq_zero_or_pos a with ha | ha
  · exact dvd_mul_of_dvd_right (hT.2 b (by omega)) _
  · exact dvd_mul_of_dvd_left (hS.2 a ha) _

lemma InT.pow {S : PowerSeries ℤ_[p]} (hS : InT S) (k : ℕ) : InT (S ^ k) := by
  induction k with
  | zero => simpa using inT_C (1 : ℤ_[p])
  | succ j ih => rw [pow_succ]; exact ih.mul hS

lemma InT.C_mul {S : PowerSeries ℤ_[p]} (hS : InT S) (a : ℤ_[p]) : InT (C a * S) :=
  (inT_C a).mul hS

/-- For `S ∈ 𝒯`, `S(x) ≡ S(0) (mod p̃)`. -/
lemma InT.dvd_ev_sub {S : PowerSeries ℤ_[p]} (hS : InT S) (x : ℤ_[p]) :
    (p : ℤ_[p]) ^ pa p ∣ ev S x - coeff 0 S := by
  have h1 : IsRes (S - C (coeff 0 S)) := hS.1.sub (isRes_C _)
  rw [← ev_C (coeff 0 S) x, ← ev_sub hS.1 (isRes_C _), pow_dvd_iff_norm]
  refine norm_ev_le (p_zpow_pos _) (fun i => ?_) x
  rw [← pow_dvd_iff_norm]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
  · rw [map_sub, coeff_C, if_neg (by omega), sub_zero]; exact hS.dvd hi

/-! ### Polynomials in a restricted series -/

lemma evPoly (P : Polynomial ℤ_[p]) {V : PowerSeries ℤ_[p]} (hV : IsRes V) :
    IsRes (P.eval₂ C V) ∧ ∀ x, ev (P.eval₂ C V) x = P.eval (ev V x) := by
  induction P using Polynomial.induction_on with
  | C a => exact ⟨by simpa using isRes_C a, fun x => by simp [ev_C]⟩
  | add P Q hP hQ =>
    refine ⟨by rw [Polynomial.eval₂_add]; exact hP.1.add hQ.1, fun x => ?_⟩
    rw [Polynomial.eval₂_add, ev_add hP.1 hQ.1, hP.2, hQ.2, Polynomial.eval_add]
  | monomial n a h =>
    have hres : IsRes (C a * V ^ (n + 1)) := (isRes_C a).mul (hV.pow _)
    refine ⟨by simpa using hres, fun x => ?_⟩
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [ev_mul (isRes_C a) (hV.pow _), ev_C, ev_pow hV]

/-! ### Convergent sums of power series -/

/-- Coefficientwise sum of a family of power series. -/
noncomputable def sumSeries (F : ℕ → PowerSeries ℤ_[p]) : PowerSeries ℤ_[p] :=
  PowerSeries.mk fun k => ∑' i, coeff k (F i)

section sumSeries

variable {F : ℕ → PowerSeries ℤ_[p]} {g : ℕ → ℕ} (hg : Tendsto g atTop atTop)
  (hgF : ∀ i k, (p : ℤ_[p]) ^ g i ∣ coeff k (F i))
include hg hgF

lemma isRes_sumSeries (hF : ∀ i, IsRes (F i)) : IsRes (sumSeries F) := by
  rw [isRes_iff, tendsto_zero_iff_dvd]
  intro m
  obtain ⟨I, hI⟩ := (hg.eventually_ge_atTop m).exists_forall_of_atTop
  have hfin : ∀ᶠ k in atTop, ∀ i ∈ Finset.range I, (p : ℤ_[p]) ^ m ∣ coeff k (F i) :=
    (Finset.range I).eventually_all.2 fun i _ =>
      ((tendsto_zero_iff_dvd _).1 ((isRes_iff _).1 (hF i))) m
  filter_upwards [hfin] with k hk
  rw [sumSeries, coeff_mk]
  refine pow_dvd_tsum fun i => ?_
  by_cases hi : i < I
  · exact hk i (Finset.mem_range.2 hi)
  · exact (pow_dvd_pow _ (hI i (by omega))).trans (hgF i k)

lemma summable_coeff_sumSeries (k : ℕ) : Summable fun i => coeff k (F i) :=
  summable_of_dvd hg fun i => hgF i k

lemma ev_sumSeries (hF : ∀ i, IsRes (F i)) (x : ℤ_[p]) :
    ev (sumSeries F) x = ∑' i, ev (F i) x := by
  have hsum : Summable (Function.uncurry fun (i k : ℕ) => coeff k (F i) * x ^ k) := by
    refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
    rw [tendsto_zero_iff_dvd]
    intro m
    obtain ⟨I, hI⟩ := (hg.eventually_ge_atTop m).exists_forall_of_atTop
    have hfin : ∀ᶠ k in atTop, ∀ i ∈ Finset.range I, (p : ℤ_[p]) ^ m ∣ coeff k (F i) :=
      (Finset.range I).eventually_all.2 fun i _ =>
        ((tendsto_zero_iff_dvd _).1 ((isRes_iff _).1 (hF i))) m
    obtain ⟨K, hK⟩ := hfin.exists_forall_of_atTop
    rw [Filter.eventually_cofinite]
    refine ((Finset.range I ×ˢ Finset.range K).finite_toSet).subset ?_
    rintro ⟨i, k⟩ hik
    simp only [Set.mem_setOf_eq, Function.uncurry_apply_pair] at hik
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
    by_contra hcon
    apply hik
    refine dvd_mul_of_dvd_left ?_ _
    by_cases hi : i < I
    · have hk : K ≤ k := by omega
      exact hK k hk i (Finset.mem_range.2 hi)
    · exact (pow_dvd_pow _ (hI i (by omega))).trans (hgF i k)
  have h1 : ∀ i, Summable fun k => coeff k (F i) * x ^ k := fun i => summable_ev (hF i) x
  have h2 : ∀ k, Summable fun i => coeff k (F i) * x ^ k :=
    fun k => (summable_coeff_sumSeries hg hgF k).mul_right _
  simp only [ev, sumSeries, coeff_mk]
  rw [← hsum.tsum_comm' h1 h2]
  exact tsum_congr fun k => ((summable_coeff_sumSeries hg hgF k).tsum_mul_right _).symm

end sumSeries

end SPrimes.Padic

#print axioms SPrimes.Padic.InT.mul
#print axioms SPrimes.Padic.evPoly
#print axioms SPrimes.Padic.isRes_sumSeries
#print axioms SPrimes.Padic.ev_sumSeries
