import Mathlib

/-!
# Proposition `prop:zeta` (Section 12, "Order and series")

`ζ_F(s) = ∑_{n ≥ 0} F_n^{-s}`, `F_n = 2^{2^n} + 1`, converges for `Re s > 0` and is holomorphic
there; for `s₀ = 2πia/(2^k log 2)`, `Re ζ_F(s₀ + σ) → +∞` as `σ → 0⁺`; hence `ζ_F` has no
analytic continuation to a neighbourhood of any point of the line `Re s = 0`.

The growth at `s₀` is proved directly from the lacunary structure (the same computation as the
paper's comparison with `g(z) = ∑ z^{2^n}`): for `n ≥ k` the phase `θ·2^n log 2` of `F_n^{-s₀}`
is a multiple of `2π`, so the terms with large `n` have real part `≥ F_n^{-σ}/2`.
-/

namespace SPrimes

open Filter Finset Complex Topology

namespace OrderZeta

/-- `log F_n`. -/
noncomputable def L (n : ℕ) : ℝ := Real.log ((2:ℝ) ^ (2 ^ n) + 1)

/-- The series `ζ_F(s) = ∑_{n ≥ 0} F_n^{-s}`. -/
noncomputable def zetaF (s : ℂ) : ℂ := ∑' n : ℕ, (((2:ℝ) ^ (2 ^ n) + 1 : ℝ) : ℂ) ^ (-s)

/-- The points `s₀ = 2πia/(2^k log 2)`. -/
noncomputable def s0 (a : ℤ) (k : ℕ) : ℂ := 2 * Real.pi * I * a / (2 ^ k * Real.log 2)

lemma F_pos (n : ℕ) : (0:ℝ) < (2:ℝ) ^ (2 ^ n) + 1 := by positivity

lemma term_eq (n : ℕ) (s : ℂ) :
    (((2:ℝ) ^ (2 ^ n) + 1 : ℝ) : ℂ) ^ (-s) = Complex.exp (-s * L n) := by
  rw [cpow_def_of_ne_zero (by exact_mod_cast (F_pos n).ne'), ← ofReal_log (F_pos n).le, L]
  ring_nf

lemma L_ge (n : ℕ) : (2:ℝ) ^ n * Real.log 2 ≤ L n := by
  have : Real.log ((2:ℝ) ^ (2 ^ n)) = (2:ℝ) ^ n * Real.log 2 := by
    rw [Real.log_pow]; push_cast; ring
  rw [← this, L]; exact Real.log_le_log (by positivity) (by linarith)

lemma L_pos (n : ℕ) : 0 < L n :=
  lt_of_lt_of_le (by have := Real.log_pos (by norm_num : (1:ℝ) < 2); positivity) (L_ge n)

lemma L_mono {n m : ℕ} (h : n ≤ m) : L n ≤ L m := by
  unfold L
  apply Real.log_le_log (by positivity)
  have : (2:ℝ) ^ (2 ^ n) ≤ 2 ^ (2 ^ m) :=
    pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)
  linarith

/-- `δ_n = log F_n - 2^n log 2 ≤ 1/(n+1)`. -/
lemma L_sub_le (n : ℕ) : L n - (2:ℝ) ^ n * Real.log 2 ≤ 1 / (n + 1) := by
  have hA : (0:ℝ) < (2:ℝ) ^ (2 ^ n) := by positivity
  have hlog : Real.log ((2:ℝ) ^ (2 ^ n)) = (2:ℝ) ^ n * Real.log 2 := by
    rw [Real.log_pow]; push_cast; ring
  have h1 : L n - Real.log ((2:ℝ) ^ (2 ^ n)) ≤ 1 / (2:ℝ) ^ (2 ^ n) := by
    rw [L, ← Real.log_div (by positivity) hA.ne']
    have := Real.log_le_sub_one_of_pos (x := ((2:ℝ) ^ (2 ^ n) + 1) / 2 ^ (2 ^ n)) (by positivity)
    rw [add_div, div_self hA.ne'] at this ⊢; linarith
  have h2 : (n:ℝ) + 1 ≤ (2:ℝ) ^ (2 ^ n) := by
    have : n + 1 ≤ 2 ^ (2 ^ n) := by
      have a := Nat.lt_two_pow_self (n := n)
      have b := Nat.lt_two_pow_self (n := 2 ^ n)
      omega
    exact_mod_cast this
  rw [← hlog]
  exact h1.trans (one_div_le_one_div_of_le (by positivity) h2)

lemma norm_term (n : ℕ) (s : ℂ) :
    ‖(((2:ℝ) ^ (2 ^ n) + 1 : ℝ) : ℂ) ^ (-s)‖ = Real.exp (-s.re * L n) := by
  rw [term_eq, norm_exp]; simp

lemma norm_term_le {σ : ℝ} (hσ : 0 < σ) (n : ℕ) (s : ℂ) (hs : σ ≤ s.re) :
    ‖(((2:ℝ) ^ (2 ^ n) + 1 : ℝ) : ℂ) ^ (-s)‖ ≤ Real.exp (-σ * Real.log 2) ^ n := by
  rw [norm_term, ← Real.exp_nat_mul]
  apply Real.exp_le_exp.2
  have h1 : (n:ℝ) ≤ (2:ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2 := L_ge n
  have h3 : (n:ℝ) * Real.log 2 ≤ L n := le_trans (by nlinarith) h2
  nlinarith [L_pos n]

lemma summable_geom {σ : ℝ} (hσ : 0 < σ) : Summable (fun n : ℕ => Real.exp (-σ * Real.log 2) ^ n) :=
  summable_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.2 (by have := Real.log_pos (by norm_num : (1:ℝ) < 2); nlinarith))

/-- Convergence for `Re s > 0`. -/
theorem zetaF_summable (s : ℂ) (hs : 0 < s.re) :
    Summable (fun n : ℕ => (((2:ℝ) ^ (2 ^ n) + 1 : ℝ) : ℂ) ^ (-s)) :=
  Summable.of_norm_bounded (summable_geom hs) fun n => norm_term_le hs n s le_rfl

/-- Holomorphy on `Re s > 0`. -/
theorem zetaF_differentiableOn : DifferentiableOn ℂ zetaF {s : ℂ | 0 < s.re} := by
  intro s hs
  have hs' : 0 < s.re / 2 := by simp only [Set.mem_setOf_eq] at hs; linarith
  have hU : IsOpen {w : ℂ | s.re / 2 < w.re} := isOpen_lt continuous_const continuous_re
  have hD : DifferentiableOn ℂ zetaF {w : ℂ | s.re / 2 < w.re} := by
    unfold zetaF
    refine differentiableOn_tsum_of_summable_norm (summable_geom hs') (fun n => ?_) hU
      (fun n w hw => norm_term_le hs' n w (le_of_lt hw))
    have : (fun w : ℂ => (((2:ℝ) ^ (2 ^ n) + 1 : ℝ) : ℂ) ^ (-w)) =
        fun w => Complex.exp (-w * L n) := funext fun w => term_eq n w
    rw [this]; fun_prop
  have hmem : s ∈ {w : ℂ | s.re / 2 < w.re} := by
    simp only [Set.mem_setOf_eq] at hs ⊢; linarith
  exact ((hD s hmem).differentiableAt (hU.mem_nhds hmem)).differentiableWithinAt

/-- `s₀ = θ i` with `θ = 2πa/(2^k log 2)`. -/
lemma s0_eq (a : ℤ) (k : ℕ) :
    s0 a k = ((2 * Real.pi * a / (2 ^ k * Real.log 2) : ℝ) : ℂ) * I := by
  unfold s0; push_cast; ring

lemma s0_re (a : ℤ) (k : ℕ) : (s0 a k).re = 0 := by
  rw [s0_eq]; simp only [mul_re, ofReal_re, ofReal_im, I_re, I_im]; ring

lemma s0_im (a : ℤ) (k : ℕ) : (s0 a k).im = 2 * Real.pi * a / (2 ^ k * Real.log 2) := by
  rw [s0_eq]; simp only [mul_im, ofReal_re, ofReal_im, I_re, I_im]; ring

/-- **Proposition `prop:zeta`, growth.** `Re ζ_F(s₀ + σ) → +∞` as `σ → 0⁺`. -/
theorem zetaF_re_tendsto (a : ℤ) (k : ℕ) :
    Tendsto (fun σ : ℝ => (zetaF (s0 a k + σ)).re) (𝓝[>] 0) atTop := by
  set θ : ℝ := 2 * Real.pi * a / (2 ^ k * Real.log 2) with hθ
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- real part of the n-th term
  have hre : ∀ σ : ℝ, ∀ n, ((((2:ℝ) ^ (2 ^ n) + 1 : ℝ) : ℂ) ^ (-(s0 a k + σ))).re =
      Real.exp (-σ * L n) * Real.cos (θ * L n) := by
    intro σ n
    rw [term_eq, exp_re]
    simp only [mul_re, mul_im, neg_re, neg_im, add_re, add_im, ofReal_re, ofReal_im, s0_re, s0_im]
    rw [← Real.cos_neg]; congr 2 <;> ring
  -- periodicity: for n ≥ k, cos (θ L n) = cos (θ δ n)
  have hper : ∀ n, k ≤ n → Real.cos (θ * L n) = Real.cos (θ * (L n - 2 ^ n * Real.log 2)) := by
    intro n hn
    have hpow : (2:ℝ) ^ n = 2 ^ k * 2 ^ (n - k) := by rw [← pow_add, Nat.add_sub_cancel' hn]
    have : θ * L n = θ * (L n - 2 ^ n * Real.log 2) + ((a * 2 ^ (n - k) : ℤ) : ℝ) * (2 * Real.pi) := by
      rw [hθ, hpow]; push_cast; field_simp; ring
    rw [this, Real.cos_add_int_mul_two_pi]
  set n1 : ℕ := max k ⌈|θ|⌉₊ with hn1
  have hcos : ∀ n, n1 ≤ n → 1 / 2 ≤ Real.cos (θ * L n) := by
    intro n hn
    rw [hper n (le_trans (le_max_left _ _) hn)]
    set d := L n - 2 ^ n * Real.log 2
    have hd0 : 0 ≤ d := by have := L_ge n; simp only [d]; linarith
    have hd1 := L_sub_le n
    have hθn : |θ| ≤ n := le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hn)
    have hbound : |θ * d| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hd0]
      calc |θ| * d ≤ n * (1 / (n + 1)) := by
            apply mul_le_mul hθn hd1 hd0 (Nat.cast_nonneg _)
        _ ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith
    have := Real.one_sub_sq_div_two_le_cos (x := θ * d)
    have : (θ * d) ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (θ * d)]
    linarith
  rw [tendsto_atTop]
  intro B
  obtain ⟨M, hM⟩ : ∃ M : ℕ, 4 * (B + n1) < M := exists_nat_gt _
  set Λ := L (n1 + M)
  have hexp : ∀ᶠ σ : ℝ in 𝓝[>] 0, 1 / 2 < Real.exp (-σ * Λ) := by
    have hc : Tendsto (fun σ : ℝ => Real.exp (-σ * Λ)) (𝓝 0) (𝓝 1) := by
      have : Continuous (fun σ : ℝ => Real.exp (-σ * Λ)) := by fun_prop
      simpa using this.tendsto 0
    exact nhdsWithin_le_nhds ((tendsto_order.1 hc).1 (1/2) (by norm_num))
  filter_upwards [hexp, self_mem_nhdsWithin] with σ hσ hσpos
  simp only [Set.mem_Ioi] at hσpos
  have hsre : 0 < (s0 a k + σ).re := by rw [add_re, s0_re, ofReal_re]; linarith
  have hsum := zetaF_summable _ hsre
  set f : ℕ → ℝ := fun n => Real.exp (-σ * L n) * Real.cos (θ * L n) with hf
  have hzeta : (zetaF (s0 a k + σ)).re = ∑' n, f n := by
    unfold zetaF; rw [re_tsum hsum]; exact tsum_congr fun n => hre σ n
  have hfsum : Summable f := by
    have := (Complex.reCLM.summable hsum)
    refine this.congr fun n => ?_
    simp only [reCLM_apply]; exact hre σ n
  have hexp_le : ∀ n, Real.exp (-σ * L n) ≤ 1 := fun n =>
    Real.exp_le_one_iff.2 (by nlinarith [L_pos n])
  have hf_ge : ∀ n, -1 ≤ f n := by
    intro n; simp only [hf]
    have := Real.neg_one_le_cos (θ * L n); have := Real.exp_pos (-σ * L n)
    nlinarith [hexp_le n, Real.cos_le_one (θ * L n)]
  have hf_nonneg : ∀ n, n1 ≤ n → Real.exp (-σ * L n) / 2 ≤ f n := by
    intro n hn; simp only [hf]
    have := hcos n hn; have := Real.exp_pos (-σ * L n); nlinarith
  have hlow : ∑ n ∈ range (n1 + M), f n ≤ ∑' n, f n :=
    hfsum.sum_le_tsum _ fun n hn => by
      simp only [mem_range, not_lt] at hn
      exact le_trans (by positivity) (hf_nonneg n (by omega))
  rw [sum_range_add] at hlow
  have h1 : -(n1 : ℝ) ≤ ∑ n ∈ range n1, f n := by
    have := card_nsmul_le_sum (range n1) f (-1) fun n _ => hf_ge n
    simpa using this
  have h2 : (M : ℝ) * (1 / 4) ≤ ∑ m ∈ range M, f (n1 + m) := by
    have := card_nsmul_le_sum (range M) (fun m => f (n1 + m)) (1 / 4) fun m hm => by
      simp only [mem_range] at hm
      have a1 := hf_nonneg (n1 + m) (by omega)
      have a2 : Real.exp (-σ * Λ) ≤ Real.exp (-σ * L (n1 + m)) := by
        apply Real.exp_le_exp.2; have := L_mono (show n1 + m ≤ n1 + M by omega); nlinarith
      linarith
    simpa using this
  rw [hzeta]; linarith

/-- **Proposition `prop:zeta`, natural boundary.** `ζ_F` has no analytic continuation to a
neighbourhood of any point of the line `Re s = 0`. -/
theorem zetaF_no_continuation (U : Set ℂ) (hU : IsOpen U) (t : ℂ) (ht : t ∈ U) (ht0 : t.re = 0) :
    ¬ ∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧ ∀ s ∈ U, 0 < s.re → g s = zetaF s := by
  rintro ⟨g, hg, hgz⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU t ht
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 * Real.pi / (ε * Real.log 2)) (by norm_num : (1:ℝ) < 2)
  set h : ℝ := 2 * Real.pi / (2 ^ k * Real.log 2) with hh
  have hhpos : 0 < h := by positivity
  have hhε : h < ε := by
    rw [hh, div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at hk; nlinarith
  set a : ℤ := ⌊t.im / h⌋
  have ha1 : (a : ℝ) * h ≤ t.im := by
    have := Int.floor_le (t.im / h); rwa [le_div_iff₀ hhpos] at this
  have ha2 : t.im < (a : ℝ) * h + h := by
    have := Int.lt_floor_add_one (t.im / h); rw [div_lt_iff₀ hhpos] at this; linarith
  have hs0 : s0 a k ∈ U := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    refine lt_of_le_of_lt (norm_le_abs_re_add_abs_im _) ?_
    rw [s0_eq]
    have : (2 * Real.pi * a / (2 ^ k * Real.log 2) : ℝ) = a * h := by rw [hh]; ring
    rw [this]
    simp [ht0]
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
  have hcont : ContinuousAt g (s0 a k) := (hg.continuousOn).continuousAt (hU.mem_nhds hs0)
  have hpath : Tendsto (fun σ : ℝ => s0 a k + (σ : ℂ)) (𝓝[>] 0) (𝓝 (s0 a k)) := by
    have : Continuous (fun σ : ℝ => s0 a k + (σ : ℂ)) := by fun_prop
    have h0 := this.tendsto 0
    simp only [ofReal_zero, add_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun σ : ℝ => (g (s0 a k + σ)).re) (𝓝[>] 0) (𝓝 (g (s0 a k)).re) :=
    (continuous_re.tendsto _).comp (hcont.tendsto.comp hpath)
  have hev : ∀ᶠ σ : ℝ in 𝓝[>] 0, (g (s0 a k + σ)).re = (zetaF (s0 a k + σ)).re := by
    filter_upwards [hpath (hU.mem_nhds hs0), self_mem_nhdsWithin] with σ hσU hσ
    simp only [Set.mem_Ioi] at hσ
    rw [hgz _ hσU (by rw [add_re, s0_re, ofReal_re]; linarith)]
  exact not_tendsto_nhds_of_tendsto_atTop (zetaF_re_tendsto a k) _ (hlim.congr' hev)

end OrderZeta

open OrderZeta

/-- **Proposition `prop:zeta`.** -/
theorem prop_zeta :
    (∀ s : ℂ, 0 < s.re → Summable (fun n : ℕ => (((2:ℝ) ^ (2 ^ n) + 1 : ℝ) : ℂ) ^ (-s))) ∧
    DifferentiableOn ℂ zetaF {s : ℂ | 0 < s.re} ∧
    (∀ (a : ℤ) (k : ℕ), Tendsto (fun σ : ℝ => (zetaF (s0 a k + σ)).re) (𝓝[>] 0) atTop) ∧
    (∀ (U : Set ℂ), IsOpen U → ∀ t ∈ U, t.re = 0 →
      ¬ ∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧ ∀ s ∈ U, 0 < s.re → g s = zetaF s) :=
  ⟨zetaF_summable, zetaF_differentiableOn, zetaF_re_tendsto,
    fun U hU t ht ht0 => zetaF_no_continuation U hU t ht ht0⟩

end SPrimes

#print axioms SPrimes.prop_zeta
