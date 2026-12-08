import SPrimes.PadicSeries

/-!
# The tower step of Theorem `thm:padic`

Instead of `exp` and `log`, we use the binomial series
`(1 + p̃ w)^N = ∑ᵢ (p̃ⁱ / i!) · N(N-1)⋯(N-i+1) · wⁱ`, whose coefficients `cᵢ = p̃ⁱ / i!` lie in
`ℤ_[p]`, are divisible by `p̃` for `i ≥ 1` and tend to `0` (Legendre's formula). Replacing the
integer `N` by a series `V(t)` gives a series in `𝒯`; this is the series `exp(V log(U/ω))` of the paper.
-/

namespace SPrimes.Padic

open PowerSeries Filter Topology

variable {p : ℕ} [hp : Fact p.Prime]

/-! ### The coefficients `cᵢ = p̃ⁱ / i!` -/

/-- `v_p(p̃ⁱ / i!)`. -/
def gexp (p i : ℕ) : ℕ := pa p * i - padicValNat p i.factorial

lemma vfact_bound {i : ℕ} (hi : 1 ≤ i) :
    pa p + padicValNat p i.factorial ≤ pa p * i ∧ i ≤ 2 * gexp p i := by
  have h := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p (n := i) (by omega)
  unfold gexp pa
  set v := padicValNat p i.factorial
  split_ifs with h2
  · subst h2; norm_num at h; omega
  · have hp3 : 2 ≤ p - 1 := by have := hp.out.two_le; have : p ≠ 2 := h2; omega
    have : 2 * v ≤ (p - 1) * v := Nat.mul_le_mul_right _ hp3
    omega

lemma tendsto_gexp : Tendsto (gexp p) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine ⟨2 * b + 1, fun i hi => ?_⟩
  have := (vfact_bound (p := p) (i := i) (by omega)).2
  omega

lemma exists_c : ∃ c : ℕ → ℤ_[p], ∀ i, c i * (i.factorial : ℤ_[p]) = (p : ℤ_[p]) ^ (pa p * i) ∧
    (p : ℤ_[p]) ^ gexp p i ∣ c i := by
  have key : ∀ i, ∃ c : ℤ_[p], c * (i.factorial : ℤ_[p]) = (p : ℤ_[p]) ^ (pa p * i) ∧
      (p : ℤ_[p]) ^ gexp p i ∣ c := by
    intro i
    set v := padicValNat p i.factorial
    have hfz : i.factorial ≠ 0 := Nat.factorial_ne_zero i
    have hv : i.factorial.factorization p = v := Nat.factorization_def _ hp.out
    set m := ordCompl[p] i.factorial
    have hm : p ^ v * m = i.factorial := by
      rw [← hv]; exact Nat.ordProj_mul_ordCompl_eq_self _ _
    have hpm : ¬ p ∣ m := Nat.not_dvd_ordCompl hp.out hfz
    have hmu : IsUnit (m : ℤ_[p]) := by
      rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
      exact (Nat.Prime.coprime_iff_not_dvd hp.out).2 hpm
    have hle : v ≤ pa p * i := by
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · simp [v]
      · have := (vfact_bound (p := p) hi).1; omega
    refine ⟨(p : ℤ_[p]) ^ gexp p i * ↑(hmu.unit⁻¹), ?_, dvd_mul_right _ _⟩
    rw [← hm]; push_cast
    have h1 : (m : ℤ_[p]) * ↑(hmu.unit⁻¹) = 1 := hmu.mul_val_inv
    have h2 : gexp p i + v = pa p * i := by unfold gexp; omega
    calc (p : ℤ_[p]) ^ gexp p i * ↑(hmu.unit⁻¹) * ((p : ℤ_[p]) ^ v * (m : ℤ_[p]))
        = (p : ℤ_[p]) ^ (gexp p i + v) * ((m : ℤ_[p]) * ↑(hmu.unit⁻¹)) := by ring
      _ = _ := by rw [h1, h2, mul_one]
  choose c hc using key
  exact ⟨c, hc⟩

/-! ### Roots of unity -/

/-- `p - 1` for `p` odd, `2` for `p = 2`. -/
def ee (p : ℕ) : ℕ := if p = 2 then 2 else p - 1

lemma ee_pos : 0 < ee p := by
  unfold ee; split_ifs
  · omega
  · have := hp.out.two_le; omega

lemma p_dvd_iff_toZMod (x : ℤ_[p]) : (p : ℤ_[p]) ∣ x ↔ PadicInt.toZMod x = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]

lemma toZMod_ne_zero_of_isUnit {u : ℤ_[p]} (hu : IsUnit u) : PadicInt.toZMod u ≠ 0 := by
  rw [ne_eq, ← p_dvd_iff_toZMod]
  intro h
  exact PadicInt.p_nonunit (isUnit_of_dvd_unit h hu)

lemma zmod2_aux : ∀ x : ZMod 2, x ≠ 0 → x - 1 = 0 := by decide

/-- The root of unity `ω ≡ u (mod p̃)` of the paper. -/
lemma exists_omega {u : ℤ_[p]} (hu : IsUnit u) :
    ∃ ω : ℤ_[p], ω ^ ee p = 1 ∧ (p : ℤ_[p]) ^ pa p ∣ u - ω := by
  by_cases h2 : p = 2
  · subst h2
    simp only [ee, pa, if_true]
    have hz := zmod2_aux
    have h1 : ∀ y : ℤ_[2], ¬ ((2 : ℕ) : ℤ_[2]) ∣ y → ((2 : ℕ) : ℤ_[2]) ∣ y - 1 := by
      intro y hy
      rw [p_dvd_iff_toZMod] at hy ⊢
      rw [map_sub, map_one]; exact hz _ hy
    obtain ⟨b, hb⟩ := h1 u (fun h => PadicInt.p_nonunit (isUnit_of_dvd_unit h hu))
    by_cases hb2 : ((2 : ℕ) : ℤ_[2]) ∣ b
    · obtain ⟨c, hc⟩ := hb2
      refine ⟨1, by norm_num, ⟨c, ?_⟩⟩
      rw [hb, hc]; ring
    · obtain ⟨c, hc⟩ := h1 b hb2
      refine ⟨-1, by norm_num, ⟨c + 1, ?_⟩⟩
      have hu' : u = 2 * b + 1 := by push_cast at hb; linear_combination hb
      have hb' : b = 2 * c + 1 := by push_cast at hc; linear_combination hc
      rw [hu', hb']; push_cast; ring
  · have hee : ee p = p - 1 := by simp [ee, h2]
    have hpa : pa p = 1 := by simp [pa, h2]
    rw [hee, hpa, pow_one]
    set F : Polynomial ℤ_[p] := Polynomial.X ^ (p - 1) - 1
    have hder : ‖Polynomial.aeval u (Polynomial.derivative F)‖ = 1 := by
      simp only [F, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
        Polynomial.derivative_one, sub_zero, map_mul, Polynomial.aeval_C, map_pow,
        Polynomial.aeval_X, norm_mul, norm_pow, Algebra.algebraMap_self, RingHom.id_apply]
      rw [PadicInt.norm_natCast_p_sub_one, (PadicInt.isUnit_iff).1 hu]; simp
    have hval : ‖Polynomial.aeval u F‖ < 1 := by
      simp only [F, map_sub, map_pow, Polynomial.aeval_X, map_one]
      rw [PadicInt.norm_lt_one_iff_dvd, p_dvd_iff_toZMod, map_sub, map_pow, map_one,
        ZMod.pow_card_sub_one_eq_one (toZMod_ne_zero_of_isUnit hu), sub_self]
    obtain ⟨z, hz, hzu, -⟩ := hensels_lemma (F := F) (a := u) (by rw [hder]; simpa using hval)
    refine ⟨z, ?_, ?_⟩
    · simp only [F, map_sub, map_pow, Polynomial.aeval_X, map_one] at hz
      exact sub_eq_zero.1 hz
    · rw [← PadicInt.norm_lt_one_iff_dvd, norm_sub_rev]; rwa [hder] at hzu

lemma pow_eq_pow_mod {ω : ℤ_[p]} (hω : ω ^ ee p = 1) (N : ℕ) : ω ^ N = ω ^ (N % ee p) := by
  conv_lhs => rw [← Nat.div_add_mod N (ee p), pow_add, pow_mul, hω, one_pow, one_mul]

/-! ### The tower step -/

/-- The tower step of the proof of Theorem `thm:padic`: for `U, V ∈ 𝒯` with `U(0)` a unit and a
residue `ζ`, there is `S ∈ 𝒯` with `U(t)^N ≡ S(t) (mod pⁿ)` whenever `N ≡ ζ (mod e)` and
`N ≡ V(t) (mod pⁿ)` (`e = p - 1`, resp. `2`). Here `S = ω^ζ ∑ᵢ cᵢ V(V-1)⋯(V-i+1) Wⁱ` with
`U = ω (1 + p̃ W)`. -/
theorem tower_step {U V : PowerSeries ℤ_[p]} (hU : InT U) (hV : InT V) (hu : IsUnit (coeff 0 U))
    (ζ : ℕ) : ∃ S, InT S ∧ ∀ (t : ℤ_[p]) (N n : ℕ), N % ee p = ζ % ee p →
      (p : ℤ_[p]) ^ n ∣ (N : ℤ_[p]) - ev V t → (p : ℤ_[p]) ^ n ∣ ev U t ^ N - ev S t := by
  obtain ⟨ω, hω, hωU⟩ := exists_omega hu
  have hωu : IsUnit ω := IsUnit.of_mul_eq_one (ω ^ (ee p - 1)) (by
    rw [← pow_succ', Nat.sub_add_cancel ee_pos, hω])
  set ω' : ℤ_[p] := ↑(hωu.unit⁻¹) with hω'def
  have hωω' : ω * ω' = 1 := hωu.mul_val_inv
  set W : PowerSeries ℤ_[p] := C ω' * U - 1 with hWdef
  have hWres : IsRes W := ((isRes_C ω').mul hU.1).sub isRes_one
  have hW : ∀ k, (p : ℤ_[p]) ^ pa p ∣ coeff k W := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have : coeff 0 W = ω' * (coeff 0 U - ω) := by
        simp only [W, map_sub, coeff_C_mul, coeff_zero_one]
        linear_combination hωω'
      rw [this]; exact dvd_mul_of_dvd_right hωU _
    · have : coeff k W = ω' * coeff k U := by
        simp only [W, map_sub, coeff_C_mul, coeff_one, if_neg (Nat.pos_iff_ne_zero.1 hk), sub_zero]
      rw [this]; exact dvd_mul_of_dvd_right (hU.dvd hk) _
  choose w hw using hW
  set W' : PowerSeries ℤ_[p] := PowerSeries.mk w with hW'def
  have hp0 : (p : ℤ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hW'res : IsRes W' := by
    rw [isRes_iff, tendsto_zero_iff_dvd]
    intro m
    filter_upwards [((tendsto_zero_iff_dvd _).1 ((isRes_iff _).1 hWres)) (pa p + m)] with k hk
    rw [hw k, pow_add] at hk
    simpa [W'] using (mul_dvd_mul_iff_left (pow_ne_zero (pa p) hp0)).1 hk
  have hWW' : W = C ((p : ℤ_[p]) ^ pa p) * W' := by
    ext k; rw [coeff_C_mul, hw k]; simp [W']
  have hevU : ∀ t, ev U t = ω * (1 + (p : ℤ_[p]) ^ pa p * ev W' t) := by
    intro t
    have h1 : ev W t = ω' * ev U t - 1 := by
      rw [hWdef, ev_sub ((isRes_C ω').mul hU.1) isRes_one, ev_mul (isRes_C ω') hU.1, ev_C]
      simpa using congrArg (fun z => ω' * ev U t - z) (ev_C 1 t)
    have h2 : ev W t = (p : ℤ_[p]) ^ pa p * ev W' t := by
      rw [hWW', ev_mul (isRes_C _) hW'res, ev_C]
    rw [← h2, h1]
    linear_combination (-(ev U t)) * hωω'
  obtain ⟨c, hc⟩ := exists_c (p := p)
  set P : ℕ → PowerSeries ℤ_[p] := fun i => (descPochhammer ℤ_[p] i).eval₂ C V with hPdef
  set F : ℕ → PowerSeries ℤ_[p] := fun i => C (c i) * (P i * W' ^ i) with hFdef
  have hFres : ∀ i, IsRes (F i) := fun i =>
    (isRes_C _).mul ((evPoly _ hV.1).1.mul (hW'res.pow i))
  have hgF : ∀ i k, (p : ℤ_[p]) ^ gexp p i ∣ coeff k (F i) := by
    intro i k; rw [hFdef]; simp only [coeff_C_mul]; exact dvd_mul_of_dvd_left (hc i).2 _
  have hevF : ∀ t i, ev (F i) t =
      c i * ((descPochhammer ℤ_[p] i).eval (ev V t) * ev W' t ^ i) := by
    intro t i
    rw [hFdef]; dsimp only
    rw [ev_mul (isRes_C _) ((evPoly _ hV.1).1.mul (hW'res.pow i)), ev_C,
      ev_mul (evPoly _ hV.1).1 (hW'res.pow i), (evPoly _ hV.1).2, ev_pow hW'res]
  refine ⟨C (ω ^ (ζ % ee p)) * sumSeries F, ?_, ?_⟩
  · refine InT.C_mul ⟨isRes_sumSeries tendsto_gexp hgF hFres, fun k hk => ?_⟩ _
    rw [ptil_cast, sumSeries, coeff_mk]
    refine pow_dvd_tsum fun i => ?_
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · have : F 0 = C (c 0) := by simp [F, P]
      rw [this, coeff_C, if_neg (by omega)]; exact dvd_zero _
    · exact (pow_dvd_pow _ (by have := (vfact_bound (p := p) hi).1; unfold gexp; omega)).trans
        (hgF i k)
  · intro t N n hN hn
    set x := ev W' t
    have hsum : ∀ y : ℤ_[p], Summable fun i =>
        c i * ((descPochhammer ℤ_[p] i).eval y * x ^ i) := fun y =>
      summable_of_dvd tendsto_gexp fun i => dvd_mul_of_dvd_left (hc i).2 _
    have hS : ev (C (ω ^ (ζ % ee p)) * sumSeries F) t =
        ω ^ (ζ % ee p) * ∑' i, c i * ((descPochhammer ℤ_[p] i).eval (ev V t) * x ^ i) := by
      rw [ev_mul (isRes_C _) (isRes_sumSeries tendsto_gexp hgF hFres), ev_C,
        ev_sumSeries tendsto_gexp hgF hFres]
      simp only [hevF]; rfl
    have hUN : ev U t ^ N =
        ω ^ (ζ % ee p) * ∑' i, c i * ((descPochhammer ℤ_[p] i).eval (N : ℤ_[p]) * x ^ i) := by
      rw [hevU, mul_pow, pow_eq_pow_mod hω, hN]
      congr 1
      rw [tsum_eq_sum (s := Finset.range (N + 1)) (fun i hi => by
        rw [descPochhammer_eval_eq_descFactorial,
          Nat.descFactorial_eq_zero_iff_lt.2 (by simpa using hi)]; simp)]
      rw [add_comm, add_pow]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
      push_cast
      have := (hc i).1
      calc ((p : ℤ_[p]) ^ pa p * x) ^ i * 1 ^ (N - i) * (N.choose i : ℤ_[p])
          = (p : ℤ_[p]) ^ (pa p * i) * (N.choose i : ℤ_[p]) * x ^ i := by ring
        _ = _ := by rw [← this]; ring
    rw [hS, hUN, ← mul_sub, ← (hsum _).tsum_sub (hsum _)]
    refine dvd_mul_of_dvd_right (pow_dvd_tsum fun i => ?_) _
    rw [← mul_sub, ← sub_mul]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (hn.trans (Polynomial.sub_dvd_eval_sub _ _ _)) _) _

end SPrimes.Padic

#print axioms SPrimes.Padic.exists_c
#print axioms SPrimes.Padic.exists_omega
#print axioms SPrimes.Padic.tower_step
