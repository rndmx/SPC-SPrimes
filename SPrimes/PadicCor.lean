import SPrimes.PadicThm

/-!
# Corollary `cor:padic`(b): `\hat f(μ)_p = S((μ_p - ρ)/D)` for `μ ≡ ρ (mod D)`
-/

namespace SPrimes.Padic

open SPCL PowerSeries Filter Topology

variable {p : ℕ} [hp : Fact p.Prime]

lemma D_pos : 0 < D p := by
  unfold D
  have := period_pos (m := p - 1) (by have := hp.out.two_le; omega)
  have : 0 < ptil p := by unfold ptil; split_ifs <;> [omega; exact hp.out.pos]
  positivity

/-- `D` as an element of `I`. -/
def DP (p : ℕ) [Fact p.Prime] : ℕ+ := ⟨D p, D_pos⟩

/-- `D = p^v d` with `d` a unit of `ℤ_[p]`. -/
lemma D_split : ∃ v : ℕ, ∃ d : ℕ, D p = p ^ v * d ∧ IsUnit (d : ℤ_[p]) := by
  refine ⟨(D p).factorization p, ordCompl[p] (D p), (Nat.ordProj_mul_ordCompl_eq_self _ _).symm, ?_⟩
  rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
  exact (Nat.Prime.coprime_iff_not_dvd hp.out).2 (Nat.not_dvd_ordCompl hp.out D_pos.ne')

lemma cast_rep_of_dvd (μ : Zhat) (M : ℕ+) (T : ℕ) {d : ℕ+} (h : (d : ℕ) ∣ M) :
    (((rep μ M T : ℕ+) : ℕ) : ZMod d) = μ.1 d := by
  rw [← μ.compat h, ← rep_cast μ M T, map_natCast]

/-- The quotient `(μ_p - ρ)/D` exists in `ℤ_[p]` when `μ ≡ ρ (mod D)` (it is unique since `D ≠ 0`). -/
theorem exists_quot (μ : Zhat) (ρ : ℕ) (hμ : μ.1 (DP p) = (ρ : ZMod (DP p))) :
    ∃ τ : ℤ_[p], ((D p : ℕ) : ℤ_[p]) * τ = pcomp p μ - ρ := by
  obtain ⟨v, d, hD, hd⟩ := D_split (p := p)
  have hdv : (p ^ v : ℕ) ∣ D p := ⟨d, hD⟩
  have : (p : ℤ_[p]) ^ v ∣ pcomp p (μ - (ρ : Zhat)) := by
    rw [pow_dvd_pcomp_iff]
    have h1 := μ.compat (d := ppow p v) (m := DP p) hdv
    rw [hμ, map_natCast] at h1
    simp only [AddSubgroupClass.coe_sub, Pi.sub_apply, Zhat.natCast_apply]
    rw [← h1, sub_self]
  rw [map_sub, map_natCast] at this
  obtain ⟨y, hy⟩ := this
  refine ⟨↑(hd.unit⁻¹) * y, ?_⟩
  rw [hD, hy]; push_cast
  have := hd.mul_val_inv
  linear_combination ((p : ℤ_[p]) ^ v * y) * this

/-- Corollary `cor:padic`(b): for `μ ∈ Ẑ` with `μ ≡ ρ (mod D)` and `τ = (μ_p - ρ)/D`,
`\hat f(μ)_p = S(τ)`. -/
theorem cor_padic_b {f : ℕ+ → ℕ+} (hf : IsNatural f) (ρ : ℕ) {S : PowerSeries ℤ_[p]} (hS : InT S)
    (hSc : PadicCong p (fun n => (f n : ℕ)) ρ S) (μ : Zhat) (hμ : μ.1 (DP p) = (ρ : ZMod (DP p)))
    (τ : ℤ_[p]) (hτ : ((D p : ℕ) : ℤ_[p]) * τ = pcomp p μ - ρ) :
    pcomp p (fhat hf μ) = ev S τ := by
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_pow_dvd fun k => ?_
  obtain ⟨v, d, hD, hd⟩ := D_split (p := p)
  set M : ℕ+ := DP p * perP (ppow p k) * ppow p (k + v) with hM
  set T := iota p + iota (p ^ k) + k + ρ
  have hDM : ((DP p : ℕ+) : ℕ) ∣ (M : ℕ) := by
    rw [hM, PNat.mul_coe, PNat.mul_coe, mul_assoc]; exact dvd_mul_right _ _
  have hPM : ((perP (ppow p k) : ℕ+) : ℕ) ∣ (M : ℕ) := by
    rw [hM, PNat.mul_coe, PNat.mul_coe]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hpM : ((ppow p (k + v) : ℕ+) : ℕ) ∣ (M : ℕ) := by
    rw [hM, PNat.mul_coe]; exact dvd_mul_left _ _
  have hnT : T < (rep μ M T : ℕ) := lt_rep _ _ _
  have hc1 := cast_rep_of_dvd μ M T hDM
  have hc2 := cast_rep_of_dvd μ M T hPM
  have hc3 := cast_rep_of_dvd μ M T hpM
  generalize rep μ M T = n at hnT hc1 hc2 hc3
  -- `n = ρ + D t`
  have h1 := hc1
  rw [hμ, natCast_eq_iff_modEq] at h1
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' (by omega)).1 h1.symm
  have hn : (n : ℕ) = ρ + D p * t := by
    have : ((DP p : ℕ+) : ℕ) = D p := rfl
    rw [this] at ht; omega
  have hι : iota p ≤ (n : ℕ) := by omega
  -- `\hat f(μ)_p ≡ f(n) (mod p^k)`
  have hA : (p : ℤ_[p]) ^ k ∣ pcomp p (fhat hf μ) - ((f n : ℕ) : ℤ_[p]) := by
    have hk : iota (p ^ k) ≤ (n : ℕ) := by omega
    have hs := fhat_spec hf μ (ppow p k) n (by rw [ppow_coe]; exact hk) hc2
    have := (pow_dvd_pcomp_iff p (fhat hf μ - ((f n : ℕ) : Zhat)) k).2 (by
      simp only [AddSubgroupClass.coe_sub, Pi.sub_apply, Zhat.natCast_apply]
      rw [hs, sub_self])
    simpa using this
  -- `f(n) ≡ S(t) (mod p^k)`
  have hB : (p : ℤ_[p]) ^ k ∣ ((f n : ℕ) : ℤ_[p]) - ev S t :=
    (pow_dvd_pow _ (by omega)).trans (hSc t n hn hι)
  -- `S(t) ≡ S(τ) (mod p^k)`
  have hC : (p : ℤ_[p]) ^ k ∣ ev S t - ev S τ := by
    have hnμ : (p : ℤ_[p]) ^ (k + v) ∣ ((n : ℕ) : ℤ_[p]) - pcomp p μ := by
      have := (pow_dvd_pcomp_iff p (((n : ℕ) : Zhat) - μ) (k + v)).2 (by
        simp only [AddSubgroupClass.coe_sub, Pi.sub_apply, Zhat.natCast_apply]
        rw [hc3, sub_self])
      simpa using this
    have hDt : ((D p : ℕ) : ℤ_[p]) * ((t : ℤ_[p]) - τ) = ((n : ℕ) : ℤ_[p]) - pcomp p μ := by
      rw [mul_sub, hτ, hn]; push_cast; ring
    rw [← hDt, hD, pow_add] at hnμ; push_cast at hnμ
    rw [mul_assoc] at hnμ
    have hp0 : (p : ℤ_[p]) ^ v ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
    have h2 : (p : ℤ_[p]) ^ k ∣ (d : ℤ_[p]) * ((t : ℤ_[p]) - τ) :=
      (mul_dvd_mul_iff_left hp0).1 (by rw [mul_comm ((p : ℤ_[p]) ^ k)] at hnμ; exact hnμ)
    have h3 := hd.dvd_mul_left.1 h2
    rw [pow_dvd_iff_norm] at h3 ⊢
    exact (norm_ev_sub_ev_le hS.1 _ _).trans h3
  have := dvd_add (dvd_add hA hB) hC
  convert this using 1; ring

/-- For `ρ ∈ {1,…,D}` and `n ≥ 1`, `n ≡ ρ (mod D)` iff `n = ρ + D t` for some integer `t ≥ 0`. -/
lemma exists_t_of_modEq {ρ n : ℕ} (hρD : ρ ≤ D p) (hn1 : 1 ≤ n) (h : n ≡ ρ [MOD D p]) :
    ∃ t, n = ρ + D p * t := by
  have hD := D_pos (p := p)
  have hρn : ρ ≤ n := by
    by_contra hlt
    have h1 : n % D p = n := Nat.mod_eq_of_lt (by omega)
    have h2 : ρ % D p = if ρ = D p then 0 else ρ := by
      split_ifs with he
      · rw [he, Nat.mod_self]
      · exact Nat.mod_eq_of_lt (by omega)
    have : n % D p = ρ % D p := h
    rw [h1, h2] at this; split_ifs at this <;> omega
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hρn).1 h.symm
  exact ⟨t, by omega⟩

/-- Corollary `cor:padic`(a), case `S = 0`, with the paper's hypothesis `n ≡ ρ (mod D)`. -/
theorem cor_padic_a_zero' {f : ℕ+ → ℕ+} (ρ : ℕ) (hρD : ρ ≤ D p) {S : PowerSeries ℤ_[p]}
    (hSc : PadicCong p (fun n => (f n : ℕ)) ρ S) (h0 : S = 0) (n : ℕ+)
    (hι : iota p ≤ n) (hnρ : (n : ℕ) ≡ ρ [MOD D p]) : p ^ (n : ℕ) ∣ (f n : ℕ) := by
  obtain ⟨t, ht⟩ := exists_t_of_modEq hρD n.pos hnρ
  exact cor_padic_a_zero ρ hSc h0 t n ht hι

end SPrimes.Padic

#print axioms SPrimes.Padic.exists_quot
#print axioms SPrimes.Padic.cor_padic_b
#print axioms SPrimes.Padic.cor_padic_a_zero'
