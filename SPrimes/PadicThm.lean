import SPrimes.PadicTower
import SPrimes.InfinityBoundary

/-!
# Theorem `thm:padic` and Corollary `cor:padic` (Section 10, `p`-adic expansions)

`D = p̃ Π(p-1)`. For a natural function `f` and `ρ ∈ {1,…,D}` there is a unique `S ∈ 𝒯` with
`f(ρ + D t) ≡ S(t) (mod p^{ρ + D t})` for every integer `t ≥ 0` with `ρ + D t ≥ ι(p)`.
-/

namespace SPrimes.Padic

open SPCL PowerSeries Filter Topology

variable {p : ℕ} [hp : Fact p.Prime]

/-- `D = p̃ Π(p-1)`. -/
def D (p : ℕ) : ℕ := ptil p * period (p - 1)

/-- The congruence of Theorem `thm:padic` for a function `g`, the class `ρ` and the series `S`. -/
def PadicCong (p : ℕ) [Fact p.Prime] (g : ℕ+ → ℕ) (ρ : ℕ) (S : PowerSeries ℤ_[p]) : Prop :=
  ∀ (t : ℕ) (n : ℕ+), (n : ℕ) = ρ + D p * t → iota p ≤ n →
    (p : ℤ_[p]) ^ (n : ℕ) ∣ ((g n : ℕ) : ℤ_[p]) - ev S t

lemma ptil_dvd_D : ((ptil p : ℕ) : ℤ_[p]) ∣ ((D p : ℕ) : ℤ_[p]) := by
  unfold D; push_cast; exact dvd_mul_right _ _

lemma iota_ee_le : iota (ee p) ≤ iota p := by
  unfold ee; split_ifs with h
  · subst h; rfl
  · rw [iota_prime_eq hp.out]; exact le_max_right _ _

lemma period_ee_dvd_D : period (ee p) ∣ D p := by
  unfold ee D ptil; split_ifs with h
  · subst h
    rw [period_dvd_iff (by norm_num)]
    intro j
    cases j with
    | zero => show 2 ∣ 4 * period (2 - 1); exact dvd_mul_of_dvd_left (by norm_num) _
    | succ j => rw [lamIt_succ', carmichael_2, lamIt_one]; exact one_dvd _
  · exact dvd_mul_left _ _

lemma cast_val_pos (n : ℕ+) : 1 ≤ (n : ℕ) := n.pos

/-- Existence in Theorem `thm:padic`, by induction on an expression. -/
theorem padic_exists_expr (ρ : ℕ) (e : Expr) : ∃ S, InT S ∧ PadicCong p e.val ρ S := by
  have hp0 : (p : ℤ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  induction e with
  | var =>
    refine ⟨C (ρ : ℤ_[p]) + C ((D p : ℕ) : ℤ_[p]) * X, (inT_C _).add
      ⟨(isRes_C _).mul isRes_X, fun i _ => by rw [coeff_C_mul]; exact dvd_mul_of_dvd_left ptil_dvd_D _⟩,
      fun t n hn _ => ?_⟩
    rw [ev_add (isRes_C _) ((isRes_C _).mul isRes_X), ev_C, ev_mul (isRes_C _) isRes_X, ev_C, ev_X]
    simp only [Expr.val_var, hn]; push_cast; simp
  | const a =>
    exact ⟨C ((a : ℕ) : ℤ_[p]), inT_C _, fun t n _ _ => by rw [ev_C]; simp⟩
  | add y z hy hz =>
    obtain ⟨U, hU, hUc⟩ := hy; obtain ⟨V, hV, hVc⟩ := hz
    refine ⟨U + V, hU.add hV, fun t n hn hι => ?_⟩
    rw [ev_add hU.1 hV.1, Expr.val_add]; push_cast
    have := dvd_add (hUc t n hn hι) (hVc t n hn hι)
    convert this using 1; ring
  | mul y z hy hz =>
    obtain ⟨U, hU, hUc⟩ := hy; obtain ⟨V, hV, hVc⟩ := hz
    refine ⟨U * V, hU.mul hV, fun t n hn hι => ?_⟩
    rw [ev_mul hU.1 hV.1, Expr.val_mul]; push_cast
    have := dvd_add (dvd_mul_of_dvd_right (hVc t n hn hι) ((y.val n : ℕ) : ℤ_[p]))
      (dvd_mul_of_dvd_right (hUc t n hn hι) (ev V t))
    convert this using 1; ring
  | pow y z hy hz =>
    obtain ⟨U, hU, hUc⟩ := hy; obtain ⟨V, hV, hVc⟩ := hz
    -- `y(n)^N ≡ U(t)^N`
    have hYU : ∀ t (n : ℕ+) (N : ℕ), (n : ℕ) = ρ + D p * t → iota p ≤ n →
        (p : ℤ_[p]) ^ (n : ℕ) ∣ ((y.val n : ℕ) : ℤ_[p]) ^ N - ev U t ^ N :=
      fun t n N hn hι => (hUc t n hn hι).trans (sub_dvd_pow_sub_pow _ _ _)
    by_cases hc : z.IsConst
    · -- constant exponent
      obtain ⟨c, hc⟩ := hc
      refine ⟨U ^ (c : ℕ), hU.pow _, fun t n hn hι => ?_⟩
      rw [ev_pow hU.1, Expr.val_pow]; push_cast
      have : z.val n = c := by simp [Expr.val, hc]
      rw [this]; exact hYU t n c hn hι
    by_cases hu : IsUnit (coeff 0 U)
    swap
    · -- `p ∣ U(0)`: `S = 0`
      refine ⟨C 0, inT_C 0, fun t n hn hι => ?_⟩
      rw [ev_C, sub_zero, Expr.val_pow]; push_cast
      have hpU : (p : ℤ_[p]) ∣ coeff 0 U := by
        rw [← PadicInt.norm_lt_one_iff_dvd]; exact PadicInt.not_isUnit_iff.1 hu
      have h1 : (p : ℤ_[p]) ∣ ((y.val n : ℕ) : ℤ_[p]) := by
        have a1 := (dvd_pow_self (p : ℤ_[p]) (Nat.pos_iff_ne_zero.1 n.pos)).trans (hUc t n hn hι)
        have a2 := (dvd_pow_self (p : ℤ_[p]) (by have := one_le_pa p; omega)).trans
          (hU.dvd_ev_sub (t : ℤ_[p]))
        have := dvd_add a1 (dvd_add a2 hpU)
        convert this using 1; ring
      exact (pow_dvd_pow _ (Expr.le_val z hc n)).trans (pow_dvd_pow_of_dvd h1 _)
    -- the tower case
    by_cases hex : ∃ (t₀ : ℕ) (n₀ : ℕ+), (n₀ : ℕ) = ρ + D p * t₀ ∧ iota p ≤ n₀
    swap
    · exact ⟨C 0, inT_C 0, fun t n hn hι => absurd ⟨t, n, hn, hι⟩ hex⟩
    obtain ⟨t₀, n₀, hn₀, hι₀⟩ := hex
    obtain ⟨S, hS, hSc⟩ := tower_step hU hV hu (z.val n₀)
    refine ⟨S, hS, fun t n hn hι => ?_⟩
    have hmod : z.val n % ee p = z.val n₀ % ee p := by
      have hP := period_ee_dvd_D (p := p)
      refine thm_index (Expr.isNatural_eval z) ee_pos (iota_ee_le.trans hι) (iota_ee_le.trans hι₀) ?_
      rw [hn, hn₀]
      exact ((Nat.ModEq.refl ρ).add (Nat.modEq_zero_iff_dvd.2 (dvd_mul_of_dvd_left hP t))).trans
        ((Nat.ModEq.refl ρ).add (Nat.modEq_zero_iff_dvd.2 (dvd_mul_of_dvd_left hP t₀))).symm
    have h2 := hSc (t : ℤ_[p]) (z.val n) n hmod (hVc t n hn hι)
    rw [Expr.val_pow]; push_cast
    have := dvd_add (hYU t n (z.val n) hn hι) h2
    convert this using 1; ring

/-- Theorem `thm:padic`, existence. -/
theorem thm_padic_exists {f : ℕ+ → ℕ+} (hf : IsNatural f) (ρ : ℕ) :
    ∃ S, InT S ∧ PadicCong p (fun n => (f n : ℕ)) ρ S := by
  obtain ⟨e, rfl⟩ := Expr.exists_expr hf
  exact padic_exists_expr ρ e

lemma eq_zero_of_forall_pow_dvd {y : ℤ_[p]} (h : ∀ m : ℕ, (p : ℤ_[p]) ^ m ∣ y) : y = 0 := by
  have : Tendsto (fun _ : ℕ => y) atTop (𝓝 0) :=
    (tendsto_zero_iff_dvd _).2 fun m => Eventually.of_forall fun _ => h m
  exact tendsto_nhds_unique tendsto_const_nhds this

/-- Theorem `thm:padic`, uniqueness (the paper uses Strassmann's theorem; we use the special case
`eq_zero_of_ev_eq_zero`). -/
theorem thm_padic_unique (g : ℕ+ → ℕ) (ρ : ℕ) (hρ : 1 ≤ ρ) {S S' : PowerSeries ℤ_[p]} (hS : InT S)
    (hS' : InT S') (h : PadicCong p g ρ S) (h' : PadicCong p g ρ S') : S = S' := by
  have hH : IsRes (S - S') := hS.1.sub hS'.1
  rw [← sub_eq_zero]
  refine eq_zero_of_ev_eq_zero hH fun x => eq_zero_of_forall_pow_dvd fun m => ?_
  -- an integer `t` close to `x` and large
  have hx := PadicInt.appr_spec m x
  rw [Ideal.mem_span_singleton] at hx
  set t : ℕ := x.appr m + p ^ m * (iota p + m) with ht
  have hDpos : 1 ≤ D p := by
    unfold D; have := period_pos (m := p - 1) (by have := hp.out.two_le; omega)
    have : 1 ≤ ptil p := by unfold ptil; split_ifs <;> [omega; exact hp.out.one_lt.le]
    exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have htm : iota p + m ≤ t := by
    have : iota p + m ≤ p ^ m * (iota p + m) :=
      Nat.le_mul_of_pos_left _ (pow_pos hp.out.pos m)
    omega
  have hDt : t ≤ D p * t := Nat.le_mul_of_pos_left _ hDpos
  set n : ℕ+ := ⟨ρ + D p * t, by omega⟩
  have hn : (n : ℕ) = ρ + D p * t := rfl
  have hι : iota p ≤ n := by rw [hn]; omega
  have hmn : m ≤ (n : ℕ) := by rw [hn]; omega
  have h1 : (p : ℤ_[p]) ^ m ∣ ev (S - S') x - ev (S - S') t := by
    rw [pow_dvd_iff_norm]
    refine (norm_ev_sub_ev_le hH x t).trans ((pow_dvd_iff_norm _ _).1 ?_)
    have : x - (t : ℤ_[p]) = (x - (x.appr m : ℤ_[p])) - (p : ℤ_[p]) ^ m * ((iota p + m : ℕ) : ℤ_[p]) := by
      rw [ht]; push_cast; ring
    rw [this]; exact dvd_sub hx (dvd_mul_right _ _)
  have h2 := (pow_dvd_pow _ hmn).trans (h t n hn hι)
  have h3 := (pow_dvd_pow _ hmn).trans (h' t n hn hι)
  simp only [ev_sub hS.1 hS'.1] at h1 ⊢
  have := dvd_add h1 (dvd_sub h3 h2)
  convert this using 1; ring

/-- Theorem `thm:padic`: existence and uniqueness of `S ∈ 𝒯` for `ρ ∈ {1, …, D}`. -/
theorem thm_padic {f : ℕ+ → ℕ+} (hf : IsNatural f) (ρ : ℕ) (hρ : 1 ≤ ρ) (_hρD : ρ ≤ D p) :
    ∃! S : PowerSeries ℤ_[p], InT S ∧ PadicCong p (fun n => (f n : ℕ)) ρ S := by
  obtain ⟨S, hS, hSc⟩ := thm_padic_exists (p := p) hf ρ
  exact ⟨S, ⟨hS, hSc⟩, fun S' ⟨hS', hS'c⟩ => thm_padic_unique _ ρ hρ hS' hS hS'c hSc⟩

/-! ### Corollary `cor:padic` (a) -/

lemma natCast_pow_dvd_iff (a k : ℕ) : (p : ℤ_[p]) ^ k ∣ (a : ℤ_[p]) ↔ p ^ k ∣ a := by
  have := PadicInt.pow_p_dvd_int_iff (p := p) k (a : ℤ)
  push_cast at this; rw [this]; exact_mod_cast Int.natCast_dvd_natCast

/-- Corollary `cor:padic`(a), case `S = 0`: `v_p(f(n)) ≥ n` for `n ≥ ι(p)`, `n ≡ ρ (mod D)`. -/
theorem cor_padic_a_zero {f : ℕ+ → ℕ+} (ρ : ℕ) {S : PowerSeries ℤ_[p]}
    (hSc : PadicCong p (fun n => (f n : ℕ)) ρ S) (h0 : S = 0) (t : ℕ) (n : ℕ+)
    (hn : (n : ℕ) = ρ + D p * t) (hι : iota p ≤ n) : p ^ (n : ℕ) ∣ (f n : ℕ) := by
  have := hSc t n hn hι
  rw [h0, show ev (0 : PowerSeries ℤ_[p]) (t : ℤ_[p]) = 0 by simpa using ev_C (p := p) 0 t,
    sub_zero] at this
  exact (natCast_pow_dvd_iff _ _).1 this

/-- Corollary `cor:padic`(a), case `S ≠ 0`: `v_p(f(ρ+Dt)) = v_p(S(t))` as soon as one side is `< n`.
Stated as: for every `k ≤ n`, `p^k ∣ f(n) ↔ p^k ∣ S(t)` (equivalent formulation; `v_p(0) = ∞`). -/
theorem cor_padic_a {f : ℕ+ → ℕ+} (ρ : ℕ) {S : PowerSeries ℤ_[p]}
    (hSc : PadicCong p (fun n => (f n : ℕ)) ρ S) (t : ℕ) (n : ℕ+)
    (hn : (n : ℕ) = ρ + D p * t) (hι : iota p ≤ n) (k : ℕ) (hk : k ≤ n) :
    p ^ k ∣ (f n : ℕ) ↔ (p : ℤ_[p]) ^ k ∣ ev S t := by
  have h := (pow_dvd_pow _ hk).trans (hSc t n hn hι)
  rw [← natCast_pow_dvd_iff]
  constructor
  · intro h1; have := dvd_sub h1 h; simpa using this
  · intro h1; have := dvd_add h h1; simpa using this

/-- Corollary `cor:padic`(a), valuation form: if `v_p(f(n)) < n`, then `S(t) ≠ 0` and
`v_p(S(t)) = v_p(f(n))`; if `S(t) ≠ 0` and `v_p(S(t)) < n`, then `v_p(f(n)) = v_p(S(t))`. -/
theorem cor_padic_a_val {f : ℕ+ → ℕ+} (ρ : ℕ) {S : PowerSeries ℤ_[p]}
    (hSc : PadicCong p (fun n => (f n : ℕ)) ρ S) (t : ℕ) (n : ℕ+)
    (hn : (n : ℕ) = ρ + D p * t) (hι : iota p ≤ n) :
    (padicValNat p (f n : ℕ) < n → ev S t ≠ 0 ∧ (ev S t).valuation = padicValNat p (f n : ℕ)) ∧
    (ev S t ≠ 0 → (ev S t).valuation < n → padicValNat p (f n : ℕ) = (ev S t).valuation) := by
  have hf0 : (f n : ℕ) ≠ 0 := (f n).ne_zero
  have key := cor_padic_a ρ hSc t n hn hι
  have hdvdS : ∀ k, (ev S t ≠ 0) → ((p : ℤ_[p]) ^ k ∣ ev S t ↔ k ≤ (ev S t).valuation) :=
    fun k h0 => by
      rw [pow_dvd_iff_norm, PadicInt.norm_le_pow_iff_le_valuation _ h0]
  have hdvdf : ∀ k, (p ^ k ∣ (f n : ℕ) ↔ k ≤ padicValNat p (f n : ℕ)) :=
    fun k => padicValNat_dvd_iff_le hf0
  constructor
  · intro hlt
    set v := padicValNat p (f n : ℕ)
    have hS0 : ev S t ≠ 0 := by
      intro h0
      have := (key (v + 1) hlt).2 (by rw [h0]; exact dvd_zero _)
      rw [hdvdf] at this; omega
    refine ⟨hS0, le_antisymm ?_ ?_⟩
    · by_contra hc; push Not at hc
      have := (key (v + 1) hlt).2 ((hdvdS _ hS0).2 (by omega))
      rw [hdvdf] at this; omega
    · exact (hdvdS _ hS0).1 ((key v hlt.le).1 ((hdvdf v).2 le_rfl))
  · intro hS0 hlt
    set w := (ev S t).valuation
    refine le_antisymm ?_ ?_
    · by_contra hc; push Not at hc
      have := (key (w + 1) hlt).1 ((hdvdf _).2 (by omega))
      rw [hdvdS _ hS0] at this; omega
    · exact (hdvdf w).1 ((key w hlt.le).2 ((hdvdS w hS0).2 le_rfl))

end SPrimes.Padic

#print axioms SPrimes.Padic.thm_padic_exists
#print axioms SPrimes.Padic.thm_padic_unique
#print axioms SPrimes.Padic.thm_padic
#print axioms SPrimes.Padic.cor_padic_a_zero
#print axioms SPrimes.Padic.cor_padic_a
#print axioms SPrimes.Padic.cor_padic_a_val
