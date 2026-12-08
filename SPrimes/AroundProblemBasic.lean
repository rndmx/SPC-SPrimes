import SPrimes.RigidFamilies
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Around Problem 1: rigid maps and the `r`-adic limit `ω` (paper v44, Remark 2.3 and Section 13)

* `IsRigidMap`: Definition 2.2 applied verbatim to a map `f : ℕ+ → ℕ` with `f(n) → ∞`
  (Remark `rem:rigmap`).
* `infinite_composite_of_not_rigidMap`: Proposition 2.4(a) for such maps.
* `isRigid_iff_isRigidMap`: for a non-constant natural function both notions agree.
* `IsOmega r b ω`: `b ^ (r ^ n) ≡ ω (mod r ^ (n+1))` in `ℤ_[r]` for every `n`;
  `omega r b` is the (unique) such element: the limit of `b ^ (r ^ n)` in `ℤ_[r]`.
  Its description in the paper (`0` if `r ∣ b`, `1` if `r = 2` and `b` odd, the Teichmüller
  representative of `b` if `r` is odd and `r ∤ b`) is `omega_eq_zero`, `omega_two_odd`,
  `omega_pow_sub_one`, `omega_sub_mem`, `eq_omega_of_pow_eq_self`.
-/

namespace SPrimes

open Filter Polynomial

/-! ### Rigid maps (Remark rem:rigmap) -/

/-- Definition 2.2 applied to a map `f : I → ℕ` with `f(n) → ∞` (Remark `rem:rigmap`). -/
def IsRigidMap (f : ℕ+ → ℕ) : Prop :=
  Tendsto f atTop atTop ∧ ∀ p : ℕ, p.Prime → {n : ℕ+ | p ∣ f n}.Finite

/-- Proposition 2.4(a) for maps with `f(n) → ∞` (Remark `rem:rigmap`): if a prime divides
infinitely many values, infinitely many values are composite. -/
theorem infinite_composite_of_not_rigidMap {f : ℕ+ → ℕ} (hf : Tendsto f atTop atTop)
    (hnr : ¬ IsRigidMap f) : {n : ℕ+ | 1 < f n ∧ ¬ (f n).Prime}.Infinite := by
  have : ¬ ∀ p : ℕ, p.Prime → {n : ℕ+ | p ∣ f n}.Finite := fun h => hnr ⟨hf, h⟩
  push Not at this
  obtain ⟨p, hp, hinf⟩ := this
  have hfin : {n : ℕ+ | f n ≤ p}.Finite := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_atTop.mp hf (p + 1))
    apply (Set.finite_Iio N).subset
    intro n hn
    by_contra h
    simp only [Set.mem_Iio, not_lt] at h
    have := hN n h
    simp only [Set.mem_setOf_eq] at hn
    omega
  refine (hinf.sdiff hfin).mono ?_
  rintro n ⟨hdvd, hgt⟩
  simp only [Set.mem_setOf_eq, not_le] at hdvd hgt ⊢
  refine ⟨by have := hp.two_le; omega, fun hprime => ?_⟩
  rcases hprime.eq_one_or_self_of_dvd p hdvd with h | h
  · exact hp.ne_one h
  · omega

/-- For a non-constant natural function, rigidity (Definition 2.2) is rigidity of the map. -/
theorem isRigid_iff_isRigidMap {f : ℕ+ → ℕ+} (hf : SPCL.IsNatural f) (hnc : ¬ ∃ c, ∀ n, f n = c) :
    IsRigid f ↔ IsRigidMap (fun n => (f n : ℕ)) := by
  have hsm := hf.strictMono_of_not_const hnc
  have ht : Tendsto (fun n => (f n : ℕ)) atTop atTop := by
    apply tendsto_atTop_mono (fun (n : ℕ+) => (show (n : ℕ) ≤ f n from hsm.le_pnat n))
    apply tendsto_atTop.mpr; intro b
    exact eventually_atTop.mpr ⟨⟨b + 1, by omega⟩, fun n hn => by
      have : b + 1 ≤ (n : ℕ) := hn; omega⟩
  exact ⟨fun h => ⟨ht, h.2.2⟩, fun h => ⟨hf, hnc, h.2⟩⟩

/-- A set of `n ∈ ℕ+` containing an arithmetic progression is infinite. -/
lemma infinite_of_progression {S : Set ℕ+} {N : ℕ+} {T : ℕ} (hT : 0 < T)
    (h : ∀ k : ℕ, (⟨N + k * T, by have := N.pos; omega⟩ : ℕ+) ∈ S) : S.Infinite := by
  let g : ℕ → ℕ+ := fun k => ⟨N + k * T, by have := N.pos; omega⟩
  have hg : Function.Injective g := by
    intro a b hab
    have : (N : ℕ) + a * T = N + b * T := congrArg PNat.val hab
    exact Nat.eq_of_mul_eq_mul_right hT (by omega)
  exact Set.infinite_of_injective_forall_mem hg h

/-! ### p-adic preliminaries -/

variable {r : ℕ} [hr : Fact r.Prime]

lemma padic_eq_zero_of_dvd_all {x : ℤ_[r]} (h : ∀ n : ℕ, (r : ℤ_[r]) ^ n ∣ x) : x = 0 := by
  by_contra hx
  have := (PadicInt.mem_span_pow_iff_le_valuation x hx (x.valuation + 1)).mp
    (Ideal.mem_span_singleton.mpr (h _))
  omega

lemma padic_eq_of_dvd_all {x y : ℤ_[r]} (h : ∀ n : ℕ, (r : ℤ_[r]) ^ (n + 1) ∣ x - y) : x = y := by
  refine sub_eq_zero.mp (padic_eq_zero_of_dvd_all fun n => ?_)
  exact (pow_dvd_pow _ (Nat.le_succ n)).trans (h n)

lemma padic_dvd_iff_norm (x : ℤ_[r]) (n : ℕ) :
    (r : ℤ_[r]) ^ n ∣ x ↔ ‖x‖ ≤ (r : ℝ) ^ (-(n : ℤ)) := by
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]

/-- Fermat in `ℤ_[r]`: `r ∣ b ^ r - b`. -/
lemma r_dvd_pow_sub (b : ℤ) : (r : ℤ_[r]) ∣ (b : ℤ_[r]) ^ r - b := by
  have h : ((b ^ r - b : ℤ) : ZMod r) = 0 := by push_cast; rw [ZMod.pow_card, sub_self]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  have := map_dvd (Int.castRingHom ℤ_[r]) h
  simpa using this

/-- The integer congruence `b ^ (r ^ (n+1)) ≡ b ^ (r ^ n) (mod r ^ (n+1))`. -/
lemma pow_succ_sub_dvd (b : ℤ) (n : ℕ) :
    (r : ℤ_[r]) ^ (n + 1) ∣ (b : ℤ_[r]) ^ r ^ (n + 1) - (b : ℤ_[r]) ^ r ^ n := by
  have := dvd_sub_pow_of_dvd_sub (p := r) (r_dvd_pow_sub (r := r) b) n
  rwa [← pow_mul, ← pow_succ'] at this

lemma pow_sub_dvd_of_le (b : ℤ) {n m : ℕ} (hnm : n ≤ m) :
    (r : ℤ_[r]) ^ (n + 1) ∣ (b : ℤ_[r]) ^ r ^ m - (b : ℤ_[r]) ^ r ^ n := by
  induction m, hnm using Nat.le_induction with
  | base => simp
  | succ m hnm ih =>
    have h1 := (pow_dvd_pow (r : ℤ_[r]) (by omega : n + 1 ≤ m + 1)).trans (pow_succ_sub_dvd b m)
    have := dvd_add h1 ih
    rwa [sub_add_sub_cancel] at this

/-! ### The r-adic limit ω -/

/-- `ω` satisfies `b ^ (r ^ n) ≡ ω (mod r ^ (n+1))` in `ℤ_[r]` for every `n ∈ ℕ`. -/
def IsOmega (r : ℕ) [Fact r.Prime] (b : ℤ) (ω : ℤ_[r]) : Prop :=
  ∀ n : ℕ, (r : ℤ_[r]) ^ (n + 1) ∣ (b : ℤ_[r]) ^ r ^ n - ω

theorem isOmega_unique {b : ℤ} {ω ω' : ℤ_[r]} (h : IsOmega r b ω) (h' : IsOmega r b ω') :
    ω = ω' := by
  refine padic_eq_of_dvd_all fun n => ?_
  have := dvd_sub (h' n) (h n)
  rwa [sub_sub_sub_cancel_left] at this

/-- Existence of the limit of `b ^ (r ^ n)` in `ℤ_[r]`. -/
theorem exists_isOmega (b : ℤ) : ∃ ω : ℤ_[r], IsOmega r b ω := by
  set u : ℕ → ℤ_[r] := fun n => (b : ℤ_[r]) ^ r ^ n with hu
  have hr1 : (1 : ℝ) < r := by exact_mod_cast hr.out.one_lt
  have hr0 : (0 : ℝ) < r := by linarith
  have hbound : ∀ n, dist (u n) (u (n + 1)) ≤ 1 * ((r : ℝ)⁻¹) ^ n := by
    intro n
    rw [dist_eq_norm, ← norm_neg, neg_sub, one_mul]
    have h := (padic_dvd_iff_norm (r := r) _ (n + 1)).mp (pow_succ_sub_dvd b n)
    refine h.trans ?_
    rw [inv_pow, ← zpow_natCast, ← zpow_neg]
    exact zpow_le_zpow_right₀ hr1.le (by omega)
  have hc : CauchySeq u :=
    cauchySeq_of_le_geometric ((r : ℝ)⁻¹) 1 (inv_lt_one_of_one_lt₀ hr1) hbound
  obtain ⟨ω, hω⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨ω, fun n => ?_⟩
  rw [padic_dvd_iff_norm, ← norm_neg, neg_sub]
  have hlim : Tendsto (fun m => ‖u m - u n‖) atTop (nhds ‖ω - u n‖) :=
    (hω.sub_const (u n)).norm
  refine le_of_tendsto hlim (eventually_atTop.mpr ⟨n, fun m hm => ?_⟩)
  exact (padic_dvd_iff_norm _ _).mp (pow_sub_dvd_of_le b hm)

/-- The limit `ω` of `b ^ (r ^ n)` in `ℤ_[r]`. -/
noncomputable def omega (r : ℕ) [Fact r.Prime] (b : ℤ) : ℤ_[r] := (exists_isOmega b).choose

theorem omega_spec (b : ℤ) : IsOmega r b (omega r b) := (exists_isOmega b).choose_spec

theorem eq_omega {b : ℤ} {ω : ℤ_[r]} (h : IsOmega r b ω) : ω = omega r b :=
  isOmega_unique h (omega_spec b)

/-- `b ^ (r ^ n) ≡ ω (mod r ^ (n+1))`. -/
theorem pow_sub_omega_dvd (b : ℤ) (n : ℕ) :
    (r : ℤ_[r]) ^ (n + 1) ∣ (b : ℤ_[r]) ^ r ^ n - omega r b := omega_spec b n

/-- `ω ≡ b (mod r)`. -/
theorem omega_sub_mem (b : ℤ) : (r : ℤ_[r]) ∣ (b : ℤ_[r]) - omega r b := by
  simpa using pow_sub_omega_dvd (r := r) b 0

/-- `ω ^ r = ω`. -/
theorem omega_pow (b : ℤ) : omega r b ^ r = omega r b := by
  refine padic_eq_of_dvd_all fun n => ?_
  have h1 : (r : ℤ_[r]) ^ (n + 1) ∣ ((b : ℤ_[r]) ^ r ^ n) ^ r - omega r b ^ r :=
    (pow_sub_omega_dvd b n).trans (sub_dvd_pow_sub_pow _ _ _)
  have h2 : (r : ℤ_[r]) ^ (n + 1) ∣ (b : ℤ_[r]) ^ r ^ (n + 1) - omega r b :=
    (pow_dvd_pow _ (Nat.le_succ _)).trans (pow_sub_omega_dvd b (n + 1))
  rw [← pow_mul, ← pow_succ] at h1
  have := dvd_sub h2 h1
  rwa [sub_sub_sub_cancel_left] at this

/-- Characterization: `ω` is the only `η ∈ ℤ_[r]` with `η ^ r = η` and `η ≡ b (mod r)`. -/
theorem eq_omega_of_pow_eq_self {b : ℤ} {η : ℤ_[r]} (hη : η ^ r = η)
    (hb : (r : ℤ_[r]) ∣ (b : ℤ_[r]) - η) : η = omega r b := by
  refine eq_omega fun n => ?_
  have hpow : ∀ n, η ^ r ^ n = η := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_mul, ih, hη]
  have := dvd_sub_pow_of_dvd_sub hb n
  rwa [hpow] at this

/-- `ω = 0` if `r ∣ b`. -/
theorem omega_eq_zero {b : ℤ} (hb : (r : ℤ) ∣ b) : omega r b = 0 := by
  refine (eq_omega_of_pow_eq_self (zero_pow hr.out.ne_zero) ?_).symm
  rw [sub_zero]; exact_mod_cast map_dvd (Int.castRingHom ℤ_[r]) hb

/-- `ω = 1` if `r = 2` and `b` is odd. -/
theorem omega_two_odd [Fact (Nat.Prime 2)] {b : ℤ} (hb : Odd b) : omega 2 b = 1 := by
  refine (eq_omega_of_pow_eq_self (one_pow 2) ?_).symm
  obtain ⟨k, rfl⟩ := hb
  exact ⟨k, by push_cast; ring⟩

lemma isUnit_omega {b : ℤ} (hb : ¬ (r : ℤ) ∣ b) : IsUnit (omega r b) := by
  by_contra hu
  have h1 : (r : ℤ_[r]) ∣ omega r b := by
    rw [← PadicInt.norm_lt_one_iff_dvd]; exact PadicInt.not_isUnit_iff.mp hu
  have h2 : (r : ℤ_[r]) ∣ (b : ℤ_[r]) := by
    have := dvd_add (omega_sub_mem (r := r) b) h1
    rwa [sub_add_cancel] at this
  apply hb
  have := (PadicInt.pow_p_dvd_int_iff 1 b).mp (by simpa using h2)
  simpa using this

/-- If `r ∤ b`, `ω` is a root of `y ^ (r-1) - 1` (and `ω ≡ b mod r`): the Teichmüller
representative of `b`. -/
theorem omega_pow_sub_one {b : ℤ} (hb : ¬ (r : ℤ) ∣ b) : omega r b ^ (r - 1) = 1 := by
  have hu := isUnit_omega (r := r) hb
  have h := omega_pow (r := r) b
  have h' : omega r b ^ (r - 1) * omega r b = omega r b := by
    rw [← pow_succ, Nat.sub_add_cancel hr.out.one_le]; exact h
  exact (hu.mul_eq_right).mp h'

theorem omega_ne_zero {b : ℤ} (hb : ¬ (r : ℤ) ∣ b) : omega r b ≠ 0 :=
  (isUnit_omega (r := r) hb).ne_zero

theorem omega_eq_zero_iff {b : ℤ} : omega r b = 0 ↔ (r : ℤ) ∣ b :=
  ⟨fun h => by by_contra hb; exact omega_ne_zero hb h, omega_eq_zero⟩

/-- `Q(b ^ (r ^ n)) ≡ Q(ω) (mod r ^ (n+1))` for `Q ∈ ℤ[y]`. -/
theorem eval_sub_omega_dvd (Q : ℤ[X]) (b : ℤ) (n : ℕ) :
    (r : ℤ_[r]) ^ (n + 1) ∣ ((Q.eval (b ^ r ^ n) : ℤ) : ℤ_[r]) - aeval (omega r b) Q := by
  have h1 : ((Q.eval (b ^ r ^ n) : ℤ) : ℤ_[r]) = aeval ((b ^ r ^ n : ℤ) : ℤ_[r]) Q := by
    rw [aeval_def, eval₂_at_intCast]; rfl
  have key : ∀ x : ℤ_[r], aeval x Q = (Q.map (algebraMap ℤ ℤ_[r])).eval x := fun x => by
    rw [aeval_def, eval_map]
  rw [h1, key, key, Int.cast_pow]
  exact (pow_sub_omega_dvd b n).trans (sub_dvd_eval_sub _ _ _)

end SPrimes

#print axioms SPrimes.infinite_composite_of_not_rigidMap
#print axioms SPrimes.isRigid_iff_isRigidMap
#print axioms SPrimes.exists_isOmega
#print axioms SPrimes.eq_omega_of_pow_eq_self
#print axioms SPrimes.omega_pow_sub_one
#print axioms SPrimes.eval_sub_omega_dvd
