import SPrimes.AroundProblemBasic
import Mathlib.Analysis.Polynomial.Basic

/-!
# Proposition 13.1 (`prop:R`), the case `r = 2`, and statement (A) (paper v44, Section 13)

For `Q ∈ ℤ[y]`, `b ≥ 2` and a prime `r`, the map is `n ↦ Q(b ^ (r ^ n))`, `n ∈ ℕ+`.
`ω = omega r b ∈ ℤ_[r]` is the limit of `b ^ (r ^ n)` (file `AroundProblemBasic`).

* `prop_R_core`: if every prime divides `Q(b^(r^n))` for finitely many `n` and all values are
  `≥ 1`, then `Q(ω) = 1`.
* `prop_R`: the statement of the paper, with rigidity in the sense of Remark `rem:rigmap`
  (`IsRigidMap`); `tendsto_eval_pow` shows that `f(n) → ∞` (so the Remark applies).
* `prop_R_two_even`, `prop_R_two_odd`, `eq_X_pow_of_eval_one`, `odd_base_not_rigidMap`,
  `odd_base_not_rigid`: the paragraph after Proposition 13.1.
* `StatementA`, `statementA_imp_infinite`, `statementA_not_rigidMap`, `statementA_of_infinite`,
  `statementA_of_not_rigidMap`: statement (A), its implication and its converse when
  `gcd(Q(0), b) = 1`.
-/

namespace SPrimes

open Filter Polynomial

lemma ap_tendsto_pnat : Tendsto (fun n : ℕ+ => (n : ℕ)) atTop atTop := by
  apply tendsto_atTop.mpr; intro b
  exact eventually_atTop.mpr ⟨⟨b + 1, by omega⟩, fun n hn => by
    have : b + 1 ≤ (n : ℕ) := hn; omega⟩

lemma intCast_eval {R : Type*} [CommRing R] (Q : ℤ[X]) (x : ℤ) :
    ((Q.eval x : ℤ) : R) = (Q.map (Int.castRingHom R)).eval (x : R) := by
  rw [eval_intCast_map]; rfl

lemma prime_dvd_eval_iff {p : ℕ} (Q : ℤ[X]) (x : ℤ) :
    (p : ℤ) ∣ Q.eval x ↔ (Q.map (Int.castRingHom (ZMod p))).eval (x : ZMod p) = 0 := by
  rw [← intCast_eval, ZMod.intCast_zmod_eq_zero_iff_dvd]

lemma infinite_of_progression' {S : Set ℕ+} {N : ℕ+} {T : ℕ} (hT : 0 < T)
    (h : ∀ k : ℕ, ∀ n : ℕ+, (n : ℕ) = N + k * T → n ∈ S) : S.Infinite :=
  infinite_of_progression hT fun k => h k _ rfl

/-- A prime dividing `b` and one value divides every value. -/
lemma dvd_all_of_dvd_base {p : ℕ} (Q : ℤ[X]) {b : ℕ} (hpb : p ∣ b) (r : ℕ) {N : ℕ}
    (hN : (p : ℤ) ∣ Q.eval ((b : ℤ) ^ r ^ N)) (hr : 0 < r) (n : ℕ) :
    (p : ℤ) ∣ Q.eval ((b : ℤ) ^ r ^ n) := by
  rw [prime_dvd_eval_iff] at hN ⊢
  have hb0 : ((b : ℤ) : ZMod p) = 0 := by
    rw [Int.cast_natCast, ZMod.natCast_eq_zero_iff]; exact hpb
  push_cast at hN ⊢
  have e : ∀ m, ((b : ZMod p)) ^ r ^ m = 0 := fun m => by
    rw [show ((b : ZMod p)) = 0 by exact_mod_cast hb0]; exact zero_pow (pow_pos hr m).ne'
  rw [e] at hN ⊢; exact hN

lemma dvd_eval_zero_of_dvd_base {p : ℕ} (Q : ℤ[X]) {b : ℕ} (hpb : p ∣ b) (r : ℕ) {N : ℕ}
    (hN : (p : ℤ) ∣ Q.eval ((b : ℤ) ^ r ^ N)) (hr : 0 < r) : (p : ℤ) ∣ Q.eval 0 := by
  rw [prime_dvd_eval_iff] at hN ⊢
  push_cast at hN ⊢
  rwa [show ((b : ZMod p)) = 0 by exact (ZMod.natCast_eq_zero_iff _ _).mpr hpb,
    zero_pow (pow_pos hr N).ne'] at hN

/-- Key step of the proof of Proposition 13.1: if `p ∤ b`, `p ∣ f(N)` and `v_r(ord_p b) ≤ N`,
then `p ∣ f(N + k t)` for all `k`, for some `t ≥ 1`. -/
theorem infinite_of_ord_le {r : ℕ} (hr : r.Prime) (Q : ℤ[X]) {b p : ℕ} (hp : p.Prime)
    (hpb : ¬ p ∣ b) {N : ℕ+} (hN : (p : ℤ) ∣ Q.eval ((b : ℤ) ^ r ^ (N : ℕ)))
    (hord : (orderOf (b : ZMod p)).factorization r ≤ N) :
    {n : ℕ+ | (p : ℤ) ∣ Q.eval ((b : ℤ) ^ r ^ (n : ℕ))}.Infinite := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hb0 : (b : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact hpb
  set o := orderOf (b : ZMod p) with ho
  have hopos : 0 < o := Nat.pos_of_dvd_of_pos (ZMod.orderOf_dvd_card_sub_one hb0)
    (by have := hp.two_le; omega)
  set u := ordCompl[r] o with hu
  have hcop : Nat.Coprime r u := Nat.coprime_ordCompl hr hopos.ne'
  have hupos : 0 < u := Nat.ordCompl_pos r hopos.ne'
  have hodvd : o ∣ r ^ (N : ℕ) * u := by
    conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self o r]
    exact Nat.mul_dvd_mul_right (pow_dvd_pow r hord) u
  set t := Nat.totient u
  have htpos : 0 < t := Nat.totient_pos.mpr hupos
  apply infinite_of_progression' (N := N) htpos
  intro k n hn
  simp only [Set.mem_setOf_eq]
  rw [hn]
  have hmod : r ^ ((N : ℕ) + k * t) ≡ r ^ (N : ℕ) [MOD o] := by
    have h1 : (r ^ t) ^ k ≡ 1 [MOD u] := by
      simpa using (Nat.ModEq.pow_totient hcop).pow k
    have h2 := Nat.ModEq.mul_left' (r ^ (N : ℕ)) h1
    rw [mul_one, ← pow_mul, ← pow_add, mul_comm t k] at h2
    exact h2.of_dvd hodvd
  have hx : ((b : ZMod p)) ^ r ^ ((N : ℕ) + k * t) = (b : ZMod p) ^ r ^ (N : ℕ) :=
    pow_eq_pow_of_modEq hmod (pow_orderOf_eq_one _)
  rw [prime_dvd_eval_iff] at hN ⊢
  push_cast at hN ⊢
  rw [hx]; exact hN

lemma modEq_one_of_prime_factors {M : ℕ} :
    ∀ m : ℕ, m ≠ 0 → (∀ p, p.Prime → p ∣ m → p ≡ 1 [MOD M]) → m ≡ 1 [MOD M] := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm h
    by_cases h1 : m = 1
    · subst h1; rfl
    · have hp := Nat.minFac_prime h1
      have hdvd := Nat.minFac_dvd m
      obtain ⟨k, hk⟩ := hdvd
      have hk0 : k ≠ 0 := by rintro rfl; simp at hk; exact hm hk
      have hklt : k < m := by
        rw [hk]; exact lt_mul_left (Nat.pos_of_ne_zero hk0) hp.one_lt
      have hkm : k ≡ 1 [MOD M] := ih k hklt hk0 fun q hq hqk =>
        h q hq (hk ▸ Dvd.dvd.mul_left hqk _)
      rw [hk]
      simpa using (h _ hp (Nat.minFac_dvd m)).mul hkm

variable {r : ℕ} [hr : Fact r.Prime]

/-- Every prime factor `p` of `f(N)` satisfies `r ^ (N+1) ∣ p - 1` when `f` has finitely many
values divisible by each prime. -/
theorem prime_factor_modEq (Q : ℤ[X]) (b : ℕ)
    (hfin : ∀ p : ℕ, p.Prime → {n : ℕ+ | (p : ℤ) ∣ Q.eval ((b : ℤ) ^ r ^ (n : ℕ))}.Finite)
    (N : ℕ+) {p : ℕ} (hp : p.Prime) (hpN : (p : ℤ) ∣ Q.eval ((b : ℤ) ^ r ^ (N : ℕ))) :
    p ≡ 1 [MOD r ^ ((N : ℕ) + 1)] := by
  haveI : Fact p.Prime := ⟨hp⟩
  by_cases hpb : p ∣ b
  · exfalso
    apply Set.infinite_univ (α := ℕ+)
    refine (hfin p hp).subset fun n _ => ?_
    exact dvd_all_of_dvd_base Q hpb r hpN hr.out.pos n
  · have hb0 : (b : ZMod p) ≠ 0 := by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hpb
    have hle : ¬ (orderOf (b : ZMod p)).factorization r ≤ N := fun h =>
      infinite_of_ord_le hr.out Q hp hpb hpN h (hfin p hp)
    have hopos : orderOf (b : ZMod p) ≠ 0 := (Nat.pos_of_dvd_of_pos
      (ZMod.orderOf_dvd_card_sub_one hb0) (by have := hp.two_le; omega)).ne'
    have h1 : r ^ ((N : ℕ) + 1) ∣ orderOf (b : ZMod p) :=
      (hr.out.pow_dvd_iff_le_factorization hopos).mpr (by omega)
    exact ((Nat.modEq_iff_dvd' hp.one_le).mpr
      (h1.trans (ZMod.orderOf_dvd_card_sub_one hb0))).symm

/-- `f(N) ≡ 1 (mod r ^ (N+1))` for every `N`, under the hypotheses of Proposition 13.1. -/
theorem value_modEq_one (Q : ℤ[X]) (b : ℕ)
    (hpos : ∀ n : ℕ+, 1 ≤ Q.eval ((b : ℤ) ^ r ^ (n : ℕ)))
    (hfin : ∀ p : ℕ, p.Prime → {n : ℕ+ | (p : ℤ) ∣ Q.eval ((b : ℤ) ^ r ^ (n : ℕ))}.Finite)
    (N : ℕ+) : ((r : ℤ) ^ ((N : ℕ) + 1)) ∣ Q.eval ((b : ℤ) ^ r ^ (N : ℕ)) - 1 := by
  set z := Q.eval ((b : ℤ) ^ r ^ (N : ℕ)) with hz
  have hz1 := hpos N
  set m := z.toNat with hm
  have hmz : (m : ℤ) = z := Int.toNat_of_nonneg (by omega)
  have hm0 : m ≠ 0 := by omega
  have hmod : m ≡ 1 [MOD r ^ ((N : ℕ) + 1)] :=
    modEq_one_of_prime_factors m hm0 fun p hp hpm =>
      prime_factor_modEq Q b hfin N hp (by
        have : (p : ℤ) ∣ (m : ℤ) := by exact_mod_cast hpm
        rwa [hmz] at this)
  have := (Nat.modEq_iff_dvd' (by omega)).mp hmod.symm
  rw [← hmz]
  have h2 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by push_cast [Nat.one_le_iff_ne_zero.mpr hm0]; ring
  rw [← h2]; exact_mod_cast this

/-- Proposition 13.1, core form. -/
theorem prop_R_core (Q : ℤ[X]) (b : ℕ)
    (hpos : ∀ n : ℕ+, 1 ≤ Q.eval ((b : ℤ) ^ r ^ (n : ℕ)))
    (hfin : ∀ p : ℕ, p.Prime → {n : ℕ+ | (p : ℤ) ∣ Q.eval ((b : ℤ) ^ r ^ (n : ℕ))}.Finite) :
    aeval (omega r b) Q = 1 := by
  have key : ∀ N : ℕ+, (r : ℤ_[r]) ^ ((N : ℕ) + 1) ∣ aeval (omega r b) Q - 1 := by
    intro N
    have h1 := map_dvd (Int.castRingHom ℤ_[r]) (value_modEq_one Q b hpos hfin N)
    simp only [map_pow, map_sub, map_one, eq_intCast, Int.cast_natCast] at h1
    have h2 := eval_sub_omega_dvd (r := r) Q b N
    have := dvd_sub h1 h2
    rwa [sub_sub_sub_cancel_left] at this
  refine padic_eq_of_dvd_all fun n => ?_
  exact (pow_dvd_pow _ (by simp)).trans (key ⟨n + 1, by omega⟩)

/-- `f(n) → ∞` for `f(n) = Q(b^(r^n))` with `Q` non-constant and `f ≥ 1` (proof of 13.1). -/
theorem tendsto_eval_pow (Q : ℤ[X]) (hQ : 0 < Q.degree) {b : ℕ} (hb : 2 ≤ b)
    (hpos : ∀ n : ℕ+, 1 ≤ Q.eval ((b : ℤ) ^ r ^ (n : ℕ))) :
    Tendsto (fun n : ℕ+ => (Q.eval ((b : ℤ) ^ r ^ (n : ℕ))).toNat) atTop atTop := by
  set P := Q.map (Int.castRingHom ℝ)
  have hPdeg : 0 < P.degree := by
    rwa [degree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℝ))]
  have hx : Tendsto (fun n : ℕ+ => ((b : ℝ) ^ r ^ (n : ℕ))) atTop atTop := by
    refine tendsto_atTop_mono (fun (n : ℕ+) => ?_)
      (tendsto_natCast_atTop_atTop.comp ap_tendsto_pnat)
    have h1 : (n : ℕ) < r ^ (n : ℕ) := Nat.lt_pow_self hr.out.one_lt
    have h2 : r ^ (n : ℕ) < b ^ r ^ (n : ℕ) := Nat.lt_pow_self (by omega)
    simp only [Function.comp_apply]
    exact_mod_cast (h1.trans h2).le
  have hval : ∀ n : ℕ+, ((Q.eval ((b : ℤ) ^ r ^ (n : ℕ)) : ℤ) : ℝ) =
      P.eval ((b : ℝ) ^ r ^ (n : ℕ)) := by
    intro n; rw [intCast_eval]; push_cast; rfl
  have hreal : Tendsto (fun n : ℕ+ => P.eval ((b : ℝ) ^ r ^ (n : ℕ))) atTop atTop := by
    rcases le_or_gt P.leadingCoeff 0 with hl | hl
    · exfalso
      have hbot := (P.tendsto_atBot_of_leadingCoeff_nonpos hPdeg hl).comp hx
      obtain ⟨n, hn⟩ := (hbot.eventually (eventually_lt_atBot (0 : ℝ))).exists
      have := hpos n
      simp only [Function.comp_apply, ← hval] at hn
      have : (1 : ℝ) ≤ ((Q.eval ((b : ℤ) ^ r ^ (n : ℕ)) : ℤ) : ℝ) := by exact_mod_cast this
      linarith
    · exact (P.tendsto_atTop_of_leadingCoeff_nonneg hPdeg hl.le).comp hx
  rw [← tendsto_natCast_atTop_iff (R := ℝ)]
  refine hreal.congr fun n => ?_
  have h := hpos n
  rw [← hval, ← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg (by omega)]

lemma setOf_dvd_toNat {g : ℕ+ → ℤ} (hg : ∀ n, 1 ≤ g n) (p : ℕ) :
    {n : ℕ+ | p ∣ (g n).toNat} = {n : ℕ+ | (p : ℤ) ∣ g n} := by
  ext n
  simp only [Set.mem_setOf_eq]
  have := hg n
  rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg (by omega)]

/-- **Proposition 13.1** (`prop:R`). Let `r` be a prime, `b ≥ 2` and `Q ∈ ℤ[y]` non-constant with
`Q(b^(r^n)) ≥ 1` for all `n ∈ ℕ+`. If the map `f(n) = Q(b^(r^n))` is rigid (Remark `rem:rigmap`),
then `Q(ω) = 1`, where `ω ∈ ℤ_[r]` is the limit of `b^(r^n)`. -/
theorem prop_R (Q : ℤ[X]) (_hQ : 0 < Q.degree) {b : ℕ} (_hb : 2 ≤ b)
    (hpos : ∀ n : ℕ+, 1 ≤ Q.eval ((b : ℤ) ^ r ^ (n : ℕ)))
    (hrig : IsRigidMap (fun n : ℕ+ => (Q.eval ((b : ℤ) ^ r ^ (n : ℕ))).toNat)) :
    aeval (omega r b) Q = 1 := by
  refine prop_R_core Q b hpos fun p hp => ?_
  have := hrig.2 p hp
  rwa [setOf_dvd_toNat hpos] at this

/-! ### The case `r = 2` -/

/-- `r = 2`, `b` even: rigidity forces `Q(0) = 1`. -/
theorem prop_R_two_even [Fact (Nat.Prime 2)] (Q : ℤ[X]) (hQ : 0 < Q.degree) {b : ℕ} (hb : 2 ≤ b)
    (heven : 2 ∣ b) (hpos : ∀ n : ℕ+, 1 ≤ Q.eval ((b : ℤ) ^ 2 ^ (n : ℕ)))
    (hrig : IsRigidMap (fun n : ℕ+ => (Q.eval ((b : ℤ) ^ 2 ^ (n : ℕ))).toNat)) :
    Q.eval 0 = 1 := by
  have h := prop_R (r := 2) Q hQ hb hpos hrig
  rw [omega_eq_zero (by exact_mod_cast heven), aeval_def, eval₂_at_zero,
    map_eq_one_iff _ (RingHom.injective_int _)] at h
  rwa [coeff_zero_eq_eval_zero] at h

/-- `r = 2`, `b` odd: rigidity forces `Q(1) = 1`. -/
theorem prop_R_two_odd [Fact (Nat.Prime 2)] (Q : ℤ[X]) (hQ : 0 < Q.degree) {b : ℕ} (hb : 2 ≤ b)
    (hodd : Odd b) (hpos : ∀ n : ℕ+, 1 ≤ Q.eval ((b : ℤ) ^ 2 ^ (n : ℕ)))
    (hrig : IsRigidMap (fun n : ℕ+ => (Q.eval ((b : ℤ) ^ 2 ^ (n : ℕ))).toNat)) :
    Q.eval 1 = 1 := by
  have h := prop_R (r := 2) Q hQ hb hpos hrig
  rw [omega_two_odd (by exact_mod_cast hodd.natCast), aeval_def, eval₂_at_one,
    map_eq_one_iff _ (RingHom.injective_int _)] at h
  exact h

/-- A non-constant `Q ∈ ℕ[y]` with `Q(1) = 1` is a monomial `y ^ j`, `j ≥ 1`. -/
theorem eq_X_pow_of_eval_one (Q : ℕ[X]) (hQ : 0 < Q.natDegree) (h1 : Q.eval 1 = 1) :
    Q = X ^ Q.natDegree := by
  set d := Q.natDegree
  have hsum : ∑ i ∈ Finset.range (d + 1), Q.coeff i = 1 := by
    rw [eval_eq_sum_range] at h1; simpa using h1
  have hlead : 1 ≤ Q.coeff d := by
    have : Q.coeff d ≠ 0 := by
      rw [← leadingCoeff]; exact leadingCoeff_ne_zero.mpr (by rintro rfl; simp [d] at hQ)
    omega
  have hd : d ∈ Finset.range (d + 1) := Finset.self_mem_range_succ d
  rw [← Finset.add_sum_erase _ _ hd] at hsum
  have hrest : ∑ i ∈ (Finset.range (d + 1)).erase d, Q.coeff i = 0 := by omega
  rw [Finset.sum_eq_zero_iff] at hrest
  ext i
  rw [coeff_X_pow]
  split_ifs with hi
  · subst hi; omega
  · by_cases hid : i ≤ d
    · exact hrest i (Finset.mem_erase.mpr ⟨hi, Finset.mem_range.mpr (by omega)⟩)
    · exact coeff_eq_zero_of_natDegree_lt (by omega)

lemma natPoly_eval_pos (Q : ℕ[X]) (hQ : 0 < Q.natDegree) {x : ℕ} (hx : 1 ≤ x) :
    1 ≤ Q.eval x := by
  have hl : Q.coeff Q.natDegree ≠ 0 := by
    rw [← leadingCoeff]; exact leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hQ)
  rw [eval_eq_sum_range]
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => Q.coeff i * x ^ i)
    (fun _ _ => Nat.zero_le _) (Finset.self_mem_range_succ _))
  exact Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hl (pow_ne_zero _ (by omega)))

/-- For odd `b ≥ 2` and non-constant `Q ∈ ℕ[y]`, the map `Q(b^(2^n))` is not rigid. -/
theorem odd_base_not_rigidMap [Fact (Nat.Prime 2)] (Q : ℕ[X]) (hQ : 0 < Q.natDegree) {b : ℕ}
    (hb : 2 ≤ b) (hodd : Odd b) :
    ¬ IsRigidMap (fun n : ℕ+ => Q.eval (b ^ 2 ^ (n : ℕ))) := by
  intro hrig
  set Qz := Q.map (Nat.castRingHom ℤ)
  have hcast : ∀ x : ℕ, Qz.eval (x : ℤ) = ((Q.eval x : ℕ) : ℤ) := fun x => by
    simp [Qz, eval_natCast_map]
  have hdeg : 0 < Qz.degree := by
    rw [degree_map_eq_of_injective (RingHom.injective_nat (Nat.castRingHom ℤ))]
    exact natDegree_pos_iff_degree_pos.mp hQ
  have hpos : ∀ n : ℕ+, 1 ≤ Qz.eval ((b : ℤ) ^ 2 ^ (n : ℕ)) := by
    intro n
    rw [← Nat.cast_pow, hcast]
    exact_mod_cast natPoly_eval_pos Q hQ (Nat.one_le_pow _ _ (by omega))
  have hrig' : IsRigidMap (fun n : ℕ+ => (Qz.eval ((b : ℤ) ^ 2 ^ (n : ℕ))).toNat) := by
    convert hrig using 2 with n
    rw [← Nat.cast_pow, hcast, Int.toNat_natCast]
  have h1 := prop_R_two_odd Qz hdeg hb hodd hpos hrig'
  have h1' : Q.eval 1 = 1 := by
    have := hcast 1; push_cast at this; rw [this] at h1; exact_mod_cast h1
  have hX := eq_X_pow_of_eval_one Q hQ h1'
  obtain ⟨p, hp, hpb⟩ := Nat.exists_prime_and_dvd (show b ≠ 1 by omega)
  apply Set.infinite_univ (α := ℕ+)
  refine (hrig.2 p hp).subset fun n _ => ?_
  simp only [Set.mem_setOf_eq]
  rw [hX, eval_pow, eval_X]
  exact dvd_pow (dvd_pow hpb (by positivity)) hQ.ne'

/-- No natural function `Q(b^(2^n))`, `Q ∈ ℕ[y]` non-constant, `b` odd, is rigid. -/
theorem odd_base_not_rigid [Fact (Nat.Prime 2)] (Q : ℕ[X]) (hQ : 0 < Q.natDegree) {b : ℕ}
    (hb : 2 ≤ b) (hodd : Odd b) {f : ℕ+ → ℕ+} (hf : ∀ n, (f n : ℕ) = Q.eval (b ^ 2 ^ (n : ℕ))) :
    ¬ IsRigid f := by
  intro hrig
  apply odd_base_not_rigidMap Q hQ hb hodd
  have hfe : (fun n : ℕ+ => Q.eval (b ^ 2 ^ (n : ℕ))) = fun n => (f n : ℕ) := funext fun n => (hf n).symm
  rw [hfe]
  exact (isRigid_iff_isRigidMap hrig.1 hrig.2.1).mp hrig

/-! ### Statement (A) -/

/-- Statement (A): a prime `p ∤ b` and `N ∈ ℕ+` with `p ∣ Q(b^(r^N))` and `v_r(ord_p b) ≤ N`. -/
def StatementA (Q : ℤ[X]) (b r : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ ¬ p ∣ b ∧ ∃ N : ℕ+, (p : ℤ) ∣ Q.eval ((b : ℤ) ^ r ^ (N : ℕ)) ∧
    (orderOf (b : ZMod p)).factorization r ≤ N

/-- (A) implies that some prime divides infinitely many values. -/
theorem statementA_imp_infinite (Q : ℤ[X]) (b : ℕ) (hA : StatementA Q b r) :
    ∃ p : ℕ, p.Prime ∧ {n : ℕ+ | (p : ℤ) ∣ Q.eval ((b : ℤ) ^ r ^ (n : ℕ))}.Infinite := by
  obtain ⟨p, hp, hpb, N, hN, hord⟩ := hA
  exact ⟨p, hp, infinite_of_ord_le hr.out Q hp hpb hN hord⟩

/-- (A) implies that `Q(b^(r^n))` is not rigid. -/
theorem statementA_not_rigidMap (Q : ℤ[X]) (b : ℕ)
    (hpos : ∀ n : ℕ+, 1 ≤ Q.eval ((b : ℤ) ^ r ^ (n : ℕ))) (hA : StatementA Q b r) :
    ¬ IsRigidMap (fun n : ℕ+ => (Q.eval ((b : ℤ) ^ r ^ (n : ℕ))).toNat) := by
  intro hrig
  obtain ⟨p, hp, hinf⟩ := statementA_imp_infinite Q b hA
  have := hrig.2 p hp
  rw [setOf_dvd_toNat hpos] at this
  exact hinf this

/-- Converse: if some prime divides infinitely many values and `gcd(Q(0), b) = 1`, then (A). -/
theorem statementA_of_infinite (Q : ℤ[X]) (b : ℕ) (hcop : Int.gcd (Q.eval 0) b = 1)
    {p : ℕ} (hp : p.Prime) (hinf : {n : ℕ+ | (p : ℤ) ∣ Q.eval ((b : ℤ) ^ r ^ (n : ℕ))}.Infinite) :
    StatementA Q b r := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hpb : ¬ p ∣ b := by
    intro hpb
    obtain ⟨n, hn⟩ := hinf.nonempty
    have h0 := dvd_eval_zero_of_dvd_base Q hpb r hn hr.out.pos
    have : (p : ℤ) ∣ (Int.gcd (Q.eval 0) b : ℤ) :=
      Int.dvd_coe_gcd h0 (by exact_mod_cast hpb)
    rw [hcop] at this
    exact hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) this)
  set v := (orderOf (b : ZMod p)).factorization r
  obtain ⟨N, hN, hgt⟩ := hinf.exists_gt ⟨v + 1, by omega⟩
  refine ⟨p, hp, hpb, N, hN, ?_⟩
  have : v + 1 < (N : ℕ) := hgt
  omega

/-- Converse, rigid-map form: if `Q(b^(r^n))` (with `f → ∞`) is not rigid and
`gcd(Q(0), b) = 1`, then (A) holds. -/
theorem statementA_of_not_rigidMap (Q : ℤ[X]) (b : ℕ) (hcop : Int.gcd (Q.eval 0) b = 1)
    (hpos : ∀ n : ℕ+, 1 ≤ Q.eval ((b : ℤ) ^ r ^ (n : ℕ)))
    (htend : Tendsto (fun n : ℕ+ => (Q.eval ((b : ℤ) ^ r ^ (n : ℕ))).toNat) atTop atTop)
    (hnr : ¬ IsRigidMap (fun n : ℕ+ => (Q.eval ((b : ℤ) ^ r ^ (n : ℕ))).toNat)) :
    StatementA Q b r := by
  have : ¬ ∀ p : ℕ, p.Prime → {n : ℕ+ | p ∣ (Q.eval ((b : ℤ) ^ r ^ (n : ℕ))).toNat}.Finite :=
    fun h => hnr ⟨htend, h⟩
  push Not at this
  obtain ⟨p, hp, hinf⟩ := this
  rw [setOf_dvd_toNat hpos] at hinf
  exact statementA_of_infinite Q b hcop hp hinf

end SPrimes

#print axioms SPrimes.prop_R
#print axioms SPrimes.prop_R_core
#print axioms SPrimes.tendsto_eval_pow
#print axioms SPrimes.prop_R_two_even
#print axioms SPrimes.prop_R_two_odd
#print axioms SPrimes.eq_X_pow_of_eval_one
#print axioms SPrimes.odd_base_not_rigidMap
#print axioms SPrimes.odd_base_not_rigid
#print axioms SPrimes.statementA_not_rigidMap
#print axioms SPrimes.statementA_of_infinite
#print axioms SPrimes.statementA_of_not_rigidMap
