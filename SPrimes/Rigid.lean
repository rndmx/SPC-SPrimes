import SPrimes.Basic

namespace SPrimes

open SPCL ArithmeticFunction

lemma carmichael_pos {M : ℕ} (hM : 0 < M) : 0 < carmichael M := by
  haveI : NeZero M := ⟨hM.ne'⟩
  rw [carmichael_eq_exponent' M]
  exact Monoid.exponent_pos.mpr Monoid.ExponentExists.of_finite

lemma carmichael_prime {p : ℕ} (hp : p.Prime) : carmichael p = p - 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  rw [carmichael_eq_exponent hp.ne_zero, IsCyclic.exponent_eq_card, Nat.card_eq_fintype_card,
    ZMod.card_units]

lemma carmichael_lt {M : ℕ} (hM : 1 < M) : carmichael M < M :=
  lt_of_le_of_lt (Nat.le_of_dvd (Nat.totient_pos.mpr (by omega : 0 < M)) (carmichael_dvd_totient M))
    (Nat.totient_lt M hM)

lemma carmichael_le {M : ℕ} (hM : 0 < M) : carmichael M ≤ M := by
  rcases Nat.lt_or_ge 1 M with h | h
  · exact (carmichael_lt h).le
  · have hM1 : M = 1 := by omega
    subst hM1
    have : carmichael 1 ∣ Nat.totient 1 := carmichael_dvd_totient 1
    simp only [Nat.totient_one, Nat.dvd_one] at this; omega

lemma period_mul {g : ℕ+ → ℕ} {M : ℕ} {n₀ T : ℕ+}
    (h : ∀ n, n₀ ≤ n → g (n + T) ≡ g n [MOD M]) (k : ℕ+) :
    ∀ n, n₀ ≤ n → g (n + k * T) ≡ g n [MOD M] := by
  induction k using PNat.recOn with
  | one => simpa using h
  | succ k ih =>
    intro n hn
    have e : n + (k + 1) * T = (n + k * T) + T := by rw [add_mul, one_mul, add_assoc]
    rw [e]
    exact (h _ (le_trans hn (le_of_lt (PNat.lt_add_right n _)))).trans (ih n hn)

lemma pow_modEq_of_ge {M a X X' : ℕ} (hM : 0 < M) (ha : 0 < a)
    (hX : ∀ p, M.factorization p ≤ X) (hX' : ∀ p, M.factorization p ≤ X')
    (h : X ≡ X' [MOD carmichael M]) : a ^ X ≡ a ^ X' [MOD M] := by
  rcases Nat.lt_or_ge 1 M with hM1 | hM1
  · obtain ⟨p, hp, hpM⟩ := Nat.exists_prime_and_dvd (show M ≠ 1 by omega)
    have hv : 1 ≤ M.factorization p := (hp.dvd_iff_one_le_factorization hM.ne').mp hpM
    have key : ∀ Y Y', 1 ≤ Y → Y ≤ Y' → (∀ p, M.factorization p ≤ Y) →
        Y ≡ Y' [MOD carmichael M] → a ^ Y' ≡ a ^ Y [MOD M] := by
      intro Y Y' hY1 hYY' hY hYY
      refine pow_congr_tower hM ha ha (Nat.ModEq.refl _) hY1 hYY'
        (hYY.of_dvd (carmichael_dvd (bPart_dvd M a))) ?_
      intro q hq hqA
      have h1 : 1 ≤ a.factorization q :=
        (hq.dvd_iff_one_le_factorization ha.ne').mp (prime_dvd_of_dvd_aPart hq hqA)
      have := hY q; nlinarith
    rcases le_total X X' with hle | hle
    · exact (key X X' (le_trans hv (hX p)) hle hX h).symm
    · exact key X' X (le_trans hv (hX' p)) hle hX' h.symm
  · have : M = 1 := by omega
    subst this; exact Nat.modEq_one

theorem evPeriodic_expr (e : Expr) :
    ∀ M, 0 < M → ∃ n₀ T : ℕ+, ∀ n, n₀ ≤ n → e.val (n + T) ≡ e.val n [MOD M] := by
  induction e with
  | var =>
    intro M hM
    refine ⟨1, ⟨M, hM⟩, fun n _ => ?_⟩
    show ((n : ℕ) + M) % M = (n : ℕ) % M
    exact Nat.add_mod_right _ _
  | const a => intro M _; exact ⟨1, 1, fun n _ => Nat.ModEq.refl _⟩
  | add y z ihy ihz =>
    intro M hM
    obtain ⟨n1, T1, h1⟩ := ihy M hM
    obtain ⟨n2, T2, h2⟩ := ihz M hM
    refine ⟨max n1 n2, T2 * T1, fun n hn => ?_⟩
    have a1 := period_mul h1 T2 n (le_trans (le_max_left _ _) hn)
    have a2 := period_mul h2 T1 n (le_trans (le_max_right _ _) hn)
    rw [mul_comm T1 T2] at a2
    simp only [Expr.val_add]; exact a1.add a2
  | mul y z ihy ihz =>
    intro M hM
    obtain ⟨n1, T1, h1⟩ := ihy M hM
    obtain ⟨n2, T2, h2⟩ := ihz M hM
    refine ⟨max n1 n2, T2 * T1, fun n hn => ?_⟩
    have a1 := period_mul h1 T2 n (le_trans (le_max_left _ _) hn)
    have a2 := period_mul h2 T1 n (le_trans (le_max_right _ _) hn)
    rw [mul_comm T1 T2] at a2
    simp only [Expr.val_mul]; exact a1.mul a2
  | pow y z ihy ihz =>
    intro M hM
    by_cases hz : z.IsConst
    · obtain ⟨c, hc⟩ := hz
      obtain ⟨n1, T1, h1⟩ := ihy M hM
      refine ⟨n1, T1, fun n hn => ?_⟩
      simp only [Expr.val_pow]
      have e1 : z.val (n + T1) = z.val n := by simp only [Expr.val, hc]
      rw [e1]; exact (h1 n hn).pow _
    · obtain ⟨n1, T1, h1⟩ := ihy M hM
      obtain ⟨n2, T2, h2⟩ := ihz (carmichael M) (carmichael_pos hM)
      refine ⟨max (max n1 n2) ⟨M, hM⟩, T2 * T1, fun n hn => ?_⟩
      have hn1 : n1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
      have hn2 : n2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
      have hnM : M ≤ (n : ℕ) := by
        have : (⟨M, hM⟩ : ℕ+) ≤ n := le_trans (le_max_right _ _) hn
        exact this
      have a1 := period_mul h1 T2 n hn1
      have a2 := period_mul h2 T1 n hn2
      rw [mul_comm T1 T2] at a2
      simp only [Expr.val_pow]
      have hXn : ∀ m : ℕ+, n ≤ m → ∀ p, M.factorization p ≤ z.val m := by
        intro m hm p
        have h1 := Nat.factorization_lt p hM.ne'
        have h2 := z.le_val hz m
        have h3 : (n : ℕ) ≤ m := hm
        omega
      have hle : n ≤ n + T2 * T1 := le_of_lt (PNat.lt_add_right n _)
      calc y.val (n + T2 * T1) ^ z.val (n + T2 * T1)
          ≡ y.val n ^ z.val (n + T2 * T1) [MOD M] := a1.pow _
        _ ≡ y.val n ^ z.val n [MOD M] :=
          (pow_modEq_of_ge hM (y.val_pos n) (hXn n le_rfl) (hXn _ hle) a2.symm).symm

theorem evPeriodic {f : ℕ+ → ℕ+} (hf : IsNatural f) {M : ℕ} (hM : 0 < M) :
    ∃ n₀ T : ℕ+, ∀ n, n₀ ≤ n → (f (n + T) : ℕ) ≡ f n [MOD M] := by
  obtain ⟨e, rfl⟩ := Expr.exists_expr hf
  exact evPeriodic_expr e M hM

def IsRigid (f : ℕ+ → ℕ+) : Prop :=
  IsNatural f ∧ ¬ (∃ c, ∀ n, f n = c) ∧ ∀ p : ℕ, p.Prime → {n : ℕ+ | p ∣ (f n : ℕ)}.Finite

theorem dvd_along_progression {f : ℕ+ → ℕ+} (hf : IsNatural f) {p : ℕ} (hp : p.Prime)
    (hinf : {n : ℕ+ | p ∣ (f n : ℕ)}.Infinite) :
    ∃ n₁ T : ℕ+, p ∣ (f n₁ : ℕ) ∧ ∀ k : ℕ+, p ∣ (f (n₁ + k * T) : ℕ) := by
  obtain ⟨n₀, T, hT⟩ := evPeriodic hf hp.pos
  obtain ⟨n₁, hn₁, hge⟩ := hinf.exists_gt n₀
  refine ⟨n₁, T, hn₁, fun k => ?_⟩
  have := period_mul (g := fun n => (f n : ℕ)) hT k n₁ (le_of_lt hge)
  exact (this.dvd_iff (dvd_refl p)).mpr hn₁

lemma finite_le_of_strictMono {f : ℕ+ → ℕ+} (hf : StrictMono f) (B : ℕ) :
    {n : ℕ+ | (f n : ℕ) ≤ B}.Finite := by
  apply (Set.finite_Iic (⟨B + 1, by omega⟩ : ℕ+)).subset
  intro n hn
  have h1 := hf.le_pnat n
  have h2 : (n : ℕ) ≤ f n := h1
  show n ≤ ⟨B + 1, _⟩
  have h3 : (f n : ℕ) ≤ B := hn
  have : (n : ℕ) ≤ B + 1 := by omega
  exact this

theorem infinite_composite_of_not_rigid {f : ℕ+ → ℕ+} (hf : IsNatural f)
    (hnc : ¬ ∃ c, ∀ n, f n = c) (hnr : ¬ IsRigid f) :
    {n : ℕ+ | ¬ (f n : ℕ).Prime}.Infinite := by
  have : ¬ ∀ p : ℕ, p.Prime → {n : ℕ+ | p ∣ (f n : ℕ)}.Finite := fun h => hnr ⟨hf, hnc, h⟩
  push Not at this
  obtain ⟨p, hp, hinf⟩ := this
  have hsm := hf.strictMono_of_not_const hnc
  have hbig := (hinf.sdiff (finite_le_of_strictMono hsm p))
  refine hbig.mono ?_
  rintro n ⟨hdvd, hgt⟩ hprime
  simp only [Set.mem_setOf_eq, not_le] at hdvd hgt
  rcases hprime.eq_one_or_self_of_dvd p hdvd with h | h
  · exact hp.ne_one h
  · omega

theorem conjecture_iff_rigid :
    Conjecture_2_1 ↔ ∀ f : ℕ+ → ℕ+, IsRigid f → ∃ n, 1 < (f n : ℕ) ∧ ¬ (f n : ℕ).Prime := by
  constructor
  · intro h f hr
    have hsm := hr.1.strictMono_of_not_const hr.2.1
    have hnc : ¬ ∃ c, ∀ n, (fun n => f (n + 1)) n = c := by
      rintro ⟨c, hc⟩
      have h12 := hsm (show (1 : ℕ+) + 1 < 2 + 1 by decide)
      have e1 : f (1 + 1) = c := hc 1
      have e2 : f (2 + 1) = c := hc 2
      rw [e1, e2] at h12
      exact lt_irrefl _ h12
    obtain ⟨n, hn⟩ := h (fun n => f (n + 1)) (hr.1.comp (isNatural_shift 1)) hnc
    refine ⟨n + 1, ?_, hn⟩
    have h1 : ((n + 1 : ℕ+) : ℕ) ≤ (f (n + 1) : ℕ) := hsm.le_pnat (n + 1)
    rw [PNat.add_coe, PNat.one_coe] at h1
    have := n.pos
    omega
  · intro h f hf hnc
    by_cases hr : IsRigid f
    · obtain ⟨n, -, hn⟩ := h f hr
      exact ⟨n, hn⟩
    · obtain ⟨n, hn⟩ := (infinite_composite_of_not_rigid hf hnc hr).nonempty
      exact ⟨n, hn⟩

lemma orderOf_two_of_dvd_fermat {p n : ℕ} (hp : p.Prime) (h : p ∣ 2 ^ 2 ^ n + 1) :
    orderOf (2 : ZMod p) = 2 ^ (n + 1) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by
    rintro rfl
    have : ¬ 2 ∣ 2 ^ 2 ^ n + 1 := by
      rw [Nat.dvd_add_right (dvd_pow_self 2 (pow_ne_zero n two_ne_zero))]; decide
    exact this h
  have hm1 : (2 : ZMod p) ^ 2 ^ n = -1 := by
    have : ((2 ^ 2 ^ n + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
    push_cast at this; exact eq_neg_of_add_eq_zero_left this
  haveI : Fact (2 < p) := ⟨by have := hp.two_le; omega⟩
  apply orderOf_eq_prime_pow
  · rw [hm1]; exact fun h1 => (ZMod.neg_one_ne_one (n := p)) h1
  · rw [pow_succ, pow_mul, hm1]; norm_num

theorem fermatFn_isRigid : IsRigid fermatFn := by
  refine ⟨fermatFn_isNatural, fermatFn_not_const, fun p hp => ?_⟩
  apply Set.Subsingleton.finite
  intro n hn m hm
  simp only [Set.mem_setOf_eq, fermatFn, PNat.add_coe, PNat.pow_coe,
    PNat.val_ofNat] at hn hm
  have h1 := orderOf_two_of_dvd_fermat hp hn
  have h2 := orderOf_two_of_dvd_fermat hp hm
  rw [h1] at h2
  have := Nat.pow_right_injective (le_refl 2) h2
  exact PNat.coe_injective (by omega)

theorem fermat_of_rigid (h : ∀ f : ℕ+ → ℕ+, IsRigid f → ∃ n, 1 < (f n : ℕ) ∧ ¬ (f n : ℕ).Prime) :
    {n : ℕ+ | ¬ Nat.Prime (fermatFn n : ℕ)}.Infinite :=
  corollary_3_2 (conjecture_iff_rigid.mpr h)

end SPrimes
