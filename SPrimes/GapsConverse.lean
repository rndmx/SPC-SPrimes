import SPrimes.GapsDepth
import SPrimes.SylowPowers
import SPrimes.RigidExamples

/-!
# Section 5: Theorem 5.1 for arbitrary maps, Proposition 5.9 (prop:conv) and the paragraph after it

* Paragraph after Theorem 5.1 (arbitrary maps `X, Y, h : ℕ+ → ℕ+`): `thm_5_1_maps_i`,
  `thm_5_1_maps_ii`, `thm_5_1_maps_iii`, example `six_pow_maps`.
* Proposition 5.9: `prop_5_9`.
* Paragraph after Proposition 5.9: `prop_5_9_iff`, `two_pow_odd_mul_isRigid`,
  `two_pow_two_pow_not_depth_one`, `two_pow_two_pow_depth_two`.
-/

namespace SPrimes

open SPCL Finset Filter

/-! ### Theorem 5.1 for arbitrary maps -/

/-- Theorem 5.1 (i) for arbitrary maps. -/
theorem thm_5_1_maps_i {r : ℕ} (hr : r.Prime) (X Y h : ℕ+ → ℕ+)
    (hcop : ∀ n, Nat.Coprime (X n) (Y n)) (n : ℕ+) {p : ℕ} (hp : p.Prime) (hpr : p ≠ r)
    (hpF : p ∣ phiFn r X Y h n) : p ≡ 1 [MOD r ^ ((h n : ℕ).factorization r + 1)] :=
  prime_dvd_Phi hr (hcop n) (h n).pos hp hpr hpF

/-- Theorem 5.1 (ii) for arbitrary maps. -/
theorem thm_5_1_maps_ii {r : ℕ} (hr : r.Prime) (X Y h : ℕ+ → ℕ+) (n : ℕ+) :
    r ∣ phiFn r X Y h n ↔ (X n : ℕ) ^ (h n : ℕ) ≡ (Y n : ℕ) ^ (h n : ℕ) [MOD r] :=
  r_dvd_Phi_iff hr _ _

lemma two_pow_le_Phi {r : ℕ} (hr : r.Prime) {x y H : ℕ} (hxy : 2 ≤ x ∨ 2 ≤ y) :
    2 ^ H ≤ Phi r (x ^ H) (y ^ H) := by
  unfold Phi
  rcases hxy with h2 | h2
  · have hle := Finset.single_le_sum (f := fun i => (x ^ H) ^ i * (y ^ H) ^ (r - 1 - i))
      (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (show r - 1 < r by have := hr.pos; omega))
    simp only [Nat.sub_self, pow_zero, mul_one] at hle
    refine le_trans ?_ hle
    calc 2 ^ H ≤ x ^ H := Nat.pow_le_pow_left h2 _
      _ ≤ (x ^ H) ^ (r - 1) := Nat.le_self_pow (by have := hr.two_le; omega) _
  · have hle := Finset.single_le_sum (f := fun i => (x ^ H) ^ i * (y ^ H) ^ (r - 1 - i))
      (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr hr.pos)
    simp only [pow_zero, one_mul, Nat.sub_zero] at hle
    refine le_trans ?_ hle
    calc 2 ^ H ≤ y ^ H := Nat.pow_le_pow_left h2 _
      _ ≤ (y ^ H) ^ (r - 1) := Nat.le_self_pow (by have := hr.two_le; omega) _

lemma eventually_not_dvd_of_finite {g : ℕ+ → ℕ} {q : ℕ} (hfin : {n : ℕ+ | q ∣ g n}.Finite) :
    ∃ n₁ : ℕ+, ∀ n, n₁ ≤ n → ¬ q ∣ g n := by
  obtain ⟨B, hB⟩ := hfin.bddAbove
  refine ⟨B + 1, fun n hn hd => ?_⟩
  have h1 : n ≤ B := hB hd
  have h2 : B < B + 1 := PNat.lt_add_right B 1
  exact absurd (lt_of_lt_of_le h2 hn) (not_lt.mpr h1)

/-- Theorem 5.1 (iii) for arbitrary maps `X, Y, h : ℕ+ → ℕ+`: if `r ∤ F(n)` for all large `n`,
then every prime divides only finitely many values of `F = Φ_r(X^h, Y^h)`, and `F(n) → ∞`
(rigidity in the sense of Remark 2.3). -/
theorem thm_5_1_maps_iii {r : ℕ} (hr : r.Prime) (X Y h : ℕ+ → ℕ+)
    (hcop : ∀ n, Nat.Coprime (X n) (Y n))
    (hv : Tendsto (fun n => (h n : ℕ).factorization r) atTop atTop)
    (hev : ∀ᶠ n in atTop, ¬ r ∣ phiFn r X Y h n) :
    Tendsto (phiFn r X Y h) atTop atTop ∧
      ∀ p : ℕ, p.Prime → {n : ℕ+ | p ∣ phiFn r X Y h n}.Finite := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨?_, fun p hp => ?_⟩
  · -- F(n) ≥ 2^{h(n)} → ∞
    have hh : Tendsto (fun n => (h n : ℕ)) atTop atTop := tendsto_of_factorization hv
    have h2 : Tendsto (fun n => 2 ^ (h n : ℕ)) atTop atTop :=
      tendsto_atTop_mono (fun n => (Nat.lt_two_pow_self).le) hh
    refine tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨N, fun n hn => ?_⟩) h2
    have hxy : 2 ≤ (X n : ℕ) ∨ 2 ≤ (Y n : ℕ) := by
      by_contra hcon
      push Not at hcon
      have hX : (X n : ℕ) = 1 := by have := (X n).pos; omega
      have hY : (Y n : ℕ) = 1 := by have := (Y n).pos; omega
      apply hN n hn
      simp [phiFn, hX, hY, Phi_one_one]
    exact two_pow_le_Phi hr hxy
  · by_cases hpr : p = r
    · subst hpr
      apply (Set.finite_Iio N).subset
      intro n hn
      by_contra hcon
      simp only [Set.mem_Iio, not_lt] at hcon
      exact hN n hcon hn
    · obtain ⟨M, hM⟩ := eventually_atTop.mp ((tendsto_atTop.mp hv) p)
      apply (Set.finite_Iio M).subset
      intro n hn
      by_contra hcon
      simp only [Set.mem_Iio, not_lt] at hcon
      have h1 := prime_dvd_Phi hr (hcop n) (h n).pos hp hpr hn
      have h2 : r ^ ((h n : ℕ).factorization r + 1) ∣ p - 1 :=
        (Nat.modEq_iff_dvd' hp.one_le).mp h1.symm
      have h3 : r ^ ((h n : ℕ).factorization r + 1) ≤ p - 1 :=
        Nat.le_of_dvd (by have := hp.two_le; omega) h2
      have h4 : p ≤ (h n : ℕ).factorization r := hM n hcon
      have h5 : p < r ^ p := Nat.lt_pow_self hr.one_lt
      have h6 : r ^ p ≤ r ^ ((h n : ℕ).factorization r + 1) :=
        Nat.pow_le_pow_right hr.pos (by omega)
      omega

/-- Example after Theorem 5.1: `6^{h(n)} + 1` is rigid in the sense of Remark 2.3 for every map
`h : ℕ+ → ℕ+` with `v_2(h(n)) → ∞`. -/
theorem six_pow_maps (h : ℕ+ → ℕ+)
    (hv : Tendsto (fun n => (h n : ℕ).factorization 2) atTop atTop) :
    Tendsto (fun n => 6 ^ (h n : ℕ) + 1) atTop atTop ∧
      ∀ p : ℕ, p.Prime → {n : ℕ+ | p ∣ 6 ^ (h n : ℕ) + 1}.Finite := by
  have hpt : ∀ n, phiFn 2 (fun _ => 6) (fun _ => 1) h n = 6 ^ (h n : ℕ) + 1 := fun n => by
    simp [phiFn, Phi_two]
  have key := thm_5_1_maps_iii Nat.prime_two (fun _ => 6) (fun _ => 1) h (fun _ => by decide) hv
    (Eventually.of_forall fun n hn => by
      rw [hpt] at hn
      have : (6 : ℕ) ^ (h n : ℕ) % 2 = 0 := by
        rw [Nat.pow_mod]; simp [Nat.zero_pow (h n).pos]
      omega)
  have hfun : phiFn 2 (fun _ => 6) (fun _ => 1) h = fun n => 6 ^ (h n : ℕ) + 1 := funext hpt
  rw [hfun] at key
  exact key

/-! ### Proposition 5.9 -/

/-- The key step of the proof of Proposition 5.9: if `p ≠ r` divides `Φ_r(x^s, y^s)`, then `p`
divides `Φ_r(x^{st}, y^{st})` for every `t` prime to `r`. -/
lemma dvd_Phi_pow_mul {r p x y s t : ℕ} (hr : r.Prime) (hp : p.Prime) (hpr : p ≠ r)
    (hcop : Nat.Coprime x y) (hs : 0 < s) (hrt : ¬ r ∣ t)
    (hG : p ∣ Phi r (x ^ s) (y ^ s)) : p ∣ Phi r (x ^ (s * t)) (y ^ (s * t)) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hrF : (r : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h; exact hpr ((Nat.prime_dvd_prime_iff_eq hp hr).mp h)
  have hG0 : ((Phi r (x ^ s) (y ^ s) : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hG
  rw [Phi_cast] at hG0
  push_cast at hG0
  have hy : (y : ZMod p) ≠ 0 := by
    intro hy0
    have hsum : ∑ i ∈ range r, ((x : ZMod p) ^ s) ^ i * ((y : ZMod p) ^ s) ^ (r - 1 - i) =
        ((x : ZMod p) ^ s) ^ (r - 1) := by
      rw [Finset.sum_eq_single (r - 1)]
      · simp
      · intro i hi hne
        have : 0 < r - 1 - i := by have := Finset.mem_range.mp hi; omega
        rw [hy0, zero_pow hs.ne', zero_pow this.ne', mul_zero]
      · intro h; exact absurd (Finset.mem_range.mpr (by have := hr.pos; omega)) h
    rw [hsum] at hG0
    have hx0 : (x : ZMod p) = 0 := pow_eq_zero_iff hs.ne' |>.mp (pow_eq_zero_iff
      (by have := hr.two_le; omega) |>.mp hG0)
    have h1 : p ∣ x := (ZMod.natCast_eq_zero_iff _ _).mp hx0
    have h2 : p ∣ y := (ZMod.natCast_eq_zero_iff _ _).mp hy0
    have hg := Nat.dvd_gcd h1 h2
    rw [hcop.gcd_eq_one] at hg
    exact hp.one_lt.ne' (Nat.dvd_one.mp hg)
  rw [geom_two_var _ _ (pow_ne_zero _ hy), mul_eq_zero] at hG0
  have hw := hG0.resolve_left (pow_ne_zero _ (pow_ne_zero _ hy))
  rw [geom_eq_zero_iff hr hrF] at hw
  rw [← ZMod.natCast_eq_zero_iff, Phi_cast]
  push_cast
  rw [geom_two_var _ _ (pow_ne_zero _ hy), mul_eq_zero]
  right
  rw [geom_eq_zero_iff hr hrF, pow_mul, pow_mul, ← div_pow]
  have ht0 : t ≠ 0 := by rintro rfl; exact hrt (dvd_zero r)
  rw [orderOf_pow' _ ht0, hw, Nat.Coprime.gcd_eq_one ((Nat.Prime.coprime_iff_not_dvd hr).mpr hrt),
    Nat.div_one]

/-- Factorization is constant on a residue class modulo `r^E` when it is `< E`. -/
lemma factorization_eq_of_modEq {r a b E : ℕ} (hr : r.Prime) (ha : 0 < a) (hb : 0 < b)
    (hab : a ≡ b [MOD r ^ E]) (hbE : b.factorization r < E) :
    a.factorization r = b.factorization r := by
  set v := b.factorization r
  have h1 : r ^ v ∣ b := Nat.ordProj_dvd b r
  have h2 : r ^ v ∣ r ^ E := pow_dvd_pow r hbE.le
  have h3 : r ^ v ∣ a := (hab.dvd_iff h2).mpr h1
  have h4 : v ≤ a.factorization r := (hr.pow_dvd_iff_le_factorization ha.ne').mp h3
  by_contra hne
  have h5 : r ^ (v + 1) ∣ a := (hr.pow_dvd_iff_le_factorization ha.ne').mpr (by omega)
  have h6 : r ^ (v + 1) ∣ r ^ E := pow_dvd_pow r hbE
  have h7 : r ^ (v + 1) ∣ b := (hab.dvd_iff h6).mp h5
  exact Nat.pow_succ_factorization_not_dvd hb.ne' hr h7

/-- `n + j` as an element of `ℕ+`. -/
def shP (n : ℕ+) (j : ℕ) : ℕ+ := ⟨n + j, Nat.add_pos_left n.pos j⟩

lemma per_iter {g : ℕ+ → ℕ} {M : ℕ} {n₀ T : ℕ+}
    (h : ∀ n, n₀ ≤ n → g (n + T) ≡ g n [MOD M]) :
    ∀ j : ℕ, ∀ n, n₀ ≤ n → g (shP n (j * T)) ≡ g n [MOD M] := by
  intro j
  induction j with
  | zero => intro n _; simp only [zero_mul]; rfl
  | succ j ih =>
    intro n hn
    have e : shP n ((j + 1) * T) = shP n (j * T) + T := PNat.eq (by simp [shP]; ring)
    have hle : n₀ ≤ shP n (j * T) := le_trans hn (show (n : ℕ) ≤ n + j * T by omega)
    rw [e]; exact (h _ hle).trans (ih n hn)

/-- **Proposition 5.9.** Let `r` be a prime and `X, Y, h` natural functions such that `X` and `Y`
have depth `≤ 1` and `gcd(X(n), Y(n)) = 1` for all `n`. If `v_r(h(n))` does not tend to
infinity, then `F = Φ_r(X^h, Y^h)` is not rigid. -/
theorem prop_5_9 {r : ℕ} (hr : r.Prime) {X Y h : ℕ+ → ℕ+} (hX1 : HasDepthLE X 1)
    (hY1 : HasDepthLE Y 1) (hh : IsNatural h) (hcop : ∀ n, Nat.Coprime (X n) (Y n))
    (hv : ¬ Tendsto (fun n => (h n : ℕ).factorization r) atTop atTop) :
    ¬ IsRigid (pf (phiFn r X Y h)) := by
  intro hrig
  set F := phiFn r X Y h with hFdef
  have hval : ∀ n, (pf F n : ℕ) = F n := pf_val (phiFn_pos hr.pos _ _ _)
  have hfin : ∀ p, p.Prime → {n : ℕ+ | p ∣ F n}.Finite := fun p hp => by
    simpa [hval] using hrig.2.2 p hp
  obtain ⟨n1, hn1⟩ := eventually_not_dvd_of_finite (hfin r hr)
  obtain ⟨E, hE⟩ : ∃ E, ∀ N : ℕ+, ∃ n, N ≤ n ∧ (h n : ℕ).factorization r < E := by
    by_contra hcon
    push Not at hcon
    apply hv
    rw [tendsto_atTop]; intro b; rw [eventually_atTop]
    exact hcon b
  obtain ⟨n₀, T, hT⟩ := evPeriodic hh (M := r ^ E) (pow_pos hr.pos E)
  obtain ⟨ns, hns, hvE⟩ := hE (max n₀ n1)
  have hns0 : n₀ ≤ ns := le_trans (le_max_left _ _) hns
  have hns1 : n1 ≤ ns := le_trans (le_max_right _ _) hns
  set v := (h ns : ℕ).factorization r with hvdef
  set s := r ^ v with hsdef
  have hs : 0 < s := pow_pos hr.pos v
  -- G = Φ_r(X^s, Y^s)
  set G : ℕ+ → ℕ := phiFn r X Y (fun _ => ⟨s, hs⟩) with hGdef
  have hGval : ∀ n, G n = Phi r ((X n : ℕ) ^ s) ((Y n : ℕ) ^ s) := fun n => rfl
  -- r ∤ F(ns)
  have hFns : ¬ r ∣ F ns := hn1 ns hns1
  -- decomposition h(ns) = s * t, r ∤ t; and the same for h(n) along the progression
  have hdec : ∀ n, (h n : ℕ).factorization r = v →
      ∃ t, (h n : ℕ) = s * t ∧ ¬ r ∣ t := by
    intro n hn
    refine ⟨(h n : ℕ) / r ^ v, ?_, ?_⟩
    · rw [hsdef, ← hn]; exact (Nat.ordProj_mul_ordCompl_eq_self _ _).symm
    · rw [← hn]; exact Nat.not_dvd_ordCompl hr (h n).ne_zero
  -- X(ns) ≥ 2 or Y(ns) ≥ 2
  have hxy : 2 ≤ (X ns : ℕ) ∨ 2 ≤ (Y ns : ℕ) := by
    by_contra hcon
    push Not at hcon
    have hX : (X ns : ℕ) = 1 := by have := (X ns).pos; omega
    have hY : (Y ns : ℕ) = 1 := by have := (Y ns).pos; omega
    apply hFns
    simp [hFdef, phiFn, hX, hY, Phi_one_one]
  -- r ∤ G(ns)
  have hGns : ¬ r ∣ G ns := by
    intro hd
    rw [hGval, r_dvd_Phi_iff hr] at hd
    obtain ⟨t, ht, -⟩ := hdec ns rfl
    apply hFns
    rw [hFdef, phiFn, r_dvd_Phi_iff hr, ht, pow_mul, pow_mul]
    exact hd.pow t
  have hG2 : 2 ≤ G ns := by
    rw [hGval]
    exact le_trans (Nat.le_self_pow hs.ne' 2 |>.trans' (by omega)) (two_pow_le_Phi hr hxy)
  set p := (G ns).minFac with hpdef
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpG : p ∣ G ns := Nat.minFac_dvd _
  have hpr : p ≠ r := fun h => hGns (h ▸ hpG)
  -- G has depth ≤ 1
  have hGd : DepthFn 1 G := by
    have hXd := DepthFn.of_hasDepthLE hX1
    have hYd := DepthFn.of_hasDepthLE hY1
    show DepthFn 1 (fun n => ∑ i ∈ range r, ((X n : ℕ) ^ s) ^ i * ((Y n : ℕ) ^ s) ^ (r - 1 - i))
    exact DepthFn.sum_range hr.pos fun i _ =>
      ((hXd.pow_const s).pow_const i).mul ((hYd.pow_const s).pow_const (r - 1 - i))
  have hGpos : ∀ n, 0 < G n := phiFn_pos hr.pos _ _ _
  have hGdvd := depth_le_one_dvd hGd.hasDepthLE_pf ns hp (by rw [pf_val hGpos]; exact hpG)
  -- the progression
  set P := p * (p - 1) with hPdef
  have hP : 0 < P := Nat.mul_pos hp.pos (by have := hp.two_le; omega)
  have hprog : ∀ j : ℕ, p ∣ F (shP ns (j * (T * P))) := by
    intro j
    set n := shP ns (j * (T * P))
    have hGn : p ∣ G n := by
      have := hGdvd (j * T)
      rw [pf_val hGpos] at this
      have e : n = ⟨ns + j * T * (p * (p - 1)), Nat.add_pos_left ns.pos _⟩ :=
        PNat.eq (by simp [n, shP, hPdef]; ring)
      rw [e]; exact this
    have hhn : (h n : ℕ) ≡ h ns [MOD r ^ E] := by
      have := per_iter (g := fun n => (h n : ℕ)) hT (j * P) ns hns0
      have e : n = shP ns (j * P * T) := PNat.eq (by simp [n, shP]; ring)
      rw [e]; exact this
    have hvn : (h n : ℕ).factorization r = v :=
      factorization_eq_of_modEq hr (h n).pos (h ns).pos hhn hvE
    obtain ⟨t, ht, hrt⟩ := hdec n hvn
    rw [hGval] at hGn
    show p ∣ Phi r ((X n : ℕ) ^ (h n : ℕ)) ((Y n : ℕ) ^ (h n : ℕ))
    rw [ht]
    exact dvd_Phi_pow_mul hr hp hpr (hcop n) hs hrt hGn
  -- infinitely many n
  apply Set.infinite_of_injective_forall_mem (f := fun j : ℕ => shP ns (j * (T * P))) _ hprog
    (hfin p hp)
  intro a b hab
  have := congrArg PNat.val hab
  simp only [shP, PNat.mk_coe] at this
  have hTP : 0 < (T : ℕ) * P := Nat.mul_pos T.pos hP
  exact Nat.eq_of_mul_eq_mul_right hTP (by omega)

/-! ### The paragraph after Proposition 5.9 -/

/-- With Theorem 5.1 (iii): for `X, Y, h` as in Proposition 5.9, `Φ_r(X^h, Y^h)` is rigid if and
only if `v_r(h(n)) → ∞` and `r` divides only finitely many of its values. -/
theorem prop_5_9_iff {r : ℕ} (hr : r.Prime) {X Y h : ℕ+ → ℕ+} (hX1 : HasDepthLE X 1)
    (hY1 : HasDepthLE Y 1) (hh : IsNatural h) (hcop : ∀ n, Nat.Coprime (X n) (Y n)) :
    IsRigid (pf (phiFn r X Y h)) ↔
      Tendsto (fun n => (h n : ℕ).factorization r) atTop atTop ∧
        {n : ℕ+ | r ∣ phiFn r X Y h n}.Finite := by
  have hval : ∀ n, (pf (phiFn r X Y h) n : ℕ) = phiFn r X Y h n :=
    pf_val (phiFn_pos hr.pos _ _ _)
  have hX : IsNatural X := by obtain ⟨e, -, rfl, -⟩ := hX1; exact Expr.isNatural_eval e
  have hY : IsNatural Y := by obtain ⟨e, -, rfl, -⟩ := hY1; exact Expr.isNatural_eval e
  constructor
  · intro hrig
    refine ⟨?_, by simpa [hval] using hrig.2.2 r hr⟩
    by_contra hv
    exact prop_5_9 hr hX1 hY1 hh hcop hv hrig
  · rintro ⟨hv, hfin⟩
    obtain ⟨n1, hn1⟩ := eventually_not_dvd_of_finite hfin
    exact phiFn_isRigid hr hX hY hh hcop hv (eventually_atTop.mpr ⟨n1, hn1⟩)

/-- `2^{(2n+1) 2^n} + 1` is rigid (Theorem 5.1 with base `2`, `Y = 1`, exponent `(2n+1)2^n`). -/
theorem two_pow_odd_mul_isRigid :
    IsRigid (pf (fun n => 2 ^ ((2 * (n : ℕ) + 1) * 2 ^ (n : ℕ)) + 1)) := by
  have hh : IsNatural (fun n : ℕ+ => (2 * n + 1) * (2 : ℕ+) ^ (n : ℕ)) :=
    ((IsNatural.const 2).mul IsNatural.id |>.add (IsNatural.const 1)).mul
      ((IsNatural.const 2).elev IsNatural.id)
  have hv : Tendsto (fun n : ℕ+ =>
      ((((2 * n + 1) * (2 : ℕ+) ^ (n : ℕ) : ℕ+) : ℕ)).factorization 2) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) tendsto_pnat_coe
    simp only [PNat.mul_coe, PNat.add_coe, PNat.pow_coe, PNat.val_ofNat]
    rw [Nat.factorization_mul (by omega) (by positivity), Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_same]
    omega
  have := rigid_two (X := fun _ => 2) (Y := fun _ => 1)
    (h := fun n : ℕ+ => (2 * n + 1) * (2 : ℕ+) ^ (n : ℕ))
    (IsNatural.const 2) (IsNatural.const 1) hh (fun n => by decide) hv (fun n => by decide)
  simpa [PNat.pow_coe, PNat.mul_coe] using this

/-- The function `X(n) = 2^{2^n}`. -/
def twoTwoPow : ℕ+ → ℕ+ := fun n => (2 : ℕ+) ^ (((2 : ℕ+) ^ (n : ℕ) : ℕ+) : ℕ)

/-- The depth hypothesis of Proposition 5.9 cannot be dropped: `X = 2^{2^n}` does not have
depth `≤ 1`. -/
theorem two_pow_two_pow_not_depth_one : ¬ HasDepthLE twoTwoPow 1 := by
  intro hX1
  have hY1 : HasDepthLE (fun _ => (1 : ℕ+)) 1 := hasDepthLE_iff.mpr ⟨.const 1, rfl, zero_le_one⟩
  have hh : IsNatural (fun n : ℕ+ => 2 * n + 1) :=
    (IsNatural.const 2).mul IsNatural.id |>.add (IsNatural.const 1)
  have hv : ¬ Tendsto (fun n : ℕ+ => (((2 * n + 1 : ℕ+)) : ℕ).factorization 2) atTop atTop := by
    intro ht
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_atTop.mp ht) 1)
    have := hN N le_rfl
    have hodd : ¬ 2 ∣ (((2 * N + 1 : ℕ+)) : ℕ) := by
      simp only [PNat.add_coe, PNat.mul_coe, PNat.val_ofNat]; omega
    rw [Nat.factorization_eq_zero_of_not_dvd hodd] at this
    omega
  apply prop_5_9 Nat.prime_two hX1 hY1 hh (fun n => Nat.coprime_one_right _) hv
  have heq : pf (phiFn 2 twoTwoPow (fun _ => 1) (fun n => 2 * n + 1)) =
      pf (fun n => 2 ^ ((2 * (n : ℕ) + 1) * 2 ^ (n : ℕ)) + 1) := by
    funext n
    simp only [pf, phiFn, Phi_two, twoTwoPow, PNat.pow_coe, PNat.add_coe, PNat.mul_coe,
      PNat.val_ofNat, one_pow, ← pow_mul]
    ring_nf
  rw [heq]; exact two_pow_odd_mul_isRigid

/-- `X = 2^{2^n}` has depth `2`. -/
theorem two_pow_two_pow_depth_two : HasDepthLE twoTwoPow 2 ∧ ¬ HasDepthLE twoTwoPow 1 := by
  refine ⟨hasDepthLE_iff.mpr ⟨.pow (.const 2) (.pow (.const 2) .var), rfl, ?_⟩,
    two_pow_two_pow_not_depth_one⟩
  have hc : ¬ (Expr.pow (.const 2) .var).IsConst := by
    rintro ⟨c, hc⟩
    have h1 := hc 1; have h2 := hc 2
    rw [← h2] at h1
    have := congrArg PNat.val h1
    simp [Expr.eval, PNat.pow_coe] at this
  simp only [Expr.depth, if_neg hc, if_neg Expr.not_isConst_var]
  omega

#print axioms thm_5_1_maps_i
#print axioms thm_5_1_maps_ii
#print axioms thm_5_1_maps_iii
#print axioms six_pow_maps
#print axioms prop_5_9
#print axioms prop_5_9_iff
#print axioms two_pow_odd_mul_isRigid
#print axioms two_pow_two_pow_not_depth_one
#print axioms two_pow_two_pow_depth_two

end SPrimes
