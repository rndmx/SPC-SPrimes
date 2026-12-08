import SPrimes.AroundProblemRcyc
import SPrimes.TableCheck

/-!
# The computation over 8325 triples (paper v44, Section 13, "A computation"): checker

A polynomial `Q = a₀ + a₁ y + ⋯` is a coefficient list `[a₀, a₁, …]` (`polyOfList`).
A certificate `(p, N, T)` for a triple `(Q, b, r)` asserts `p > 1`, `N, T ≥ 1`,
`b^(r^(N+T)) ≡ b^(r^N) (mod p)` (so the residue `b^(r^N) mod p` lies in the periodic part) and
`Q(b^(r^N) mod p) ≡ 0 (mod p)`; it is checked by `checkCert` (modular iteration `rIter`).
`checkCert_sound`: then a prime (the least prime factor of `p`) divides `Q(b^(r^n))` for all `n`
in the progression `N + kT`, so the map is not rigid.

The 18 triples without certificate (`survivors`) are rigid by Proposition 13.2
(`survivor_rigid`); the 7 other triples `(Φ_d, b, r)` with `r ∣ d` have `r` dividing all values
(`nonrigid_cyclotomic_dvd`).
-/

namespace SPrimes

open Filter Polynomial

/-- The polynomial `a₀ + a₁ y + a₂ y² + ⋯` of a coefficient list. -/
noncomputable def polyOfList : List ℤ → ℤ[X]
  | [] => 0
  | a :: l => C a + X * polyOfList l

/-- Horner evaluation. -/
def hornerZ : List ℤ → ℤ → ℤ
  | [], _ => 0
  | a :: l, x => a + x * hornerZ l x

lemma eval_polyOfList (l : List ℤ) (x : ℤ) : (polyOfList l).eval x = hornerZ l x := by
  induction l with
  | nil => simp [polyOfList, hornerZ]
  | cons a l ih => simp [polyOfList, hornerZ, ih]

/-- `b^(r^n) mod p`, computed by iteration. -/
def xsq (b r p n : ℕ) : ℕ := rIter r (b % p) p n

lemma xsq_eq (b r p n : ℕ) : xsq b r p n = b ^ r ^ n % p := rIter_eq r b p n

def checkCert (l : List ℤ) (b r p N T : ℕ) : Bool :=
  decide (1 < p) && decide (0 < N) && decide (0 < T) &&
    (xsq b r p (N + T) == xsq b r p N) && (hornerZ l (xsq b r p N) % (p : ℤ) == 0)

lemma pow_progression {b r p N T : ℕ} (h : b ^ r ^ (N + T) ≡ b ^ r ^ N [MOD p]) :
    ∀ k : ℕ, b ^ r ^ (N + k * T) ≡ b ^ r ^ N [MOD p] := by
  intro k
  induction k with
  | zero => rw [zero_mul, add_zero]
  | succ k ih =>
    have e1 : b ^ r ^ (N + (k + 1) * T) = (b ^ r ^ (N + T)) ^ r ^ (k * T) := by
      rw [← pow_mul, ← pow_add]; ring_nf
    have e2 : b ^ r ^ (N + k * T) = (b ^ r ^ N) ^ r ^ (k * T) := by
      rw [← pow_mul, ← pow_add]
    rw [e1]
    exact (h.pow _).trans (e2 ▸ ih)

/-- Soundness of a certificate: `p` divides `Q(b^(r^(N + kT)))` for every `k`. -/
theorem checkCert_dvd {l : List ℤ} {b r p N T : ℕ} (h : checkCert l b r p N T = true) (k : ℕ) :
    (p : ℤ) ∣ (polyOfList l).eval ((b : ℤ) ^ r ^ (N + k * T)) := by
  simp only [checkCert, xsq_eq, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨_, _⟩, _⟩, hper⟩, hzero⟩ := h
  have hk := pow_progression hper k
  set y := b ^ r ^ N
  have h1 : (p : ℤ) ∣ (polyOfList l).eval ((y % p : ℕ) : ℤ) := by
    rw [eval_polyOfList]; exact Int.dvd_of_emod_eq_zero hzero
  have h2 : (p : ℤ) ∣ ((b ^ r ^ (N + k * T) : ℕ) : ℤ) - ((y % p : ℕ) : ℤ) := by
    have : b ^ r ^ (N + k * T) ≡ y % p [MOD p] := hk.trans (Nat.mod_modEq y p).symm
    exact (Nat.modEq_iff_dvd.mp this.symm)
  have h3 := (h2.trans (sub_dvd_eval_sub _ _ (polyOfList l)))
  have := dvd_add h3 h1
  rw [sub_add_cancel] at this
  exact_mod_cast this

/-- A certificate gives a prime dividing infinitely many values: the map is not rigid. -/
theorem checkCert_sound {l : List ℤ} {b r p N T : ℕ} (h : checkCert l b r p N T = true) :
    ∃ q : ℕ, q.Prime ∧
      {n : ℕ+ | (q : ℤ) ∣ (polyOfList l).eval ((b : ℤ) ^ r ^ (n : ℕ))}.Infinite := by
  have h' := h
  simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h'
  obtain ⟨⟨⟨⟨hp, hN⟩, hT⟩, _⟩, _⟩ := h'
  refine ⟨p.minFac, Nat.minFac_prime (by omega), ?_⟩
  apply infinite_of_progression' (N := ⟨N, hN⟩) hT
  intro k n hn
  simp only [Set.mem_setOf_eq]
  rw [hn]
  exact (Int.natCast_dvd_natCast.mpr (Nat.minFac_dvd p)).trans (checkCert_dvd h k)

/-- The fifteen pairs `(b, r)`, `b ∈ {2,3,5,6,10}`, `r ∈ {2,3,5}`. -/
def boxPairs : List (ℕ × ℕ) :=
  [(2, 2), (2, 3), (2, 5), (3, 2), (3, 3), (3, 5), (5, 2), (5, 3), (5, 5), (6, 2), (6, 3), (6, 5),
    (10, 2), (10, 3), (10, 5)]

/-- The 18 triples without certificate. -/
def survivors : List (List ℤ × ℕ × ℕ) :=
  [([1, 1], 2, 2), ([1, 1], 6, 2), ([1, 1], 10, 2), ([1, -1, 1], 2, 2), ([1, -1, 1], 3, 2),
    ([1, -1, 1], 3, 3), ([1, -1, 1], 5, 2), ([1, -1, 1], 6, 2), ([1, -1, 1], 6, 3),
    ([1, -1, 1], 10, 2), ([1, -1, 1], 10, 3), ([1, 0, 1], 2, 2), ([1, 0, 1], 6, 2),
    ([1, 0, 1], 10, 2), ([1, 1, 1], 2, 3), ([1, 1, 1], 3, 3), ([1, 1, 1], 5, 3), ([1, 1, 1], 6, 3)]

/-- A row: a polynomial and, for each pair `(b, r)`, a certificate or `none`. -/
abbrev BoxRow := List ℤ × List (ℕ × ℕ × Option (ℕ × ℕ × ℕ))

def checkEntry (l : List ℤ) : ℕ × ℕ × Option (ℕ × ℕ × ℕ) → Bool
  | (b, r, none) => survivors.contains (l, b, r)
  | (b, r, some (p, N, T)) => checkCert l b r p N T

def checkRow (row : BoxRow) : Bool :=
  (row.2.map fun e => (e.1, e.2.1)) == boxPairs && row.2.all (checkEntry row.1)

/-- For a checked row, every triple `(Q, b, r)` is a survivor or not rigid. -/
theorem checkRow_sound {row : BoxRow} (h : checkRow row = true) {b r : ℕ}
    (hbr : (b, r) ∈ boxPairs) :
    (row.1, b, r) ∈ survivors ∨ ∃ q : ℕ, q.Prime ∧
      {n : ℕ+ | (q : ℤ) ∣ (polyOfList row.1).eval ((b : ℤ) ^ r ^ (n : ℕ))}.Infinite := by
  simp only [checkRow, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨hmap, hall⟩ := h
  rw [← hmap, List.mem_map] at hbr
  obtain ⟨⟨b', r', c⟩, hmem, he⟩ := hbr
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have := hall _ hmem
  rcases c with _ | ⟨p, N, T⟩
  · left; simpa [checkEntry] using this
  · right; exact checkCert_sound this

/-! ### The survivors are rigid (Proposition 13.2) -/

lemma polyOfList_phi2 : polyOfList [1, 1] = cyclotomic 2 ℤ := by
  rw [cyclotomic_two]; simp [polyOfList]; ring

lemma polyOfList_phi3 : polyOfList [1, 1, 1] = cyclotomic 3 ℤ := by
  rw [cyclotomic_three]; simp [polyOfList]; ring

lemma polyOfList_phi4 : polyOfList [1, 0, 1] = cyclotomic 4 ℤ := by
  rw [show (4 : ℕ) = 2 ^ (1 + 1) by norm_num, cyclotomic_prime_pow_eq_geom_sum Nat.prime_two]
  simp [polyOfList, Finset.sum_range_succ]; ring

lemma polyOfList_phi6 : polyOfList [1, -1, 1] = cyclotomic 6 ℤ := by
  rw [cyclotomic_six]; simp [polyOfList]; ring

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

lemma omega_three_neg_one {b : ℕ} (hb : (3 : ℤ) ∣ (b : ℤ) + 1) : omega 3 (b : ℤ) = -1 := by
  refine (eq_omega_of_pow_eq_self (by norm_num) ?_).symm
  have := map_dvd (Int.castRingHom ℤ_[3]) hb
  simpa using this

lemma omega_three_one {b : ℕ} (hb : (3 : ℤ) ∣ (b : ℤ) - 1) : omega 3 (b : ℤ) = 1 := by
  refine (eq_omega_of_pow_eq_self (by norm_num) ?_).symm
  have := map_dvd (Int.castRingHom ℤ_[3]) hb
  simpa using this

lemma orderOf_neg_one_padic : orderOf (-1 : ℤ_[3]) = 2 := by
  apply orderOf_eq_prime (by norm_num)
  intro h
  have : (2 : ℤ_[3]) = 0 := by
    have h2 : (2 : ℤ_[3]) = 1 - (-1) := by ring
    rw [h2, h, sub_self]
  exact two_ne_zero this

lemma ordCompl_two_two : ordCompl[2] 2 = 1 := by
  rw [Nat.Prime.factorization_self Nat.prime_two]; norm_num
lemma ordCompl_two_four : ordCompl[2] 4 = 1 := by
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.Prime.factorization_pow Nat.prime_two]; simp
lemma ordCompl_two_six : ordCompl[2] 6 = 3 := by
  rw [show (6 : ℕ) = 2 ^ 1 * 3 by norm_num, Nat.ordCompl_mul, Nat.ordCompl_self_pow Nat.prime_two]
  simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ 2 ∣ 3 by decide)]
lemma ordCompl_three_three : ordCompl[3] 3 = 1 := by
  rw [Nat.Prime.factorization_self Nat.prime_three]; norm_num
lemma ordCompl_three_six : ordCompl[3] 6 = 2 := by
  rw [show (6 : ℕ) = 3 ^ 1 * 2 by norm_num, Nat.ordCompl_mul, Nat.ordCompl_self_pow Nat.prime_three]
  simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ 3 ∣ 2 by decide)]

lemma sA (d : ℕ) (hd : 2 ≤ d) (hrd : 2 ∣ d) (b : ℕ) (hb : 2 ∣ b) :
    aeval (omega 2 (b : ℤ)) (cyclotomic d ℤ) = 1 :=
  prop_Rcyc_b_one b hd hrd (Or.inl (omega_eq_zero (by exact_mod_cast hb)))

lemma sB (d : ℕ) (hd : 2 ≤ d) (hrd : 3 ∣ d) (b : ℕ) (hb : 3 ∣ b) :
    aeval (omega 3 (b : ℤ)) (cyclotomic d ℤ) = 1 :=
  prop_Rcyc_b_one b hd hrd (Or.inl (omega_eq_zero (by exact_mod_cast hb)))

lemma sC (b : ℕ) (hb : Odd b) : aeval (omega 2 (b : ℤ)) (cyclotomic 6 ℤ) = 1 := by
  have h1 : omega 2 (b : ℤ) = 1 := omega_two_odd (by exact_mod_cast hb.natCast)
  refine prop_Rcyc_b_one b (by decide) (by decide) (Or.inr ⟨?_, ?_⟩)
  · rw [h1]; exact one_ne_zero
  · rw [h1, orderOf_one, ordCompl_two_six]; decide

lemma sD (b : ℕ) (hb : (3 : ℤ) ∣ (b : ℤ) + 1) : aeval (omega 3 (b : ℤ)) (cyclotomic 3 ℤ) = 1 := by
  have h1 := omega_three_neg_one hb
  refine prop_Rcyc_b_one b (by decide) (by decide) (Or.inr ⟨?_, ?_⟩)
  · rw [h1]; exact neg_ne_zero.mpr one_ne_zero
  · rw [h1, orderOf_neg_one_padic, ordCompl_three_three]; decide

lemma sE : aeval (omega 3 ((10 : ℕ) : ℤ)) (cyclotomic 6 ℤ) = 1 := by
  have h1 : omega 3 ((10 : ℕ) : ℤ) = 1 := omega_three_one (by norm_num)
  refine prop_Rcyc_b_one 10 (by decide) (by decide) (Or.inr ⟨?_, ?_⟩)
  · rw [h1]; exact one_ne_zero
  · rw [h1, orderOf_one, ordCompl_three_six]; decide

/-- `Φ_d(ω) = 1` for the eighteen survivors. -/
lemma survivor_omega {l : List ℤ} {b r : ℕ} (h : (l, b, r) ∈ survivors) :
    ∃ d, ∃ _ : Fact r.Prime, 2 ≤ d ∧ r ∣ d ∧ polyOfList l = cyclotomic d ℤ ∧
      aeval (omega r b) (cyclotomic d ℤ) = 1 := by
  simp only [survivors, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩
  · exact ⟨2, inferInstance, by decide, by decide, polyOfList_phi2, sA _ (by decide) (by decide) _ (by decide)⟩
  · exact ⟨2, inferInstance, by decide, by decide, polyOfList_phi2, sA _ (by decide) (by decide) _ (by decide)⟩
  · exact ⟨2, inferInstance, by decide, by decide, polyOfList_phi2, sA _ (by decide) (by decide) _ (by decide)⟩
  · exact ⟨6, inferInstance, by decide, by decide, polyOfList_phi6, sA _ (by decide) (by decide) _ (by decide)⟩
  · exact ⟨6, inferInstance, by decide, by decide, polyOfList_phi6, sC _ (by decide)⟩
  · exact ⟨6, inferInstance, by decide, by decide, polyOfList_phi6, sB _ (by decide) (by decide) _ (by decide)⟩
  · exact ⟨6, inferInstance, by decide, by decide, polyOfList_phi6, sC _ (by decide)⟩
  · exact ⟨6, inferInstance, by decide, by decide, polyOfList_phi6, sA _ (by decide) (by decide) _ (by decide)⟩
  · exact ⟨6, inferInstance, by decide, by decide, polyOfList_phi6, sB _ (by decide) (by decide) _ (by decide)⟩
  · exact ⟨6, inferInstance, by decide, by decide, polyOfList_phi6, sA _ (by decide) (by decide) _ (by decide)⟩
  · exact ⟨6, inferInstance, by decide, by decide, polyOfList_phi6, sE⟩
  · exact ⟨4, inferInstance, by decide, by decide, polyOfList_phi4, sA _ (by decide) (by decide) _ (by decide)⟩
  · exact ⟨4, inferInstance, by decide, by decide, polyOfList_phi4, sA _ (by decide) (by decide) _ (by decide)⟩
  · exact ⟨4, inferInstance, by decide, by decide, polyOfList_phi4, sA _ (by decide) (by decide) _ (by decide)⟩
  · exact ⟨3, inferInstance, by decide, by decide, polyOfList_phi3, sD _ (by decide)⟩
  · exact ⟨3, inferInstance, by decide, by decide, polyOfList_phi3, sB _ (by decide) (by decide) _ (by decide)⟩
  · exact ⟨3, inferInstance, by decide, by decide, polyOfList_phi3, sD _ (by decide)⟩
  · exact ⟨3, inferInstance, by decide, by decide, polyOfList_phi3, sB _ (by decide) (by decide) _ (by decide)⟩

/-- The 18 survivors are rigid maps (Proposition 13.2(c)). -/
theorem survivor_rigid {l : List ℤ} {b r : ℕ} (h : (l, b, r) ∈ survivors) :
    ∃ d, ∃ _ : Fact r.Prime, r ∣ d ∧ polyOfList l = cyclotomic d ℤ ∧
      aeval (omega r b) (cyclotomic d ℤ) = 1 ∧ IsRigidMap (cycMap r b d) := by
  obtain ⟨d, hF, hd, hrd, hl, h1⟩ := survivor_omega h
  have hb : 2 ≤ b := by
    simp only [survivors, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    omega
  exact ⟨d, hF, hrd, hl, h1, (prop_Rcyc_c hb hd hrd).mpr h1⟩

/-! ### The seven other cyclotomic triples: `r` divides every value -/

/-- The 7 triples `(Φ_d, b, r)` with `r ∣ d` and `Φ_d(ω) ≠ 1`. -/
def cyclotomicNonRigid : List (ℕ × ℕ × ℕ) :=
  [(2, 3, 2), (2, 5, 2), (4, 3, 2), (4, 5, 2), (6, 2, 3), (6, 5, 3), (3, 10, 3)]

theorem nonrigid_cyclotomic_dvd {d b r : ℕ} (h : (d, b, r) ∈ cyclotomicNonRigid) :
    ∃ _ : Fact r.Prime, aeval (omega r b) (cyclotomic d ℤ) ≠ 1 ∧
      ∀ n : ℕ, (r : ℤ) ∣ (cyclotomic d ℤ).eval ((b : ℤ) ^ r ^ n) := by
  have key : ∀ {d b r : ℕ} [Fact r.Prime], 2 ≤ d → r ∣ d →
      orderOf (omega r b) = ordCompl[r] d →
      aeval (omega r b) (cyclotomic d ℤ) ≠ 1 ∧
        ∀ n : ℕ, (r : ℤ) ∣ (cyclotomic d ℤ).eval ((b : ℤ) ^ r ^ n) := by
    intro d b r _ hd hrd hord
    have hne : aeval (omega r b) (cyclotomic d ℤ) ≠ 1 := by
      intro h1
      have := prop_Rcyc_b_dvd b hd hrd hord
      rw [h1] at this
      exact PadicInt.p_nonunit (isUnit_of_dvd_one this)
    exact ⟨hne, prop_Rcyc_c_dvd hd hrd hne⟩
  simp only [cyclotomicNonRigid, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact ⟨inferInstance, key le_rfl dvd_rfl (by
      rw [omega_two_odd (by decide), orderOf_one, ordCompl_two_two])⟩
  · exact ⟨inferInstance, key le_rfl dvd_rfl (by
      rw [omega_two_odd (by decide), orderOf_one, ordCompl_two_two])⟩
  · exact ⟨inferInstance, key (by norm_num) (by norm_num) (by
      rw [omega_two_odd (by decide), orderOf_one, ordCompl_two_four])⟩
  · exact ⟨inferInstance, key (by norm_num) (by norm_num) (by
      rw [omega_two_odd (by decide), orderOf_one, ordCompl_two_four])⟩
  · exact ⟨inferInstance, key (by norm_num) (by norm_num) (by
      rw [omega_three_neg_one (by norm_num), orderOf_neg_one_padic, ordCompl_three_six])⟩
  · exact ⟨inferInstance, key (by norm_num) (by norm_num) (by
      rw [omega_three_neg_one (by norm_num), orderOf_neg_one_padic, ordCompl_three_six])⟩
  · exact ⟨inferInstance, key (by norm_num) (by norm_num) (by
      rw [omega_three_one (by norm_num), orderOf_one, ordCompl_three_three])⟩

/-! ### The ten survivors with `Q ∈ {Φ₂, Φ₃, Φ₄}` are natural functions -/

theorem phi2_isNatFn (b r : ℕ) (hb : 0 < b) (hr : 0 < r) :
    IsNatFn (fun n => b ^ r ^ (n : ℕ) + 1) :=
  ((IsNatFn.const' hb).pow ((IsNatFn.const' hr).pow IsNatFn.id')).add (IsNatFn.const' one_pos)

theorem phi4_isNatFn (b r : ℕ) (hb : 0 < b) (hr : 0 < r) :
    IsNatFn (fun n => (b ^ r ^ (n : ℕ)) ^ 2 + 1) :=
  (((IsNatFn.const' hb).pow ((IsNatFn.const' hr).pow IsNatFn.id')).pow_const 2).add
    (IsNatFn.const' one_pos)

theorem phi3_isNatFn (b r : ℕ) (hb : 0 < b) (hr : 0 < r) :
    IsNatFn (fun n => (b ^ r ^ (n : ℕ)) ^ 2 + b ^ r ^ (n : ℕ) + 1) :=
  (((((IsNatFn.const' hb).pow ((IsNatFn.const' hr).pow IsNatFn.id')).pow_const 2).add
    ((IsNatFn.const' hb).pow ((IsNatFn.const' hr).pow IsNatFn.id'))).add (IsNatFn.const' one_pos))

/-- The values of `cycMap` for `Φ₂, Φ₃, Φ₄` are these natural functions. -/
lemma cycMap_two (b r : ℕ) (n : ℕ+) : cycMap r b 2 n = b ^ r ^ (n : ℕ) + 1 := by
  simp only [cycMap, cyclotomic_two, eval_add, eval_X, eval_one]
  rw [show (b : ℤ) ^ r ^ (n : ℕ) + 1 = ((b ^ r ^ (n : ℕ) + 1 : ℕ) : ℤ) by push_cast; ring,
    Int.toNat_natCast]

lemma cycMap_four (b r : ℕ) (n : ℕ+) : cycMap r b 4 n = (b ^ r ^ (n : ℕ)) ^ 2 + 1 := by
  have h4 : cyclotomic 4 ℤ = X ^ 2 + 1 := by
    rw [← polyOfList_phi4]; simp [polyOfList]; ring
  simp only [cycMap, h4, eval_add, eval_pow, eval_X, eval_one]
  rw [show ((b : ℤ) ^ r ^ (n : ℕ)) ^ 2 + 1 = (((b ^ r ^ (n : ℕ)) ^ 2 + 1 : ℕ) : ℤ) by
    push_cast; ring, Int.toNat_natCast]

lemma cycMap_three (b r : ℕ) (n : ℕ+) :
    cycMap r b 3 n = (b ^ r ^ (n : ℕ)) ^ 2 + b ^ r ^ (n : ℕ) + 1 := by
  simp only [cycMap, cyclotomic_three, eval_add, eval_pow, eval_X, eval_one]
  have : ((b : ℤ) ^ r ^ (n : ℕ)) ^ 2 + (b : ℤ) ^ r ^ (n : ℕ) + 1 =
      (((b ^ r ^ (n : ℕ)) ^ 2 + b ^ r ^ (n : ℕ) + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [this, Int.toNat_natCast]

end SPrimes

#print axioms SPrimes.checkCert_sound
#print axioms SPrimes.checkRow_sound
#print axioms SPrimes.survivor_rigid
#print axioms SPrimes.nonrigid_cyclotomic_dvd
#print axioms SPrimes.cycMap_three
