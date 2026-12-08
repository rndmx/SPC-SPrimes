import SPrimes.Transfer

/-!
# Section 10 (paper v65): index and period of a modulus

* `lamIt j m` is `λ^{(j)}(m)`, `maxv n = max_q v_q(n)`.
* Definition 10.1 (`def:index`): `iota m` and `period m` (`Π(m)` in the paper).
* Lemma 10.2 (`lem:index`) (a)–(d).
* Theorem 10.3 (`thm:index`): `thm_index`, also modulo the period: `thm_index_period`.
* Proposition 10.4 (`prop:optimal`): `prop_optimal`.
* Corollary 10.5 (`cor:gap`): `cor_gap`.
-/

namespace SPrimes

open SPCL ArithmeticFunction Filter

/-! ### Iterates of the Carmichael function and largest valuations -/

/-- `λ^{(j)}(m)`. -/
def lamIt (j m : ℕ) : ℕ := (⇑carmichael)^[j] m

@[simp] lemma lamIt_zero (m : ℕ) : lamIt 0 m = m := rfl

lemma lamIt_succ (j m : ℕ) : lamIt (j + 1) m = carmichael (lamIt j m) :=
  Function.iterate_succ_apply' _ _ _

lemma lamIt_succ' (j m : ℕ) : lamIt (j + 1) m = lamIt j (carmichael m) :=
  Function.iterate_succ_apply _ _ _

lemma lamIt_pos {m : ℕ} (hm : 0 < m) (j : ℕ) : 0 < lamIt j m := carmichael_iterate_pos hm j

lemma lamIt_eq_one {m : ℕ} (hm : 0 < m) {j : ℕ} (hj : m ≤ j) : lamIt j m = 1 :=
  carmichael_iterate_eq_one hm hj

lemma lamIt_add (i j m : ℕ) : lamIt (i + j) m = lamIt i (lamIt j m) :=
  Function.iterate_add_apply _ _ _ _

lemma lamIt_one (j : ℕ) : lamIt j 1 = 1 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [lamIt_succ, ih, carmichael_one]

lemma lamIt_zero_arg (j : ℕ) : lamIt j 0 = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [lamIt_succ, ih]; rfl

/-- `max_q v_q(n)` (`0` for `n ≤ 1`). -/
def maxv (n : ℕ) : ℕ := n.factorization.support.sup n.factorization

lemma factorization_le_maxv (n q : ℕ) : n.factorization q ≤ maxv n := by
  by_cases hq : q ∈ n.factorization.support
  · exact Finset.le_sup (f := n.factorization) hq
  · rw [Finsupp.notMem_support_iff.mp hq]; exact Nat.zero_le _

lemma maxv_le_iff {n k : ℕ} : maxv n ≤ k ↔ ∀ q, n.factorization q ≤ k :=
  ⟨fun h q => (factorization_le_maxv n q).trans h, fun h => Finset.sup_le fun q _ => h q⟩

lemma lt_maxv_iff {n k : ℕ} : k < maxv n ↔ ∃ q, k < n.factorization q := by
  constructor
  · intro h
    obtain ⟨q, -, hq⟩ := Finset.lt_sup_iff.mp h
    exact ⟨q, hq⟩
  · rintro ⟨q, hq⟩; exact lt_of_lt_of_le hq (factorization_le_maxv n q)

lemma maxv_le_of_dvd {d n : ℕ} (hn : n ≠ 0) (h : d ∣ n) : maxv d ≤ maxv n := by
  have hd : d ≠ 0 := fun h0 => hn (Nat.eq_zero_of_zero_dvd (h0 ▸ h))
  exact maxv_le_iff.mpr fun q =>
    ((Nat.factorization_le_iff_dvd hd hn).mpr h q).trans (factorization_le_maxv n q)

lemma maxv_lcm {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) : maxv (Nat.lcm a b) = max (maxv a) (maxv b) := by
  apply le_antisymm
  · refine maxv_le_iff.mpr fun q => ?_
    rw [Nat.factorization_lcm ha hb, Finsupp.sup_apply]
    exact sup_le_sup (factorization_le_maxv a q) (factorization_le_maxv b q)
  · have hl : Nat.lcm a b ≠ 0 := Nat.lcm_ne_zero ha hb
    exact max_le (maxv_le_of_dvd hl (Nat.dvd_lcm_left a b)) (maxv_le_of_dvd hl (Nat.dvd_lcm_right a b))

@[simp] lemma maxv_one : maxv 1 = 0 := by simp [maxv]

lemma maxv_prime_pow {p k : ℕ} (hp : p.Prime) : maxv (p ^ k) = k := by
  apply le_antisymm
  · refine maxv_le_iff.mpr fun q => ?_
    rw [hp.factorization_pow]
    by_cases hq : q = p
    · subst hq; simp
    · rw [Finsupp.single_apply, if_neg (Ne.symm hq)]; exact Nat.zero_le _
  · have := factorization_le_maxv (p ^ k) p
    rwa [hp.factorization_pow, Finsupp.single_eq_same] at this

lemma maxv_prime {p : ℕ} (hp : p.Prime) : maxv p = 1 := by
  simpa using maxv_prime_pow (k := 1) hp

lemma pow_maxv_le {n : ℕ} (hn : n ≠ 0) : 2 ^ maxv n ≤ n := by
  rcases Nat.eq_zero_or_pos (maxv n) with h | h
  · rw [h]; exact Nat.one_le_iff_ne_zero.mpr hn
  obtain ⟨q, hq⟩ := lt_maxv_iff.mp (show maxv n - 1 < maxv n by omega)
  have hqp : q.Prime := by
    by_contra hnp; rw [Nat.factorization_eq_zero_of_not_prime _ hnp] at hq; omega
  have hle : maxv n ≤ n.factorization q := by have := factorization_le_maxv n q; omega
  calc 2 ^ maxv n ≤ q ^ maxv n := Nat.pow_le_pow_left hqp.two_le _
    _ ≤ q ^ n.factorization q := Nat.pow_le_pow_right hqp.pos hle
    _ ≤ n := Nat.ordProj_le q hn

/-! ### Definition 10.1 -/

/-- Definition 10.1: the index `ι(m) = max {v_q(λ^{(j)}(m)) : j ≥ 0, q prime}`.
(For `m ≥ 1` one has `λ^{(j)}(m) = 1` for `j ≥ m`, so the range `j ≤ m` suffices.) -/
def iota (m : ℕ) : ℕ := (Finset.range (m + 1)).sup fun j => maxv (lamIt j m)

/-- Definition 10.1: the period `Π(m) = lcm {λ^{(j)}(m) : j ≥ 0}`. -/
def period (m : ℕ) : ℕ := (Finset.range (m + 1)).lcm fun j => lamIt j m

section Basic

variable {m : ℕ}

lemma le_iota (hm : 0 < m) (j q : ℕ) : (lamIt j m).factorization q ≤ iota m := by
  rcases Nat.lt_or_ge j (m + 1) with h | h
  · exact (factorization_le_maxv _ q).trans
      (Finset.le_sup (f := fun j => maxv (lamIt j m)) (Finset.mem_range.mpr h))
  · rw [lamIt_eq_one hm (by omega)]; simp

lemma maxv_lamIt_le_iota (hm : 0 < m) (j : ℕ) : maxv (lamIt j m) ≤ iota m :=
  maxv_le_iff.mpr (le_iota hm j)

lemma iota_le_iff (hm : 0 < m) {k : ℕ} :
    iota m ≤ k ↔ ∀ j q, (lamIt j m).factorization q ≤ k :=
  ⟨fun h j q => (le_iota hm j q).trans h,
    fun h => Finset.sup_le fun j _ => maxv_le_iff.mpr (h j)⟩

lemma lt_iota_iff {k : ℕ} : k < iota m ↔ ∃ j q, k < (lamIt j m).factorization q := by
  constructor
  · intro h
    obtain ⟨j, -, hj⟩ := Finset.lt_sup_iff.mp h
    obtain ⟨q, hq⟩ := lt_maxv_iff.mp hj
    exact ⟨j, q, hq⟩
  · rintro ⟨j, q, h⟩
    have hm : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0
        exfalso
        -- for `m = 0` the index is the valuation of `lamIt j 0 = 0`
        rw [lamIt_zero_arg] at h; simp at h
      · exact h0
    exact lt_of_lt_of_le h (le_iota hm j q)

lemma lamIt_dvd_period (hm : 0 < m) (j : ℕ) : lamIt j m ∣ period m := by
  rcases Nat.lt_or_ge j (m + 1) with h | h
  · exact Finset.dvd_lcm (Finset.mem_range.mpr h)
  · rw [lamIt_eq_one hm (by omega)]; exact one_dvd _

lemma period_dvd_iff (hm : 0 < m) {L : ℕ} : period m ∣ L ↔ ∀ j, lamIt j m ∣ L :=
  ⟨fun h j => (lamIt_dvd_period hm j).trans h, fun h => Finset.lcm_dvd fun j _ => h j⟩

lemma period_pos (hm : 0 < m) : 0 < period m := by
  apply Nat.pos_of_ne_zero
  intro h
  rw [period, Finset.lcm_eq_zero_iff] at h
  obtain ⟨i, -, hi⟩ := h
  exact (lamIt_pos hm i).ne' hi

lemma dvd_period_self (hm : 0 < m) : m ∣ period m := lamIt_dvd_period hm 0

lemma iota_one : iota 1 = 0 :=
  Nat.le_zero.mp ((iota_le_iff one_pos).mpr fun j q => by rw [lamIt_one]; simp)

lemma period_one : period 1 = 1 :=
  Nat.dvd_one.mp ((period_dvd_iff one_pos).mpr fun j => by rw [lamIt_one])

/-- Recursion `ι(m) = max(max_q v_q(m), ι(λ(m)))` (used in the proof of Lemma 10.2(c)). -/
lemma iota_eq_max (hm : 0 < m) : iota m = max (maxv m) (iota (carmichael m)) := by
  have hl : 0 < carmichael m := carmichael_pos hm
  apply le_antisymm
  · refine (iota_le_iff hm).mpr fun j q => ?_
    rcases j with _ | j
    · exact le_max_of_le_left (factorization_le_maxv _ q)
    · rw [lamIt_succ']; exact le_max_of_le_right (le_iota hl j q)
  · refine max_le (maxv_lamIt_le_iota hm 0) ((iota_le_iff hl).mpr fun j q => ?_)
    rw [← lamIt_succ']; exact le_iota hm _ q

end Basic

/-! ### Lemma 10.2 (a) -/

lemma lamIt_dvd_lamIt {d m : ℕ} (h : d ∣ m) (j : ℕ) : lamIt j d ∣ lamIt j m := by
  induction j with
  | zero => exact h
  | succ j ih => rw [lamIt_succ, lamIt_succ]; exact carmichael_dvd ih

lemma factorization_finset_lcm_le {ι : Type*} {s : Finset ι} {f : ι → ℕ} (hf : ∀ i ∈ s, f i ≠ 0)
    {q k : ℕ} (h : ∀ i ∈ s, (f i).factorization q ≤ k) : (s.lcm f).factorization q ≤ k := by
  rw [Finset.factorization_lcm hf]; exact Finset.sup_le h

/-- Lemma 10.2(a), first assertion. -/
theorem lem_index_a_dvd {d m : ℕ} (hm : 0 < m) (h : d ∣ m) :
    (∀ j, lamIt j d ∣ lamIt j m) ∧ iota d ≤ iota m ∧ period d ∣ period m := by
  have hd : 0 < d := Nat.pos_of_dvd_of_pos h hm
  refine ⟨lamIt_dvd_lamIt h, (iota_le_iff hd).mpr fun j q => ?_, (period_dvd_iff hd).mpr fun j =>
    (lamIt_dvd_lamIt h j).trans (lamIt_dvd_period hm j)⟩
  exact ((Nat.factorization_le_iff_dvd (lamIt_pos hd j).ne' (lamIt_pos hm j).ne').mpr
    (lamIt_dvd_lamIt h j) q).trans (le_iota hm j q)

lemma iota_le_of_dvd {d m : ℕ} (hm : 0 < m) (h : d ∣ m) : iota d ≤ iota m :=
  (lem_index_a_dvd hm h).2.1

lemma period_dvd_of_dvd {d m : ℕ} (hm : 0 < m) (h : d ∣ m) : period d ∣ period m :=
  (lem_index_a_dvd hm h).2.2

/-- Lemma 10.2(a): `ι(λ(m)) ≤ ι(m)` and `Π(λ(m)) ∣ Π(m)`. -/
theorem iota_carmichael_le {m : ℕ} (hm : 0 < m) : iota (carmichael m) ≤ iota m := by
  rw [iota_eq_max hm (m := m)]; exact le_max_right _ _

theorem period_carmichael_dvd {m : ℕ} (hm : 0 < m) : period (carmichael m) ∣ period m :=
  (period_dvd_iff (carmichael_pos hm)).mpr fun j => by
    rw [← lamIt_succ']; exact lamIt_dvd_period hm _

/-- Lemma 10.2(a): `ι(m) = max_q v_q(Π(m))`. -/
theorem iota_eq_maxv_period {m : ℕ} (hm : 0 < m) : iota m = maxv (period m) := by
  apply le_antisymm
  · exact (iota_le_iff hm).mpr fun j q =>
      ((Nat.factorization_le_iff_dvd (lamIt_pos hm j).ne' (period_pos hm).ne').mpr
        (lamIt_dvd_period hm j) q).trans (factorization_le_maxv _ q)
  · refine maxv_le_iff.mpr fun q => ?_
    unfold period
    exact factorization_finset_lcm_le (fun j _ => (lamIt_pos hm j).ne')
      fun j _ => le_iota hm j q

/-- Lemma 10.2(a): `λ^{(i)}(Π(m)) = lcm {λ^{(j)}(m) : j ≥ i}` (written with `j = k + i`, `k ≤ m`;
the terms with larger `j` are `1`). -/
theorem lamIt_period (m i : ℕ) :
    lamIt i (period m) = (Finset.range (m + 1)).lcm fun k => lamIt (k + i) m := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [lamIt_succ, ih, carmichael_finset_lcm]
    congr 1; funext k
    simp only [Function.comp, ← add_assoc, lamIt_succ]

/-- Lemma 10.2(a), the same formula as a characterization of the divisors. -/
theorem lamIt_period_dvd_iff {m : ℕ} (hm : 0 < m) (i L : ℕ) :
    lamIt i (period m) ∣ L ↔ ∀ j, i ≤ j → lamIt j m ∣ L := by
  rw [lamIt_period, Finset.lcm_dvd_iff]
  constructor
  · intro h j hij
    rcases Nat.lt_or_ge (j - i) (m + 1) with hl | hl
    · have := h (j - i) (Finset.mem_range.mpr hl); rwa [Nat.sub_add_cancel hij] at this
    · rw [lamIt_eq_one hm (by omega)]; exact one_dvd _
  · intro h k _; exact h _ (Nat.le_add_left _ _)

/-- Lemma 10.2(a): `λ(Π(m)) ∣ Π(m)`. -/
theorem carmichael_period_dvd {m : ℕ} (hm : 0 < m) : carmichael (period m) ∣ period m := by
  have := (lamIt_period_dvd_iff hm 1 (period m)).mpr fun j _ => lamIt_dvd_period hm j
  simpa [lamIt] using this

/-- Lemma 10.2(a), last assertion: if `λ(P) ∣ P` then `λ^{(i)}(P) ∣ P` for every `i`. -/
theorem lamIt_dvd_of_closed {P : ℕ} (hP : carmichael P ∣ P) (i : ℕ) : lamIt i P ∣ P := by
  induction i with
  | zero => exact dvd_refl _
  | succ i ih => rw [lamIt_succ]; exact (carmichael_dvd ih).trans hP

/-- Lemma 10.2(a), last assertion: if `λ(P) ∣ P` and `d ∣ P` then `Π(d) ∣ P`. -/
theorem period_dvd_of_closed {P d : ℕ} (hP0 : 0 < P) (hP : carmichael P ∣ P) (hd : d ∣ P) :
    period d ∣ P :=
  (period_dvd_iff (Nat.pos_of_dvd_of_pos hd hP0)).mpr fun j =>
    (lamIt_dvd_lamIt hd j).trans (lamIt_dvd_of_closed hP j)

theorem iota_le_of_closed {P d : ℕ} (hP0 : 0 < P) (hP : carmichael P ∣ P) (hd : d ∣ P) :
    iota d ≤ maxv P := by
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd hP0
  rw [iota_eq_maxv_period hd0]
  exact maxv_le_of_dvd hP0.ne' (period_dvd_of_closed hP0 hP hd)

/-- Lemma 10.2(a): `ι(Π(m)) = ι(m)`. -/
theorem iota_period {m : ℕ} (hm : 0 < m) : iota (period m) = iota m := by
  have hP := period_pos hm
  apply le_antisymm
  · rw [iota_eq_maxv_period hm]
    exact iota_le_of_closed hP (carmichael_period_dvd hm) (dvd_refl _)
  · rw [iota_eq_maxv_period hm]; exact maxv_lamIt_le_iota hP 0

/-- Lemma 10.2(a): `Π(Π(m)) = Π(m)`. -/
theorem period_period {m : ℕ} (hm : 0 < m) : period (period m) = period m := by
  have hP := period_pos hm
  exact Nat.dvd_antisymm (period_dvd_of_closed hP (carmichael_period_dvd hm) (dvd_refl _))
    (dvd_period_self hP)

/-- Lemma 10.2(a), collected. -/
theorem lem_index_a {m : ℕ} (hm : 0 < m) :
    (∀ d, d ∣ m → (∀ j, lamIt j d ∣ lamIt j m) ∧ iota d ≤ iota m ∧ period d ∣ period m) ∧
    iota (carmichael m) ≤ iota m ∧ period (carmichael m) ∣ period m ∧ m ∣ period m ∧
    iota m = maxv (period m) ∧
    (∀ i, lamIt i (period m) = (Finset.range (m + 1)).lcm fun k => lamIt (k + i) m) ∧
    carmichael (period m) ∣ period m ∧ iota (period m) = iota m ∧ period (period m) = period m ∧
    (∀ P, 0 < P → carmichael P ∣ P → (∀ i, lamIt i P ∣ P) ∧ ∀ d, d ∣ P → period d ∣ P) :=
  ⟨fun _ h => lem_index_a_dvd hm h, iota_carmichael_le hm, period_carmichael_dvd hm,
    dvd_period_self hm, iota_eq_maxv_period hm, lamIt_period m, carmichael_period_dvd hm,
    iota_period hm, period_period hm,
    fun _ hP0 hP => ⟨lamIt_dvd_of_closed hP, fun _ hd => period_dvd_of_closed hP0 hP hd⟩⟩

/-! ### Lemma 10.2 (b) -/

/-- Lemma 10.2(b): `ι(p^k) = max(k, ι(p))` for `k ≥ 1`. -/
theorem lem_index_b {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) : iota (p ^ k) = max k (iota p) := by
  have hpk : 0 < p ^ k := pow_pos hp.pos k
  apply le_antisymm
  · -- `P = lcm(p^k, Π(p))` satisfies `λ(P) ∣ P`
    have hPi := period_pos hp.pos
    set P := Nat.lcm (p ^ k) (period p) with hPdef
    have hP0 : 0 < P := Nat.lcm_pos hpk hPi
    have hPc : carmichael P ∣ P := by
      rw [hPdef, carmichael_lcm]
      refine Nat.lcm_dvd ?_ ((carmichael_period_dvd hp.pos).trans (Nat.dvd_lcm_right _ _))
      refine (carmichael_dvd_totient _).trans ?_
      rw [Nat.totient_prime_pow hp (by omega)]
      have hcop : Nat.Coprime (p ^ (k - 1)) (p - 1) :=
        Nat.Coprime.pow_left _ ((Nat.coprime_self_sub_right hp.one_le).mpr (Nat.coprime_one_right _))
      refine hcop.mul_dvd_of_dvd_of_dvd ((pow_dvd_pow p (Nat.sub_le k 1)).trans
        (Nat.dvd_lcm_left _ _)) ?_
      have : p - 1 ∣ period p := by
        have := lamIt_dvd_period hp.pos 1
        rwa [lamIt_succ, lamIt_zero, carmichael_prime hp] at this
      exact this.trans (Nat.dvd_lcm_right _ _)
    calc iota (p ^ k) ≤ maxv P := iota_le_of_closed hP0 hPc (Nat.dvd_lcm_left _ _)
      _ = max k (iota p) := by
        rw [hPdef, maxv_lcm hpk.ne' hPi.ne', maxv_prime_pow hp, ← iota_eq_maxv_period hp.pos]
  · refine max_le ?_ (iota_le_of_dvd hpk (dvd_pow_self p (by omega)))
    have := le_iota hpk 0 p
    rwa [lamIt_zero, hp.factorization_pow, Finsupp.single_eq_same] at this

lemma iota_prime_eq {p : ℕ} (hp : p.Prime) : iota p = max 1 (iota (p - 1)) := by
  rw [iota_eq_max hp.pos, maxv_prime hp, carmichael_prime hp]

lemma iota_two : iota 2 = 1 := by
  rw [iota_prime_eq Nat.prime_two]; simp [iota_one]

lemma iota_two_pow (e : ℕ) : iota (2 ^ e) = e := by
  rcases Nat.eq_zero_or_pos e with h | h
  · subst h; simpa using iota_one
  · rw [lem_index_b Nat.prime_two h, iota_two]; omega

/-! ### Lemma 10.2 (c) -/

/-- Lemma 10.2(c): `ι(m) ≤ log₂ m`, i.e. `2^{ι(m)} ≤ m`. -/
theorem two_pow_iota_le {m : ℕ} (hm : 0 < m) : 2 ^ iota m ≤ m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.lt_or_ge 1 m with h1 | h1
    · rw [iota_eq_max hm]
      have hA : 2 ^ maxv m ≤ m := pow_maxv_le hm.ne'
      have hl := carmichael_lt h1
      have hB : 2 ^ iota (carmichael m) ≤ carmichael m := ih _ hl (carmichael_pos hm)
      rcases le_total (maxv m) (iota (carmichael m)) with h | h
      · rw [max_eq_right h]; omega
      · rw [max_eq_left h]; exact hA
    · have : m = 1 := by omega
      subst this; simp [iota_one]

/-- Lemma 10.2(c): equality `ι(m) = log₂ m` holds iff `m` is a power of `2`. -/
theorem two_pow_iota_eq_iff {m : ℕ} (hm : 0 < m) : 2 ^ iota m = m ↔ ∃ e, m = 2 ^ e := by
  constructor
  · intro h; exact ⟨iota m, h.symm⟩
  · rintro ⟨e, rfl⟩; rw [iota_two_pow]

/-- Lemma 10.2(c), odd primes: `ι(p) ≤ log₂(p-1)`. -/
theorem two_pow_iota_prime_le {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : 2 ^ iota p ≤ p - 1 := by
  have h3 : 3 ≤ p := by have := hp.two_le; omega
  rw [iota_prime_eq hp]
  have hB := two_pow_iota_le (m := p - 1) (by omega)
  rcases le_total 1 (iota (p - 1)) with h | h
  · rw [max_eq_right h]; exact hB
  · rw [max_eq_left h]; omega

/-- Lemma 10.2(c), odd primes: equality iff `p - 1` is a power of `2`. -/
theorem two_pow_iota_prime_eq_iff {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    2 ^ iota p = p - 1 ↔ ∃ e, p = 2 ^ e + 1 := by
  have h3 : 3 ≤ p := by have := hp.two_le; omega
  rw [iota_prime_eq hp]
  constructor
  · intro h
    rcases le_total 1 (iota (p - 1)) with h' | h'
    · rw [max_eq_right h'] at h; exact ⟨iota (p - 1), by omega⟩
    · rw [max_eq_left h'] at h; exact ⟨1, by omega⟩
  · rintro ⟨e, he⟩
    have hp1 : p - 1 = 2 ^ e := by omega
    rw [hp1, iota_two_pow]
    have : 1 ≤ e := by
      rcases Nat.eq_zero_or_pos e with h | h
      · subst h; simp at hp1; omega
      · exact h
    rw [max_eq_right this]

/-- Lemma 10.2(c), odd primes: equality iff `p` is a Fermat prime `2^{2^K}+1`. -/
theorem two_pow_iota_prime_eq_iff_fermat {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    2 ^ iota p = p - 1 ↔ ∃ K, p = 2 ^ 2 ^ K + 1 := by
  rw [two_pow_iota_prime_eq_iff hp hp2]
  constructor
  · rintro ⟨e, rfl⟩
    have he : e ≠ 0 := by rintro rfl; norm_num at hp2
    obtain ⟨K, rfl⟩ := Nat.pow_of_pow_add_prime (by norm_num) he hp
    exact ⟨K, rfl⟩
  · rintro ⟨K, rfl⟩; exact ⟨2 ^ K, rfl⟩

/-- Lemma 10.2(c), collected. -/
theorem lem_index_c :
    (∀ m, 0 < m → 2 ^ iota m ≤ m ∧ (2 ^ iota m = m ↔ ∃ e, m = 2 ^ e)) ∧
    (∀ p, p.Prime → p ≠ 2 → 2 ^ iota p ≤ p - 1 ∧ (2 ^ iota p = p - 1 ↔ ∃ K, p = 2 ^ 2 ^ K + 1)) :=
  ⟨fun _ hm => ⟨two_pow_iota_le hm, two_pow_iota_eq_iff hm⟩,
    fun _ hp hp2 => ⟨two_pow_iota_prime_le hp hp2, two_pow_iota_prime_eq_iff_fermat hp hp2⟩⟩

/-! ### Lemma 10.2 (d) -/

lemma lcm_1806 : Nat.lcm 2 (Nat.lcm 3 (Nat.lcm 7 43)) = 1806 := by norm_num
lemma lcm_42 : Nat.lcm 2 (Nat.lcm 3 7) = 42 := by norm_num
lemma lcm_6 : Nat.lcm 2 3 = 6 := by norm_num

/-- The chain of `1806` is `1806, 42, 6, 2, 1`. -/
theorem carmichael_1806 : carmichael 1806 = 42 := by
  rw [← lcm_1806, carmichael_lcm, carmichael_lcm, carmichael_lcm, carmichael_prime Nat.prime_two,
    carmichael_prime (by norm_num), carmichael_prime (by norm_num), carmichael_prime (by norm_num)]
  norm_num

theorem carmichael_42 : carmichael 42 = 6 := by
  rw [← lcm_42, carmichael_lcm, carmichael_lcm, carmichael_prime Nat.prime_two,
    carmichael_prime (by norm_num), carmichael_prime (by norm_num)]
  norm_num

theorem carmichael_6 : carmichael 6 = 2 := by
  rw [← lcm_6, carmichael_lcm, carmichael_prime Nat.prime_two, carmichael_prime (by norm_num)]
  norm_num

theorem carmichael_2 : carmichael 2 = 1 := by rw [carmichael_prime Nat.prime_two]

lemma maxv_1806 : maxv 1806 ≤ 1 := by
  have hsq : Squarefree 1806 := by
    rw [show (1806 : ℕ) = 2 * 3 * 7 * 43 by norm_num, Nat.squarefree_mul_iff, Nat.squarefree_mul_iff,
      Nat.squarefree_mul_iff]
    refine ⟨by norm_num, ⟨by norm_num, ⟨by norm_num, ?_, ?_⟩, ?_⟩, ?_⟩ <;>
      exact Irreducible.squarefree (Nat.prime_iff.mp (by norm_num)).irreducible
  exact maxv_le_iff.mpr ((Nat.squarefree_iff_factorization_le_one (by norm_num)).mp hsq)

theorem iota_1806 : iota 1806 = 1 := by
  apply le_antisymm
  · have := iota_le_of_closed (P := 1806) (d := 1806) (by norm_num)
      (by rw [carmichael_1806]; norm_num) (dvd_refl _)
    exact this.trans maxv_1806
  · have := le_iota (m := 1806) (by norm_num) 0 2
    have h2 : 1 ≤ (1806 : ℕ).factorization 2 :=
      (Nat.prime_two.dvd_iff_one_le_factorization (by norm_num)).mp (by norm_num)
    simp only [lamIt_zero] at this; omega

theorem period_1806 : period 1806 = 1806 :=
  Nat.dvd_antisymm (period_dvd_of_closed (by norm_num) (by rw [carmichael_1806]; norm_num)
    (dvd_refl _)) (dvd_period_self (by norm_num))

lemma prime_of_dvd_1806_succ : ∀ d ∈ Nat.divisors 1806, (d + 1).Prime → d + 1 ∈ ({2, 3, 7, 43} : Finset ℕ) := by
  decide +kernel

/-- Lemma 10.2(d), proof: the primes of index `≤ 1` are `2, 3, 7, 43`. -/
theorem prime_iota_le_one {p : ℕ} (hp : p.Prime) (h : iota p ≤ 1) : p ∈ ({2, 3, 7, 43} : Finset ℕ) := by
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    by_cases hp2 : p = 2
    · subst hp2; decide
    have h3 : 3 ≤ p := by have := hp.two_le; omega
    rw [iota_prime_eq hp] at h
    have hq1 : iota (p - 1) ≤ 1 := le_trans (le_max_right _ _) h
    have hpos : 0 < p - 1 := by omega
    -- `p - 1` divides `1806`
    have hdvd : p - 1 ∣ 1806 := by
      apply dvd_of_factorization_le hpos (by norm_num)
      intro q hq hqd
      have hqi : iota q ≤ 1 := (iota_le_of_dvd hpos hqd).trans hq1
      have hqlt : q < p := by have := Nat.le_of_dvd hpos hqd; omega
      have hqS := ih q hqlt hq hqi
      have hq1806 : q ∣ 1806 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hqS
        rcases hqS with rfl | rfl | rfl | rfl <;> norm_num
      have h1 : (p - 1).factorization q ≤ 1 :=
        (factorization_le_maxv _ q).trans ((maxv_lamIt_le_iota hpos 0).trans hq1)
      have h2 : 1 ≤ (1806 : ℕ).factorization q :=
        (hq.dvd_iff_one_le_factorization (by norm_num)).mp hq1806
      omega
    have := prime_of_dvd_1806_succ (p - 1) (Nat.mem_divisors.mpr ⟨hdvd, by norm_num⟩)
      (by rw [Nat.sub_add_cancel hp.one_le]; exact hp)
    rwa [Nat.sub_add_cancel hp.one_le] at this

/-- Lemma 10.2(d): `ι(m) = 1` iff `m > 1` and `m ∣ 1806 = 2·3·7·43`. -/
theorem lem_index_d (m : ℕ) : iota m = 1 ↔ 1 < m ∧ m ∣ 1806 := by
  constructor
  · intro h
    have hm0 : m ≠ 0 := by
      rintro rfl
      have : iota 0 = 0 := by simp [iota, lamIt_zero_arg, maxv]
      omega
    have hm1 : m ≠ 1 := by rintro rfl; rw [iota_one] at h; omega
    refine ⟨by omega, dvd_of_factorization_le (by omega) (by norm_num) fun q hq hqd => ?_⟩
    have hmpos : 0 < m := by omega
    have hqS := prime_iota_le_one hq ((iota_le_of_dvd hmpos hqd).trans h.le)
    have hq1806 : q ∣ 1806 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hqS
      rcases hqS with rfl | rfl | rfl | rfl <;> norm_num
    have h1 : m.factorization q ≤ 1 := by have := le_iota hmpos 0 q; simp at this; omega
    have h2 : 1 ≤ (1806 : ℕ).factorization q :=
      (hq.dvd_iff_one_le_factorization (by norm_num)).mp hq1806
    omega
  · rintro ⟨h1, hd⟩
    have hmpos : 0 < m := by omega
    apply le_antisymm
    · exact (iota_le_of_dvd (by norm_num) hd).trans iota_1806.le
    · obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
      have := le_iota hmpos 0 q
      have h2 : 1 ≤ m.factorization q := (hq.dvd_iff_one_le_factorization (by omega)).mp hqm
      simp only [lamIt_zero] at this; omega

/-! ### Theorem 10.3 (`thm:index`) -/

/-- Theorem 10.3 for an expression, by induction on the expression, for all moduli at once. -/
theorem thm_index_expr (e : Expr) :
    ∀ m, 0 < m → ∀ n n' : ℕ+, iota m ≤ n → iota m ≤ n' → (n : ℕ) ≡ n' [MOD period m] →
      e.val n ≡ e.val n' [MOD m] := by
  induction e with
  | var => intro m hm n n' _ _ h; exact h.of_dvd (dvd_period_self hm)
  | const a => intro m _ n n' _ _ _; exact Nat.ModEq.refl _
  | add y z ihy ihz =>
    intro m hm n n' h1 h2 h; simp only [Expr.val_add]
    exact (ihy m hm n n' h1 h2 h).add (ihz m hm n n' h1 h2 h)
  | mul y z ihy ihz =>
    intro m hm n n' h1 h2 h; simp only [Expr.val_mul]
    exact (ihy m hm n n' h1 h2 h).mul (ihz m hm n n' h1 h2 h)
  | pow y z ihy ihz =>
    intro m hm n n' h1 h2 h; simp only [Expr.val_pow]
    have hy := ihy m hm n n' h1 h2 h
    by_cases hz : z.IsConst
    · obtain ⟨c, hc⟩ := hz
      have e1 : z.val n' = z.val n := by simp only [Expr.val, hc]
      rw [e1]; exact hy.pow _
    · have hl := carmichael_pos hm
      have hzz : z.val n ≡ z.val n' [MOD carmichael m] :=
        ihz _ hl n n' ((iota_carmichael_le hm).trans h1) ((iota_carmichael_le hm).trans h2)
          (h.of_dvd (period_carmichael_dvd hm))
      have hX : ∀ k : ℕ+, iota m ≤ k → ∀ q, m.factorization q ≤ z.val k := fun k hk q =>
        (factorization_le_maxv m q).trans ((maxv_lamIt_le_iota hm 0).trans
          (hk.trans (z.le_val hz k)))
      calc y.val n ^ z.val n ≡ y.val n ^ z.val n' [MOD m] :=
            pow_modEq_of_ge hm (y.val_pos n) (hX n h1) (hX n' h2) hzz
        _ ≡ y.val n' ^ z.val n' [MOD m] := hy.pow _

/-- Theorem 10.3 (`thm:index`): if `n, n' ≥ ι(m)` and `n ≡ n' (mod Π(m))`, then
`f(n) ≡ f(n') (mod m)`. -/
theorem thm_index {f : ℕ+ → ℕ+} (hf : IsNatural f) {m : ℕ} (hm : 0 < m) {n n' : ℕ+}
    (hn : iota m ≤ n) (hn' : iota m ≤ n') (h : (n : ℕ) ≡ n' [MOD period m]) :
    (f n : ℕ) ≡ f n' [MOD m] := by
  obtain ⟨e, rfl⟩ := Expr.exists_expr hf
  exact thm_index_expr e m hm n n' hn hn' h

/-- Remark after Theorem 10.3: the congruence also holds modulo the period `Π(m)`. -/
theorem thm_index_period {f : ℕ+ → ℕ+} (hf : IsNatural f) {m : ℕ} (hm : 0 < m) {n n' : ℕ+}
    (hn : iota m ≤ n) (hn' : iota m ≤ n') (h : (n : ℕ) ≡ n' [MOD period m]) :
    (f n : ℕ) ≡ f n' [MOD period m] := by
  have hP := period_pos hm
  refine thm_index hf hP ?_ ?_ ?_
  · rwa [iota_period hm]
  · rwa [iota_period hm]
  · rwa [period_period hm]

/-- Remark after Theorem 10.3: `f(1) ≡ f(1 + 1806 k) (mod 1806)`. -/
theorem f_one_modEq_1806 {f : ℕ+ → ℕ+} (hf : IsNatural f) (k : ℕ) :
    (f 1 : ℕ) ≡ f ⟨1 + 1806 * k, by omega⟩ [MOD 1806] := by
  refine thm_index hf (by norm_num) ?_ ?_ ?_
  · rw [iota_1806]; rfl
  · rw [iota_1806]; show 1 ≤ 1 + 1806 * k; omega
  · rw [period_1806]
    show 1 ≡ 1 + 1806 * k [MOD 1806]
    exact (Nat.modEq_iff_dvd' (by omega)).mpr (by simp)

/-- Theorem 3.2 is the case `m = p`: `Π(p)` is the number `L = lamL p` of Theorem 3.2. -/
theorem period_eq_lamL {p : ℕ} (hp : 0 < p) : period p = lamL p := by
  apply Nat.dvd_antisymm
  · exact (period_dvd_iff hp).mpr fun j => carmichael_iterate_dvd_lamL hp j
  · exact Finset.lcm_dvd fun j _ => lamIt_dvd_period hp j

/-! ### Proposition 10.4 (`prop:optimal`) -/

/-- An integer `a ≥ 2` whose class has order `λ(M)` modulo `M`, in the form used in the proof:
`a^u ≡ a^{u'} (mod M)` iff `u ≡ u' (mod λ(M))`. -/
lemma exists_base_order_carmichael {M : ℕ} (hM : 0 < M) :
    ∃ a : ℕ, 2 ≤ a ∧ ∀ u u' : ℕ, a ^ u ≡ a ^ u' [MOD M] ↔ u ≡ u' [MOD carmichael M] := by
  haveI : NeZero M := ⟨hM.ne'⟩
  obtain ⟨g, hg⟩ := Monoid.exists_orderOf_eq_exponent (G := (ZMod M)ˣ)
    Monoid.ExponentExists.of_finite
  refine ⟨(g : ZMod M).val + 2 * M, by omega, fun u u' => ?_⟩
  have hcast : (((g : ZMod M).val + 2 * M : ℕ) : ZMod M) = (g : ZMod M) := by
    push_cast; simp
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  rw [show ((g : ZMod M).val : ZMod M) + 2 * (M : ZMod M) = (g : ZMod M) by
    rw [ZMod.natCast_self]; simp]
  rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, Units.val_inj, pow_eq_pow_iff_modEq,
    hg, carmichael_eq_exponent' M]

/-- Proposition 10.4 (`prop:optimal`): for `m ≥ 2` and `n < ι(m)` there is a natural function `f` with
`f(n') ≢ f(n) (mod m)` for every `n' ≥ ι(m)`. -/
theorem prop_optimal {m : ℕ} (hm : 2 ≤ m) (n : ℕ+) (hn : (n : ℕ) < iota m) :
    ∃ f : ℕ+ → ℕ+, IsNatural f ∧ ∀ n' : ℕ+, iota m ≤ n' → ¬ (f n' : ℕ) ≡ f n [MOD m] := by
  have hm0 : 0 < m := by omega
  obtain ⟨j, q, hjq⟩ := lt_iota_iff.mp hn
  set e := (lamIt j m).factorization q
  have hq : q.Prime := by
    by_contra hnp; rw [show e = 0 from Nat.factorization_eq_zero_of_not_prime _ hnp] at hjq; omega
  have hei : e ≤ iota m := le_iota hm0 j q
  -- downward induction on `i = j, j-1, …, 0`
  have key : ∀ d, d ≤ j → ∃ g : ℕ+ → ℕ+, IsNatural g ∧
      ∀ n' : ℕ+, iota m ≤ n' → ¬ (g n' : ℕ) ≡ g n [MOD lamIt (j - d) m] := by
    intro d
    induction d with
    | zero =>
      intro _
      refine ⟨fun x => ⟨q, hq.pos⟩ ^ (x : ℕ), IsNatural.elev (f := fun _ => ⟨q, hq.pos⟩) (g := fun x => x) (IsNatural.const _) IsNatural.id,
        fun n' hn' hcon => ?_⟩
      simp only [Nat.sub_zero, PNat.pow_coe, PNat.mk_coe] at hcon
      have hqe : q ^ e ∣ lamIt j m := Nat.ordProj_dvd _ _
      have h1 : q ^ e ∣ q ^ (n' : ℕ) := pow_dvd_pow q (hei.trans hn')
      have h2 : q ^ e ∣ q ^ (n : ℕ) := ((hcon.of_dvd hqe).dvd_iff (dvd_refl _)).mp h1
      have := (Nat.pow_dvd_pow_iff_le_right hq.one_lt).mp h2
      omega
    | succ d ih =>
      intro hd
      obtain ⟨g, hg, hgn⟩ := ih (by omega)
      have hM := lamIt_pos hm0 (j - (d + 1))
      obtain ⟨a, ha2, ha⟩ := exists_base_order_carmichael hM
      refine ⟨fun x => ⟨a, by omega⟩ ^ (g x : ℕ), IsNatural.elev (f := fun _ => ⟨a, by omega⟩) (IsNatural.const _) hg,
        fun n' hn' hcon => hgn n' hn' ?_⟩
      simp only [PNat.pow_coe, PNat.mk_coe] at hcon
      have := (ha _ _).mp hcon
      rwa [← lamIt_succ, show j - (d + 1) + 1 = j - d by omega] at this
  obtain ⟨g, hg, hgn⟩ := key j le_rfl
  exact ⟨g, hg, by simpa using hgn⟩

/-! ### Corollary 10.5 (`cor:gap`) -/

/-- Corollary 10.5 (`cor:gap`): if `v_r(h(n)) → ∞`, then `v_r(h(n)) ≥ n` for every `n ≥ ι(r)`. -/
theorem cor_gap {h : ℕ+ → ℕ+} (hh : IsNatural h) {r : ℕ} (hr : r.Prime)
    (hv : Tendsto (fun n => (h n : ℕ).factorization r) atTop atTop) (n : ℕ+)
    (hn : iota r ≤ n) : (n : ℕ) ≤ (h n : ℕ).factorization r := by
  by_contra hlt
  push Not at hlt
  set v := (h n : ℕ).factorization r
  have hrn : 0 < r ^ (n : ℕ) := pow_pos hr.pos _
  have hι : iota (r ^ (n : ℕ)) = n := by
    rw [lem_index_b hr n.pos]; exact max_eq_left hn
  set P := period (r ^ (n : ℕ))
  have hP := period_pos hrn
  obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_atTop.mp hv (v + 1))
  let m' : ℕ+ := ⟨n + (N : ℕ) * P, by have := n.pos; omega⟩
  have hcong : (h m' : ℕ) ≡ h n [MOD r ^ (n : ℕ)] := by
    refine thm_index hh hrn (by rw [hι]; show (n : ℕ) ≤ n + N * P; omega) (by rw [hι]) ?_
    show (n : ℕ) + N * P ≡ n [MOD P]
    exact (Nat.modEq_iff_dvd' (by omega)).mpr (by simp) |>.symm
  have hdvd : r ^ (v + 1) ∣ r ^ (n : ℕ) := pow_dvd_pow r (by omega)
  have hnot : ¬ r ^ (v + 1) ∣ (h n : ℕ) := Nat.pow_succ_factorization_not_dvd (h n).ne_zero hr
  have hge : N ≤ m' := by
    show (N : ℕ) ≤ n + N * P
    have : (N : ℕ) ≤ N * P := Nat.le_mul_of_pos_right _ hP
    omega
  have h1 := hN m' hge
  have : r ^ (v + 1) ∣ (h m' : ℕ) := (hr.pow_dvd_iff_le_factorization (h m').ne_zero).mpr h1
  exact hnot (((hcong.of_dvd hdvd).dvd_iff (dvd_refl _)).mp this)

end SPrimes

#print axioms SPrimes.lem_index_a
#print axioms SPrimes.lem_index_b
#print axioms SPrimes.lem_index_c
#print axioms SPrimes.lem_index_d
#print axioms SPrimes.thm_index
#print axioms SPrimes.thm_index_period
#print axioms SPrimes.f_one_modEq_1806
#print axioms SPrimes.period_eq_lamL
#print axioms SPrimes.prop_optimal
#print axioms SPrimes.cor_gap
