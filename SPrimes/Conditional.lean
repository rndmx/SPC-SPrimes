import SPrimes.PrimeFamilies
import SPrimes.Schinzel

namespace SPrimes

open SPCL ArithmeticFunction Finset

theorem infinite_composite_of_family {f : ℕ → ℕ} (hf0 : ∀ n, f n ≠ 0) {P : Set ℕ}
    (hP : P.Infinite) (hprime : ∀ p ∈ P, p.Prime) (hdiv : ∀ p ∈ P, ∃ n, p ∣ f n) {N0 : ℕ}
    (hnot : ∀ n, N0 ≤ n → f n ∉ P) : {n : ℕ | ¬ (f n).Prime}.Infinite := by
  by_contra hfin
  rw [Set.not_infinite] at hfin
  have hT : ({n : ℕ | ¬ (f n).Prime} ∪ Set.Iio N0).Finite := hfin.union (Set.finite_Iio N0)
  apply hP
  refine (hT.biUnion fun n _ => Set.finite_Iic (f n)).subset ?_
  intro p hp
  obtain ⟨n, hn⟩ := hdiv p hp
  have hnT : n ∈ {n : ℕ | ¬ (f n).Prime} ∪ Set.Iio N0 := by
    by_cases hN : n < N0
    · exact Or.inr hN
    · left
      intro hfp
      apply hnot n (by omega)
      rcases hfp.eq_one_or_self_of_dvd p hn with h | h
      · exact absurd h (hprime p hp).ne_one
      · rw [← h]; exact hp
  exact Set.mem_biUnion hnT (Set.mem_Iic.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero (hf0 n)) hn))

lemma pnat_infinite {Q : ℕ → Prop} (h : {n : ℕ | Q n}.Infinite) : {n : ℕ+ | Q n}.Infinite := by
  intro hfin
  apply h
  refine ((hfin.image (fun n : ℕ+ => (n : ℕ))).union (Set.finite_singleton 0)).subset ?_
  intro n hn
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · right; rfl
  · left; exact ⟨⟨n, hpos⟩, hn, rfl⟩

lemma image_infinite {g : ℕ+ → ℕ} (hg : StrictMono g) {S : Set ℕ+} (hS : S.Infinite) :
    (g '' S).Infinite := hS.image hg.injective.injOn

lemma three_pow_two_pow {n : ℕ} (hn : 1 ≤ n) : ∃ o, o % 2 = 1 ∧ 3 ^ 2 ^ n = 1 + 2 ^ (n + 2) * o := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨1, rfl, by norm_num⟩
  | succ n hn ih =>
    obtain ⟨o, ho, h⟩ := ih
    refine ⟨o + 2 ^ (n + 1) * o ^ 2, ?_, ?_⟩
    · have : 2 ∣ 2 ^ (n + 1) * o ^ 2 := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
      omega
    · rw [pow_succ, pow_mul, h]; ring

lemma le_two_pow_sub {n : ℕ} (hn : 3 ≤ n) : n + 4 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; omega

lemma factorization_pow_mul {ℓ a o : ℕ} (hℓ : ℓ.Prime) (ho : ¬ ℓ ∣ o) :
    (ℓ ^ a * o).factorization ℓ = a := by
  have ho0 : o ≠ 0 := by rintro rfl; exact ho (dvd_zero ℓ)
  rw [Nat.factorization_mul (pow_ne_zero _ hℓ.ne_zero) ho0, Finsupp.add_apply,
    hℓ.factorization_pow, Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd ho,
    add_zero]

lemma two_three_not_family {n m : ℕ} (hn : 3 ≤ n) : 2 ^ 2 ^ n + 3 ^ 2 ^ n ≠ 3 * 2 ^ m + 1 := by
  intro h
  obtain ⟨o, ho, h3⟩ := three_pow_two_pow (n := n) (by omega)
  have hle := le_two_pow_sub hn
  obtain ⟨D, hD⟩ : ∃ D, 2 ^ n = (n + 2) + D := ⟨2 ^ n - (n + 2), by omega⟩
  have hD2 : 2 ≤ D := by omega
  have heq : 2 ^ (n + 2) * (2 ^ D + o) = 2 ^ m * 3 := by
    rw [h3, hD, pow_add] at h; linarith
  have hodd : ¬ 2 ∣ 2 ^ D + o := by
    have : 2 ∣ 2 ^ D := dvd_pow_self 2 (by omega)
    omega
  have hv : (2 ^ (n + 2) * (2 ^ D + o)).factorization 2 = (2 ^ m * 3).factorization 2 := by
    rw [heq]
  rw [factorization_pow_mul Nat.prime_two hodd, factorization_pow_mul Nat.prime_two (by norm_num)]
    at hv
  subst hv
  have := Nat.eq_of_mul_eq_mul_left (by positivity) heq
  have : 4 ≤ 2 ^ D := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hD2)
  omega

lemma three_dvd_not_family {b n m : ℕ} (hb : 3 ∣ b) (hn : 1 ≤ n) :
    b ^ 2 ^ n + 1 ≠ 3 * 2 ^ m + 1 := by
  intro h
  have h9 : 9 ∣ b ^ 2 ^ n := by
    have : b ^ 2 ∣ b ^ 2 ^ n := pow_dvd_pow b (by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn)
    exact (show 9 = 3 ^ 2 by norm_num) ▸ (pow_dvd_pow_of_dvd hb 2).trans this
  have : 9 ∣ 3 * 2 ^ m := by omega
  have : 3 ∣ 2 ^ m := by
    obtain ⟨q, hq⟩ := this; exact ⟨q, by omega⟩
  have := Nat.prime_three.dvd_of_dvd_pow this
  omega

lemma six_not_family9 {n m : ℕ} (hn : 2 ≤ n) : 6 ^ 2 ^ n + 1 ≠ 9 * 2 ^ m + 1 := by
  intro h
  have h27 : 27 ∣ 6 ^ 2 ^ n := by
    have : 6 ^ 3 ∣ 6 ^ 2 ^ n := pow_dvd_pow 6 (by
      calc 3 ≤ 2 ^ 2 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn)
    exact (dvd_trans (by norm_num : 27 ∣ 6 ^ 3) this)
  have : 27 ∣ 9 * 2 ^ m := by omega
  have : 3 ∣ 2 ^ m := by obtain ⟨q, hq⟩ := this; exact ⟨q, by omega⟩
  have := Nat.prime_three.dvd_of_dvd_pow this
  omega

lemma Phi_three_one (X : ℕ) : Phi 3 X 1 = 1 + X + X ^ 2 := by
  simp [Phi, Finset.sum_range_succ]

lemma phi3_not_family {n m : ℕ} (hn : 1 ≤ n) : Phi 3 (2 ^ 3 ^ n) 1 ≠ 2 * 3 ^ m + 1 := by
  rw [Phi_three_one]
  intro h
  have h4 : 4 ∣ 2 ^ 3 ^ n := pow_dvd_pow 2 (by
    calc 2 ≤ 3 ^ 1 := by norm_num
      _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) hn) |> fun h => (by norm_num : 4 = 2 ^ 2) ▸ h
  have h4' : 4 ∣ (2 ^ 3 ^ n) ^ 2 := dvd_pow h4 two_ne_zero
  have : 4 ∣ 2 * 3 ^ m := by omega
  have : 2 ∣ 3 ^ m := by obtain ⟨q, hq⟩ := this; exact ⟨q, by omega⟩
  have := (Nat.prime_two.dvd_of_dvd_pow this)
  omega

lemma geom_succ (X k : ℕ) : ∑ i ∈ range (k + 1), X ^ i = 1 + X * ∑ i ∈ range k, X ^ i := by
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_succ', pow_zero]
  ring

lemma phil_not_family {ℓ n m : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hn : 1 ≤ n) :
    Phi ℓ (ℓ ^ ℓ ^ n) 1 ≠ 4 * ℓ ^ m + 1 := by
  intro h
  have hℓ3 : 3 ≤ ℓ := by have := hℓ.two_le; omega
  set N := ℓ ^ n
  set X := ℓ ^ N
  have hN : ℓ ≤ N := Nat.le_self_pow (by omega) ℓ
  have hX27 : 27 ≤ X := by
    have h1 : ℓ ^ 3 ≤ X := Nat.pow_le_pow_right (by omega) (le_trans hℓ3 hN)
    have h2 : 3 ^ 3 ≤ ℓ ^ 3 := Nat.pow_le_pow_left hℓ3 3
    norm_num at h2; omega
  obtain ⟨r, hr⟩ : ∃ r, ℓ = r + 2 := ⟨ℓ - 2, by omega⟩
  have hr1 : 1 ≤ r := by omega
  set S := ∑ i ∈ range r, X ^ i
  set Q := ∑ i ∈ range (r + 1), X ^ i
  have hQS : Q = 1 + X * S := geom_succ X r
  have hPhi : Phi ℓ X 1 = 1 + X * Q := by
    simp only [Phi, one_pow, mul_one, hr]; exact geom_succ X (r + 1)
  have hS1 : 1 ≤ S :=
    le_trans (by simp) (Finset.single_le_sum (f := fun i => X ^ i) (fun i _ => Nat.zero_le _)
      (Finset.mem_range.mpr (show 0 < r by omega)))
  have hQ : 28 ≤ Q := by
    have : X ≤ X * S := Nat.le_mul_of_pos_right X hS1
    omega
  have hQℓ : ¬ ℓ ∣ Q := by
    intro hd
    have hXS : ℓ ∣ X * S := dvd_mul_of_dvd_left (dvd_pow_self ℓ (by positivity)) _
    have : ℓ ∣ X * S + 1 := by rw [add_comm, ← hQS]; exact hd
    have := (Nat.dvd_add_right hXS).mp this
    exact hℓ.one_lt.ne' (Nat.dvd_one.mp this)
  have hℓ4 : ¬ ℓ ∣ 4 := by
    intro hd
    have := (Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp
      (hℓ.dvd_of_dvd_pow (show ℓ ∣ 2 ^ 2 by norm_num; exact hd))
    exact hℓ2 this
  rw [hPhi] at h
  have heq : ℓ ^ N * Q = ℓ ^ m * 4 := by
    have : X * Q = 4 * ℓ ^ m := by omega
    rw [mul_comm (ℓ ^ m)]; exact this
  have hv : (ℓ ^ N * Q).factorization ℓ = (ℓ ^ m * 4).factorization ℓ := by rw [heq]
  rw [factorization_pow_mul hℓ hQℓ, factorization_pow_mul hℓ hℓ4] at hv
  rw [hv] at heq
  have := Nat.eq_of_mul_eq_mul_left (by positivity) heq
  omega

theorem twelve_isRigid : IsRigid (pf (fun n => 12 ^ 2 ^ (n : ℕ) + 1)) := by
  simpa using rigid_pow_two_add_one (X := fun _ => 12) (IsNatural.const 12) (fun _ => by decide)
theorem eighteen_isRigid : IsRigid (pf (fun n => 18 ^ 2 ^ (n : ℕ) + 1)) := by
  simpa using rigid_pow_two_add_one (X := fun _ => 18) (IsNatural.const 18) (fun _ => by decide)
theorem twentyfour_isRigid : IsRigid (pf (fun n => 24 ^ 2 ^ (n : ℕ) + 1)) := by
  simpa using rigid_pow_two_add_one (X := fun _ => 24) (IsNatural.const 24) (fun _ => by decide)

theorem phil_isRigid {ℓ : ℕ} (hℓ : ℓ.Prime) :
    IsRigid (pf (phiFn ℓ (fun _ => Nat.toPNat' ℓ) (fun _ => 1)
      (fun n => (Nat.toPNat' ℓ) ^ (n : ℕ)))) := by
  have hc : ((Nat.toPNat' ℓ : ℕ+) : ℕ) = ℓ := PNat.toPNat'_coe hℓ.pos
  refine phi_const_isRigid hℓ (Nat.toPNat' ℓ) ?_ (IsNatural.elev (IsNatural.const _) IsNatural.id)
    (fun n => by rw [PNat.pow_coe, hc])
  rw [hc]; intro h
  have : ℓ % ℓ = 1 % ℓ := h
  rw [Nat.mod_self, Nat.one_mod_eq_one.mpr hℓ.one_lt.ne'] at this; omega

theorem cor_6_3_a {S : Set ℕ+} (hS : S.Infinite)
    (hSp : ∀ n ∈ S, (3 * 2 ^ (3 * (n : ℕ) + 2) + 1).Prime) :
    {n : ℕ+ | ¬ (2 ^ 2 ^ (n : ℕ) + 3 ^ 2 ^ (n : ℕ)).Prime}.Infinite ∧
    {n : ℕ+ | ¬ (12 ^ 2 ^ (n : ℕ) + 1).Prime}.Infinite ∧
    {n : ℕ+ | ¬ (18 ^ 2 ^ (n : ℕ) + 1).Prime}.Infinite := by
  set g : ℕ+ → ℕ := fun n => 3 * 2 ^ (3 * (n : ℕ) + 2) + 1
  have hg : StrictMono g := fun a b hab => by
    have : (a : ℕ) < b := hab
    have := Nat.pow_lt_pow_right (by norm_num : 1 < 2) (by omega : 3 * (a : ℕ) + 2 < 3 * b + 2)
    simp only [g]; omega
  have hP := image_infinite hg hS
  have hprime : ∀ p ∈ g '' S, p.Prime := by rintro _ ⟨n, hn, rfl⟩; exact hSp n hn
  have hform : ∀ p ∈ g '' S, ∃ m, p = 3 * 2 ^ m + 1 ∧ m % 3 = 2 := by
    rintro _ ⟨n, -, rfl⟩; exact ⟨3 * n + 2, rfl, by omega⟩
  refine ⟨pnat_infinite (infinite_composite_of_family (f := fun n : ℕ => 2 ^ 2 ^ n + 3 ^ 2 ^ n) (fun _ => by positivity) hP hprime
      (fun p hp => ?_) (N0 := 3) fun n hn hmem => ?_),
    pnat_infinite (infinite_composite_of_family (f := fun n : ℕ => 12 ^ 2 ^ n + 1) (fun _ => by positivity) hP hprime
      (fun p hp => ?_) (N0 := 1) fun n hn hmem => ?_),
    pnat_infinite (infinite_composite_of_family (f := fun n : ℕ => 18 ^ 2 ^ n + 1) (fun _ => by positivity) hP hprime
      (fun p hp => ?_) (N0 := 1) fun n hn hmem => ?_)⟩
  · obtain ⟨m, rfl, hm⟩ := hform p hp
    obtain ⟨n, hn, -⟩ := (thm_6_2_1a (hprime _ hp) rfl hm).1; exact ⟨n, hn⟩
  · obtain ⟨m, hm, -⟩ := hform _ hmem; exact two_three_not_family hn hm
  · obtain ⟨m, rfl, hm⟩ := hform p hp
    obtain ⟨n, hn, -⟩ := (thm_6_2_1a (hprime _ hp) rfl hm).2.1; exact ⟨n, hn⟩
  · obtain ⟨m, hm, -⟩ := hform _ hmem; exact three_dvd_not_family (by norm_num) hn hm
  · obtain ⟨m, rfl, hm⟩ := hform p hp
    obtain ⟨n, hn, -⟩ := (thm_6_2_1a (hprime _ hp) rfl hm).2.2; exact ⟨n, hn⟩
  · obtain ⟨m, hm, -⟩ := hform _ hmem; exact three_dvd_not_family (by norm_num) hn hm

theorem cor_6_3_a' {S : Set ℕ+} (hS : S.Infinite)
    (hSp : ∀ n ∈ S, (3 * 2 ^ (3 * (n : ℕ)) + 1).Prime) :
    {n : ℕ+ | ¬ (24 ^ 2 ^ (n : ℕ) + 1).Prime}.Infinite := by
  set g : ℕ+ → ℕ := fun n => 3 * 2 ^ (3 * (n : ℕ)) + 1
  have hg : StrictMono g := fun a b hab => by
    have : (a : ℕ) < b := hab
    have := Nat.pow_lt_pow_right (by norm_num : 1 < 2) (by omega : 3 * (a : ℕ) < 3 * b)
    simp only [g]; omega
  have hP := image_infinite hg hS
  have hprime : ∀ p ∈ g '' S, p.Prime := by rintro _ ⟨n, hn, rfl⟩; exact hSp n hn
  have hform : ∀ p ∈ g '' S, ∃ m, p = 3 * 2 ^ m + 1 ∧ m % 3 = 0 := by
    rintro _ ⟨n, -, rfl⟩; exact ⟨3 * n, rfl, by omega⟩
  refine pnat_infinite (infinite_composite_of_family (f := fun n : ℕ => 24 ^ 2 ^ n + 1) (fun _ => by positivity) hP hprime
      (fun p hp => ?_) (N0 := 1) fun n hn hmem => ?_)
  · obtain ⟨m, rfl, hm⟩ := hform p hp
    obtain ⟨n, hn, -⟩ := thm_6_2_1b (hprime _ hp) rfl hm; exact ⟨n, hn⟩
  · obtain ⟨m, hm, -⟩ := hform _ hmem; exact three_dvd_not_family (by norm_num) hn hm

theorem cor_6_3_b {S : Set ℕ+} (hS : S.Infinite)
    (hSp : ∀ n ∈ S, (2 * 3 ^ (2 * (n : ℕ) + 1) + 1).Prime) :
    {n : ℕ+ | ¬ (Phi 3 (2 ^ 3 ^ (n : ℕ)) 1).Prime}.Infinite := by
  set g : ℕ+ → ℕ := fun n => 2 * 3 ^ (2 * (n : ℕ) + 1) + 1
  have hg : StrictMono g := fun a b hab => by
    have : (a : ℕ) < b := hab
    have := Nat.pow_lt_pow_right (by norm_num : 1 < 3) (by omega : 2 * (a : ℕ) + 1 < 2 * b + 1)
    simp only [g]; omega
  have hP := image_infinite hg hS
  have hprime : ∀ p ∈ g '' S, p.Prime := by rintro _ ⟨n, hn, rfl⟩; exact hSp n hn
  have hform : ∀ p ∈ g '' S, ∃ m, p = 2 * 3 ^ m + 1 ∧ m % 2 = 1 := by
    rintro _ ⟨n, -, rfl⟩; exact ⟨2 * n + 1, rfl, by omega⟩
  refine pnat_infinite (infinite_composite_of_family (f := fun n : ℕ => Phi 3 (2 ^ 3 ^ n) 1) (fun n => ?_) hP hprime
      (fun p hp => ?_) (N0 := 1) fun n hn hmem => ?_)
  · rw [Phi_three_one]; positivity
  · obtain ⟨m, rfl, hm⟩ := hform p hp
    obtain ⟨n, hn, -⟩ := thm_6_2_2a (hprime _ hp) rfl hm; exact ⟨n, hn⟩
  · obtain ⟨m, hm, -⟩ := hform _ hmem; exact phi3_not_family hn hm

theorem cor_6_3_c {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) {S : Set ℕ+} (hS : S.Infinite)
    (hSp : ∀ n ∈ S, (4 * ℓ ^ (2 * (n : ℕ) + 1) + 1).Prime) :
    {n : ℕ+ | ¬ (Phi ℓ (ℓ ^ ℓ ^ (n : ℕ)) 1).Prime}.Infinite := by
  set g : ℕ+ → ℕ := fun n => 4 * ℓ ^ (2 * (n : ℕ) + 1) + 1
  have hg : StrictMono g := fun a b hab => by
    have : (a : ℕ) < b := hab
    have := Nat.pow_lt_pow_right hℓ.one_lt (by omega : 2 * (a : ℕ) + 1 < 2 * b + 1)
    simp only [g]; omega
  have hP := image_infinite hg hS
  have hprime : ∀ p ∈ g '' S, p.Prime := by rintro _ ⟨n, hn, rfl⟩; exact hSp n hn
  have hform : ∀ p ∈ g '' S, ∃ m, p = 4 * ℓ ^ m + 1 ∧ m % 2 = 1 := by
    rintro _ ⟨n, -, rfl⟩; exact ⟨2 * n + 1, rfl, by omega⟩
  refine pnat_infinite (infinite_composite_of_family (f := fun n : ℕ => Phi ℓ (ℓ ^ ℓ ^ n) 1) (fun n => ?_) hP hprime
    (fun p hp => ?_) (N0 := 1) fun n hn hmem => ?_)
  · apply Nat.pos_iff_ne_zero.mp
    unfold Phi
    exact Finset.sum_pos (fun i _ => Nat.mul_pos (pow_pos (pow_pos hℓ.pos _) _)
      (pow_pos one_pos _)) ⟨0, Finset.mem_range.mpr hℓ.pos⟩
  · obtain ⟨m, rfl, hm⟩ := hform p hp
    obtain ⟨n, hn, -⟩ := thm_6_2_2b hℓ hℓ2 (hprime _ hp) rfl hm; exact ⟨n, hn⟩
  · obtain ⟨m, hm, -⟩ := hform _ hmem; exact phil_not_family hℓ hℓ2 hn hm

theorem cor_6_3_d {S : Set ℕ+} (hS : S.Infinite)
    (hSp : ∀ n ∈ S, (9 * 2 ^ (9 * (n : ℕ) + 2) + 1).Prime) :
    {n : ℕ+ | ¬ (6 ^ 2 ^ (n : ℕ) + 1).Prime}.Infinite := by
  set g : ℕ+ → ℕ := fun n => 9 * 2 ^ (9 * (n : ℕ) + 2) + 1
  have hg : StrictMono g := fun a b hab => by
    have : (a : ℕ) < b := hab
    have := Nat.pow_lt_pow_right (by norm_num : 1 < 2) (by omega : 9 * (a : ℕ) + 2 < 9 * b + 2)
    simp only [g]; omega
  have hP := image_infinite hg hS
  have hprime : ∀ p ∈ g '' S, p.Prime := by rintro _ ⟨n, hn, rfl⟩; exact hSp n hn
  have hform : ∀ p ∈ g '' S, ∃ m, p = 9 * 2 ^ m + 1 ∧ m % 9 = 2 := by
    rintro _ ⟨n, -, rfl⟩; exact ⟨9 * n + 2, rfl, by omega⟩
  refine pnat_infinite (infinite_composite_of_family (f := fun n : ℕ => 6 ^ 2 ^ n + 1) (fun _ => by positivity) hP hprime
      (fun p hp => ?_) (N0 := 2) fun n hn hmem => ?_)
  · obtain ⟨m, rfl, hm⟩ := hform p hp
    obtain ⟨n, hn, -⟩ := thm_6_2_4_six (hprime _ hp) rfl hm; exact ⟨n, hn⟩
  · obtain ⟨m, hm, -⟩ := hform _ hmem; exact six_not_family9 hn hm

theorem cor_6_3_d_fermat
    (h : {n' : ℕ | ∃ m, (3 * 2 ^ m + 1).Prime ∧ 3 * 2 ^ m + 1 ∣ 2 ^ 2 ^ n' + 1}.Infinite) :
    {n : ℕ+ | ¬ (6 ^ 2 ^ (n : ℕ) + 1).Prime}.Infinite ∧
    {n : ℕ+ | ¬ (2 ^ 2 ^ (n : ℕ) + 3 ^ 2 ^ (n : ℕ)).Prime}.Infinite := by
  set P : Set ℕ := {p | p.Prime ∧ ∃ m n', 1 ≤ n' ∧ p = 3 * 2 ^ m + 1 ∧ p ∣ 2 ^ 2 ^ n' + 1}
  have hP : P.Infinite := by
    intro hPfin
    apply h
    have hsub : {n' : ℕ | ∃ m, (3 * 2 ^ m + 1).Prime ∧ 3 * 2 ^ m + 1 ∣ 2 ^ 2 ^ n' + 1} ⊆
        {0} ∪ ⋃ p ∈ P, {n' : ℕ | p ∣ 2 ^ 2 ^ n' + 1} := by
      rintro n' ⟨m, hm, hdvd⟩
      rcases Nat.eq_zero_or_pos n' with h0 | h0
      · left; exact h0
      · right
        exact Set.mem_biUnion (x := 3 * 2 ^ m + 1) ⟨hm, m, n', h0, rfl, hdvd⟩ hdvd
    refine ((Set.finite_singleton 0).union (hPfin.biUnion fun p hp => ?_)).subset hsub
    apply Set.Subsingleton.finite
    intro a ha b hb
    by_contra hab
    have hc := Nat.coprime_fermatNumber_fermatNumber hab
    simp only [Nat.fermatNumber] at hc
    have := Nat.dvd_gcd ha hb
    rw [hc] at this
    exact hp.1.one_lt.ne' (Nat.dvd_one.mp this)
  have hprime : ∀ p ∈ P, p.Prime := fun p hp => hp.1
  refine ⟨pnat_infinite (infinite_composite_of_family (f := fun n : ℕ => 6 ^ 2 ^ n + 1) (fun _ => by positivity) hP hprime
      (fun p hp => ?_) (N0 := 1) fun n hn hmem => ?_),
    pnat_infinite (infinite_composite_of_family (f := fun n : ℕ => 2 ^ 2 ^ n + 3 ^ 2 ^ n) (fun _ => by positivity) hP hprime
      (fun p hp => ?_) (N0 := 3) fun n hn hmem => ?_)⟩
  · obtain ⟨hpp, m, n', hn', rfl, hdvd⟩ := hp
    exact ⟨_, by simpa using thm_6_2_3 (k := 3) hpp rfl (by decide) hn' hdvd⟩
  · obtain ⟨-, m, -, -, hm, -⟩ := hmem; exact three_dvd_not_family (by norm_num) hn hm
  · obtain ⟨hpp, m, n', hn', rfl, hdvd⟩ := hp
    exact ⟨_, thm_6_2_3_three hpp rfl hn' hdvd⟩
  · obtain ⟨-, m, -, -, hm, -⟩ := hmem; exact two_three_not_family hn hm

namespace Expr

lemma ne_const_of_lt {e : Expr} (h : e.val 1 < e.val 2) : ¬ e.IsConst := by
  rintro ⟨c, hc⟩
  have : e.val 1 = e.val 2 := by simp only [val, hc]
  omega

lemma poly_bound (e : Expr) (hr : e.Reduced) (hd : e.depth = 0) :
    ∃ C d : ℕ, ∀ n : ℕ+, e.val n ≤ C * (n : ℕ) ^ d := by
  classical
  induction e with
  | var => exact ⟨1, 1, fun n => by simp⟩
  | const a => exact ⟨a, 0, fun n => by simp⟩
  | add y z ihy ihz =>
    obtain ⟨-, hry, hrz⟩ := hr
    simp only [depth] at hd
    obtain ⟨C1, d1, h1⟩ := ihy hry (by omega)
    obtain ⟨C2, d2, h2⟩ := ihz hrz (by omega)
    refine ⟨C1 + C2, d1 + d2, fun n => ?_⟩
    have hn : 1 ≤ (n : ℕ) := n.pos
    have e1 : (n : ℕ) ^ d1 ≤ (n : ℕ) ^ (d1 + d2) := Nat.pow_le_pow_right hn (by omega)
    have e2 : (n : ℕ) ^ d2 ≤ (n : ℕ) ^ (d1 + d2) := Nat.pow_le_pow_right hn (by omega)
    simp only [val_add]
    nlinarith [h1 n, h2 n]
  | mul y z ihy ihz =>
    obtain ⟨-, hry, hrz⟩ := hr
    simp only [depth] at hd
    obtain ⟨C1, d1, h1⟩ := ihy hry (by omega)
    obtain ⟨C2, d2, h2⟩ := ihz hrz (by omega)
    refine ⟨C1 * C2, d1 + d2, fun n => ?_⟩
    simp only [val_mul, pow_add]
    calc y.val n * z.val n ≤ (C1 * (n : ℕ) ^ d1) * (C2 * (n : ℕ) ^ d2) :=
          Nat.mul_le_mul (h1 n) (h2 n)
      _ = C1 * C2 * ((n : ℕ) ^ d1 * (n : ℕ) ^ d2) := by ring
  | pow y z ihy _ =>
    obtain ⟨-, hry, hrz⟩ := hr
    by_cases hc : z.IsConst
    · simp only [depth, if_pos hc] at hd
      obtain ⟨C1, d1, h1⟩ := ihy hry hd
      obtain ⟨c, rfl⟩ := Expr.eq_const_of_isConstLeaf (hrz.isConstLeaf_of_isConst hc)
      refine ⟨C1 ^ (c : ℕ), d1 * c, fun n => ?_⟩
      simp only [val_pow, val_const, pow_mul]
      calc y.val n ^ (c : ℕ) ≤ (C1 * (n : ℕ) ^ d1) ^ (c : ℕ) := Nat.pow_le_pow_left (h1 n) _
        _ = C1 ^ (c : ℕ) * ((n : ℕ) ^ d1) ^ (c : ℕ) := by rw [mul_pow]
    · simp only [depth, if_neg hc] at hd; omega

end Expr

def famExpr (k ℓ : ℕ+) (Z : Expr) : Expr := .add (.mul (.const k) (.pow (.const ℓ) Z)) (.const 1)

lemma famExpr_val (k ℓ : ℕ+) (Z : Expr) (n : ℕ+) :
    (famExpr k ℓ Z).val n = (k : ℕ) * (ℓ : ℕ) ^ Z.val n + 1 := by
  simp [famExpr]

theorem famExpr_depth_one {k ℓ : ℕ+} (hℓ : 2 ≤ (ℓ : ℕ)) {Z : Expr} (hZr : Z.Reduced)
    (hZd : Z.depth = 0) (hZ : Z.val 1 < Z.val 2) (hZn : ∀ n : ℕ+, (n : ℕ) ≤ Z.val n) :
    HasDepthLE (famExpr k ℓ Z).eval 1 ∧ ¬ HasDepthLE (famExpr k ℓ Z).eval 0 := by
  classical
  have hZc : ¬ Z.IsConst := Expr.ne_const_of_lt hZ
  have hpow : ((Expr.pow (.const ℓ) Z)).val 1 < (Expr.pow (.const ℓ) Z).val 2 := by
    simp only [Expr.val_pow, Expr.val_const]; exact Nat.pow_lt_pow_right (by omega) hZ
  have hmul : (Expr.mul (.const k) (.pow (.const ℓ) Z)).val 1 <
      (Expr.mul (.const k) (.pow (.const ℓ) Z)).val 2 := by
    simp only [Expr.val_mul, Expr.val_const]
    exact Nat.mul_lt_mul_of_pos_left hpow k.pos
  have htop : (famExpr k ℓ Z).val 1 < (famExpr k ℓ Z).val 2 := by
    rw [famExpr_val, famExpr_val]
    have := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by omega : 1 < (ℓ : ℕ)) hZ) k.pos
    omega
  have hred : (famExpr k ℓ Z).Reduced :=
    ⟨Expr.ne_const_of_lt htop, ⟨Expr.ne_const_of_lt hmul, trivial,
      ⟨Expr.ne_const_of_lt hpow, trivial, hZr⟩⟩, trivial⟩
  refine ⟨⟨_, hred, rfl, ?_⟩, ?_⟩
  · simp [famExpr, Expr.depth, if_neg hZc, hZd]
  · rintro ⟨e, he, hev, hd⟩
    obtain ⟨C, d, hC⟩ := e.poly_bound he (by omega)
    obtain ⟨N, hN⟩ := eventually_mul_pow_lt_two_pow C d
    set n : ℕ+ := ⟨N + 1, by omega⟩
    have h1 := hC n
    have h2 := hN n (by show N ≤ N + 1; omega)
    have hval : e.val n = (famExpr k ℓ Z).val n := by
      simp only [Expr.val, hev]
    rw [hval, famExpr_val] at h1
    have h3 : 2 ^ (n : ℕ) ≤ (ℓ : ℕ) ^ Z.val n :=
      le_trans (Nat.pow_le_pow_left hℓ _) (Nat.pow_le_pow_right (by omega) (hZn n))
    have h4 : (ℓ : ℕ) ^ Z.val n ≤ (k : ℕ) * (ℓ : ℕ) ^ Z.val n := Nat.le_mul_of_pos_left _ k.pos
    omega

def linExpr (α β : ℕ+) : Expr := .add (.mul (.const α) .var) (.const β)

lemma linExpr_props (α β : ℕ+) :
    (linExpr α β).Reduced ∧ (linExpr α β).depth = 0 ∧ (linExpr α β).val 1 < (linExpr α β).val 2 ∧
      ∀ n : ℕ+, (n : ℕ) ≤ (linExpr α β).val n ∧ (linExpr α β).val n = α * n + β := by
  have hv : ∀ n : ℕ+, (linExpr α β).val n = α * n + β := fun n => by simp [linExpr]
  have hm : (Expr.mul (.const α) .var).val 1 < (Expr.mul (.const α) .var).val 2 := by
    simp only [Expr.val_mul, Expr.val_const, Expr.val_var]
    exact Nat.mul_lt_mul_of_pos_left (by norm_num) α.pos
  have hlt : (linExpr α β).val 1 < (linExpr α β).val 2 := by
    rw [hv, hv]; have := α.pos; push_cast; nlinarith
  refine ⟨⟨Expr.ne_const_of_lt hlt, ⟨Expr.ne_const_of_lt hm, trivial, trivial⟩, trivial⟩, ?_, hlt,
    fun n => ⟨?_, hv n⟩⟩
  · simp [linExpr, Expr.depth]
  · rw [hv]; have := α.pos; nlinarith [n.pos]

def mulExpr (α : ℕ+) : Expr := .mul (.const α) .var

lemma mulExpr_props (α : ℕ+) :
    (mulExpr α).Reduced ∧ (mulExpr α).depth = 0 ∧ (mulExpr α).val 1 < (mulExpr α).val 2 ∧
      ∀ n : ℕ+, (n : ℕ) ≤ (mulExpr α).val n ∧ (mulExpr α).val n = α * n := by
  have hv : ∀ n : ℕ+, (mulExpr α).val n = α * n := fun n => by simp [mulExpr]
  have hm : (mulExpr α).val 1 < (mulExpr α).val 2 := by
    rw [hv, hv]; exact Nat.mul_lt_mul_of_pos_left (by norm_num) α.pos
  refine ⟨⟨Expr.ne_const_of_lt hm, trivial, trivial⟩, by simp [mulExpr, Expr.depth], hm,
    fun n => ⟨?_, hv n⟩⟩
  rw [hv]; have := α.pos; nlinarith [n.pos]

theorem depth_one_family (ℓ : ℕ+) (hℓ : 2 ≤ (ℓ : ℕ)) :
    (HasDepthLE (famExpr 3 2 (linExpr 3 2)).eval 1 ∧ ¬ HasDepthLE (famExpr 3 2 (linExpr 3 2)).eval 0) ∧
    (HasDepthLE (famExpr 3 2 (mulExpr 3)).eval 1 ∧ ¬ HasDepthLE (famExpr 3 2 (mulExpr 3)).eval 0) ∧
    (HasDepthLE (famExpr 2 3 (linExpr 2 1)).eval 1 ∧ ¬ HasDepthLE (famExpr 2 3 (linExpr 2 1)).eval 0) ∧
    (HasDepthLE (famExpr 4 ℓ (linExpr 2 1)).eval 1 ∧ ¬ HasDepthLE (famExpr 4 ℓ (linExpr 2 1)).eval 0) ∧
    (HasDepthLE (famExpr 9 2 (linExpr 9 2)).eval 1 ∧ ¬ HasDepthLE (famExpr 9 2 (linExpr 9 2)).eval 0) := by
  have l32 := linExpr_props 3 2
  have m3 := mulExpr_props 3
  have l21 := linExpr_props 2 1
  have l92 := linExpr_props 9 2
  exact ⟨famExpr_depth_one (by norm_num) l32.1 l32.2.1 l32.2.2.1 (fun n => (l32.2.2.2 n).1),
    famExpr_depth_one (by norm_num) m3.1 m3.2.1 m3.2.2.1 (fun n => (m3.2.2.2 n).1),
    famExpr_depth_one (by norm_num) l21.1 l21.2.1 l21.2.2.1 (fun n => (l21.2.2.2 n).1),
    famExpr_depth_one hℓ l21.1 l21.2.1 l21.2.2.1 (fun n => (l21.2.2.2 n).1),
    famExpr_depth_one (by norm_num) l92.1 l92.2.1 l92.2.2.1 (fun n => (l92.2.2.2 n).1)⟩

example (n : ℕ+) : (famExpr 3 2 (linExpr 3 2)).val n = 3 * 2 ^ (3 * (n : ℕ) + 2) + 1 := by
  simp [famExpr, linExpr]

end SPrimes
