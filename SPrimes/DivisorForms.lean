import SPrimes.RigidFamilies

namespace SPrimes

open SPCL Finset

theorem shift_isNatural {f : ℕ+ → ℕ+} (hf : IsNatural f) (k : ℕ+) :
    IsNatural (fun n => f (n + k)) :=
  hf.comp (isNatural_shift k)

theorem shift_composite {f : ℕ+ → ℕ+} {N : ℕ+} (hN : ¬ (f N : ℕ).Prime) (k : ℕ) (hk : k < N) :
    ∃ n : ℕ+, (n : ℕ) + k = N ∧ ¬ (f N : ℕ).Prime :=
  ⟨Nat.toPNat' (N - k), by rw [PNat.toPNat'_coe (by omega)]; omega, hN⟩

theorem prime_dvd_two_tower {X Y n p : ℕ} (hcop : Nat.Coprime X Y) (hp : p.Prime) (hp2 : p ≠ 2)
    (hdvd : p ∣ X ^ 2 ^ n + Y ^ 2 ^ n) : p ≡ 1 [MOD 2 ^ (n + 1)] := by
  have h := prime_dvd_Phi Nat.prime_two hcop (H := 2 ^ n) (by positivity) hp hp2
    (by rw [Phi_two]; exact hdvd)
  rwa [Nat.prime_two.factorization_pow, Finsupp.single_eq_same] at h

theorem prime_dvd_phi_odd {r b n p : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hp : p.Prime) (hpr : p ≠ r)
    (hdvd : p ∣ Phi r (b ^ r ^ n) 1) : p ≡ 1 [MOD 2 * r ^ (n + 1)] := by
  have h := prime_dvd_Phi hr (Nat.coprime_one_right b) (H := r ^ n) (by positivity [hr.pos]) hp hpr
    (by simpa using hdvd)
  rw [hr.factorization_pow, Finsupp.single_eq_same] at h

  have hodd : ¬ 2 ∣ Phi r (b ^ r ^ n) 1 := by
    have hr' : Odd r := hr.odd_of_ne_two hr2
    rw [← ZMod.natCast_eq_zero_iff, Phi_cast]
    simp only [Nat.cast_one, one_pow, mul_one]
    generalize (((b ^ r ^ n : ℕ)) : ZMod 2) = y
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by have := hr.pos; omega⟩
    have hr1 : ((r' + 1 : ℕ) : ZMod 2) = 1 := by
      rw [← ZMod.natCast_mod, Nat.odd_iff.mp hr']; rfl
    have hy : y = 0 ∨ y = 1 := by
      have : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      exact this y
    rcases hy with rfl | rfl
    · rw [Finset.sum_range_succ']; simp [pow_succ]
    · simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      rw [hr1]; exact one_ne_zero
  have hp2 : p ≠ 2 := fun h2 => hodd (h2 ▸ hdvd)
  have h2p : 2 ∣ p - 1 := by
    rcases Nat.even_or_odd p with he | ho
    · exact absurd ((Nat.Prime.even_iff hp).mp he) hp2
    · obtain ⟨t, ht⟩ := ho; exact ⟨t, by omega⟩
  have hrp : r ^ (n + 1) ∣ p - 1 := (Nat.modEq_iff_dvd' hp.one_le).mp h.symm
  have hco : Nat.Coprime 2 (r ^ (n + 1)) :=
    Nat.Coprime.pow_right _ ((Nat.coprime_primes Nat.prime_two hr).mpr (Ne.symm hr2))
  exact ((Nat.modEq_iff_dvd' hp.one_le).mpr (hco.mul_dvd_of_dvd_of_dvd h2p hrp)).symm

end SPrimes
