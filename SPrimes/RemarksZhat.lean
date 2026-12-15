import SPrimes.InfinityBoundary

/-!
# `Ẑ = ∏_p ℤ_p` (Section 10)

`zhatEquivPi : Zhat ≃+* ∀ p : Nat.Primes, ℤ_[p]`, given by the `p`-components `pcomp p`
(injective: `zhatToPi_injective`; surjective by the Chinese remainder theorem:
`zhatToPi_surjective`).
-/

namespace SPrimes

open SPCL

local instance (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩

/-- An element of `Z/mZ` is determined by its images in the `Z/p^jZ`, `p^j ∣ m`. -/
lemma zmod_eq_iff_primePow (m : ℕ+) (u v : ZMod m) :
    u = v ↔ ∀ p j : ℕ, p.Prime → ∀ h : p ^ j ∣ (m : ℕ),
      ZMod.castHom h (ZMod (p ^ j)) u = ZMod.castHom h (ZMod (p ^ j)) v := by
  constructor
  · rintro rfl _ _ _ _; rfl
  · intro H
    rw [← ZMod.intCast_zmod_cast u, ← ZMod.intCast_zmod_cast v,
      ZMod.intCast_eq_intCast_iff_dvd_sub, Int.natCast_dvd, Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p j hp h
    have H' := H p j hp h
    rw [← ZMod.intCast_zmod_cast u, ← ZMod.intCast_zmod_cast v, map_intCast, map_intCast,
      ZMod.intCast_eq_intCast_iff_dvd_sub, Int.natCast_dvd] at H'
    exact H'

/-- The `p`-components, `μ ↦ (μ_p)_p`. -/
noncomputable def zhatToPi : Zhat →+* ∀ p : Nat.Primes, ℤ_[p.1] :=
  RingHom.pi fun p => pcomp p.1

theorem zhatToPi_injective : Function.Injective zhatToPi := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  apply Zhat.ext'
  intro m
  rw [zmod_eq_iff_primePow]
  intro p j hp h
  haveI : Fact p.Prime := ⟨hp⟩
  have h0 : pcomp p x = 0 := congrFun hx ⟨p, hp⟩
  have h1 : ZMod.castHom h (ZMod (p ^ j)) (x.1 m) = x.1 (ppow p j) := x.compat (d := ppow p j) h
  have h2 := toZModPow_pcomp p x j
  rw [h0, map_zero] at h2
  rw [h1, ← h2]
  exact (map_zero _).symm

/-- The Chinese remainder theorem, in the form used below. -/
lemma exists_zmod_primePow (z : ∀ p : Nat.Primes, ℤ_[p.1]) (m : ℕ+) :
    ∃ t : ZMod m, ∀ p j : ℕ, ∀ hp : p.Prime, ∀ h : p ^ j ∣ (m : ℕ),
      ZMod.castHom h (ZMod (p ^ j)) t =
        (haveI : Fact p.Prime := ⟨hp⟩; PadicInt.toZModPow j (z ⟨p, hp⟩)) := by
  set v := (m : ℕ).factorization
  let a : ℕ → ℕ := fun p => if hp : p.Prime then
    (haveI : Fact p.Prime := ⟨hp⟩; (PadicInt.toZModPow (v p) (z ⟨p, hp⟩)).val) else 0
  let s : ℕ → ℕ := fun p => p ^ v p
  obtain ⟨k, hk⟩ := Nat.chineseRemainderOfFinset a s (m : ℕ).primeFactors
    (fun p hp => (pow_pos (Nat.prime_of_mem_primeFactors hp).pos _).ne')
    (fun p hp q hq hpq => Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq) hpq)
  refine ⟨k, fun p j hp h => ?_⟩
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero (p ^ v p) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hjv : j ≤ v p := (hp.pow_dvd_iff_le_factorization m.ne_zero).mp h
  have hmod : k ≡ (PadicInt.toZModPow (v p) (z ⟨p, hp⟩)).val [MOD p ^ j] := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [pow_zero]; exact Nat.modEq_one
    · have hpm : p ∈ (m : ℕ).primeFactors := Nat.mem_primeFactors.mpr
        ⟨hp, dvd_trans (dvd_pow_self p hj.ne') h, m.ne_zero⟩
      have := hk p hpm
      simp only [a, s, dif_pos hp] at this
      exact this.of_dvd (pow_dvd_pow p hjv)
  rw [map_natCast, (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod, ZMod.natCast_val,
    PadicInt.cast_toZModPow j (v p) hjv]

theorem zhatToPi_surjective : Function.Surjective zhatToPi := by
  intro z
  choose t ht using exists_zmod_primePow z
  refine ⟨⟨t, ?_⟩, ?_⟩
  · intro d m hdm
    rw [zmod_eq_iff_primePow]
    intro p j hp h
    have hc : (ZMod.castHom h (ZMod (p ^ j))).comp (ZMod.castHom hdm (ZMod d)) =
        ZMod.castHom (h.trans hdm) (ZMod (p ^ j)) := Subsingleton.elim _ _
    rw [← RingHom.comp_apply, hc, ht m p j hp (h.trans hdm), ht d p j hp h]
  · funext ⟨p, hp⟩
    haveI : Fact p.Prime := ⟨hp⟩
    show pcomp p _ = z ⟨p, hp⟩
    rw [pcomp_eq_iff]
    intro k
    have := ht (ppow p k) p k hp (dvd_refl _)
    have hid : ZMod.castHom (dvd_refl ((ppow p k : ℕ+) : ℕ)) (ZMod (p ^ k)) = RingHom.id _ :=
      Subsingleton.elim _ _
    exact (RingHom.congr_fun hid _).symm.trans this

/-- `Ẑ = ∏_p ℤ_p`, as rings. -/
noncomputable def zhatEquivPi : Zhat ≃+* ∀ p : Nat.Primes, ℤ_[p.1] :=
  RingEquiv.ofBijective zhatToPi ⟨zhatToPi_injective, zhatToPi_surjective⟩

@[simp] theorem zhatEquivPi_apply (x : Zhat) (p : Nat.Primes) : zhatEquivPi x p = pcomp p.1 x :=
  rfl

end SPrimes
