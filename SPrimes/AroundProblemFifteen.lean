import SPrimes.RigidExamples
import SPrimes.Transfer

/-!
# Example `ex:fifteen` (paper v44, Introduction): fifteen rigid natural functions

Each function `g : ℕ+ → ℕ` is shown to be a natural function (`IsNatFn g`) and rigid
(`IsRigid (pf g)`), by Theorem `thm:K`(iii) (`phiFn_isRigid` and its corollaries `rigid_two`,
`rigid_pow_two_add`, `rigid_pow_two_add_one`, `phi_const_isRigid`). `fifteen_prime_factor_gt`
gives the consequence of Corollary `cor:cert`: every prime factor of `g(n)` exceeds `2^(n+1)`
(in particular for `1 ≤ n ≤ 11`).
-/

namespace SPrimes

open Filter Finset SPCL

lemma natFn_of_rigid_pf {g : ℕ+ → ℕ} (hg : ∀ n, 0 < g n) (h : IsRigid (pf g)) : IsNatFn g :=
  ⟨pf g, h.1, pf_val hg⟩

/-- The statement of the example for one function. -/
def RigidNat (g : ℕ+ → ℕ) : Prop := IsNatFn g ∧ IsRigid (pf g)

lemma RigidNat.mk {g : ℕ+ → ℕ} (hg : ∀ n, 0 < g n) (h : IsRigid (pf g)) : RigidNat g :=
  ⟨natFn_of_rigid_pf hg h, h⟩

lemma Phi_three (x y : ℕ) : Phi 3 x y = x ^ 2 + x * y + y ^ 2 := by
  simp [Phi, Finset.sum_range_succ]; ring

lemma pow_sq_eq (a k : ℕ) : (a ^ k) ^ 2 = (a ^ 2) ^ k := by rw [← pow_mul, mul_comm, pow_mul]

/-- (1) `6^(2^n) + 1`. -/
theorem fifteen_1 : RigidNat (fun n => 6 ^ 2 ^ (n : ℕ) + 1) :=
  RigidNat.mk (fun _ => by positivity) six_isRigid

/-- (2) `10^(2^n) + 1`. -/
theorem fifteen_2 : RigidNat (fun n => 10 ^ 2 ^ (n : ℕ) + 1) := by
  have h := rigid_pow_two_add_one (X := fun _ => 10) (IsNatural.const 10) (fun _ => by decide)
  exact RigidNat.mk (fun _ => by positivity) (by simpa using h)

/-- (3) `2^(2^n) + 3^(2^n)`. -/
theorem fifteen_3 : RigidNat (fun n => 2 ^ 2 ^ (n : ℕ) + 3 ^ 2 ^ (n : ℕ)) :=
  RigidNat.mk (fun _ => by positivity) two_three_isRigid

/-- (4) `2^(2^n) + 5^(2^n)`. -/
theorem fifteen_4 : RigidNat (fun n => 2 ^ 2 ^ (n : ℕ) + 5 ^ 2 ^ (n : ℕ)) := by
  have h := rigid_pow_two_add (X := fun _ => 2) (Y := fun _ => 5) (IsNatural.const 2)
    (IsNatural.const 5) (fun _ => by decide) (fun _ => by decide)
  exact RigidNat.mk (fun _ => by positivity) (by simpa using h)

/-- (5) `3^(2^n) + 10^(2^n)`. -/
theorem fifteen_5 : RigidNat (fun n => 3 ^ 2 ^ (n : ℕ) + 10 ^ 2 ^ (n : ℕ)) := by
  have h := rigid_pow_two_add (X := fun _ => 3) (Y := fun _ => 10) (IsNatural.const 3)
    (IsNatural.const 10) (fun _ => by decide) (fun _ => by decide)
  exact RigidNat.mk (fun _ => by positivity) (by simpa using h)

/-- (6) `4^(3^n) + 2^(3^n) + 1`. -/
theorem fifteen_6 : RigidNat (fun n => 4 ^ 3 ^ (n : ℕ) + 2 ^ 3 ^ (n : ℕ) + 1) := by
  have e : phiFn 3 (fun _ => 2) (fun _ => 1) (fun n => (3 : ℕ+) ^ (n : ℕ)) =
      fun n : ℕ+ => 4 ^ 3 ^ (n : ℕ) + 2 ^ 3 ^ (n : ℕ) + 1 := by
    funext n
    simp only [phiFn, Phi_three, PNat.pow_coe, PNat.val_ofNat, PNat.one_coe, one_pow, mul_one,
      pow_sq_eq]
    norm_num
  have h := phi3_two_isRigid
  rw [e] at h
  exact RigidNat.mk (fun _ => by positivity) h

/-- (7) `9^(3^n) + 3^(3^n) + 1`. -/
theorem fifteen_7 : RigidNat (fun n => 9 ^ 3 ^ (n : ℕ) + 3 ^ 3 ^ (n : ℕ) + 1) := by
  have e : phiFn 3 (fun _ => 3) (fun _ => 1) (fun n => (3 : ℕ+) ^ (n : ℕ)) =
      fun n : ℕ+ => 9 ^ 3 ^ (n : ℕ) + 3 ^ 3 ^ (n : ℕ) + 1 := by
    funext n
    simp only [phiFn, Phi_three, PNat.pow_coe, PNat.val_ofNat, PNat.one_coe, one_pow, mul_one,
      pow_sq_eq]
    norm_num
  have h := phi3_three_isRigid
  rw [e] at h
  exact RigidNat.mk (fun _ => by positivity) h

lemma two_ne_three_zmod : (2 : ZMod 3) ≠ 3 := by decide

lemma tendsto_fact_three :
    Tendsto (fun n : ℕ+ => (((3 : ℕ+) ^ (n : ℕ) : ℕ+) : ℕ).factorization 3) atTop atTop := by
  simpa [PNat.pow_coe, Nat.prime_three.factorization_pow] using tendsto_pnat_coe

/-- (8) `4^(3^n) + 6^(3^n) + 9^(3^n)`. -/
theorem fifteen_8 : RigidNat (fun n => 4 ^ 3 ^ (n : ℕ) + 6 ^ 3 ^ (n : ℕ) + 9 ^ 3 ^ (n : ℕ)) := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h := phiFn_isRigid Nat.prime_three (X := fun _ => 2) (Y := fun _ => 3)
    (h := fun n => (3 : ℕ+) ^ (n : ℕ)) (IsNatural.const 2) (IsNatural.const 3)
    (IsNatural.elev (IsNatural.const 3) IsNatural.id) (fun _ => by decide) tendsto_fact_three
    (Eventually.of_forall fun n hdvd => by
      rw [phiFn, r_dvd_Phi_iff Nat.prime_three, ← ZMod.natCast_eq_natCast_iff] at hdvd
      simp only [PNat.pow_coe, PNat.val_ofNat] at hdvd
      push_cast at hdvd
      rw [ZMod.pow_card_pow, ZMod.pow_card_pow] at hdvd
      exact two_ne_three_zmod hdvd)
  have e : phiFn 3 (fun _ => 2) (fun _ => 3) (fun n => (3 : ℕ+) ^ (n : ℕ)) =
      fun n : ℕ+ => 4 ^ 3 ^ (n : ℕ) + 6 ^ 3 ^ (n : ℕ) + 9 ^ 3 ^ (n : ℕ) := by
    funext n
    simp only [phiFn, Phi_three, PNat.pow_coe, PNat.val_ofNat, pow_sq_eq, ← mul_pow]
    norm_num
  rw [e] at h
  exact RigidNat.mk (fun _ => by positivity) h

/-- (9) `∑_{i=0}^{4} 2^(i·5^n)`. -/
theorem fifteen_9 : RigidNat (fun n => ∑ i ∈ range 5, 2 ^ (i * 5 ^ (n : ℕ))) := by
  have e : phiFn 5 (fun _ => 2) (fun _ => 1) (fun n => (5 : ℕ+) ^ (n : ℕ)) =
      fun n : ℕ+ => ∑ i ∈ range 5, 2 ^ (i * 5 ^ (n : ℕ)) := by
    funext n
    simp only [phiFn, Phi, PNat.pow_coe, PNat.val_ofNat, PNat.one_coe, one_pow, mul_one]
    exact Finset.sum_congr rfl fun i _ => by rw [← pow_mul, mul_comm]
  have h := phi5_two_isRigid
  rw [e] at h
  exact RigidNat.mk (fun _ => Finset.sum_pos (fun _ _ => by positivity)
    ⟨0, Finset.mem_range.mpr (by norm_num)⟩) h

/-- (10) `∑_{i=0}^{6} 2^(i·7^n)`. -/
theorem fifteen_10 : RigidNat (fun n => ∑ i ∈ range 7, 2 ^ (i * 7 ^ (n : ℕ))) := by
  have h := phi_const_isRigid (r := 7) (by norm_num) 2 (by decide)
    (h := fun n => (7 : ℕ+) ^ (n : ℕ)) (IsNatural.elev (IsNatural.const 7) IsNatural.id)
    (fun n => by simp [PNat.pow_coe])
  have e : phiFn 7 (fun _ => 2) (fun _ => 1) (fun n => (7 : ℕ+) ^ (n : ℕ)) =
      fun n : ℕ+ => ∑ i ∈ range 7, 2 ^ (i * 7 ^ (n : ℕ)) := by
    funext n
    simp only [phiFn, Phi, PNat.pow_coe, PNat.val_ofNat, PNat.one_coe, one_pow, mul_one]
    exact Finset.sum_congr rfl fun i _ => by rw [← pow_mul, mul_comm]
  rw [e] at h
  exact RigidNat.mk (fun _ => Finset.sum_pos (fun _ _ => by positivity)
    ⟨0, Finset.mem_range.mpr (by norm_num)⟩) h

/-- (11) `n^(2^n) + (n+1)^(2^n)`. -/
theorem fifteen_11 : RigidNat (fun n => (n : ℕ) ^ 2 ^ (n : ℕ) + ((n : ℕ) + 1) ^ 2 ^ (n : ℕ)) :=
  RigidNat.mk (fun _ => by positivity) w_isRigid

/-- (12) `(4n+2)^(2^n) + 1`. -/
theorem fifteen_12 : RigidNat (fun n => (4 * (n : ℕ) + 2) ^ 2 ^ (n : ℕ) + 1) :=
  RigidNat.mk (fun _ => by positivity) u_isRigid

/-- (13) `2^(2^n) + (2n+1)^(2^n)`. -/
theorem fifteen_13 : RigidNat (fun n => 2 ^ 2 ^ (n : ℕ) + (2 * (n : ℕ) + 1) ^ 2 ^ (n : ℕ)) := by
  have h := rigid_pow_two_add (X := fun _ => 2) (Y := fun n => 2 * n + 1) (IsNatural.const 2)
    (IsNatural.add (IsNatural.mul (IsNatural.const 2) IsNatural.id) (IsNatural.const 1))
    (fun n => by
      simp only [PNat.add_coe, PNat.mul_coe, PNat.val_ofNat, PNat.one_coe]
      rw [Nat.coprime_two_left]; exact odd_two_mul_add_one _)
    (fun n => by simp only [PNat.add_coe, PNat.mul_coe, PNat.val_ofNat, PNat.one_coe]; omega)
  exact RigidNat.mk (fun _ => by positivity) (by simpa using h)

/-- (14) `n^(2·3^n) + (n(n+1))^(3^n) + (n+1)^(2·3^n)`. -/
theorem fifteen_14 : RigidNat (fun n => (n : ℕ) ^ (2 * 3 ^ (n : ℕ)) +
    ((n : ℕ) * ((n : ℕ) + 1)) ^ 3 ^ (n : ℕ) + ((n : ℕ) + 1) ^ (2 * 3 ^ (n : ℕ))) := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hc : ∀ n : ℕ+, Nat.Coprime ((n : ℕ+) : ℕ) ((n + 1 : ℕ+) : ℕ) := fun n => by
    rw [PNat.add_coe, PNat.one_coe]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have h := phiFn_isRigid Nat.prime_three (X := fun n => n) (Y := fun n => n + 1)
    (h := fun n => (3 : ℕ+) ^ (n : ℕ)) IsNatural.id
    (IsNatural.add IsNatural.id (IsNatural.const 1))
    (IsNatural.elev (IsNatural.const 3) IsNatural.id) hc tendsto_fact_three
    (Eventually.of_forall fun n hdvd => by
      rw [phiFn, r_dvd_Phi_iff Nat.prime_three, ← ZMod.natCast_eq_natCast_iff] at hdvd
      simp only [PNat.pow_coe, PNat.val_ofNat, PNat.add_coe, PNat.one_coe] at hdvd
      push_cast at hdvd
      rw [ZMod.pow_card_pow, ZMod.pow_card_pow] at hdvd
      have := congrArg (· - ((n : ℕ) : ZMod 3)) hdvd
      simp only [sub_self, add_sub_cancel_left] at this
      exact zero_ne_one this)
  have e : phiFn 3 (fun n => n) (fun n => n + 1) (fun n => (3 : ℕ+) ^ (n : ℕ)) =
      fun n : ℕ+ => (n : ℕ) ^ (2 * 3 ^ (n : ℕ)) +
        ((n : ℕ) * ((n : ℕ) + 1)) ^ 3 ^ (n : ℕ) + ((n : ℕ) + 1) ^ (2 * 3 ^ (n : ℕ)) := by
    funext n
    simp only [phiFn, Phi_three, PNat.pow_coe, PNat.val_ofNat, PNat.add_coe, PNat.one_coe]
    rw [mul_pow]; ring
  rw [e] at h
  exact RigidNat.mk (fun _ => by positivity) h

/-- (15) `n^(2^(2^n)) + (n+1)^(2^(2^n))`. -/
theorem fifteen_15 : RigidNat (fun n => (n : ℕ) ^ 2 ^ 2 ^ (n : ℕ) + ((n : ℕ) + 1) ^ 2 ^ 2 ^ (n : ℕ)) := by
  have hc : ∀ n : ℕ+, Nat.Coprime ((n : ℕ+) : ℕ) ((n + 1 : ℕ+) : ℕ) := fun n => by
    rw [PNat.add_coe, PNat.one_coe]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have ho : ∀ n : ℕ+, ¬ 2 ∣ ((n : ℕ+) : ℕ) + ((n + 1 : ℕ+) : ℕ) := fun n => by
    rw [PNat.add_coe, PNat.one_coe]; omega
  have hv : Tendsto (fun n : ℕ+ => (((2 : ℕ+) ^ 2 ^ (n : ℕ) : ℕ+) : ℕ).factorization 2)
      atTop atTop := by
    simp only [PNat.pow_coe, PNat.val_ofNat, Nat.prime_two.factorization_pow,
      Finsupp.single_eq_same]
    exact tendsto_atTop_mono (fun n => (Nat.lt_two_pow_self).le) tendsto_pnat_coe
  have h := rigid_two (X := fun n => n) (Y := fun n => n + 1)
    (h := fun n => (2 : ℕ+) ^ 2 ^ (n : ℕ)) IsNatural.id
    (IsNatural.add IsNatural.id (IsNatural.const 1))
    (IsNatural.elev (IsNatural.const 2) (IsNatural.elev (IsNatural.const 2) IsNatural.id)) hc hv ho
  exact RigidNat.mk (fun _ => by positivity) (by simpa [PNat.pow_coe] using h)

/-- Consequence of Corollary `cor:cert`: for a rigid natural function `g` (such as the fifteen
functions above), every prime factor of `g(n)` exceeds `2^(n+1)`, for every `n ∈ ℕ+`. -/
theorem fifteen_prime_factor_gt {g : ℕ+ → ℕ} (h : RigidNat g) (n : ℕ+) {p : ℕ} (hp : p.Prime)
    (hpg : p ∣ g n) : 2 ^ ((n : ℕ) + 1) < p :=
  h.2.prime_factor_gt n hp (by rw [pf_val h.1.pos]; exact hpg)

end SPrimes

#print axioms SPrimes.fifteen_1
#print axioms SPrimes.fifteen_2
#print axioms SPrimes.fifteen_3
#print axioms SPrimes.fifteen_4
#print axioms SPrimes.fifteen_5
#print axioms SPrimes.fifteen_6
#print axioms SPrimes.fifteen_7
#print axioms SPrimes.fifteen_8
#print axioms SPrimes.fifteen_9
#print axioms SPrimes.fifteen_10
#print axioms SPrimes.fifteen_11
#print axioms SPrimes.fifteen_12
#print axioms SPrimes.fifteen_13
#print axioms SPrimes.fifteen_14
#print axioms SPrimes.fifteen_15
#print axioms SPrimes.fifteen_prime_factor_gt
