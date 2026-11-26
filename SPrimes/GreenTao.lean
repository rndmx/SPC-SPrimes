import SPrimes.Schinzel
import SPrimes.RigidFamilies

namespace SPrimes

open SPCL

def GreenTaoStatement : Prop := ∀ k : ℕ, ∃ a d : ℕ, 0 < d ∧ ∀ i ≤ k, (a + i * d).Prime

theorem prop_8_1 (hGT : GreenTaoStatement) {g : ℕ+ → ℕ+} (hg : IsNatural g) (m : ℕ+) :
    ∃ a d : ℕ+, IsNatural (fun n => a + d * g n) ∧
      ∀ n : ℕ+, n ≤ m → ((a + d * g n : ℕ+) : ℕ).Prime := by
  obtain ⟨a, d, hd, hap⟩ := hGT (g m)
  have ha : 0 < a := by simpa using (hap 0 (Nat.zero_le _)).pos
  refine ⟨⟨a, ha⟩, ⟨d, hd⟩, IsNatural.add (IsNatural.const _) (IsNatural.mul (IsNatural.const _) hg),
    fun n hn => ?_⟩
  have hle : (g n : ℕ) ≤ g m := by exact_mod_cast hg.monotone hn
  have := hap (g n) hle
  simpa [PNat.add_coe, PNat.mul_coe, mul_comm] using this

theorem prop_8_1_two_pow (hGT : GreenTaoStatement) (m : ℕ+) :
    ∃ a d : ℕ+, ∀ n : ℕ+, n ≤ m → ((a : ℕ) + d * 2 ^ (n : ℕ)).Prime := by
  obtain ⟨a, d, -, h⟩ := prop_8_1 hGT (g := fun n => (2 : ℕ+) ^ (n : ℕ))
    (IsNatural.elev (IsNatural.const 2) IsNatural.id) m
  exact ⟨a, d, fun n hn => by simpa [PNat.add_coe, PNat.mul_coe, PNat.pow_coe] using h n hn⟩

theorem prop_8_1_two_pow_two_pow (hGT : GreenTaoStatement) (m : ℕ+) :
    ∃ a d : ℕ+, ∀ n : ℕ+, n ≤ m → ((a : ℕ) + d * 2 ^ 2 ^ (n : ℕ)).Prime := by
  obtain ⟨a, d, -, h⟩ := prop_8_1 hGT (g := fun n => (2 : ℕ+) ^ (((2 : ℕ+) ^ (n : ℕ) : ℕ+) : ℕ))
    (IsNatural.elev (IsNatural.const 2) (IsNatural.elev (IsNatural.const 2) IsNatural.id)) m
  exact ⟨a, d, fun n hn => by simpa [PNat.add_coe, PNat.mul_coe, PNat.pow_coe] using h n hn⟩

lemma not_mem_FPolynomial {f : ℕ+ → ℕ+} (hf : ∀ n : ℕ+, 2 ^ (n : ℕ) ≤ (f n : ℕ)) :
    f ∉ FPolynomial := by
  rintro ⟨s, -, c, hc⟩
  set C := ∑ k ∈ s, (c k : ℕ)
  set D := s.sup id
  obtain ⟨N, hN⟩ := eventually_mul_pow_lt_two_pow C D
  set n : ℕ+ := ⟨N + 1, by omega⟩
  have h1 : (f n : ℕ) ≤ C * (n : ℕ) ^ D := by
    rw [hc n, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro k hk
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right n.pos (Finset.le_sup (f := id) hk))
  have h2 := hN n (by show N ≤ N + 1; omega)
  have h3 := hf n
  omega

theorem question_i (hGT : GreenTaoStatement) : Question_i := by
  intro m
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨fun n => (2 : ℕ+) ^ (n : ℕ), IsNatural.elev (IsNatural.const 2) IsNatural.id,
      not_mem_FPolynomial fun n => by simp [PNat.pow_coe], fun n hn => absurd hn (by
        have := n.pos; omega)⟩
  · obtain ⟨a, d, hf, h⟩ := prop_8_1 hGT (g := fun n => (2 : ℕ+) ^ (n : ℕ))
      (IsNatural.elev (IsNatural.const 2) IsNatural.id) ⟨m, hm⟩
    refine ⟨fun n => a + d * (2 : ℕ+) ^ (n : ℕ), hf, not_mem_FPolynomial fun n => ?_,
      fun n hn => h n hn⟩
    simp only [PNat.add_coe, PNat.mul_coe, PNat.pow_coe, PNat.val_ofNat]
    have : 2 ^ (n : ℕ) ≤ (d : ℕ) * 2 ^ (n : ℕ) := Nat.le_mul_of_pos_left _ d.pos
    omega

theorem five_six_prime : ∀ n ∈ Finset.Icc 1 7, (5 + 6 * 2 ^ n).Prime := by
  intro n hn
  simp only [Finset.mem_Icc] at hn
  obtain ⟨h1, h7⟩ := hn
  interval_cases n <;> norm_num

theorem f93_prime : ∀ n ∈ Finset.Icc 1 6, (2 ^ 2 ^ n + 93).Prime := by
  intro n hn
  simp only [Finset.mem_Icc] at hn
  obtain ⟨h1, h6⟩ := hn
  interval_cases n
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact Pratt.prime_4294967389
  · exact Pratt.prime_18446744073709551709

end SPrimes
