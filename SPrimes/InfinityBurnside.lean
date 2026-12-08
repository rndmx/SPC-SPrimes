import SPrimes.InfinityIndex

/-!
# Section 10.5 (paper v65): evaluation at `Z/p`-sets

Proposition 10.14 (`prop:burnside`): `prop_burnside`, and the example after it
(`burnside_example`).

The paper proves Proposition 10.14 by evaluating the expression on the `Z/p`-set
`{1, …, n} ⊔ Z/p` (formula (eq:burnside) for sets of maps). Here the same induction on the expression
is carried out on the numbers `τ_x, φ_x` directly: at every node, `τ_x(n) = x(n + p)`,
`φ_x(n) ≤ τ_x(n)` and `τ_x(n) ≡ φ_x(n) (mod p)`; at a node `y^z` the congruence follows from
Fermat's little theorem `a^p ≡ a (mod p)`, which is the counting of the free orbits in (eq:burnside).
-/

namespace SPrimes

open SPCL

namespace Expr

/-- The pair `(τ_x(n), φ_x(n))` of Proposition 10.14. -/
def tauPhi (p : ℕ) : Expr → ℕ → ℕ × ℕ
  | var, n => (n + p, n)
  | const a, _ => ((a : ℕ), (a : ℕ))
  | add y z, n => ((y.tauPhi p n).1 + (z.tauPhi p n).1, (y.tauPhi p n).2 + (z.tauPhi p n).2)
  | mul y z, n => ((y.tauPhi p n).1 * (z.tauPhi p n).1, (y.tauPhi p n).2 * (z.tauPhi p n).2)
  | pow y z, n => ((y.tauPhi p n).1 ^ (z.tauPhi p n).1,
      (y.tauPhi p n).2 ^ (z.tauPhi p n).2 *
        (y.tauPhi p n).1 ^ (((z.tauPhi p n).1 - (z.tauPhi p n).2) / p))

/-- The invariants of the induction in Proposition 10.14. -/
theorem tauPhi_spec {p : ℕ} (hp : p.Prime) (e : Expr) (n : ℕ+) :
    (e.tauPhi p n).1 = e.val ⟨n + p, by have := n.pos; omega⟩ ∧
    (e.tauPhi p n).2 ≤ (e.tauPhi p n).1 ∧
    (e.tauPhi p n).1 ≡ (e.tauPhi p n).2 [MOD p] := by
  haveI : Fact p.Prime := ⟨hp⟩
  induction e with
  | var => exact ⟨rfl, by simp [tauPhi], by simp [tauPhi, Nat.ModEq]⟩
  | const a => exact ⟨rfl, le_rfl, rfl⟩
  | add y z ihy ihz =>
    obtain ⟨a1, a2, a3⟩ := ihy
    obtain ⟨b1, b2, b3⟩ := ihz
    refine ⟨?_, ?_, ?_⟩
    · simp only [tauPhi, val_add, a1, b1]
    · simp only [tauPhi]; omega
    · simp only [tauPhi]; exact a3.add b3
  | mul y z ihy ihz =>
    obtain ⟨a1, a2, a3⟩ := ihy
    obtain ⟨b1, b2, b3⟩ := ihz
    refine ⟨?_, ?_, ?_⟩
    · simp only [tauPhi, val_mul, a1, b1]
    · simp only [tauPhi]; exact Nat.mul_le_mul a2 b2
    · simp only [tauPhi]; exact a3.mul b3
  | pow y z ihy ihz =>
    obtain ⟨a1, a2, a3⟩ := ihy
    obtain ⟨b1, b2, b3⟩ := ihz
    set ty := (y.tauPhi p n).1
    set fy := (y.tauPhi p n).2
    set tz := (z.tauPhi p n).1
    set fz := (z.tauPhi p n).2
    -- `τ_z - φ_z` is a non-negative multiple of `p`
    obtain ⟨k, hk⟩ : p ∣ tz - fz := (Nat.modEq_iff_dvd' b2).mp b3.symm
    have htz : tz = fz + p * k := by omega
    have hdiv : (tz - fz) / p = k := by rw [hk]; exact Nat.mul_div_cancel_left k hp.pos
    have hty : 1 ≤ ty := by rw [a1]; exact y.val_pos _
    refine ⟨?_, ?_, ?_⟩
    · show ty ^ tz = _
      rw [a1, b1]; rfl
    · show fy ^ fz * ty ^ ((tz - fz) / p) ≤ ty ^ tz
      rw [hdiv, htz, pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left a2 _)
        (Nat.pow_le_pow_right hty (Nat.le_mul_of_pos_left k hp.pos))
    · show ty ^ tz ≡ fy ^ fz * ty ^ ((tz - fz) / p) [MOD p]
      rw [hdiv, htz, pow_add, pow_mul]
      rw [← ZMod.natCast_eq_natCast_iff]
      push_cast
      have hF : ((ty : ZMod p) ^ p) = ty := ZMod.pow_card _
      have ha3 : (ty : ZMod p) = fy := (ZMod.natCast_eq_natCast_iff _ _ _).mpr a3
      rw [hF, ha3]

end Expr

/-- Proposition 10.14 (`prop:burnside`): for an expression `E` of `f` and a prime `p`, the numbers
`τ, φ` defined at the root satisfy `τ(n) = f(n + p)` and `f(n + p) ≡ φ(n) (mod p)` for all `n ∈ I`;
at every node, `τ_x - φ_x` is a non-negative multiple of `p`. -/
theorem prop_burnside {p : ℕ} (hp : p.Prime) (E : Expr) (n : ℕ+) :
    (E.tauPhi p n).1 = E.val ⟨n + p, by have := n.pos; omega⟩ ∧
    E.val ⟨n + p, by have := n.pos; omega⟩ ≡ (E.tauPhi p n).2 [MOD p] ∧
    (E.tauPhi p n).2 ≤ (E.tauPhi p n).1 ∧ p ∣ (E.tauPhi p n).1 - (E.tauPhi p n).2 := by
  obtain ⟨h1, h2, h3⟩ := E.tauPhi_spec hp n
  exact ⟨h1, h1 ▸ h3, h2, (Nat.modEq_iff_dvd' h2).mp h3.symm⟩

/-- Proposition 10.14 for a natural function `f` (through any of its expressions). -/
theorem prop_burnside_fn {p : ℕ} (hp : p.Prime) {f : ℕ+ → ℕ+} (hf : IsNatural f) :
    ∃ E : Expr, E.eval = f ∧ ∀ n : ℕ+,
      (E.tauPhi p n).1 = (f ⟨n + p, by have := n.pos; omega⟩ : ℕ) ∧
      (f ⟨n + p, by have := n.pos; omega⟩ : ℕ) ≡ (E.tauPhi p n).2 [MOD p] := by
  obtain ⟨E, rfl⟩ := Expr.exists_expr hf
  exact ⟨E, rfl, fun n => ⟨(prop_burnside hp E n).1, (prop_burnside hp E n).2.1⟩⟩

/-- The example after Proposition 10.14: `a^{b^{n+p}} ≡ a^{b^{n+1} + (b^{n+p} - b^{n+1})/p} (mod p)`. -/
theorem burnside_example {p : ℕ} (hp : p.Prime) (a b : ℕ+) (n : ℕ+) :
    (a : ℕ) ^ ((b : ℕ) ^ ((n : ℕ) + p)) ≡
      (a : ℕ) ^ ((b : ℕ) ^ ((n : ℕ) + 1) + ((b : ℕ) ^ ((n : ℕ) + p) - (b : ℕ) ^ ((n : ℕ) + 1)) / p)
        [MOD p] := by
  have h := (prop_burnside hp (.pow (.const a) (.pow (.const b) .var)) n).2.1
  have hinner : ((n : ℕ) + p - n) / p = 1 := by
    rw [Nat.add_sub_cancel_left]; exact Nat.div_self hp.pos
  simp only [Expr.tauPhi, Expr.val_pow, Expr.val_const, Expr.val_var, hinner, pow_one] at h
  rwa [pow_add (a : ℕ) ((b : ℕ) ^ ((n : ℕ) + 1))]

end SPrimes

#print axioms SPrimes.prop_burnside
#print axioms SPrimes.prop_burnside_fn
#print axioms SPrimes.burnside_example
