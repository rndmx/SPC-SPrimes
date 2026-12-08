import SPrimes.AroundProblemKnuth

/-!
# Knuth arrows of every order (paper v68, Section 13, paragraph "Knuth arrows")

`knuthArrow b k N = b ↑^k N` for `k ≥ 1`: `b ↑^1 M = b ^ M`, `b ↑^k 0 = 1`, and
`b ↑^(k+1) (N+1) = b ↑^k (b ↑^(k+1) N)`, so that `b ↑^k 1 = b` (the paper's normalization) for `k ≥ 1`.
The order `k = 0` is multiplication (`b ↑^0 M = b * M`), used only to start the recursion.

* `knuthArrow_two`: `b ↑^2 N = knuthTower b N`.
* `knuthArrow_eventually_const`: for `b ≥ 2`, `k ≥ 2` and `m ≥ 1`, the residue of `b ↑^k N`
  modulo `m` is constant for large `N` (induction on `k`, base `k = 2` from
  `knuthTower_eventually_const`).
-/

namespace SPrimes

/-- Knuth's up-arrow `b ↑^k N` (hyperoperation of order `k + 2`). -/
def knuthArrow (b : ℕ) : ℕ → ℕ → ℕ
  | 0, M => b * M
  | _ + 1, 0 => 1
  | k + 1, N + 1 => knuthArrow b k (knuthArrow b (k + 1) N)

lemma knuthArrow_succ_zero (b k : ℕ) : knuthArrow b (k + 1) 0 = 1 := by rw [knuthArrow]

lemma knuthArrow_succ_succ (b k N : ℕ) :
    knuthArrow b (k + 1) (N + 1) = knuthArrow b k (knuthArrow b (k + 1) N) := by
  rw [knuthArrow]

/-- `b ↑^1 M = b ^ M`. -/
lemma knuthArrow_one (b M : ℕ) : knuthArrow b 1 M = b ^ M := by
  induction M with
  | zero => rw [knuthArrow_succ_zero, pow_zero]
  | succ M ih => rw [knuthArrow_succ_succ, ih]; simp [knuthArrow, pow_succ, mul_comm]

/-- `b ↑^k 1 = b` for `k ≥ 1`. -/
lemma knuthArrow_at_one (b : ℕ) : ∀ k, 1 ≤ k → knuthArrow b k 1 = b
  | 0, h => absurd h (by omega)
  | 1, _ => by rw [knuthArrow_one, pow_one]
  | k + 2, _ => by
      rw [knuthArrow_succ_succ, knuthArrow_succ_zero]; exact knuthArrow_at_one b (k + 1) (by omega)

/-- `b ↑^2 N = b ↑↑ N`. -/
lemma knuthArrow_two (b N : ℕ) : knuthArrow b 2 N = knuthTower b N := by
  induction N with
  | zero => rw [knuthArrow_succ_zero]; rfl
  | succ N ih => rw [knuthArrow_succ_succ, ih, knuthArrow_one, knuthTower_succ]

/-- `M < b ↑^k M` for `b ≥ 2`, `k ≥ 1`. -/
lemma lt_knuthArrow {b : ℕ} (hb : 2 ≤ b) : ∀ k, 1 ≤ k → ∀ M, M < knuthArrow b k M
  | 0, h, _ => absurd h (by omega)
  | 1, _, M => by
      rw [knuthArrow_one]
      exact lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hb M)
  | k + 2, _, M => by
      induction M with
      | zero => rw [knuthArrow_succ_zero]; omega
      | succ M ih =>
        rw [show k + 2 = (k + 1) + 1 from rfl, knuthArrow_succ_succ]
        have := lt_knuthArrow hb (k + 1) (by omega) (knuthArrow b (k + 1 + 1) M)
        have h2 : knuthArrow b (k + 1 + 1) M = knuthArrow b (k + 2) M := rfl
        omega

/-- Section 13, paragraph "Knuth arrows": for fixed `b ≥ 2`, every order `k ≥ 2` and every
`m ≥ 1`, the residue of `b ↑^k N` modulo `m` is constant for large `N`. -/
theorem knuthArrow_eventually_const {b : ℕ} (hb : 2 ≤ b) :
    ∀ k, 2 ≤ k → ∀ m : ℕ, 0 < m → ∃ n₀ r : ℕ, ∀ N, n₀ ≤ N → knuthArrow b k N % m = r
  | 0, h, _, _ => absurd h (by omega)
  | 1, h, _, _ => absurd h (by omega)
  | 2, _, m, hm => by
      obtain ⟨n₀, r, h⟩ := knuthTower_eventually_const hb m hm
      exact ⟨n₀, r, fun N hN => by rw [knuthArrow_two]; exact h N hN⟩
  | k + 3, _, m, hm => by
      obtain ⟨n₀, r, h⟩ := knuthArrow_eventually_const hb (k + 2) (by omega) m hm
      refine ⟨n₀ + 1, r, fun N hN => ?_⟩
      obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
      rw [show k + 3 = (k + 2) + 1 from rfl, knuthArrow_succ_succ]
      apply h
      have := lt_knuthArrow hb (k + 2 + 1) (by omega) M
      omega

end SPrimes

#print axioms SPrimes.knuthArrow_eventually_const
#print axioms SPrimes.knuthArrow_at_one
