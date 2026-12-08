import Mathlib

/-!
# Proposition `prop:order` (Section 12, "Order and series")

For `k ≥ 1`, `a_k(n) = (n^2+n+k)^n`. For a finite non-empty multiset `φ` of positive integers,
`a_φ = ∑_{k ∈ φ} a_k` and `S_i(φ) = ∑_{k ∈ φ} (k-1)^i` (`0^0 = 1`). If `φ ≠ ψ` and `i` is least
with `S_i(φ) ≠ S_i(ψ)`, then `a_φ(n) < a_ψ(n)` for all large `n` iff `S_i(φ) < S_i(ψ)`. The
functions `a_φ`, ordered by eventual domination, form a well-ordered set of order type `ω^2`.

Proof as in the paper: `a_φ(n) = ∑_{j ≤ n} C(n,j) N^{n-j} S_j(φ)` with `N = n^2+n+1`, the term
`j = i` dominates the terms `j > i`. The existence of `i` is proved by evaluating polynomials on
the power sums (instead of Newton's identities): power sums of all orders determine a multiset.
-/

namespace SPrimes

open Filter Finset

namespace OrderDomination

/-- `a_k(n) = (n^2+n+k)^n`. -/
def aFn (k n : ℕ) : ℕ := (n ^ 2 + n + k) ^ n

/-- `a_φ = ∑_{k ∈ φ} a_k`. -/
def aPhi (φ : Multiset ℕ) (n : ℕ) : ℕ := (φ.map fun k => aFn k n).sum

/-- `S_i(φ) = ∑_{k ∈ φ} (k-1)^i`. -/
def S (i : ℕ) (φ : Multiset ℕ) : ℕ := (φ.map fun k => (k - 1) ^ i).sum

/-- Eventual domination. -/
def DomLt (f g : ℕ → ℕ) : Prop := ∀ᶠ n in atTop, f n < g n

lemma S_zero (φ : Multiset ℕ) : S 0 φ = Multiset.card φ := by simp [S]

/-! ### The expansion `a_φ(n) = ∑_j C(n,j) N^{n-j} S_j(φ)` -/

lemma aPhi_expand (φ : Multiset ℕ) (hφ : ∀ k ∈ φ, 1 ≤ k) (n : ℕ) :
    aPhi φ n = ∑ j ∈ range (n + 1), S j φ * (n ^ 2 + n + 1) ^ (n - j) * n.choose j := by
  induction φ using Multiset.induction_on with
  | empty => simp [aPhi, S]
  | cons k φ ih =>
    have hk : 1 ≤ k := hφ k (Multiset.mem_cons_self _ _)
    have ih' := ih fun x hx => hφ x (Multiset.mem_cons_of_mem hx)
    simp only [aPhi, S, Multiset.map_cons, Multiset.sum_cons] at ih' ⊢
    rw [ih', aFn]
    have : n ^ 2 + n + k = (k - 1) + (n ^ 2 + n + 1) := by omega
    rw [this, add_pow, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => by push_cast; ring

/-! ### Power sums determine the multiset -/

lemma sum_map_poly (A : Multiset ℕ) (s : Finset ℕ) (c : ℕ → ℤ) :
    (A.map fun u : ℕ => ∑ i ∈ s, c i * (u : ℤ) ^ i).sum =
      ∑ i ∈ s, c i * ((A.map fun u => u ^ i).sum : ℕ) := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a A ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, ih, Nat.cast_add, Nat.cast_pow, mul_add,
      sum_add_distrib]

lemma eq_of_powSums (A B : Multiset ℕ)
    (h : ∀ i, (A.map fun u => u ^ i).sum = (B.map fun u => u ^ i).sum) : A = B := by
  classical
  have hP : ∀ P : Polynomial ℤ, (A.map fun u : ℕ => P.eval (u : ℤ)).sum =
      (B.map fun u : ℕ => P.eval (u : ℤ)).sum := by
    intro P
    simp only [Polynomial.eval_eq_sum_range]
    rw [sum_map_poly, sum_map_poly]
    simp only [h]
  ext u0
  set P : Polynomial ℤ := ∏ v ∈ (A + B).toFinset.erase u0, (Polynomial.X - Polynomial.C (v : ℤ))
  have hPu0 : P.eval (u0 : ℤ) ≠ 0 := by
    simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    rw [prod_ne_zero_iff]
    intro v hv
    have := ne_of_mem_erase hv
    intro h0; apply this; omega
  have hPv : ∀ v ∈ A + B, v ≠ u0 → P.eval (v : ℤ) = 0 := by
    intro v hv hne
    simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    exact prod_eq_zero (mem_erase.2 ⟨hne, Multiset.mem_toFinset.2 hv⟩) (sub_self _)
  have hcount : ∀ C : Multiset ℕ, C ≤ A + B →
      (C.map fun u : ℕ => P.eval (u : ℤ)).sum = (C.count u0 : ℤ) * P.eval (u0 : ℤ) := by
    intro C hC
    rw [Finset.sum_multiset_map_count]
    rw [Finset.sum_eq_single u0]
    · simp
    · intro b hb hne
      rw [hPv b (Multiset.mem_of_le hC (Multiset.mem_toFinset.1 hb)) hne, smul_zero]
    · intro hu; rw [Multiset.mem_toFinset, ← Multiset.count_eq_zero] at hu; simp [hu]
  have := hP P
  rw [hcount A (Multiset.le_add_right _ _), hcount B (Multiset.le_add_left _ _)] at this
  exact_mod_cast mul_right_cancel₀ hPu0 this

lemma eq_of_S (φ ψ : Multiset ℕ) (hφ : ∀ k ∈ φ, 1 ≤ k) (hψ : ∀ k ∈ ψ, 1 ≤ k)
    (h : ∀ i, S i φ = S i ψ) : φ = ψ := by
  have e : ∀ χ : Multiset ℕ, (∀ k ∈ χ, 1 ≤ k) → χ = (χ.map fun k => k - 1).map fun u => u + 1 := by
    intro χ hχ
    rw [Multiset.map_map]
    conv_lhs => rw [← Multiset.map_id χ]
    exact Multiset.map_congr rfl fun k hk => by have := hχ k hk; simp; omega
  rw [e φ hφ, e ψ hψ]
  congr 1
  apply eq_of_powSums
  intro i
  simpa [S, Multiset.map_map] using h i

/-- The index `i` exists. -/
theorem exists_S_ne (φ ψ : Multiset ℕ) (hφ : ∀ k ∈ φ, 1 ≤ k) (hψ : ∀ k ∈ ψ, 1 ≤ k)
    (hne : φ ≠ ψ) : ∃ i, S i φ ≠ S i ψ := by
  by_contra h; push Not at h; exact hne (eq_of_S φ ψ hφ hψ h)

/-! ### The comparison -/

lemma choose_le_mul_pow (n i d : ℕ) : n.choose (i + d) ≤ n.choose i * n ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 := Nat.choose_succ_right_eq n (i + d)
    calc n.choose (i + (d + 1)) ≤ n.choose (i + d + 1) * (i + d + 1) := Nat.le_mul_of_pos_right _ (by omega)
      _ = n.choose (i + d) * (n - (i + d)) := h1
      _ ≤ n.choose (i + d) * n := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ ≤ n.choose i * n ^ d * n := Nat.mul_le_mul_right _ ih
      _ = n.choose i * n ^ (d + 1) := by ring

lemma tail_bound (n i e V : ℕ) (hV : 1 ≤ V) (hn : 2 * V ≤ n) (hj : i + e + 1 ≤ n) :
    n.choose (i + e + 1) * (n ^ 2 + n + 1) ^ (n - (i + e + 1)) * V ^ (i + e + 1) * n * 2 ^ e ≤
      n.choose i * (n ^ 2 + n + 1) ^ (n - i) * V ^ (i + 1) := by
  set N := n ^ 2 + n + 1
  set d := e + 1
  have hnpos : 0 < n := by omega
  set X := n.choose (i + d) * N ^ (n - (i + d))
  have hpowN : N ^ (n - i) = N ^ (n - (i + d)) * N ^ d := by
    rw [← pow_add]; congr 1; omega
  have hNd : n ^ d * n ^ d ≤ N ^ d := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by simp only [N]; nlinarith) _
  have h1 : X * n ^ d * n ^ d ≤ n.choose i * N ^ (n - i) * n ^ d := by
    calc X * n ^ d * n ^ d = n.choose (i + d) * N ^ (n - (i + d)) * (n ^ d * n ^ d) := by
          simp only [X]; ring
      _ ≤ (n.choose i * n ^ d) * N ^ (n - (i + d)) * N ^ d := by
          have := Nat.mul_le_mul (Nat.mul_le_mul_right (N ^ (n - (i + d)))
            (choose_le_mul_pow n i d)) hNd
          linarith
      _ = n.choose i * N ^ (n - i) * n ^ d := by rw [hpowN]; ring
  have h2 : X * n ^ d ≤ n.choose i * N ^ (n - i) :=
    Nat.le_of_mul_le_mul_right h1 (by positivity)
  have h3 : V ^ e * n * 2 ^ e ≤ n ^ d := by
    have : (2 * V) ^ e ≤ n ^ e := Nat.pow_le_pow_left hn _
    calc V ^ e * n * 2 ^ e = (2 * V) ^ e * n := by rw [mul_pow]; ring
      _ ≤ n ^ e * n := Nat.mul_le_mul_right _ this
      _ = n ^ d := by simp only [d]; ring
  calc n.choose (i + e + 1) * N ^ (n - (i + e + 1)) * V ^ (i + e + 1) * n * 2 ^ e
      = X * V ^ (i + 1) * (V ^ e * n * 2 ^ e) := by
        simp only [X, d]; rw [show i + e + 1 = i + (e + 1) by ring]; ring
    _ ≤ X * V ^ (i + 1) * n ^ d := Nat.mul_le_mul_left _ h3
    _ = X * n ^ d * V ^ (i + 1) := by ring
    _ ≤ n.choose i * N ^ (n - i) * V ^ (i + 1) := Nat.mul_le_mul_right _ h2

lemma S_le (φ : Multiset ℕ) (V j : ℕ) (h : ∀ k ∈ φ, k - 1 ≤ V) :
    S j φ ≤ Multiset.card φ * V ^ j := by
  have := Multiset.sum_le_card_nsmul (φ.map fun k => (k - 1) ^ j) (V ^ j) (by
    intro x hx; obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.1 hx
    exact Nat.pow_le_pow_left (h k hk) _)
  simpa [S] using this

/-- The key comparison: if `S_j(φ) = S_j(ψ)` for `j < i` and `S_i(φ) < S_i(ψ)`, then
`a_φ(n) < a_ψ(n)` for all large `n`. -/
theorem eventually_lt (φ ψ : Multiset ℕ) (hφ : ∀ k ∈ φ, 1 ≤ k) (hψ : ∀ k ∈ ψ, 1 ≤ k) (i : ℕ)
    (heq : ∀ j < i, S j φ = S j ψ) (hlt : S i φ < S i ψ) :
    ∀ᶠ n in atTop, aPhi φ n < aPhi ψ n := by
  set V := 1 + (φ + ψ).sum
  have hV : 1 ≤ V := by omega
  have hVk : ∀ k ∈ φ + ψ, k - 1 ≤ V := fun k hk => by
    have := Multiset.le_sum_of_mem hk; omega
  set c := Multiset.card φ + Multiset.card ψ
  set K := c * V ^ (i + 1) * 2 ^ (i + 1)
  filter_upwards [eventually_ge_atTop (i + 2 * V + 4 * K + 1)] with n hn
  set N := n ^ 2 + n + 1
  have hnpos : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set A : ℕ := n.choose i * N ^ (n - i)
  have hA : 0 < A := Nat.mul_pos (Nat.choose_pos (by omega)) (by positivity)
  have hApos : (0:ℝ) < A := by exact_mod_cast hA
  set W : ℝ := (K : ℝ) * A / n
  -- the difference as a sum
  have hD : (aPhi ψ n : ℝ) - aPhi φ n =
      ∑ j ∈ range (n + 1), ((n.choose j * N ^ (n - j) : ℕ) : ℝ) * ((S j ψ : ℝ) - S j φ) := by
    rw [aPhi_expand φ hφ, aPhi_expand ψ hψ]; push_cast
    rw [← sum_sub_distrib]; refine sum_congr rfl fun j _ => by simp only [N]; push_cast; ring
  have hterm : ∀ j ∈ range (n + 1),
      (if j = i then (A : ℝ) else 0) - W * (1 / 2) ^ j ≤
        ((n.choose j * N ^ (n - j) : ℕ) : ℝ) * ((S j ψ : ℝ) - S j φ) := by
    intro j hj
    have hj' : j ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hj)
    have hW : 0 ≤ W * (1 / 2) ^ j := by positivity
    rcases lt_trichotomy j i with hji | hji | hji
    · rw [if_neg hji.ne, heq j hji, sub_self, mul_zero]; linarith
    · subst hji
      rw [if_pos rfl]
      have : (1:ℝ) ≤ (S j ψ : ℝ) - S j φ := by
        have : S j φ + 1 ≤ S j ψ := hlt
        have : ((S j φ + 1 : ℕ) : ℝ) ≤ S j ψ := by exact_mod_cast this
        push_cast at this; linarith
      have h2 : (A : ℝ) ≤ ((n.choose j * N ^ (n - j) : ℕ) : ℝ) * ((S j ψ : ℝ) - S j φ) := by
        have := mul_le_mul_of_nonneg_left this hApos.le
        simpa [A] using this
      linarith
    · rw [if_neg hji.ne']
      obtain ⟨e, rfl⟩ : ∃ e, j = i + e + 1 := ⟨j - i - 1, by omega⟩
      have hb := tail_bound n i e V hV (by omega) hj'
      have hSφ : (S (i + e + 1) φ : ℝ) ≤ c * (V : ℝ) ^ (i + e + 1) := by
        have := S_le φ V (i + e + 1) fun k hk => hVk k (Multiset.mem_add.2 (Or.inl hk))
        have h' : (S (i + e + 1) φ : ℝ) ≤ (Multiset.card φ : ℝ) * (V : ℝ) ^ (i + e + 1) := by
          exact_mod_cast this
        have : (Multiset.card φ : ℝ) ≤ c := by simp only [c]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (Multiset.card ψ)]
        nlinarith [pow_pos (by exact_mod_cast hV : (0:ℝ) < V) (i + e + 1)]
      set X : ℝ := ((n.choose (i + e + 1) * N ^ (n - (i + e + 1)) : ℕ) : ℝ)
      have hX0 : 0 ≤ X := Nat.cast_nonneg _
      have hb' : X * (V : ℝ) ^ (i + e + 1) * n * 2 ^ e ≤ (A : ℝ) * (V : ℝ) ^ (i + 1) := by
        have : ((n.choose (i + e + 1) * N ^ (n - (i + e + 1)) * V ^ (i + e + 1) * n * 2 ^ e : ℕ) : ℝ)
            ≤ ((n.choose i * N ^ (n - i) * V ^ (i + 1) : ℕ) : ℝ) := by exact_mod_cast hb
        push_cast at this; simp only [X, A]; push_cast; linarith
      -- `c X V^j ≤ W (1/2)^j`
      have hWeq : W * (1 / 2) ^ (i + e + 1) = c * A * (V : ℝ) ^ (i + 1) / (n * 2 ^ e) := by
        simp only [W, K]; push_cast
        rw [one_div_pow, pow_add, pow_add]; field_simp; ring
      have hcX : c * X * (V : ℝ) ^ (i + e + 1) ≤ W * (1 / 2) ^ (i + e + 1) := by
        rw [hWeq, le_div_iff₀ (by positivity)]
        have hc0 : (0:ℝ) ≤ c := Nat.cast_nonneg _
        nlinarith [mul_le_mul_of_nonneg_left hb' hc0]
      have : -(c * X * (V : ℝ) ^ (i + e + 1)) ≤ X * ((S (i + e + 1) ψ : ℝ) - S (i + e + 1) φ) := by
        have := Nat.cast_nonneg (α := ℝ) (S (i + e + 1) ψ)
        nlinarith
      linarith
  have hsum := sum_le_sum hterm
  rw [← hD, sum_sub_distrib, sum_ite_eq' (range (n + 1)) i, if_pos (mem_range.2 (by omega)),
    ← mul_sum] at hsum
  have hgeom := sum_geometric_two_le (n + 1)
  have hW2 : 2 * W < A := by
    simp only [W]; rw [← mul_div_assoc, div_lt_iff₀ hnpos]
    have : (4 * K : ℝ) + 1 ≤ n := by exact_mod_cast (by omega : 4 * K + 1 ≤ n)
    nlinarith [Nat.cast_nonneg (α := ℝ) K]
  have hW0 : 0 ≤ W := by positivity
  have : (0:ℝ) < aPhi ψ n - aPhi φ n := by nlinarith
  exact_mod_cast (sub_pos.1 this)

/-- **Proposition `prop:order`, first assertion.** -/
theorem domLt_iff (φ ψ : Multiset ℕ) (hφ : ∀ k ∈ φ, 1 ≤ k) (hψ : ∀ k ∈ ψ, 1 ≤ k) (i : ℕ)
    (hne : S i φ ≠ S i ψ) (hmin : ∀ j < i, S j φ = S j ψ) :
    DomLt (aPhi φ) (aPhi ψ) ↔ S i φ < S i ψ := by
  constructor
  · intro h
    by_contra h'
    have h2 := eventually_lt ψ φ hψ hφ i (fun j hj => (hmin j hj).symm) (by omega)
    obtain ⟨n, h1, h3⟩ := (h.and h2).exists
    omega
  · exact eventually_lt φ ψ hφ hψ i hmin

/-! ### The order type `ω^2` -/

/-- Finite non-empty multisets of positive integers. -/
def PosMS : Type := {φ : Multiset ℕ // φ ≠ 0 ∧ ∀ k ∈ φ, 1 ≤ k}

/-- Eventual domination of the functions `a_φ`, pulled back to multisets. -/
def R (φ ψ : PosMS) : Prop := DomLt (aPhi φ.1) (aPhi ψ.1)

lemma R_of_S (φ ψ : PosMS) (i : ℕ) (hmin : ∀ j < i, S j φ.1 = S j ψ.1)
    (hlt : S i φ.1 < S i ψ.1) : R φ ψ :=
  eventually_lt _ _ φ.2.2 ψ.2.2 i hmin hlt

lemma R_asymm (φ ψ : PosMS) (h1 : R φ ψ) : ¬ R ψ φ := fun h2 => by
  obtain ⟨n, a, b⟩ := (h1.and h2).exists; omega

lemma R_trans {φ ψ χ : PosMS} (h1 : R φ ψ) (h2 : R ψ χ) : R φ χ := by
  filter_upwards [h1, h2] with n a b; omega

lemma R_irrefl (φ : PosMS) : ¬ R φ φ := fun h => R_asymm φ φ h h

lemma R_trichotomous (φ ψ : PosMS) : R φ ψ ∨ φ = ψ ∨ R ψ φ := by
  classical
  by_cases h : φ.1 = ψ.1
  · exact Or.inr (Or.inl (Subtype.ext h))
  · have hex := exists_S_ne _ _ φ.2.2 ψ.2.2 h
    have hi : S (Nat.find hex) φ.1 ≠ S (Nat.find hex) ψ.1 := Nat.find_spec hex
    have hmin : ∀ j < Nat.find hex, S j φ.1 = S j ψ.1 := fun j hj => by
      by_contra h'; exact Nat.find_min hex hj h'
    rcases lt_or_gt_of_ne hi with h1 | h1
    · exact Or.inl (R_of_S φ ψ _ hmin h1)
    · exact Or.inr (Or.inr (R_of_S ψ φ _ (fun j hj => (hmin j hj).symm) h1))

instance : Std.Asymm R := ⟨R_asymm⟩

instance : Std.Trichotomous R := ⟨fun a b h1 h2 => by
  rcases R_trichotomous a b with h | h | h
  · exact absurd h h1
  · exact h
  · exact absurd h h2⟩

lemma card_le_of_R {φ ψ : PosMS} (h : R φ ψ) : Multiset.card φ.1 ≤ Multiset.card ψ.1 := by
  by_contra h'
  have : R ψ φ := R_of_S ψ φ 0 (fun j hj => absurd hj (Nat.not_lt_zero _))
    (by rw [S_zero, S_zero]; omega)
  exact R_asymm _ _ h this

lemma S1_le_of_R {φ ψ : PosMS} (h : R φ ψ) (hc : Multiset.card φ.1 = Multiset.card ψ.1) :
    S 1 φ.1 ≤ S 1 ψ.1 := by
  by_contra h'
  have : R ψ φ := R_of_S ψ φ 1 (fun j hj => by
      obtain rfl : j = 0 := by omega
      rw [S_zero, S_zero, hc]) (by omega)
  exact R_asymm _ _ h this

/-- The elements below `φ` with the same number of elements. -/
def below (φ : PosMS) : Set PosMS := {ψ | Multiset.card ψ.1 = Multiset.card φ.1 ∧ R ψ φ}

lemma below_finite (φ : PosMS) : (below φ).Finite := by
  classical
  set M : Multiset ℕ := Multiset.card φ.1 • (range (S 1 φ.1 + 2)).val
  have hsub : Subtype.val '' below φ ⊆ (M.powerset.toFinset : Set (Multiset ℕ)) := by
    rintro _ ⟨ψ, ⟨hc, hR⟩, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Multiset.mem_powerset, Multiset.le_iff_count]
    intro k
    by_cases hk : k ∈ ψ.1
    · have h1 : k - 1 ≤ S 1 ψ.1 := by
        have := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem (fun k => (k - 1) ^ 1) hk)
        simpa [S] using this
      have h2 := S1_le_of_R hR hc
      have hmem : k ∈ range (S 1 φ.1 + 2) := mem_range.2 (by omega)
      rw [Multiset.count_nsmul, Multiset.count_eq_one_of_mem (range _).nodup hmem, mul_one, ← hc]
      exact Multiset.count_le_card _ _
    · rw [Multiset.count_eq_zero.2 hk]; exact Nat.zero_le _
  exact (Set.Finite.subset (Finset.finite_toSet _) hsub).of_finite_image
    Subtype.val_injective.injOn

/-- The rank of `φ` among the multisets with the same number of elements. -/
noncomputable def rank (φ : PosMS) : ℕ := (below φ).ncard

lemma rank_lt {φ ψ : PosMS} (h : R φ ψ) (hc : Multiset.card φ.1 = Multiset.card ψ.1) :
    rank φ < rank ψ := by
  apply Set.ncard_lt_ncard _ (below_finite ψ)
  rw [Set.ssubset_iff_of_subset]
  · exact ⟨φ, ⟨hc, h⟩, fun hφ => R_irrefl φ hφ.2⟩
  · rintro χ ⟨h1, h2⟩; exact ⟨h1.trans hc, R_trans h2 h⟩

/-- Embedding into `ω^2 = ℕ ×ₗ ℕ`: `φ ↦ (|φ|, rank φ)`. -/
noncomputable def toPair : R ↪r Prod.Lex (· < · : ℕ → ℕ → Prop) (· < · : ℕ → ℕ → Prop) :=
  RelEmbedding.ofMonotone (fun φ => (Multiset.card φ.1, rank φ)) fun φ ψ h => by
    rw [Prod.lex_def]
    rcases lt_or_eq_of_le (card_le_of_R h) with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨h1, rank_lt h h1⟩

/-- The multiset `{1^m, j+1}`. -/
def ofPair (p : ℕ × ℕ) : PosMS :=
  ⟨(p.2 + 1) ::ₘ Multiset.replicate p.1 1, Multiset.cons_ne_zero, fun k hk => by
    rcases Multiset.mem_cons.1 hk with h | h
    · omega
    · rw [Multiset.eq_of_mem_replicate h]⟩

lemma S0_ofPair (p : ℕ × ℕ) : S 0 (ofPair p).1 = p.1 + 1 := by
  rw [S_zero]; simp [ofPair]

lemma S1_ofPair (p : ℕ × ℕ) : S 1 (ofPair p).1 = p.2 := by
  simp [S, ofPair, Multiset.map_replicate]

/-- Embedding of `ℕ ×ₗ ℕ`: `(m, j) ↦ {1^m, j+1}`. -/
def fromPair : Prod.Lex (· < · : ℕ → ℕ → Prop) (· < · : ℕ → ℕ → Prop) ↪r R :=
  RelEmbedding.ofMonotone ofPair fun p q h => by
    rw [Prod.lex_def] at h
    rcases h with h | ⟨h1, h2⟩
    · exact R_of_S _ _ 0 (fun j hj => absurd hj (Nat.not_lt_zero _))
        (by rw [S0_ofPair, S0_ofPair]; omega)
    · refine R_of_S _ _ 1 (fun j hj => ?_) (by rw [S1_ofPair, S1_ofPair]; exact h2)
      obtain rfl : j = 0 := by omega
      rw [S0_ofPair, S0_ofPair, h1]

instance : IsWellOrder PosMS R := toPair.isWellOrder

lemma type_lex : Ordinal.type (Prod.Lex (· < · : ℕ → ℕ → Prop) (· < · : ℕ → ℕ → Prop)) =
    Ordinal.omega0 ^ 2 := by
  rw [Ordinal.type_prod_lex, Ordinal.type_nat_lt, sq]

theorem type_R : Ordinal.type R = Ordinal.omega0 ^ 2 := by
  rw [← type_lex]
  exact le_antisymm (Ordinal.type_le_iff'.2 ⟨toPair⟩) (Ordinal.type_le_iff'.2 ⟨fromPair⟩)

/-! ### The set of functions `a_φ` -/

lemma aPhi_injective : Function.Injective (fun φ : PosMS => aPhi φ.1) := by
  intro φ ψ h
  simp only at h
  rcases R_trichotomous φ ψ with h1 | h1 | h1
  · exfalso; obtain ⟨n, hn⟩ := h1.exists; rw [h] at hn; exact lt_irrefl _ hn
  · exact h1
  · exfalso; obtain ⟨n, hn⟩ := h1.exists; rw [h] at hn; exact lt_irrefl _ hn

/-- The set of functions `a_φ`. -/
def AFun : Set (ℕ → ℕ) := Set.range (fun φ : PosMS => aPhi φ.1)

/-- Eventual domination on `AFun`. -/
def domLtA (f g : AFun) : Prop := DomLt f.1 g.1

/-- `φ ↦ a_φ` is an isomorphism of ordered sets. -/
noncomputable def isoAFun : R ≃r domLtA :=
  ⟨Equiv.ofInjective _ aPhi_injective, fun {_ _} => Iff.rfl⟩

instance : IsWellOrder AFun domLtA := isoAFun.symm.toRelEmbedding.isWellOrder

/-- **Proposition `prop:order`, second assertion.** The functions `a_φ`, ordered by eventual
domination, form a well-ordered set (instance above) of order type `ω^2`. -/
theorem prop_order_type : Ordinal.type domLtA = Ordinal.omega0 ^ 2 := by
  rw [← isoAFun.ordinalType_congr]; exact type_R

end OrderDomination

open OrderDomination

/-- **Proposition `prop:order`.** First assertion: for `φ ≠ ψ`, an index `i` with
`S_i(φ) ≠ S_i(ψ)` exists, and for the least one, `a_φ < a_ψ` eventually iff `S_i(φ) < S_i(ψ)`.
Second assertion: eventual domination well-orders the set of the `a_φ`, with type `ω^2`. -/
theorem prop_order :
    (∀ φ ψ : Multiset ℕ, φ ≠ 0 → ψ ≠ 0 → (∀ k ∈ φ, 1 ≤ k) → (∀ k ∈ ψ, 1 ≤ k) → φ ≠ ψ →
      (∃ i, S i φ ≠ S i ψ) ∧
      ∀ i, S i φ ≠ S i ψ → (∀ j < i, S j φ = S j ψ) →
        ((∀ᶠ n in atTop, aPhi φ n < aPhi ψ n) ↔ S i φ < S i ψ)) ∧
    IsWellOrder AFun domLtA ∧ Ordinal.type domLtA = Ordinal.omega0 ^ 2 :=
  ⟨fun φ ψ _ _ hφ hψ hne => ⟨exists_S_ne φ ψ hφ hψ hne,
    fun i hi hmin => domLt_iff φ ψ hφ hψ i hi hmin⟩, inferInstance, prop_order_type⟩

end SPrimes

#print axioms SPrimes.prop_order
