import Mathlib
import SPCL

/-!
# Proposition `prop:liouville` (Section 12, "Order and series")

Let `f` be a natural function with `log f(n+1) / log f(n) → ∞`. Then `∑_{n ≥ 1} 1/f(n)` is a
Liouville number. The proof is the paper's: `q_N = ∏_{n ≤ N} f(n) ≤ c f(N)^2` and
`0 < x - p_N/q_N ≤ 2/f(N+1) < q_N^{-e}` for large `N`.
-/

namespace SPrimes

open Filter Finset Real

namespace OrderLiouville

variable {g : ℕ → ℕ}

/-- From `log g(m+1)/log g(m) → ∞`: for every `K`, eventually `2 ≤ g m` and `g m ^ K ≤ g (m+1)`. -/
lemma eventually_pow_le (hg : ∀ m, 1 ≤ g m)
    (hR : Tendsto (fun m => Real.log (g (m + 1)) / Real.log (g m)) atTop atTop) (K : ℕ) :
    ∀ᶠ m in atTop, 2 ≤ g m ∧ g m ^ K ≤ g (m + 1) := by
  filter_upwards [hR.eventually_ge_atTop ((K : ℝ) + 1)] with m hm
  have hlog0 : Real.log (g m) ≠ 0 := by
    intro h0; rw [h0, div_zero] at hm; linarith [(Nat.cast_nonneg K : (0:ℝ) ≤ K)]
  have h2 : 2 ≤ g m := by
    rcases Nat.lt_or_ge (g m) 2 with h | h
    · exfalso; apply hlog0; have : g m = 1 := by have := hg m; omega
      simp [this]
    · exact h
  have hpos : 0 < Real.log (g m) := Real.log_pos (by exact_mod_cast h2)
  have h1 : (K : ℝ) * Real.log (g m) ≤ Real.log (g (m + 1)) := by
    rw [le_div_iff₀ hpos] at hm; nlinarith
  refine ⟨h2, ?_⟩
  have hgm1 : (0:ℝ) < g (m + 1) := by exact_mod_cast hg (m + 1)
  have : ((g m : ℝ) ^ K) ≤ g (m + 1) := by
    rw [← Real.log_le_log_iff (by positivity) hgm1, Real.log_pow]; exact h1
  exact_mod_cast this

/-- Liouville criterion, for a sequence `g : ℕ → ℕ` (here `g m = f (m+1)`). -/
theorem liouville_of_ratio (hg : ∀ m, 1 ≤ g m)
    (hR : Tendsto (fun m => Real.log (g (m + 1)) / Real.log (g m)) atTop atTop) :
    Liouville (∑' m, 1 / (g m : ℝ)) := by
  classical
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 (eventually_pow_le hg hR 2)
  have gpos : ∀ m, (0:ℝ) < g m := fun m => by exact_mod_cast hg m
  -- g (m+1) ≥ 2 g m for m ≥ n0
  have hdouble : ∀ m, n0 ≤ m → 2 * g m ≤ g (m + 1) := by
    intro m hm; obtain ⟨h2, h3⟩ := hn0 m hm; nlinarith
  have hsum : Summable (fun m => 1 / (g m : ℝ)) := by
    refine summable_of_ratio_norm_eventually_le (r := 1/2) (by norm_num) ?_
    filter_upwards [eventually_ge_atTop n0] with m hm
    have := hdouble m hm
    have h' : (2:ℝ) * g m ≤ g (m + 1) := by exact_mod_cast this
    rw [Real.norm_of_nonneg (by have := gpos (m+1); positivity),
      Real.norm_of_nonneg (by have := gpos m; positivity)]
    have := gpos m; have := gpos (m+1)
    rw [div_le_iff₀ (by positivity)]
    field_simp
    linarith
  set x := ∑' m, 1 / (g m : ℝ) with hx
  -- tail bound
  have htail_le : ∀ N, n0 ≤ N → ∀ j, 1 / (g (j + (N + 1)) : ℝ) ≤ (1/2) ^ j * (1 / g (N + 1)) := by
    intro N hN j
    induction j with
    | zero => simp
    | succ j ih =>
      have hd := hdouble (j + (N + 1)) (by omega)
      have hd' : (2:ℝ) * g (j + (N + 1)) ≤ g (j + 1 + (N + 1)) := by
        have : j + 1 + (N + 1) = j + (N + 1) + 1 := by ring
        rw [this]; exact_mod_cast hd
      have a1 := gpos (j + (N + 1)); have a2 := gpos (j + 1 + (N + 1))
      calc 1 / (g (j + 1 + (N + 1)) : ℝ) ≤ (1/2) * (1 / g (j + (N + 1))) := by
            rw [div_le_iff₀ a2]; field_simp; linarith
        _ ≤ (1/2) * ((1/2) ^ j * (1 / g (N + 1))) := by gcongr
        _ = (1/2) ^ (j+1) * (1 / g (N + 1)) := by ring
  have hsplit : ∀ N, x = ∑ m ∈ range (N + 1), 1 / (g m : ℝ) + ∑' j, 1 / (g (j + (N + 1)) : ℝ) :=
    fun N => (hsum.sum_add_tsum_nat_add (N + 1)).symm
  have hsumN : ∀ N, Summable (fun j => 1 / (g (j + (N + 1)) : ℝ)) :=
    fun N => (summable_nat_add_iff (N + 1)).2 hsum
  have htail_pos : ∀ N, 0 < ∑' j, 1 / (g (j + (N + 1)) : ℝ) := fun N =>
    (hsumN N).tsum_pos (fun j => by have := gpos (j + (N+1)); positivity) 0
      (by have := gpos (0 + (N+1)); positivity)
  have htail_bd : ∀ N, n0 ≤ N → ∑' j, 1 / (g (j + (N + 1)) : ℝ) ≤ 2 / g (N + 1) := by
    intro N hN
    calc ∑' j, 1 / (g (j + (N + 1)) : ℝ) ≤ ∑' j : ℕ, (1/2 : ℝ) ^ j * (1 / g (N + 1)) :=
          (hsumN N).tsum_le_tsum (htail_le N hN)
            ((summable_geometric_two).mul_right _)
      _ = 2 / g (N + 1) := by rw [tsum_mul_right, tsum_geometric_two]; ring
  -- q_N, p_N
  let q : ℕ → ℕ := fun N => ∏ m ∈ range (N + 1), g m
  let p : ℕ → ℕ := fun N => ∑ m ∈ range (N + 1), ∏ l ∈ (range (N + 1)).erase m, g l
  have hpq : ∀ N, (p N : ℝ) / q N = ∑ m ∈ range (N + 1), 1 / (g m : ℝ) := by
    intro N
    have hq : (0:ℝ) < q N := by
      simp only [q]; push_cast; exact prod_pos fun m _ => gpos m
    rw [div_eq_iff hq.ne', sum_mul]
    simp only [p, q]; push_cast
    refine sum_congr rfl fun m hm => ?_
    rw [← mul_prod_erase _ _ hm]; have := gpos m; field_simp
  let c : ℕ := ∏ m ∈ range n0, g m
  have hq_bd : ∀ N, n0 ≤ N → q N ≤ c * g N ^ 2 := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base =>
      simp only [q, c]; rw [prod_range_succ]
      have := hg n0; exact Nat.mul_le_mul_left _ (by nlinarith)
    | succ N hN ih =>
      simp only [q] at ih ⊢; rw [prod_range_succ]
      have h3 := (hn0 N hN).2
      calc (∏ m ∈ range (N + 1), g m) * g (N + 1) ≤ c * g N ^ 2 * g (N + 1) :=
            Nat.mul_le_mul_right _ ih
        _ ≤ c * g (N + 1) * g (N + 1) := by
            rw [mul_assoc, mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h3)
        _ = c * g (N + 1) ^ 2 := by ring
  have hq_ge : ∀ N, g N ≤ q N := fun N =>
    single_le_prod' (fun m _ => hg m) (mem_range.2 (Nat.lt_succ_self N))
  -- g grows: g (n0 + j) ≥ j
  have hgrow : ∀ j, j ≤ g (n0 + j) := by
    intro j; induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have := hdouble (n0 + j) (by omega); have := (hn0 (n0 + j) (by omega)).1
      show j + 1 ≤ g (n0 + j + 1); omega
  intro e
  -- choose N
  have hev : ∀ᶠ N in atTop, n0 ≤ N ∧ g N ^ (2 * e + 1) ≤ g (N + 1) ∧ 2 * c ^ e < g N := by
    refine (eventually_ge_atTop n0).and ((eventually_pow_le hg hR (2 * e + 1)).mono
      fun _ h => h.2) |>.and ?_ |>.mono fun N h => ⟨h.1.1, h.1.2, h.2⟩
    filter_upwards [eventually_ge_atTop (n0 + (2 * c ^ e + 1))] with N hN
    have := hgrow (N - n0); rw [Nat.add_sub_cancel' (by omega)] at this; omega
  obtain ⟨N, hN, hN1, hN2⟩ := hev.exists
  have hgN2 : 2 ≤ g N := (hn0 N hN).1
  have hq1 : 1 < q N := lt_of_lt_of_le hgN2 (hq_ge N)
  -- key: 2 q^e < g (N+1)
  have hkey : 2 * q N ^ e < g (N + 1) := by
    calc 2 * q N ^ e ≤ 2 * (c * g N ^ 2) ^ e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hq_bd N hN) _)
      _ = 2 * c ^ e * g N ^ (2 * e) := by ring
      _ < g N * g N ^ (2 * e) := by
          apply Nat.mul_lt_mul_of_pos_right hN2; positivity
      _ = g N ^ (2 * e + 1) := by ring
      _ ≤ g (N + 1) := hN1
  refine ⟨(p N : ℤ), (q N : ℤ), by exact_mod_cast hq1, ?_, ?_⟩
  · push_cast; rw [hpq N]; intro h
    have := hsplit N; have := htail_pos N; linarith
  · push_cast; rw [hpq N]
    have h1 := hsplit N; have h2 := htail_pos N; have h3 := htail_bd N hN
    rw [abs_of_pos (by linarith)]
    have hkey' : (2:ℝ) * (q N : ℝ) ^ e < g (N + 1) := by exact_mod_cast hkey
    have hq0 : (0:ℝ) < q N := by exact_mod_cast (by omega : 0 < q N)
    have hqpos : (0:ℝ) < (q N : ℝ) ^ e := pow_pos hq0 e
    have : 2 / (g (N + 1) : ℝ) < 1 / (q N : ℝ) ^ e := by
      rw [div_lt_div_iff₀ (gpos _) hqpos]; linarith
    linarith

end OrderLiouville

open OrderLiouville

/-- **Proposition `prop:liouville`.** Let `f` be a natural function with
`log f(n+1) / log f(n) → ∞`. Then `∑_{n ≥ 1} 1/f(n)` is a Liouville number. -/
theorem prop_liouville (f : ℕ+ → ℕ+) (_hf : SPCL.IsNatural f)
    (h : Tendsto (fun n : ℕ+ => Real.log ((f (n + 1) : ℕ) : ℝ) / Real.log ((f n : ℕ) : ℝ))
      atTop atTop) :
    Liouville (∑' n : ℕ+, 1 / ((f n : ℕ) : ℝ)) := by
  have hsucc : Tendsto (fun m : ℕ => m.succPNat) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨b.natPred, fun m hm => by
      rw [← PNat.coe_le_coe]; simp only [Nat.succPNat_coe]
      have := PNat.natPred_add_one b; omega⟩
  have e := (Equiv.pnatEquivNat.symm.tsum_eq (fun n : ℕ+ => 1 / ((f n : ℕ) : ℝ)))
  simp only [Equiv.pnatEquivNat_symm_apply] at e
  rw [← e]
  apply liouville_of_ratio (g := fun m => (f m.succPNat : ℕ)) (fun m => (f _).pos)
  refine (h.comp hsucc).congr fun m => ?_
  simp only [Function.comp]
  congr 4

/-! ### The examples `2^{2^{2^n}}`, `2^{n^n}`, `n^{n^n}` -/

namespace OrderLiouville

/-- A growth condition implying the hypothesis of `prop_liouville`. -/
lemma ratio_tendsto (f : ℕ+ → ℕ+)
    (h : ∀ n : ℕ+, 2 ≤ (n : ℕ) → 0 < Real.log ((f n : ℕ) : ℝ) ∧
      ((n : ℕ) + 1 : ℝ) * Real.log ((f n : ℕ) : ℝ) ≤ Real.log ((f (n + 1) : ℕ) : ℝ)) :
    Tendsto (fun n : ℕ+ => Real.log ((f (n + 1) : ℕ) : ℝ) / Real.log ((f n : ℕ) : ℝ))
      atTop atTop := by
  have hcoe : Tendsto (fun n : ℕ+ => ((n : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_atTop.2 fun b =>
      ⟨⟨b + 1, by omega⟩, fun a ha => by
        have := (PNat.coe_le_coe _ _).2 ha; simp at this; omega⟩)
  refine tendsto_atTop_mono' atTop ?_ hcoe
  filter_upwards [eventually_ge_atTop (⟨2, by norm_num⟩ : ℕ+)] with n hn
  have hn2 : 2 ≤ (n : ℕ) := (PNat.coe_le_coe _ _).2 hn
  obtain ⟨h1, h2⟩ := h n hn2
  rw [le_div_iff₀ h1]; nlinarith

/-- `2^{2^{2^n}}`. -/
def ex1 : ℕ+ → ℕ+ := fun n => (2 : ℕ+) ^ ((((2 : ℕ+) ^ ((((2 : ℕ+) ^ (n : ℕ)) : ℕ+) : ℕ)) : ℕ+) : ℕ)

/-- `2^{n^n}`. -/
def ex2 : ℕ+ → ℕ+ := fun n => (2 : ℕ+) ^ (((n ^ (n : ℕ)) : ℕ+) : ℕ)

/-- `n^{n^n}`. -/
def ex3 : ℕ+ → ℕ+ := fun n => n ^ (((n ^ (n : ℕ)) : ℕ+) : ℕ)

lemma ex1_isNatural : SPCL.IsNatural ex1 :=
  .elev (.const 2) (.elev (.const 2) (.elev (.const 2) .id))

lemma ex2_isNatural : SPCL.IsNatural ex2 := .elev (.const 2) (.elev .id .id)

lemma ex3_isNatural : SPCL.IsNatural ex3 := .elev .id (.elev .id .id)

lemma log2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

lemma ex1_ratio : Tendsto (fun n : ℕ+ => Real.log ((ex1 (n + 1) : ℕ) : ℝ) /
    Real.log ((ex1 n : ℕ) : ℝ)) atTop atTop := by
  apply ratio_tendsto
  intro n _
  have e : ∀ m : ℕ+, Real.log ((ex1 m : ℕ) : ℝ) = ((2 ^ (2 ^ (m : ℕ)) : ℕ) : ℝ) * Real.log 2 := by
    intro m; simp only [ex1, PNat.pow_coe, PNat.val_ofNat]; push_cast; rw [Real.log_pow]; push_cast; ring
  rw [e, e]
  refine ⟨by have := log2_pos; positivity, ?_⟩
  have hk : (n : ℕ) + 1 ≤ 2 ^ (2 ^ (n : ℕ)) := by
    have a := Nat.lt_two_pow_self (n := (n : ℕ)); have b := Nat.lt_two_pow_self (n := 2 ^ (n : ℕ))
    omega
  have : ((n : ℕ) + 1) * 2 ^ (2 ^ (n : ℕ)) ≤ 2 ^ (2 ^ ((n + 1 : ℕ+) : ℕ)) := by
    rw [PNat.add_coe, PNat.one_coe, pow_succ, pow_mul, sq]
    exact Nat.mul_le_mul_right _ hk
  have : (((n : ℕ) + 1 : ℕ) : ℝ) * ((2 ^ (2 ^ (n : ℕ)) : ℕ) : ℝ) ≤ ((2 ^ (2 ^ ((n + 1 : ℕ+) : ℕ)) : ℕ) : ℝ) := by
    exact_mod_cast this
  push_cast at this ⊢
  have := log2_pos; nlinarith

lemma pow_self_succ (n : ℕ) : (n + 1) * n ^ n ≤ (n + 1) ^ (n + 1) := by
  rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)

lemma ex2_ratio : Tendsto (fun n : ℕ+ => Real.log ((ex2 (n + 1) : ℕ) : ℝ) /
    Real.log ((ex2 n : ℕ) : ℝ)) atTop atTop := by
  apply ratio_tendsto
  intro n hn
  have e : ∀ m : ℕ+, Real.log ((ex2 m : ℕ) : ℝ) = (((m : ℕ) ^ (m : ℕ) : ℕ) : ℝ) * Real.log 2 := by
    intro m; simp only [ex2, PNat.pow_coe, PNat.val_ofNat]; push_cast; rw [Real.log_pow]; push_cast; ring
  rw [e, e]
  refine ⟨by have := log2_pos; have : 0 < (n : ℕ) := n.pos; positivity, ?_⟩
  have h := pow_self_succ (n : ℕ)
  have : (((n : ℕ) + 1 : ℕ) : ℝ) * (((n : ℕ) ^ (n : ℕ) : ℕ) : ℝ) ≤
      ((((n + 1 : ℕ+) : ℕ) ^ ((n + 1 : ℕ+) : ℕ) : ℕ) : ℝ) := by
    rw [PNat.add_coe, PNat.one_coe]; exact_mod_cast h
  push_cast at this ⊢
  have := log2_pos; nlinarith

lemma ex3_ratio : Tendsto (fun n : ℕ+ => Real.log ((ex3 (n + 1) : ℕ) : ℝ) /
    Real.log ((ex3 n : ℕ) : ℝ)) atTop atTop := by
  apply ratio_tendsto
  intro n hn
  have e : ∀ m : ℕ+, Real.log ((ex3 m : ℕ) : ℝ) =
      (((m : ℕ) ^ (m : ℕ) : ℕ) : ℝ) * Real.log ((m : ℕ) : ℝ) := by
    intro m; simp only [ex3, PNat.pow_coe]; push_cast; rw [Real.log_pow]; push_cast; ring
  rw [e, e, PNat.add_coe, PNat.one_coe]; push_cast
  set m : ℝ := ((n : ℕ) : ℝ)
  have hm : (2:ℝ) ≤ m := by simp only [m]; exact_mod_cast hn
  have hl : 0 < Real.log m := Real.log_pos (by linarith)
  have hl' : Real.log m ≤ Real.log (m + 1) := Real.log_le_log (by linarith) (by linarith)
  refine ⟨by positivity, ?_⟩
  have h := pow_self_succ (n : ℕ)
  have h' : (m + 1) * m ^ (n : ℕ) ≤ (m + 1) ^ ((n : ℕ) + 1) := by
    simp only [m]; exact_mod_cast h
  calc (m + 1) * (m ^ (n : ℕ) * Real.log m) = ((m + 1) * m ^ (n : ℕ)) * Real.log m := by ring
    _ ≤ (m + 1) ^ ((n : ℕ) + 1) * Real.log m := mul_le_mul_of_nonneg_right h' hl.le
    _ ≤ (m + 1) ^ ((n : ℕ) + 1) * Real.log (m + 1) :=
        mul_le_mul_of_nonneg_left hl' (by positivity)

end OrderLiouville

/-- The examples of `prop:liouville`: `∑ 1/2^{2^{2^n}}`, `∑ 1/2^{n^n}`, `∑ 1/n^{n^n}` are Liouville. -/
theorem prop_liouville_examples :
    Liouville (∑' n : ℕ+, 1 / ((OrderLiouville.ex1 n : ℕ) : ℝ)) ∧
    Liouville (∑' n : ℕ+, 1 / ((OrderLiouville.ex2 n : ℕ) : ℝ)) ∧
    Liouville (∑' n : ℕ+, 1 / ((OrderLiouville.ex3 n : ℕ) : ℝ)) :=
  ⟨prop_liouville _ ex1_isNatural ex1_ratio, prop_liouville _ ex2_isNatural ex2_ratio,
    prop_liouville _ ex3_isNatural ex3_ratio⟩

end SPrimes

#print axioms SPrimes.prop_liouville
#print axioms SPrimes.prop_liouville_examples
