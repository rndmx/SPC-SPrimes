import SPrimes.GapsConverse
import SPrimes.RigidExamples

/-!
# Depth of the rigid functions of Theorem 5.1 (paragraph after the examples of Section 5)

* `DepthFn.pow'`: a tower node `g ^ k` has depth `≤ max(d_g, 1 + d_k)`.
* `phiFn_hasDepthLE`: `Φ_r(X^h, Y^h)` has depth `≤ max(d_X, d_Y, 1 + d_h)`.
* `not_hasDepthLE_one_of_rigid`, `phiFn_depth_two`: a rigid function has depth `≥ 2` (Theorem 3.5),
  so depth exactly `2` when `h` has depth `≤ 1` and `X, Y` have depth `≤ 2`.
* The examples of Section 5 have depth exactly `2`; `F_{2^n}` is given by an expression of
  depth `3` (`fermat_two_pow_hasDepthLE_three`).
-/

namespace SPrimes

open SPCL Finset

namespace DepthFn

variable {d d' : ℕ} {g k : ℕ+ → ℕ}

lemma mono (hg : DepthFn d g) (h : d ≤ d') : DepthFn d' g := by
  obtain ⟨e, he, hd⟩ := hg; exact ⟨e, he, hd.trans h⟩

/-- A tower node: the exponent's depth is increased by `1`. -/
lemma pow' (hg : DepthFn d g) (hk : DepthFn d' k) :
    DepthFn (max d (d' + 1)) (fun n => g n ^ k n) := by
  obtain ⟨e1, h1, d1⟩ := hg; obtain ⟨e2, h2, d2⟩ := hk
  refine ⟨.pow e1 e2, fun n => by simp [h1, h2], ?_⟩
  simp only [Expr.depth]; split_ifs <;> omega

lemma pow_succ (hg : DepthFn (d + 1) g) (hk : DepthFn d k) :
    DepthFn (d + 1) (fun n => g n ^ k n) :=
  (pow' hg hk).mono (by omega)

end DepthFn

lemma pf_coe (f : ℕ+ → ℕ+) : pf (fun n => (f n : ℕ)) = f :=
  funext fun n => PNat.eq (pf_val (fun n => (f n).pos) n)

/-- `Φ_r(X^h, Y^h)` has depth at most `max(d_X, d_Y, 1 + d_h)`. -/
theorem phiFn_hasDepthLE {r : ℕ} (hr : 0 < r) {X Y h : ℕ+ → ℕ+} {dX dY dh : ℕ}
    (hX : HasDepthLE X dX) (hY : HasDepthLE Y dY) (hh : HasDepthLE h dh) :
    HasDepthLE (pf (phiFn r X Y h)) (max (max dX dY) (dh + 1)) := by
  set D := max (max dX dY) (dh + 1)
  have hXh : DepthFn D (fun n => (X n : ℕ) ^ (h n : ℕ)) :=
    ((DepthFn.of_hasDepthLE hX).pow' (DepthFn.of_hasDepthLE hh)).mono (by omega)
  have hYh : DepthFn D (fun n => (Y n : ℕ) ^ (h n : ℕ)) :=
    ((DepthFn.of_hasDepthLE hY).pow' (DepthFn.of_hasDepthLE hh)).mono (by omega)
  apply DepthFn.hasDepthLE_pf
  unfold phiFn Phi
  exact DepthFn.sum_range hr fun i _ => (hXh.pow_const i).mul (hYh.pow_const _)

/-- Theorem 3.5: a rigid function does not have depth `≤ 1`. -/
theorem not_hasDepthLE_one_of_rigid {f : ℕ+ → ℕ+} (hr : IsRigid f) : ¬ HasDepthLE f 1 :=
  fun h1 => (depth_le_one h1 hr.2.1).1 hr

/-- A rigid `Φ_r(X^h, Y^h)` with `h` of depth `≤ 1` and `X, Y` of depth `≤ 2` has depth exactly
`2`. -/
theorem phiFn_depth_two {r : ℕ} (hr : 0 < r) {X Y h : ℕ+ → ℕ+} (hX : HasDepthLE X 2)
    (hY : HasDepthLE Y 2) (hh : HasDepthLE h 1) (hrig : IsRigid (pf (phiFn r X Y h))) :
    HasDepthLE (pf (phiFn r X Y h)) 2 ∧ ¬ HasDepthLE (pf (phiFn r X Y h)) 1 :=
  ⟨(phiFn_hasDepthLE hr hX hY hh).mono (by omega), not_hasDepthLE_one_of_rigid hrig⟩

/-! ### The examples -/

/-- Builds a `DepthFn` certificate following the shape of the expression. -/
macro "depth_fn" : tactic => `(tactic| repeat (first
  | apply DepthFn.add | apply DepthFn.mul | apply DepthFn.pow_const | apply DepthFn.pow_succ
  | exact DepthFn.var' | (apply DepthFn.const'; norm_num)))

lemma depth_two_of {g : ℕ+ → ℕ} (h2 : DepthFn 2 g) (hr : IsRigid (pf g)) :
    HasDepthLE (pf g) 2 ∧ ¬ HasDepthLE (pf g) 1 :=
  ⟨h2.hasDepthLE_pf, not_hasDepthLE_one_of_rigid hr⟩

theorem fermat_depth_two : HasDepthLE fermatFn 2 ∧ ¬ HasDepthLE fermatFn 1 := by
  have h : DepthFn 2 (fun n => (fermatFn n : ℕ)) := by
    have : (fun n => (fermatFn n : ℕ)) = fun n : ℕ+ => 2 ^ 2 ^ (n : ℕ) + 1 :=
      funext fun n => by simp only [fermatFn, PNat.add_coe, PNat.pow_coe, PNat.val_ofNat]
    rw [this]; depth_fn
  have h2 := h.hasDepthLE_pf
  rw [pf_coe] at h2
  exact ⟨h2, not_hasDepthLE_one_of_rigid fermatFn_isRigid⟩

theorem six_depth_two :
    HasDepthLE (pf (fun n => 6 ^ 2 ^ (n : ℕ) + 1)) 2 ∧
      ¬ HasDepthLE (pf (fun n => 6 ^ 2 ^ (n : ℕ) + 1)) 1 :=
  depth_two_of (by depth_fn) six_isRigid

theorem two_three_depth_two :
    HasDepthLE (pf (fun n => 2 ^ 2 ^ (n : ℕ) + 3 ^ 2 ^ (n : ℕ))) 2 ∧
      ¬ HasDepthLE (pf (fun n => 2 ^ 2 ^ (n : ℕ) + 3 ^ 2 ^ (n : ℕ))) 1 :=
  depth_two_of (by depth_fn) two_three_isRigid

theorem m_depth_two :
    HasDepthLE (pf (fun n => (2 * (n : ℕ)) ^ 2 ^ (n : ℕ) + 1)) 2 ∧
      ¬ HasDepthLE (pf (fun n => (2 * (n : ℕ)) ^ 2 ^ (n : ℕ) + 1)) 1 :=
  depth_two_of (by depth_fn) m_isRigid

theorem u_depth_two :
    HasDepthLE (pf (fun n => (4 * (n : ℕ) + 2) ^ 2 ^ (n : ℕ) + 1)) 2 ∧
      ¬ HasDepthLE (pf (fun n => (4 * (n : ℕ) + 2) ^ 2 ^ (n : ℕ) + 1)) 1 :=
  depth_two_of (by depth_fn) u_isRigid

theorem v_depth_two :
    HasDepthLE (pf (fun n => ((n : ℕ) ^ 2 + n) ^ 2 ^ (n : ℕ) + 1)) 2 ∧
      ¬ HasDepthLE (pf (fun n => ((n : ℕ) ^ 2 + n) ^ 2 ^ (n : ℕ) + 1)) 1 :=
  depth_two_of (by depth_fn) v_isRigid

theorem w_depth_two :
    HasDepthLE (pf (fun n => (n : ℕ) ^ 2 ^ (n : ℕ) + ((n : ℕ) + 1) ^ 2 ^ (n : ℕ))) 2 ∧
      ¬ HasDepthLE (pf (fun n => (n : ℕ) ^ 2 ^ (n : ℕ) + ((n : ℕ) + 1) ^ 2 ^ (n : ℕ))) 1 :=
  depth_two_of (by depth_fn) w_isRigid

theorem h_depth_two :
    HasDepthLE (pf (fun n => (2 + 2 ^ (n : ℕ)) ^ 2 ^ (n : ℕ) + 1)) 2 ∧
      ¬ HasDepthLE (pf (fun n => (2 + 2 ^ (n : ℕ)) ^ 2 ^ (n : ℕ) + 1)) 1 :=
  depth_two_of (by depth_fn) h_isRigid

lemma const_hasDepthLE_zero (a : ℕ+) : HasDepthLE (fun _ => a) 0 :=
  hasDepthLE_iff.mpr ⟨.const a, rfl, by simp [Expr.depth]⟩

lemma const_pow_hasDepthLE_one (a : ℕ+) : HasDepthLE (fun n => a ^ (n : ℕ)) 1 :=
  hasDepthLE_iff.mpr ⟨.pow (.const a) .var, rfl, by
    simp only [Expr.depth, if_neg Expr.not_isConst_var]; omega⟩

lemma phi_const_depth_two {r : ℕ} (hr : 0 < r) (X : ℕ+) (a : ℕ+)
    (hrig : IsRigid (pf (phiFn r (fun _ => X) (fun _ => 1) (fun n => a ^ (n : ℕ))))) :
    HasDepthLE (pf (phiFn r (fun _ => X) (fun _ => 1) (fun n => a ^ (n : ℕ)))) 2 ∧
      ¬ HasDepthLE (pf (phiFn r (fun _ => X) (fun _ => 1) (fun n => a ^ (n : ℕ)))) 1 :=
  phiFn_depth_two hr ((const_hasDepthLE_zero X).mono (by omega))
    ((const_hasDepthLE_zero 1).mono (by omega)) (const_pow_hasDepthLE_one a) hrig

theorem phi3_two_depth_two :
    HasDepthLE (pf (phiFn 3 (fun _ => 2) (fun _ => 1) (fun n => (3 : ℕ+) ^ (n : ℕ)))) 2 ∧
      ¬ HasDepthLE (pf (phiFn 3 (fun _ => 2) (fun _ => 1) (fun n => (3 : ℕ+) ^ (n : ℕ)))) 1 :=
  phi_const_depth_two (by norm_num) 2 3 phi3_two_isRigid

theorem phi3_three_depth_two :
    HasDepthLE (pf (phiFn 3 (fun _ => 3) (fun _ => 1) (fun n => (3 : ℕ+) ^ (n : ℕ)))) 2 ∧
      ¬ HasDepthLE (pf (phiFn 3 (fun _ => 3) (fun _ => 1) (fun n => (3 : ℕ+) ^ (n : ℕ)))) 1 :=
  phi_const_depth_two (by norm_num) 3 3 phi3_three_isRigid

theorem phi5_two_depth_two :
    HasDepthLE (pf (phiFn 5 (fun _ => 2) (fun _ => 1) (fun n => (5 : ℕ+) ^ (n : ℕ)))) 2 ∧
      ¬ HasDepthLE (pf (phiFn 5 (fun _ => 2) (fun _ => 1) (fun n => (5 : ℕ+) ^ (n : ℕ)))) 1 :=
  phi_const_depth_two (by norm_num) 2 5 phi5_two_isRigid

/-- `F_{2^n} = 2^{2^{2^n}} + 1` is given by an expression of depth `3`. -/
theorem fermat_two_pow_hasDepthLE_three :
    HasDepthLE (pf (fun n => 2 ^ 2 ^ 2 ^ (n : ℕ) + 1)) 3 :=
  DepthFn.hasDepthLE_pf (by depth_fn)

end SPrimes
