import SPrimes.Transfer
import SPrimes.RigidFamilies
import SPrimes.Schinzel

/-!
# Depth: closure properties, depth ≤ length, and the comparison with [Ma, Prop. 2.2]

* `Expr.depth_reduce_le`, `hasDepthLE_iff`: reduction does not increase depth, so `HasDepthLE`
  can be checked on any (not necessarily reduced) expression.
* Section 2 (paper): depth ≤ length of [Ma, Def. 1.7]: `hasDepthLE_count_elev`,
  `hasDepthLE_natLength`.
* Remark after Theorem 3.5: Theorem 3.5 contains [Ma, Prop. 2.2 (i), (ii)]:
  `poly_hasDepthLE_zero`, `prop_2_2_i_of_depth`, `exp_hasDepthLE_one`, `prop_2_2_ii_of_depth`.
-/

namespace SPrimes

open SPCL Finset Filter Polynomial

namespace Expr

lemma isConst_reduce_iff (e : Expr) : e.reduce.IsConst ↔ e.IsConst := by
  unfold IsConst; rw [eval_reduce]

theorem depth_reduce_le (e : Expr) : e.reduce.depth ≤ e.depth := by
  classical
  induction e with
  | var => exact le_rfl
  | const a => exact le_rfl
  | add y z hy hz =>
    simp only [reduce]
    split_ifs with h
    · simp [depth]
    · simp only [depth]; omega
  | mul y z hy hz =>
    simp only [reduce]
    split_ifs with h
    · simp [depth]
    · simp only [depth]; omega
  | pow y z hy hz =>
    simp only [reduce]
    split_ifs with h
    · simp [depth]
    · simp only [depth, isConst_reduce_iff]
      split_ifs <;> omega

lemma not_isConst_var : ¬ (var : Expr).IsConst := by
  rintro ⟨c, hc⟩
  have h1 := hc 1; have h2 := hc 2
  simp only [eval] at h1 h2
  rw [← h2] at h1; exact absurd h1 (by decide)

lemma isConst_const (a : ℕ+) : (const a).IsConst := ⟨a, fun _ => rfl⟩

lemma depth_of_isPoly (e : Expr) (he : e.IsPoly) : e.depth = 0 := by
  induction e with
  | var => rfl
  | const a => rfl
  | add y z hy hz => simp only [depth, hy he.1, hz he.2, max_self]
  | mul y z hy hz => simp only [depth, hy he.1, hz he.2, max_self]
  | pow y z _ _ => exact he.elim

end Expr

/-- `HasDepthLE` may be checked on any expression, reduced or not. -/
theorem hasDepthLE_iff {f : ℕ+ → ℕ+} {d : ℕ} :
    HasDepthLE f d ↔ ∃ e : Expr, e.eval = f ∧ e.depth ≤ d :=
  ⟨fun ⟨e, _, he, hd⟩ => ⟨e, he, hd⟩, fun ⟨e, he, hd⟩ =>
    ⟨e.reduce, Expr.reduced_reduce e, (Expr.eval_reduce e).trans he,
      (Expr.depth_reduce_le e).trans hd⟩⟩

lemma HasDepthLE.mono {f : ℕ+ → ℕ+} {d d' : ℕ} (h : HasDepthLE f d) (hd : d ≤ d') :
    HasDepthLE f d' := by
  obtain ⟨e, hr, he, hde⟩ := h; exact ⟨e, hr, he, hde.trans hd⟩

/-- ℕ-valued functions computed by an expression of depth `≤ d`. -/
def DepthFn (d : ℕ) (g : ℕ+ → ℕ) : Prop := ∃ e : Expr, (∀ n, e.val n = g n) ∧ e.depth ≤ d

namespace DepthFn

variable {d : ℕ}

lemma var' : DepthFn d (fun n => (n : ℕ)) := ⟨.var, fun _ => rfl, Nat.zero_le _⟩

lemma const' {c : ℕ} (hc : 0 < c) : DepthFn d (fun _ => c) :=
  ⟨.const ⟨c, hc⟩, fun _ => rfl, Nat.zero_le _⟩

lemma add {g k : ℕ+ → ℕ} (hg : DepthFn d g) (hk : DepthFn d k) :
    DepthFn d (fun n => g n + k n) := by
  obtain ⟨e1, h1, d1⟩ := hg; obtain ⟨e2, h2, d2⟩ := hk
  exact ⟨.add e1 e2, fun n => by simp [h1, h2], by simp only [Expr.depth]; omega⟩

lemma mul {g k : ℕ+ → ℕ} (hg : DepthFn d g) (hk : DepthFn d k) :
    DepthFn d (fun n => g n * k n) := by
  obtain ⟨e1, h1, d1⟩ := hg; obtain ⟨e2, h2, d2⟩ := hk
  exact ⟨.mul e1 e2, fun n => by simp [h1, h2], by simp only [Expr.depth]; omega⟩

lemma pow_const {g : ℕ+ → ℕ} (hg : DepthFn d g) (c : ℕ) : DepthFn d (fun n => g n ^ c) := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simpa using (const' (d := d) one_pos)
  · obtain ⟨e, h, hd⟩ := hg
    refine ⟨.pow e (.const ⟨c, hc⟩), fun n => by simp [h], ?_⟩
    simp only [Expr.depth, if_pos (Expr.isConst_const _)]; exact hd

lemma sum_range {g : ℕ → ℕ+ → ℕ} {k : ℕ} (hk : 0 < k) (hg : ∀ i < k, DepthFn d (g i)) :
    DepthFn d (fun n => ∑ i ∈ range k, g i n) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk'
    · simpa using hg 0 (by omega)
    · simp only [sum_range_succ]
      exact (ih hk' fun i hi => hg i (by omega)).add (hg k (by omega))

lemma of_hasDepthLE {f : ℕ+ → ℕ+} (h : HasDepthLE f d) : DepthFn d (fun n => (f n : ℕ)) := by
  obtain ⟨e, -, rfl, hd⟩ := h; exact ⟨e, fun _ => rfl, hd⟩

lemma hasDepthLE_pf {g : ℕ+ → ℕ} (h : DepthFn d g) : HasDepthLE (pf g) d := by
  obtain ⟨e, he, hd⟩ := h
  have hpos : ∀ n, 0 < g n := fun n => he n ▸ e.val_pos n
  exact hasDepthLE_iff.mpr ⟨e, funext fun n => PNat.eq (by rw [pf_val hpos]; exact he n), hd⟩

end DepthFn

/-! ### Depth ≤ length (Section 2) -/

/-- Number of letters `A_∧` in a word. -/
def elevCount : Word → ℕ
  | [] => 0
  | OpLetter.elev :: σ => elevCount σ + 1
  | OpLetter.plus :: σ => elevCount σ
  | OpLetter.mul :: σ => elevCount σ

lemma elevCount_le_length : ∀ σ : Word, elevCount σ ≤ σ.length
  | [] => le_rfl
  | OpLetter.elev :: σ => by simp only [elevCount, List.length_cons]; have := elevCount_le_length σ; omega
  | OpLetter.plus :: σ => by simp only [elevCount, List.length_cons]; have := elevCount_le_length σ; omega
  | OpLetter.mul :: σ => by simp only [elevCount, List.length_cons]; have := elevCount_le_length σ; omega

/-- Every function in `σ(F_s)` has a reduced expression whose depth is at most the number of
letters `A_∧` in `σ`. -/
theorem hasDepthLE_elevCount :
    ∀ (σ : Word) {f : ℕ+ → ℕ+}, f ∈ Word.apply σ Fs → HasDepthLE f (elevCount σ) := by
  intro σ
  induction σ with
  | nil =>
    rintro f (rfl | ⟨c, rfl⟩)
    · exact hasDepthLE_iff.mpr ⟨.var, rfl, le_rfl⟩
    · exact hasDepthLE_iff.mpr ⟨.const c, rfl, le_rfl⟩
  | cons l σ ih =>
    intro f hf
    cases l with
    | plus =>
      rcases hf with hf | ⟨g, hg, k, hk, rfl⟩
      · exact ih hf
      · obtain ⟨eg, rfl, hdg⟩ := hasDepthLE_iff.mp (ih hg)
        obtain ⟨ek, rfl, hdk⟩ := hasDepthLE_iff.mp (ih hk)
        exact hasDepthLE_iff.mpr ⟨.add eg ek, rfl, by simp only [Expr.depth, elevCount]; omega⟩
    | mul =>
      rcases hf with hf | ⟨g, hg, k, hk, rfl⟩
      · exact ih hf
      · obtain ⟨eg, rfl, hdg⟩ := hasDepthLE_iff.mp (ih hg)
        obtain ⟨ek, rfl, hdk⟩ := hasDepthLE_iff.mp (ih hk)
        exact hasDepthLE_iff.mpr ⟨.mul eg ek, rfl, by simp only [Expr.depth, elevCount]; omega⟩
    | elev =>
      rcases hf with hf | ⟨g, hg, k, hk, rfl⟩
      · exact (ih hf).mono (by simp only [elevCount]; omega)
      · obtain ⟨eg, rfl, hdg⟩ := hasDepthLE_iff.mp (ih hg)
        obtain ⟨ek, rfl, hdk⟩ := hasDepthLE_iff.mp (ih hk)
        refine hasDepthLE_iff.mpr ⟨.pow eg ek, rfl, ?_⟩
        simp only [Expr.depth, elevCount]; split_ifs <;> omega

/-- Depth ≤ length [Ma, Def. 1.7]. -/
theorem hasDepthLE_natLength {f : ℕ+ → ℕ+} (hf : IsNatural f) : HasDepthLE f (natLength f) := by
  obtain ⟨σ, hσ, hmem⟩ := natLength_spec hf
  exact (hasDepthLE_elevCount σ hmem).mono (hσ ▸ elevCount_le_length σ)

/-! ### Theorem 3.5 contains [Ma, Prop. 2.2 (i), (ii)] -/

/-- A function `n ↦ P(n)` with `P ∈ ℕ[x]`, `P ≠ 0`, has depth `0`. -/
theorem poly_hasDepthLE_zero (P : ℕ[X]) (hP : P ≠ 0) :
    HasDepthLE (pf fun n => P.eval (n : ℕ)) 0 := by
  obtain ⟨e, he, hev⟩ := exists_polyExpr P hP
  exact DepthFn.hasDepthLE_pf ⟨e, hev, (Expr.depth_of_isPoly e he).le⟩

/-- [Ma, Prop. 2.2 (i)] for `P ∈ ℕ[x]`, from Theorem 3.5: a non-constant function `n ↦ P(n)`
is not rigid and takes infinitely many composite values. -/
theorem prop_2_2_i_of_depth (P : ℕ[X]) (hnc : ¬ ∃ c, ∀ n : ℕ+, P.eval (n : ℕ) = c) :
    ¬ IsRigid (pf fun n => P.eval (n : ℕ)) ∧
      {n : ℕ+ | ¬ (P.eval (n : ℕ)).Prime}.Infinite := by
  have hP : P ≠ 0 := by rintro rfl; exact hnc ⟨0, fun n => by simp⟩
  obtain ⟨e, he, hev⟩ := exists_polyExpr P hP
  have hpos : ∀ n : ℕ+, 0 < P.eval (n : ℕ) := fun n => hev n ▸ e.val_pos n
  have hnc' : ¬ ∃ c, ∀ n, pf (fun n => P.eval (n : ℕ)) n = c := by
    rintro ⟨c, hc⟩
    exact hnc ⟨c, fun n => by rw [← pf_val hpos n, hc n]⟩
  have := depth_le_one ((poly_hasDepthLE_zero P hP).mono zero_le_one) hnc'
  refine ⟨this.1, ?_⟩
  simpa [pf_val hpos] using this.2

/-- `a^n + b` has depth `≤ 1` (`a ≥ 2`, `b ∈ ℕ`). -/
theorem exp_hasDepthLE_one {a : ℕ} (ha : 2 ≤ a) (b : ℕ) :
    HasDepthLE (pf fun n => a ^ (n : ℕ) + b) 1 := by
  have hpow : DepthFn 1 (fun n => a ^ (n : ℕ)) := by
    refine ⟨.pow (.const ⟨a, by omega⟩) .var, fun n => by simp, ?_⟩
    simp only [Expr.depth, if_neg Expr.not_isConst_var]; omega
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simpa using hpow.hasDepthLE_pf
  · exact (hpow.add (DepthFn.const' hb)).hasDepthLE_pf

/-- [Ma, Prop. 2.2 (ii)] from Theorem 3.5: for `a ≥ 2` and `b ∈ ℕ`, `a^n + b` is not rigid and
takes infinitely many composite values. -/
theorem prop_2_2_ii_of_depth {a : ℕ} (ha : 2 ≤ a) (b : ℕ) :
    ¬ IsRigid (pf fun n => a ^ (n : ℕ) + b) ∧
      {n : ℕ+ | ¬ (a ^ (n : ℕ) + b).Prime}.Infinite := by
  have hpos : ∀ n : ℕ+, 0 < a ^ (n : ℕ) + b := fun n => by positivity
  have hnc : ¬ ∃ c, ∀ n, pf (fun n => a ^ (n : ℕ) + b) n = c := by
    rintro ⟨c, hc⟩
    have h1 := hc 1; have h2 := hc 2
    rw [← h2] at h1
    have := congrArg PNat.val h1
    simp only [PNat.val, ] at this
    have e1 := pf_val hpos 1; have e2 := pf_val hpos 2
    have : a ^ ((1 : ℕ+) : ℕ) + b = a ^ ((2 : ℕ+) : ℕ) + b := by rw [← e1, ← e2, h1]
    simp only [PNat.val_ofNat, pow_one] at this
    nlinarith
  have := depth_le_one (exp_hasDepthLE_one ha b) hnc
  refine ⟨this.1, ?_⟩
  simpa [pf_val hpos] using this.2

#print axioms hasDepthLE_iff
#print axioms hasDepthLE_elevCount
#print axioms hasDepthLE_natLength
#print axioms poly_hasDepthLE_zero
#print axioms prop_2_2_i_of_depth
#print axioms exp_hasDepthLE_one
#print axioms prop_2_2_ii_of_depth

end SPrimes
