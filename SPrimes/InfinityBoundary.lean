import SPrimes.InfinityQuot
import SPrimes.RigidFamilies
import SPrimes.AroundProblemBasic
import Mathlib.Topology.Instances.ZMod

/-!
# Section 10.3 (paper v65): points at infinity and the boundary function

* `Zhat`: `Ẑ = lim Z/mZ`, as the subring of compatible families in `∏_{m ∈ I} Z/mZ`
  (with the product topology of the discrete `Z/mZ`).
* `pcomp p : Ẑ →+* ℤ_[p]`: the `p`-component `μ ↦ μ_p`.
* `fhat hf μ`: the boundary function `\hat f` (`fhat_spec`, `exists_unique_fhat`,
  `fhat_continuous`, `fhat_tendsto`, `fhat_const`).
* Proposition 10.10 (`prop:bdry`): `prop_bdry_a`, `prop_bdry_a_padic`, `prop_bdry_b`,
  `prop_bdry_b_rigid`, `prop_bdry_c`.
* Proposition 10.11 (`prop:Kbdry`): `prop_Kbdry_a`, `prop_Kbdry_b_unit`, `prop_Kbdry_b_r`,
  `prop_Kbdry_rigid`.
-/

namespace SPrimes

open SPCL ArithmeticFunction Filter Topology

/-! ### `Ẑ` -/

/-- Compatible families `(x_m)_{m ∈ I}`, `x_m ∈ Z/mZ`. -/
def zhatSubring : Subring (∀ m : ℕ+, ZMod m) where
  carrier := {x | ∀ d m : ℕ+, ∀ h : (d : ℕ) ∣ m, ZMod.castHom h (ZMod d) (x m) = x d}
  mul_mem' := by
    intro a b ha hb d m h
    simp only [Set.mem_setOf_eq] at ha hb
    simp only [Pi.mul_apply, map_mul, ha d m h, hb d m h]
  one_mem' := by intro d m h; exact _root_.map_one (ZMod.castHom h (ZMod d))
  add_mem' := by
    intro a b ha hb d m h
    simp only [Set.mem_setOf_eq] at ha hb
    simp only [Pi.add_apply, map_add, ha d m h, hb d m h]
  zero_mem' := by intro d m h; exact _root_.map_zero (ZMod.castHom h (ZMod d))
  neg_mem' := by
    intro a ha d m h
    simp only [Set.mem_setOf_eq] at ha
    simp only [Pi.neg_apply, map_neg, ha d m h]

/-- `Ẑ`. -/
abbrev Zhat := ↥zhatSubring

lemma Zhat.compat (x : Zhat) {d m : ℕ+} (h : (d : ℕ) ∣ m) : ZMod.castHom h (ZMod d) (x.1 m) = x.1 d :=
  x.2 d m h

@[simp] lemma Zhat.natCast_apply (n : ℕ) (m : ℕ+) : ((n : Zhat) : ∀ m : ℕ+, ZMod m) m = n := by
  simp

lemma Zhat.ext' {x y : Zhat} (h : ∀ m, x.1 m = y.1 m) : x = y := Subtype.ext (funext h)

/-- Evaluation `Ẑ → Z/mZ`. -/
def zhatEval (m : ℕ+) : Zhat →+* ZMod m :=
  (Pi.evalRingHom (fun m : ℕ+ => ZMod m) m).comp zhatSubring.subtype

@[simp] lemma zhatEval_apply (m : ℕ+) (x : Zhat) : zhatEval m x = x.1 m := rfl

/-- The `p`-component `Ẑ → ℤ_p`, `μ ↦ μ_p`. -/
noncomputable def pcomp (p : ℕ) [hp : Fact p.Prime] : Zhat →+* ℤ_[p] :=
  PadicInt.lift (f := fun k => zhatEval ⟨p ^ k, pow_pos hp.out.pos k⟩) (by
    intro k1 k2 hk
    ext x
    exact x.compat (d := ⟨p ^ k1, pow_pos hp.out.pos k1⟩) (m := ⟨p ^ k2, pow_pos hp.out.pos k2⟩)
      (pow_dvd_pow p hk))

section pcomp

variable (p : ℕ) [hp : Fact p.Prime]

/-- `p^k` as an element of `I`. -/
def ppow (k : ℕ) : ℕ+ := ⟨p ^ k, pow_pos hp.out.pos k⟩

@[simp] lemma ppow_coe (k : ℕ) : ((ppow p k : ℕ+) : ℕ) = p ^ k := rfl

lemma toZModPow_pcomp (x : Zhat) (k : ℕ) :
    PadicInt.toZModPow k (pcomp p x) = x.1 (ppow p k) :=
  RingHom.congr_fun (PadicInt.lift_spec _ k) x

lemma pow_dvd_pcomp_iff (x : Zhat) (k : ℕ) :
    (p : ℤ_[p]) ^ k ∣ pcomp p x ↔ x.1 (ppow p k) = 0 := by
  have e := toZModPow_pcomp p x k
  have key : (p : ℤ_[p]) ^ k ∣ pcomp p x ↔ PadicInt.toZModPow k (pcomp p x) = 0 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  rw [key]
  constructor
  · intro h; exact e.symm.trans h
  · intro h; exact e.trans h

lemma pcomp_eq_iff (x : Zhat) (z : ℤ_[p]) :
    pcomp p x = z ↔ ∀ k, x.1 (ppow p k) = PadicInt.toZModPow k z := by
  rw [← PadicInt.ext_of_toZModPow]
  simp only [toZModPow_pcomp]
  constructor <;> intro h k <;> exact h k

/-- `p` as an element of `I`. -/
def pP : ℕ+ := ⟨p, hp.out.pos⟩

lemma dvd_pcomp_iff (x : Zhat) : (p : ℤ_[p]) ∣ pcomp p x ↔ x.1 (pP p) = 0 := by
  have := pow_dvd_pcomp_iff p x 1
  rw [pow_one] at this
  rw [this]
  have h1 : ((pP p : ℕ+) : ℕ) ∣ ((ppow p 1 : ℕ+) : ℕ) := by simp [pP]
  have h2 : ((ppow p 1 : ℕ+) : ℕ) ∣ ((pP p : ℕ+) : ℕ) := by simp [pP]
  constructor
  · intro h; rw [← x.compat h1, h, _root_.map_zero]
  · intro h; rw [← x.compat h2, h, _root_.map_zero]

lemma isUnit_pcomp_iff (x : Zhat) : IsUnit (pcomp p x) ↔ x.1 (pP p) ≠ 0 := by
  rw [ne_eq, ← dvd_pcomp_iff, PadicInt.isUnit_iff, ← PadicInt.norm_lt_one_iff_dvd]
  constructor
  · intro h; rw [h]; exact lt_irrefl 1
  · intro h; exact le_antisymm (PadicInt.norm_le_one _) (not_lt.mp h)

end pcomp

/-- A unit of `Ẑ` is an element none of whose components at primes vanishes. -/
theorem zhat_isUnit_iff (x : Zhat) : IsUnit x ↔ ∀ p : ℕ+, (p : ℕ).Prime → x.1 p ≠ 0 := by
  constructor
  · rintro ⟨u, rfl⟩ p hp h0
    haveI : Fact (1 < (p : ℕ)) := ⟨hp.one_lt⟩
    have := congrArg (fun y : Zhat => y.1 p) u.mul_inv
    simp only [Subring.coe_mul, Pi.mul_apply, h0, zero_mul, OneMemClass.coe_one, Pi.one_apply] at this
    exact zero_ne_one this
  · intro h
    -- every component is a unit
    have hu : ∀ m : ℕ+, IsUnit (x.1 m) := by
      intro m
      rw [← ZMod.natCast_zmod_val (x.1 m), ZMod.isUnit_iff_coprime]
      by_contra hc
      obtain ⟨q, hq, hq1, hq2⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
      have hqm : ((⟨q, hq.pos⟩ : ℕ+) : ℕ) ∣ m := hq2
      apply h ⟨q, hq.pos⟩ hq
      rw [← x.compat hqm, ← ZMod.natCast_zmod_val (x.1 m), map_natCast]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr hq1
    let y : ∀ m : ℕ+, ZMod m := fun m => (x.1 m)⁻¹
    have hy : ∀ m, x.1 m * y m = 1 := fun m => ZMod.mul_inv_of_unit _ (hu m)
    have hymem : y ∈ zhatSubring := by
      intro d m hdm
      have e1 : ZMod.castHom hdm (ZMod d) (x.1 m) * ZMod.castHom hdm (ZMod d) (y m) = 1 := by
        rw [← map_mul, hy m, map_one]
      rw [x.compat hdm] at e1
      calc ZMod.castHom hdm (ZMod d) (y m)
          = ZMod.castHom hdm (ZMod d) (y m) * (x.1 d * y d) := by rw [hy d, mul_one]
        _ = (x.1 d * ZMod.castHom hdm (ZMod d) (y m)) * y d := by ring
        _ = y d := by rw [e1, one_mul]
    refine IsUnit.of_mul_eq_one (a := x) ⟨y, hymem⟩ (Zhat.ext' fun m => ?_)
    simpa using hy m

/-! ### The boundary function -/

/-- `Π(m)` as an element of `I`. -/
def perP (m : ℕ+) : ℕ+ := ⟨period m, period_pos m.pos⟩

/-- A representative `n > T` of the class of `x` modulo `M`. -/
def rep (x : Zhat) (M : ℕ+) (T : ℕ) : ℕ+ := ⟨(x.1 M).val + M * (T + 1), by have := M.pos; positivity⟩

lemma lt_rep (x : Zhat) (M : ℕ+) (T : ℕ) : T < (rep x M T : ℕ) := by
  show T < (x.1 M).val + M * (T + 1)
  have := Nat.le_mul_of_pos_left (T + 1) M.pos; omega

lemma rep_cast (x : Zhat) (M : ℕ+) (T : ℕ) : (((rep x M T : ℕ+) : ℕ) : ZMod M) = x.1 M := by
  show (((x.1 M).val + M * (T + 1) : ℕ) : ZMod M) = x.1 M
  push_cast; simp

/-- The components of the boundary function. -/
noncomputable def fhatFun (f : ℕ+ → ℕ+) (μ : Zhat) (m : ℕ+) : ZMod m :=
  ((f (rep μ (perP m) (iota m)) : ℕ) : ZMod m)

lemma natCast_eq_iff_modEq {M : ℕ} {a b : ℕ} : ((a : ZMod M) = b) ↔ a ≡ b [MOD M] :=
  ZMod.natCast_eq_natCast_iff _ _ _

/-- The defining property of `\hat f(μ)`, component by component. -/
theorem fhatFun_spec {f : ℕ+ → ℕ+} (hf : IsNatural f) (μ : Zhat) (m : ℕ+) (n : ℕ+)
    (hn : iota m ≤ n) (hμ : (((n : ℕ) : ZMod (perP m)) = μ.1 (perP m))) :
    fhatFun f μ m = ((f n : ℕ) : ZMod m) := by
  unfold fhatFun
  rw [natCast_eq_iff_modEq]
  refine thm_index hf m.pos (lt_rep _ _ _).le hn ?_
  rw [← natCast_eq_iff_modEq]
  exact (rep_cast μ (perP m) _).trans hμ.symm

lemma cast_period_of_dvd (μ : Zhat) {d m : ℕ+} (h : (d : ℕ) ∣ m) (n : ℕ)
    (hn : ((n : ZMod (perP m)) = μ.1 (perP m))) : ((n : ZMod (perP d)) = μ.1 (perP d)) := by
  have hP : ((perP d : ℕ+) : ℕ) ∣ (perP m : ℕ+) := period_dvd_of_dvd m.pos h
  rw [← μ.compat hP, ← hn, map_natCast]

lemma fhatFun_mem {f : ℕ+ → ℕ+} (hf : IsNatural f) (μ : Zhat) : fhatFun f μ ∈ zhatSubring := by
  intro d m h
  have hι : iota d ≤ iota m := iota_le_of_dvd m.pos h
  show ZMod.castHom h (ZMod d) (fhatFun f μ m) = fhatFun f μ d
  rw [fhatFun_spec hf μ d (rep μ (perP m) (iota m)) (hι.trans (lt_rep _ _ _).le)
    (cast_period_of_dvd μ h _ (rep_cast _ _ _))]
  unfold fhatFun
  rw [map_natCast]

/-- The boundary function `\hat f : Ẑ → Ẑ` of a natural function `f`. -/
noncomputable def fhat {f : ℕ+ → ℕ+} (hf : IsNatural f) (μ : Zhat) : Zhat :=
  ⟨fhatFun f μ, fhatFun_mem hf μ⟩

theorem fhat_spec {f : ℕ+ → ℕ+} (hf : IsNatural f) (μ : Zhat) (m : ℕ+) (n : ℕ+)
    (hn : iota m ≤ n) (hμ : (((n : ℕ) : ZMod (perP m)) = μ.1 (perP m))) :
    (fhat hf μ).1 m = ((f n : ℕ) : ZMod m) :=
  fhatFun_spec hf μ m n hn hμ

/-- `\hat f(μ)` is the unique element of `Ẑ` with `\hat f(μ) ≡ f(n) (mod m)` for all
`n ≥ ι(m)` with `n ≡ μ (mod Π(m))`. -/
theorem exists_unique_fhat {f : ℕ+ → ℕ+} (hf : IsNatural f) (μ : Zhat) :
    ∃! ν : Zhat, ∀ m n : ℕ+, iota m ≤ n → (((n : ℕ) : ZMod (perP m)) = μ.1 (perP m)) →
      ν.1 m = ((f n : ℕ) : ZMod m) := by
  refine ⟨fhat hf μ, fun m n hn hμ => fhat_spec hf μ m n hn hμ, fun ν hν => Zhat.ext' fun m => ?_⟩
  have h1 := hν m (rep μ (perP m) (iota m)) (lt_rep _ _ _).le (rep_cast _ _ _)
  rw [h1]; rfl

/-- `\hat f` is continuous. -/
theorem fhat_continuous {f : ℕ+ → ℕ+} (hf : IsNatural f) : Continuous (fhat hf) := by
  refine continuous_induced_rng.2 (continuous_pi fun m => ?_)
  let G : ZMod (perP m) → ZMod m := fun z =>
    ((f ⟨z.val + (perP m : ℕ) * (iota m + 1), by have := (perP m).pos; positivity⟩ : ℕ) : ZMod m)
  have hc : Continuous (fun μ : Zhat => G (μ.1 (perP m))) :=
    (continuous_of_discreteTopology (f := G)).comp ((continuous_apply (perP m)).comp continuous_subtype_val)
  exact hc

lemma zhat_tendsto_iff {ι : Type*} {l : Filter ι} (u : ι → Zhat) (x : Zhat) :
    Tendsto u l (𝓝 x) ↔ ∀ m : ℕ+, ∀ᶠ i in l, (u i).1 m = x.1 m := by
  rw [tendsto_subtype_rng, tendsto_pi_nhds]
  simp only [nhds_discrete, tendsto_pure]

/-- `\hat f(μ) = lim f(n_i)` for every sequence `n_i → ∞` in `I` converging to `μ` in `Ẑ`. -/
theorem fhat_tendsto {f : ℕ+ → ℕ+} (hf : IsNatural f) (μ : Zhat) (n : ℕ → ℕ+)
    (hinf : Tendsto n atTop atTop) (hμ : Tendsto (fun i => ((n i : ℕ) : Zhat)) atTop (𝓝 μ)) :
    Tendsto (fun i => ((f (n i) : ℕ) : Zhat)) atTop (𝓝 (fhat hf μ)) := by
  rw [zhat_tendsto_iff] at hμ ⊢
  intro m
  have h1 : ∀ᶠ i in atTop, (⟨iota m + 1, by omega⟩ : ℕ+) ≤ n i := tendsto_atTop.mp hinf _
  filter_upwards [h1, hμ (perP m)] with i hi1 hi2
  simp only [Zhat.natCast_apply] at hi2 ⊢
  rw [fhat_spec hf μ m (n i) (by have : iota m + 1 ≤ (n i : ℕ) := hi1; omega) hi2]

/-- If `f` is constant, `\hat f` is that constant. -/
theorem fhat_const {f : ℕ+ → ℕ+} (hf : IsNatural f) {c : ℕ+} (hc : ∀ n, f n = c) (μ : Zhat) :
    fhat hf μ = ((c : ℕ) : Zhat) := by
  refine Zhat.ext' fun m => ?_
  rw [fhat_spec hf μ m (rep μ (perP m) (iota m)) (lt_rep _ _ _).le (rep_cast _ _ _), hc]
  simp

/-! ### Proposition 10.10 (`prop:bdry`) -/

section bdry

variable {f : ℕ+ → ℕ+} (hf : IsNatural f) (p : ℕ) [hp : Fact p.Prime]
include hf

/-- Proposition 10.10(a): `f(n) ≡ \hat f(\bar n) (mod p^n)` for `n ≥ ι(p)`. -/
theorem prop_bdry_a (n : ℕ+) (hn : iota p ≤ n) :
    (fhat hf ((n : ℕ) : Zhat)).1 (ppow p n) = ((f n : ℕ) : ZMod (ppow p n)) := by
  apply fhat_spec
  · show iota (p ^ (n : ℕ)) ≤ n
    rw [lem_index_b hp.out n.pos, max_eq_left hn]
  · simp

/-- Proposition 10.10(a), read in `ℤ_p`. -/
theorem prop_bdry_a_padic (n : ℕ+) (hn : iota p ≤ n) :
    (p : ℤ_[p]) ^ (n : ℕ) ∣ ((f n : ℕ) : ℤ_[p]) - pcomp p (fhat hf ((n : ℕ) : Zhat)) := by
  have : ((f n : ℕ) : ℤ_[p]) - pcomp p (fhat hf ((n : ℕ) : Zhat)) =
      pcomp p (((f n : ℕ) : Zhat) - fhat hf ((n : ℕ) : Zhat)) := by simp
  rw [this, pow_dvd_pcomp_iff]
  simp only [AddSubgroupClass.coe_sub, Pi.sub_apply, Zhat.natCast_apply]
  rw [prop_bdry_a hf p n hn, sub_self]

/-- Values of `\hat f(μ)` at `p` read off `f(n)` for `n ≥ ι(p)`, `n ≡ μ (mod Π(p))`. -/
lemma fhat_at_p (μ : Zhat) (n : ℕ+) (hn : iota p ≤ n)
    (hμ : (((n : ℕ) : ZMod (perP (pP p))) = μ.1 (perP (pP p)))) :
    (fhat hf μ).1 (pP p) = ((f n : ℕ) : ZMod p) :=
  fhat_spec hf μ (pP p) n hn hμ

/-- Proposition 10.10(b): `p` divides infinitely many values of `f` iff `p ∣ \hat f(μ)_p` for some `μ`. -/
theorem prop_bdry_b :
    {n : ℕ+ | p ∣ (f n : ℕ)}.Infinite ↔ ∃ μ : Zhat, (p : ℤ_[p]) ∣ pcomp p (fhat hf μ) := by
  simp only [dvd_pcomp_iff]
  constructor
  · intro hinf
    obtain ⟨n, hn, hgt⟩ := hinf.exists_gt ⟨iota p + 1, by omega⟩
    refine ⟨((n : ℕ) : Zhat), ?_⟩
    rw [fhat_at_p hf p _ n (by have : iota p + 1 < (n : ℕ) := hgt; omega) (by simp)]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hn
  · rintro ⟨μ, hμ⟩
    refine infinite_of_progression (S := {n : ℕ+ | p ∣ (f n : ℕ)}) (N := rep μ (perP (pP p)) (iota p))
      (T := period p) (period_pos hp.out.pos) (fun k => ?_)
    show p ∣ (f _ : ℕ)
    have hk : iota p ≤ (rep μ (perP (pP p)) (iota p) : ℕ) + k * period p :=
      (lt_rep _ _ _).le.trans (Nat.le_add_right _ _)
    have := fhat_at_p hf p μ ⟨(rep μ (perP (pP p)) (iota p) : ℕ) + k * period p,
      by have := (rep μ (perP (pP p)) (iota p)).pos; omega⟩ hk (by
      show (((rep μ (perP (pP p)) (iota p) : ℕ) + k * period p : ℕ) : ZMod (period p)) = _
      push_cast
      rw [ZMod.natCast_self, mul_zero, add_zero]
      exact rep_cast _ _ _)
    rw [hμ] at this
    exact (ZMod.natCast_eq_zero_iff _ _).mp this.symm

/-- Proposition 10.10(c): `v_p(f(n)) → ∞` iff `\hat f(μ)_p = 0` for every `μ`. -/
theorem prop_bdry_c :
    Tendsto (fun n => (f n : ℕ).factorization p) atTop atTop ↔ ∀ μ : Zhat, pcomp p (fhat hf μ) = 0 := by
  constructor
  · intro hv μ
    rw [pcomp_eq_iff]
    intro k
    rw [_root_.map_zero]
    set n := rep μ (perP (ppow p k)) (k + iota (p ^ k) + iota p)
    have hnT : k + iota (p ^ k) + iota p < (n : ℕ) := lt_rep _ _ _
    rw [fhat_spec hf μ (ppow p k) n (by show iota (p ^ k) ≤ (n : ℕ); omega) (rep_cast _ _ _)]
    have hg := cor_gap hf hp.out hv n (by omega)
    have : p ^ k ∣ (f n : ℕ) :=
      (hp.out.pow_dvd_iff_le_factorization (f n).ne_zero).mpr (by omega)
    exact (ZMod.natCast_eq_zero_iff _ _).mpr this
  · intro h
    have key : ∀ n : ℕ+, iota p ≤ n → (n : ℕ) ≤ (f n : ℕ).factorization p := by
      intro n hn
      have h1 := prop_bdry_a hf p n hn
      have h2 := (pow_dvd_pcomp_iff p (fhat hf ((n : ℕ) : Zhat)) n).mp (by rw [h ((n : ℕ) : Zhat)]; exact dvd_zero _)
      rw [h2] at h1
      have := (ZMod.natCast_eq_zero_iff _ _).mp h1.symm
      exact (hp.out.pow_dvd_iff_le_factorization (f n).ne_zero).mp this
    rw [tendsto_atTop]
    intro b
    filter_upwards [eventually_ge_atTop (⟨b + iota p + 1, by omega⟩ : ℕ+)] with n hn
    have hn' : b + iota p + 1 ≤ (n : ℕ) := hn
    have := key n (by omega)
    omega

end bdry

/-- Proposition 10.10(b), last assertion: a non-constant natural function is rigid iff `\hat f(μ)` is a
unit of `Ẑ` for every `μ`. -/
theorem prop_bdry_b_rigid {f : ℕ+ → ℕ+} (hf : IsNatural f) (hnc : ¬ ∃ c, ∀ n, f n = c) :
    IsRigid f ↔ ∀ μ : Zhat, IsUnit (fhat hf μ) := by
  constructor
  · rintro ⟨-, -, hfin⟩ μ
    rw [zhat_isUnit_iff]
    intro p hp h0
    haveI : Fact (p : ℕ).Prime := ⟨hp⟩
    have : (⟨p, p.pos⟩ : ℕ+) = pP p := rfl
    have hinf := (prop_bdry_b hf p).mpr ⟨μ, (dvd_pcomp_iff p _).mpr (by exact h0)⟩
    exact hinf (hfin p hp)
  · intro h
    refine ⟨hf, hnc, fun p hp => ?_⟩
    haveI : Fact p.Prime := ⟨hp⟩
    by_contra hinf
    obtain ⟨μ, hμ⟩ := (prop_bdry_b hf p).mp hinf
    rw [dvd_pcomp_iff] at hμ
    exact (zhat_isUnit_iff _).mp (h μ) (pP p) hp hμ

/-! ### Proposition 10.11 (`prop:Kbdry`) -/

/-- The congruences of Proposition 10.11(a) for `Φ_r(x^H, y^H)` with `r^k ∣ H` and `H ≥ k + 1`. -/
theorem phi_pow_mod {r : ℕ} (hr : r.Prime) {x y H k : ℕ} (hcop : Nat.Coprime x y)
    (hH : r ^ k ∣ H) (hHk : k + 1 ≤ H) :
    (r ∣ Phi r (x ^ H) (y ^ H) → Phi r (x ^ H) (y ^ H) ≡ r [MOD r ^ (k + 1)]) ∧
    (¬ r ∣ Phi r (x ^ H) (y ^ H) → Phi r (x ^ H) (y ^ H) ≡ 1 [MOD r ^ (k + 1)]) := by
  set R := r ^ (k + 1) with hR
  have hr2 := hr.two_le
  have hR0 : (R : ZMod R) = 0 := ZMod.natCast_self R
  -- facts A and B
  have factA : ∀ z : ℕ, r ∣ z → ((z ^ H : ℕ) : ZMod R) = 0 := by
    intro z hz
    rw [ZMod.natCast_eq_zero_iff]
    exact (pow_dvd_pow r hHk).trans (pow_dvd_pow_of_dvd hz H)
  have factB : ∀ z : ℕ, ¬ r ∣ z → ((z ^ H : ℕ) : ZMod R) ^ (r - 1) = 1 := by
    intro z hz
    have hcopR : Nat.Coprime z R := Nat.Coprime.pow_right _ ((Nat.coprime_comm).mp
      ((Nat.Prime.coprime_iff_not_dvd hr).mpr hz))
    have htot : R.totient = r ^ k * (r - 1) := by
      rw [hR, Nat.totient_prime_pow hr (by omega), Nat.add_sub_cancel]
    obtain ⟨c, hc⟩ := hH
    have he : H * (r - 1) = R.totient * c := by rw [htot, hc]; ring
    have := (Nat.ModEq.pow_totient hcopR).pow c
    rw [one_pow, ← pow_mul, ← he] at this
    rw [← natCast_eq_iff_modEq] at this
    push_cast at this ⊢
    rw [← pow_mul]; exact this
  set a := x ^ H
  set b := y ^ H
  have hPhi : ((Phi r a b : ℕ) : ZMod R) = ∑ i ∈ Finset.range r, (a : ZMod R) ^ i * (b : ZMod R) ^ (r - 1 - i) :=
    Phi_cast r a b
  have hdvd := r_dvd_Phi_iff hr a b
  have hxy : ¬ (r ∣ x ∧ r ∣ y) := fun ⟨h1, h2⟩ =>
    hr.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hcop h1 h2)
  have hdx : r ∣ a ↔ r ∣ x := ⟨fun h => hr.dvd_of_dvd_pow h, fun h => dvd_pow h (by omega)⟩
  have hdy : r ∣ b ↔ r ∣ y := ⟨fun h => hr.dvd_of_dvd_pow h, fun h => dvd_pow h (by omega)⟩
  -- the case where `a ≢ b (mod r)`: `F ≡ 1`
  suffices hmain : (a ≡ b [MOD r] → (Phi r a b : ZMod R) = r) ∧
      (¬ a ≡ b [MOD r] → (Phi r a b : ZMod R) = 1) by
    constructor
    · intro h; rw [← natCast_eq_iff_modEq]; exact hmain.1 (hdvd.mp h)
    · intro h; rw [← natCast_eq_iff_modEq, Nat.cast_one]; exact hmain.2 (fun h' => h (hdvd.mpr h'))
  by_cases hx : r ∣ x
  · have hy : ¬ r ∣ y := fun hy => hxy ⟨hx, hy⟩
    have hA : (a : ZMod R) = 0 := factA x hx
    have hB : (b : ZMod R) ^ (r - 1) = 1 := factB y hy
    have hab : ¬ a ≡ b [MOD r] := by
      intro h
      exact hy (hdy.mp ((Nat.modEq_zero_iff_dvd.mpr (hdx.mpr hx)).symm.trans h |>.symm |>
        Nat.modEq_zero_iff_dvd.mp))
    refine ⟨fun h => absurd h hab, fun _ => ?_⟩
    rw [hPhi, Finset.sum_eq_single 0]
    · simp [hA, hB]
    · intro i _ hi; rw [hA, zero_pow hi, zero_mul]
    · intro h; exact absurd (Finset.mem_range.mpr hr.pos) h
  by_cases hy : r ∣ y
  · have hA : (a : ZMod R) ^ (r - 1) = 1 := factB x hx
    have hB : (b : ZMod R) = 0 := factA y hy
    have hab : ¬ a ≡ b [MOD r] := by
      intro h
      exact hx (hdx.mp ((Nat.modEq_zero_iff_dvd.mpr (hdy.mpr hy)).symm.trans h.symm |>.symm |>
        Nat.modEq_zero_iff_dvd.mp))
    refine ⟨fun h => absurd h hab, fun _ => ?_⟩
    rw [hPhi, Finset.sum_eq_single (r - 1)]
    · simp [hA, hB]
    · intro i hi hne
      have : 0 < r - 1 - i := by have := Finset.mem_range.mp hi; omega
      rw [hB, zero_pow this.ne', mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  -- neither `a` nor `b` divisible by `r`
  have hA : (a : ZMod R) ^ (r - 1) = 1 := factB x hx
  have hB : (b : ZMod R) ^ (r - 1) = 1 := factB y hy
  set A : ZMod R := (a : ZMod R)
  set B : ZMod R := (b : ZMod R)
  have hAr : A ^ r = A := by
    rw [show r = r - 1 + 1 by omega, pow_succ, hA, one_mul]
  have hBr : B ^ r = B := by
    rw [show r = r - 1 + 1 by omega, pow_succ, hB, one_mul]
  have hgeom : (∑ i ∈ Finset.range r, A ^ i * B ^ (r - 1 - i)) * (A - B) = A - B := by
    rw [geom_sum₂_mul, hAr, hBr]
  constructor
  · intro hab
    -- `a ≡ b (mod r^{k+1})`: the kernel of reduction modulo `r` has order `r^k`, prime to `r - 1`
    set B' : ZMod R := B ^ (r - 2)
    have hBB' : B * B' = 1 := by
      rw [← pow_succ', show r - 2 + 1 = r - 1 by omega, hB]
    set z := A * B'
    have hz1 : (r : ZMod R) ∣ z - 1 := by
      have : z - 1 = (A - B) * B' := by linear_combination hBB'
      rw [this]
      apply Dvd.dvd.mul_right
      have := (Nat.modEq_iff_dvd.mp hab.symm)
      have h' : ((r : ℤ) : ZMod R) ∣ (((a : ℤ) - b : ℤ) : ZMod R) := map_dvd (Int.castRingHom _) this
      simpa [A, B] using h'
    have hzr : z ^ (r ^ k) = 1 := by
      have := dvd_sub_pow_of_dvd_sub hz1 k
      rw [one_pow, ← Nat.cast_pow, ← hR, hR0, zero_dvd_iff, sub_eq_zero] at this
      exact this
    have hB'r : B' ^ (r - 1) = 1 := by
      have : (B * B') ^ (r - 1) = 1 := by rw [hBB', one_pow]
      rwa [mul_pow, hB, one_mul] at this
    have hzr1 : z ^ (r - 1) = 1 := by rw [mul_pow, hA, hB'r, one_mul]
    have hz : z = 1 := by
      have := (pow_gcd_eq_one (a := z)).mpr ⟨hzr, hzr1⟩
      have hg : Nat.gcd (r ^ k) (r - 1) = 1 :=
        Nat.Coprime.pow_left _ ((Nat.coprime_self_sub_right hr.one_le).mpr (Nat.coprime_one_right _))
      rwa [hg, pow_one] at this
    have hAB : A = B := by
      calc A = A * (B' * B) := by rw [mul_comm B' B, hBB', mul_one]
        _ = z * B := by ring
        _ = B := by rw [hz, one_mul]
    rw [hPhi]
    show ∑ i ∈ Finset.range r, A ^ i * B ^ (r - 1 - i) = (r : ZMod R)
    rw [hAB]
    have : ∀ i ∈ Finset.range r, B ^ i * B ^ (r - 1 - i) = 1 := by
      intro i hi; rw [← pow_add, show i + (r - 1 - i) = r - 1 by
        have := Finset.mem_range.mp hi; omega, hB]
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · intro hab
    -- `A - B` is a unit
    have hcop : IsCoprime ((a : ℤ) - b) (R : ℤ) := by
      rw [hR]; push_cast
      apply IsCoprime.pow_right
      rw [Int.isCoprime_iff_gcd_eq_one]
      have hnd : ¬ (r : ℤ) ∣ (a : ℤ) - b := by
        intro h; exact hab (Nat.modEq_iff_dvd.mpr (dvd_sub_comm.mp h))
      have : Nat.Coprime ((a : ℤ) - b).natAbs r := by
        rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hr]
        intro h; exact hnd (Int.natCast_dvd.mpr h)
      simpa [Int.gcd] using this
    obtain ⟨u, v, huv⟩ := hcop
    have hu : (u : ZMod R) * (A - B) = 1 := by
      have := congrArg (Int.cast : ℤ → ZMod R) huv
      push_cast at this
      rw [hR0, mul_zero, add_zero] at this
      exact this
    rw [hPhi]
    calc (∑ i ∈ Finset.range r, A ^ i * B ^ (r - 1 - i))
        = (∑ i ∈ Finset.range r, A ^ i * B ^ (r - 1 - i)) * ((A - B) * u) := by
          rw [mul_comm (A - B), hu, mul_one]
      _ = (A - B) * u := by rw [← mul_assoc, hgeom]
      _ = 1 := by rw [mul_comm, hu]

section Kbdry

variable {r : ℕ} (hr : r.Prime) {X Y h : ℕ+ → ℕ+} (hX : IsNatural X) (hY : IsNatural Y)
  (hh : IsNatural h) (hcop : ∀ n, Nat.Coprime (X n) (Y n))
  (hv : Tendsto (fun n => (h n : ℕ).factorization r) atTop atTop)

include hr hh hcop hv in
/-- Proposition 10.11(a): for `n ≥ ι(r)`, `F(n) ≡ r (mod r^{n+1})` if `r ∣ F(n)` and
`F(n) ≡ 1 (mod r^{n+1})` otherwise. -/
theorem prop_Kbdry_a (n : ℕ+) (hn : iota r ≤ n) :
    (r ∣ phiFn r X Y h n → phiFn r X Y h n ≡ r [MOD r ^ ((n : ℕ) + 1)]) ∧
    (¬ r ∣ phiFn r X Y h n → phiFn r X Y h n ≡ 1 [MOD r ^ ((n : ℕ) + 1)]) := by
  have hg := cor_gap hh hr hv n hn
  have hH : r ^ (n : ℕ) ∣ (h n : ℕ) := (hr.pow_dvd_iff_le_factorization (h n).ne_zero).mpr hg
  have hHk : (n : ℕ) + 1 ≤ (h n : ℕ) := by
    have h1 := Nat.le_of_dvd (h n).pos hH
    have h2 : (n : ℕ) < 2 ^ (n : ℕ) := Nat.lt_two_pow_self
    have h3 : 2 ^ (n : ℕ) ≤ r ^ (n : ℕ) := Nat.pow_le_pow_left hr.two_le _
    omega
  exact phi_pow_mod hr (hcop n) hH hHk

include hr hX hY hh in
/-- The function `F = Φ_r(X^h, Y^h)` as a natural function (the extra hypotheses of Theorem 5.1
are carried along so that `\hat F` below is attached to them). -/
lemma phiF_isNatural (_hcop : ∀ n, Nat.Coprime (X n) (Y n))
    (_hv : Tendsto (fun n => (h n : ℕ).factorization r) atTop atTop) :
    IsNatural (pf (phiFn r X Y h)) :=
  (phiFn_isNatFn hr.pos hX hY hh).isNatural_pf

include hr in
lemma phiF_val (n : ℕ+) : (pf (phiFn r X Y h) n : ℕ) = phiFn r X Y h n :=
  pf_val (phiFn_pos hr.pos X Y h) n

include hr hX hY hh hcop hv

/-- Proposition 10.11(b), first assertion: `\hat F(μ)_p` is a unit of `ℤ_p` for every prime `p ≠ r`. -/
theorem prop_Kbdry_b_unit (μ : Zhat) (p : ℕ) [hp : Fact p.Prime] (hpr : p ≠ r) :
    IsUnit (pcomp p (fhat (phiF_isNatural hr hX hY hh hcop hv) μ)) := by
  rw [isUnit_pcomp_iff]
  set n := rep μ (perP (pP p)) (iota p + iota r)
  have hn : iota p + iota r < (n : ℕ) := lt_rep μ (perP (pP p)) (iota p + iota r)
  rw [fhat_spec _ μ (pP p) n (show iota p ≤ (n : ℕ) by omega) (rep_cast _ _ _), phiF_val hr]
  intro h0
  have hpF : p ∣ phiFn r X Y h n := (ZMod.natCast_eq_zero_iff _ _).mp h0
  have hg := cor_gap hh hr hv n (by omega)
  have h1 := prime_dvd_Phi hr (hcop n) (h n).pos hp.out hpr hpF
  -- `v_r(p - 1) ≤ ι(p) ≤ n ≤ v_r(h(n))`
  have h2 : (p - 1).factorization r ≤ iota p := by
    have := le_iota hp.out.pos 1 r
    rwa [lamIt_succ, lamIt_zero, carmichael_prime hp.out] at this
  have h3 : r ^ ((h n : ℕ).factorization r + 1) ∣ p - 1 :=
    (Nat.modEq_iff_dvd' hp.out.one_le).mp h1.symm
  have h4 := (hr.pow_dvd_iff_le_factorization (by have := hp.out.two_le; omega)).mp h3
  omega

/-- Proposition 10.11(b), second assertion: `\hat F(μ)_r ∈ {1, r}`, and `\hat F(μ)_r = r` iff `r ∣ F(n)` for
every `n ≥ ι(r)` with `n ≡ μ (mod Π(r))`. -/
theorem prop_Kbdry_b_r (μ : Zhat) [Fact r.Prime] :
    (pcomp r (fhat (phiF_isNatural hr hX hY hh hcop hv) μ) = 1 ∨
      pcomp r (fhat (phiF_isNatural hr hX hY hh hcop hv) μ) = r) ∧
    (pcomp r (fhat (phiF_isNatural hr hX hY hh hcop hv) μ) = r ↔
      ∀ n : ℕ+, iota r ≤ n → (((n : ℕ) : ZMod (perP (pP r))) = μ.1 (perP (pP r))) →
        r ∣ phiFn r X Y h n) := by
  set hF := phiF_isNatural hr hX hY hh hcop hv
  -- `c = r` if `r ∣ \hat F(μ)` at `r`, `c = 1` otherwise
  have hat : ∀ n : ℕ+, iota r ≤ n → (((n : ℕ) : ZMod (perP (pP r))) = μ.1 (perP (pP r))) →
      ((fhat hF μ).1 (pP r) = 0 ↔ r ∣ phiFn r X Y h n) := by
    intro n hn hμ
    rw [fhat_spec hF μ (pP r) n hn hμ, phiF_val hr]
    exact ZMod.natCast_eq_zero_iff _ _
  -- for every `k`, the component at `r^k` is `c`
  have hk : ∀ k : ℕ, (fhat hF μ).1 (ppow r k) =
      if (fhat hF μ).1 (pP r) = 0 then (r : ZMod (ppow r k)) else 1 := by
    intro k
    set n := rep μ (perP (ppow r k)) (k + iota (r ^ k) + iota r)
    have hn : k + iota (r ^ k) + iota r < (n : ℕ) := lt_rep μ (perP (ppow r k)) (k + iota (r ^ k) + iota r)
    have hμk : (((n : ℕ) : ZMod (perP (ppow r k)))) = μ.1 (perP (ppow r k)) := rep_cast _ _ _
    have hdk : ((pP r : ℕ+) : ℕ) ∣ ((ppow r k : ℕ+) : ℕ) ∨ k = 0 := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · exact Or.inr h0
      · exact Or.inl (dvd_pow_self r h0.ne')
    rw [fhat_spec hF μ (ppow r k) n (show iota (r ^ k) ≤ (n : ℕ) by omega) hμk,
      phiF_val hr]
    rcases hdk with hdk | rfl
    · have hμr := cast_period_of_dvd μ hdk _ hμk
      have hiff := hat n (by omega) hμr
      obtain ⟨h1, h2⟩ := prop_Kbdry_a hr hh hcop hv n (by omega)
      have hkn : r ^ k ∣ r ^ ((n : ℕ) + 1) := pow_dvd_pow r (by omega)
      by_cases hd : (fhat hF μ).1 (pP r) = 0
      · rw [if_pos hd]; exact natCast_eq_iff_modEq.mpr ((h1 (hiff.mp hd)).of_dvd hkn)
      · rw [if_neg hd]
        have := (h2 (fun h' => hd (hiff.mpr h'))).of_dvd hkn
        rw [show ((phiFn r X Y h n : ℕ) : ZMod (ppow r k)) = ((1 : ℕ) : ZMod (ppow r k)) from
          natCast_eq_iff_modEq.mpr this, Nat.cast_one]
    · haveI : Subsingleton (ZMod ((ppow r 0 : ℕ+) : ℕ)) := ZMod.subsingleton_iff.mpr (by simp)
      split_ifs <;> exact Subsingleton.elim _ _
  have hr1 : (r : ℤ_[r]) ≠ 1 := by exact_mod_cast hr.one_lt.ne'
  have hval : pcomp r (fhat hF μ) = if (fhat hF μ).1 (pP r) = 0 then (r : ℤ_[r]) else 1 := by
    rw [pcomp_eq_iff]
    intro k
    rw [hk k]
    split_ifs <;> simp <;> rfl
  -- `n₀`: one admissible `n`
  set n₀ := rep μ (perP (pP r)) (iota r)
  have hn₀ : iota r < (n₀ : ℕ) := lt_rep μ (perP (pP r)) (iota r)
  refine ⟨?_, ?_⟩
  · rw [hval]; split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  · rw [hval]
    constructor
    · intro hc n hn hμ
      split_ifs at hc with hd
      · exact (hat n hn hμ).mp hd
      · exact absurd hc.symm hr1
    · intro hall
      have hd := (hat n₀ hn₀.le (rep_cast _ _ _)).mpr (hall n₀ hn₀.le (rep_cast _ _ _))
      rw [if_pos hd]

/-- Proposition 10.11, last assertion: if `F` is non-constant, `F` is rigid iff `\hat F(μ)_r = 1` for every
`μ`. -/
theorem prop_Kbdry_rigid [Fact r.Prime] (hnc : ¬ ∃ c, ∀ n, pf (phiFn r X Y h) n = c) :
    IsRigid (pf (phiFn r X Y h)) ↔
      ∀ μ : Zhat, pcomp r (fhat (phiF_isNatural hr hX hY hh hcop hv) μ) = 1 := by
  set hF := phiF_isNatural hr hX hY hh hcop hv
  have hr1 : (r : ℤ_[r]) ≠ 1 := by exact_mod_cast hr.one_lt.ne'
  rw [prop_bdry_b_rigid hF hnc]
  constructor
  · intro hu μ
    rcases (prop_Kbdry_b_r hr hX hY hh hcop hv μ).1 with h1 | h1
    · exact h1
    · exfalso
      have := (zhat_isUnit_iff _).mp (hu μ) (pP r) hr
      rw [← isUnit_pcomp_iff, h1] at this
      rw [PadicInt.isUnit_iff, PadicInt.norm_p] at this
      have := hr.one_lt
      have : (r : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hr.one_lt)
      linarith
  · intro h1 μ
    rw [zhat_isUnit_iff]
    intro p hp
    haveI : Fact (p : ℕ).Prime := ⟨hp⟩
    have hpe : p = pP (p : ℕ) := rfl
    rw [hpe, ← isUnit_pcomp_iff]
    by_cases hpr : (p : ℕ) = r
    · subst hpr
      rw [h1 μ]; exact isUnit_one
    · exact prop_Kbdry_b_unit hr hX hY hh hcop hv μ p hpr

end Kbdry

end SPrimes

#print axioms SPrimes.exists_unique_fhat
#print axioms SPrimes.fhat_continuous
#print axioms SPrimes.fhat_tendsto
#print axioms SPrimes.fhat_const
#print axioms SPrimes.zhat_isUnit_iff
#print axioms SPrimes.prop_bdry_a
#print axioms SPrimes.prop_bdry_a_padic
#print axioms SPrimes.prop_bdry_b
#print axioms SPrimes.prop_bdry_b_rigid
#print axioms SPrimes.prop_bdry_c
#print axioms SPrimes.prop_Kbdry_a
#print axioms SPrimes.prop_Kbdry_b_unit
#print axioms SPrimes.prop_Kbdry_b_r
#print axioms SPrimes.prop_Kbdry_rigid
