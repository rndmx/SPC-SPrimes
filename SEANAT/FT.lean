import SEANAT.Schanuel
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib

/-!
# FT: the tower `y_0 = r^N`, `y_(j+1) = r^(y_j)` (Theorem 14.12 of the paper)
-/

namespace SEANAT

noncomputable section

/-- `y_0 = r^N`, `y_(j+1) = r^(y_j)`. -/
def ytow (N : ℕ) (r : ℝ) : ℕ → ℝ
  | 0 => r ^ N
  | j + 1 => r ^ ytow N r j

/-- `S_j = span_ℚ(1, y_0, ..., y_j)`. -/
def Sj (N : ℕ) (r : ℝ) (j : ℕ) : Submodule ℚ ℝ :=
  Submodule.span ℚ (insert 1 (ytow N r '' Set.Iic j))

/-- `j ≥ 1` is dependent if `y_j ∈ S_(j-1)`. -/
def Dependent (N : ℕ) (r : ℝ) (j : ℕ) : Prop := 1 ≤ j ∧ ytow N r j ∈ Sj N r (j - 1)

namespace FTaux

/-! ### Relative algebraic closures and transcendence degree -/

/-- The elements of `ℝ` algebraic over `ℚ(B)`. -/
def AC (B : Set ℝ) : IntermediateField ℚ ℝ :=
  (algebraicClosure (IntermediateField.adjoin ℚ B) ℝ).restrictScalars ℚ

theorem mem_AC {B : Set ℝ} {x : ℝ} : x ∈ AC B ↔ IsAlgebraic (IntermediateField.adjoin ℚ B) x := by
  rw [AC, IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]

theorem subset_AC (B : Set ℝ) : B ⊆ AC B := fun x hx => by
  show x ∈ AC B
  rw [mem_AC]
  exact isAlgebraic_algebraMap (R := IntermediateField.adjoin ℚ B)
    (⟨x, IntermediateField.subset_adjoin ℚ B hx⟩)

theorem mem_AC_of_isAlgebraic (B : Set ℝ) {x : ℝ} (hx : IsAlgebraic ℚ x) : x ∈ AC B := by
  rw [mem_AC]; exact hx.tower_top _

theorem trdeg_AC_le (B : Set ℝ) : Algebra.trdeg ℚ (AC B) ≤ Cardinal.mk B := by
  set K := AC B
  let s : Set K := K.val ⁻¹' B
  have himg : (K.val : K →ₐ[ℚ] ℝ) '' s = B := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx; exact ⟨⟨x, subset_AC B hx⟩, hx, rfl⟩
  haveI : Algebra.IsAlgebraic (Algebra.adjoin ℚ s) K := ⟨fun x => by
    have h1 : IsAlgebraic (Algebra.adjoin ℚ B) (x : ℝ) :=
      IntermediateField.isAlgebraic_adjoin_iff.mp (mem_AC.mp x.2)
    rw [← himg, Algebra.adjoin_image] at h1
    let e := (Algebra.adjoin ℚ s).equivMapOfInjective (K.val : K →ₐ[ℚ] ℝ) Subtype.val_injective
    exact (isAlgebraic_ringHom_iff_of_comp_eq e (K.val : K →ₐ[ℚ] ℝ) Subtype.val_injective
      (by ext; rfl)).mp h1⟩
  obtain ⟨t, hts, hb⟩ := exists_isTranscendenceBasis_subset (R := ℚ) s
  have h2 := hb.lift_cardinalMk_eq_trdeg
  rw [Cardinal.lift_id, Cardinal.lift_id] at h2
  rw [← h2]
  calc Cardinal.mk t ≤ Cardinal.mk s := Cardinal.mk_le_mk_of_subset hts
    _ ≤ Cardinal.mk B := by
      rw [← himg]; exact (Cardinal.mk_image_eq Subtype.val_injective).ge

theorem trdeg_mono {E F : IntermediateField ℚ ℝ} (h : E ≤ F) :
    Algebra.trdeg ℚ E ≤ Algebra.trdeg ℚ F := by
  have := lift_trdeg_le_of_injective (R := ℚ) (IntermediateField.inclusion h)
    (IntermediateField.inclusion h).injective
  rw [Cardinal.lift_id, Cardinal.lift_id] at this
  convert this using 1 <;> congr 1

/-- SC count for a finite set of reals. -/
theorem sc_span (hSC : SchanuelConjecture) (s : Set ℝ) (hs : s.Finite) (K : IntermediateField ℚ ℝ)
    (h : ∀ z ∈ s, z ∈ K ∧ Real.exp z ∈ K) :
    Module.rank ℚ (Submodule.span ℚ s) ≤ Algebra.trdeg ℚ K := by
  classical
  obtain ⟨b, hbS, hspan, hli⟩ := exists_linearIndependent ℚ s
  have hbfin : b.Finite := hs.subset hbS
  have hrank : Module.rank ℚ (Submodule.span ℚ s) = Cardinal.mk b := by
    rw [← hspan]; exact rank_span_set hli
  haveI := hbfin.fintype
  let e : Fin (Fintype.card b) ≃ b := (Fintype.equivFin b).symm
  let z : Fin (Fintype.card b) → ℝ := fun i => (e i : ℝ)
  have hz : LinearIndependent ℚ z := hli.comp e e.injective
  have h1 := hSC.real _ z hz
  rw [hrank, Cardinal.mk_fintype]
  refine h1.trans (trdeg_mono ?_)
  rw [IntermediateField.adjoin_le_iff]
  rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · exact (h _ (hbS (e i).2)).1
  · exact (h _ (hbS (e i).2)).2

theorem rpow_rat_mem_AC {B : Set ℝ} {x : ℝ} (hx0 : 0 < x) (hx : x ∈ AC B) (q : ℚ) :
    x ^ (q : ℝ) ∈ AC B := by
  have h1 : (x ^ (q : ℝ)) ^ q.den = x ^ q.num := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, ← Real.rpow_intCast]
    congr 1
    have := Rat.mul_den_eq_num q
    exact_mod_cast this
  have h2 : (x ^ (q : ℝ)) ^ q.den ∈ AC B := by
    rw [h1]; exact zpow_mem hx _
  rw [mem_AC] at h2 ⊢
  exact h2.of_pow q.den_pos

/-- `(a/b)^(a/b)` is irrational for a non-integer rational `a/b > 1` (sc-common-core 4.2, step 7). -/
theorem rat_rpow_self_not_rat (q : ℚ) (hq1 : 1 < q) (hqn : ∀ n : ℕ, (q : ℝ) ≠ n) (s : ℚ)
    (hs : (q : ℝ) ^ (q : ℝ) = s) : False := by
  have hnum : 0 < q.num := Rat.num_pos.mpr (by linarith)
  obtain ⟨a, ha⟩ : ∃ a : ℕ, q.num = a := ⟨q.num.toNat, (Int.toNat_of_nonneg hnum.le).symm⟩
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show (0:ℚ) < q by linarith)
  have key : (s ^ q.den : ℚ) = q ^ a := by
    have : ((s : ℝ)) ^ q.den = (q : ℝ) ^ a := by
      rw [← hs, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le, ← Real.rpow_natCast (q : ℝ) a]
      congr 1
      have := Rat.mul_den_eq_num q
      rw [ha] at this
      exact_mod_cast this
    exact_mod_cast this
  have hden : s.den ^ q.den = q.den ^ a := by
    have := congrArg Rat.den key
    rwa [Rat.den_pow, Rat.den_pow] at this
  have hb1 : q.den ≠ 1 := by
    intro h1
    apply hqn a
    have : q = (q.num : ℚ) := (Rat.den_eq_one_iff q).mp h1 |>.symm
    rw [this, ha]; push_cast; rfl
  have hcop : Nat.Coprime q.den a := by
    have := q.reduced
    rw [ha] at this
    simpa using this.symm
  set b := q.den with hb
  have hb0 : b ≠ 0 := q.den_nz
  set l := b.minFac
  have hl : l.Prime := Nat.minFac_prime hb1
  have hlb : l ∣ b := Nat.minFac_dvd b
  have hfac := congrArg (fun n => n.factorization l) hden
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hfac
  have hdvd : b ∣ b.factorization l := by
    have : b ∣ a * b.factorization l := ⟨_, hfac.symm⟩
    exact hcop.dvd_of_dvd_mul_left this
  have hpos : 0 < b.factorization l := hl.factorization_pos_of_dvd hb0 hlb
  have hge : b ≤ b.factorization l := Nat.le_of_dvd hpos hdvd
  have h1 : l ^ b.factorization l ≤ b :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hb0) (Nat.ordProj_dvd b l)
  have h2 : 2 ^ b ≤ l ^ b.factorization l :=
    (Nat.pow_le_pow_left hl.two_le b).trans (Nat.pow_le_pow_right hl.pos hge)
  have h3 : b < 2 ^ b := Nat.lt_two_pow_self
  omega

/-! ### The tower and the spaces `S_j` -/

variable {N : ℕ} {r : ℝ}

theorem ytow_pos (hr : 0 < r) : ∀ j, 0 < ytow N r j
  | 0 => pow_pos hr N
  | _ + 1 => Real.rpow_pos_of_pos hr _

theorem ytow_succ (j : ℕ) : ytow N r (j + 1) = r ^ ytow N r j := rfl

theorem exp_log_mul (hr : 0 < r) (j : ℕ) :
    Real.exp (Real.log r * ytow N r j) = ytow N r (j + 1) := by
  rw [ytow_succ, Real.rpow_def_of_pos hr]

theorem one_mem_Sj (j : ℕ) : (1 : ℝ) ∈ Sj N r j := Submodule.subset_span (Set.mem_insert _ _)

theorem ytow_mem_Sj {i j : ℕ} (h : i ≤ j) : ytow N r i ∈ Sj N r j :=
  Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, h, rfl⟩)

theorem Sj_mono {i j : ℕ} (h : i ≤ j) : Sj N r i ≤ Sj N r j :=
  Submodule.span_mono (Set.insert_subset_insert (Set.image_mono (Set.Iic_subset_Iic.2 h)))

theorem Sj_set_finite (j : ℕ) : (insert 1 (ytow N r '' Set.Iic j)).Finite :=
  ((Set.finite_Iic j).image _).insert 1

instance (j : ℕ) : FiniteDimensional ℚ (Sj N r j) :=
  FiniteDimensional.span_of_finite ℚ (Sj_set_finite j)

theorem finrank_step (j : ℕ) :
    Module.finrank ℚ (Sj N r j) ≤ Module.finrank ℚ (Sj N r (j + 1)) :=
  Submodule.finrank_mono (Sj_mono (Nat.le_succ j))

theorem finrank_step_strict {j : ℕ} (h : ytow N r (j + 1) ∉ Sj N r j) :
    Module.finrank ℚ (Sj N r j) < Module.finrank ℚ (Sj N r (j + 1)) :=
  Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (Sj_mono (Nat.le_succ j))
    (fun e => h (e ▸ ytow_mem_Sj le_rfl)))

theorem finrank_S0_pos : 1 ≤ Module.finrank ℚ (Sj N r 0) := by
  have hT : Submodule.span ℚ {(1 : ℝ)} ≤ Sj N r 0 := by
    rw [Submodule.span_le, Set.singleton_subset_iff]; exact one_mem_Sj 0
  have := Submodule.finrank_mono hT
  rwa [finrank_span_singleton one_ne_zero] at this

theorem finrank_S0_two (h : ∀ q : ℚ, ytow N r 0 ≠ q) : 2 ≤ Module.finrank ℚ (Sj N r 0) := by
  have hT : Submodule.span ℚ {(1 : ℝ)} ≤ Sj N r 0 := by
    rw [Submodule.span_le, Set.singleton_subset_iff]; exact one_mem_Sj 0
  have hne : Submodule.span ℚ {(1 : ℝ)} ≠ Sj N r 0 := by
    intro e
    have h0 : ytow N r 0 ∈ Submodule.span ℚ {(1 : ℝ)} := e ▸ ytow_mem_Sj le_rfl
    obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp h0
    exact h q (by rw [← hq, Rat.smul_def, mul_one])
  have := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hT hne)
  rw [finrank_span_singleton one_ne_zero] at this
  omega

theorem dep_succ_iff (j : ℕ) : Dependent N r (j + 1) ↔ ytow N r (j + 1) ∈ Sj N r j := by
  simp [Dependent]

theorem finrank_count_A : ∀ j : ℕ, (∀ i, 1 ≤ i → i ≤ j → ¬ Dependent N r i) →
    Module.finrank ℚ (Sj N r 0) + j ≤ Module.finrank ℚ (Sj N r j)
  | 0, _ => le_rfl
  | j + 1, h => by
    have ih := finrank_count_A j (fun i h1 h2 => h i h1 (by omega))
    have := finrank_step_strict (N := N) (r := r) (j := j)
      (fun hm => h (j + 1) (by omega) le_rfl ((dep_succ_iff j).2 hm))
    omega

theorem finrank_count_B (k : ℕ) : ∀ j : ℕ, (∀ i, 1 ≤ i → i ≤ j → i ≠ k → ¬ Dependent N r i) →
    Module.finrank ℚ (Sj N r 0) + j ≤ Module.finrank ℚ (Sj N r j) + 1
  | 0, _ => by omega
  | j + 1, h => by
    by_cases hk : j + 1 = k
    · have := finrank_count_A (N := N) (r := r) j
        (fun i h1 h2 => h i h1 (by omega) (by omega))
      have := finrank_step (N := N) (r := r) j
      omega
    · have ih := finrank_count_B k j (fun i h1 h2 => h i h1 (by omega))
      have := finrank_step_strict (N := N) (r := r) (j := j)
        (fun hm => h (j + 1) (by omega) le_rfl hk ((dep_succ_iff j).2 hm))
      omega

theorem Sj_le {m : ℕ} (K : IntermediateField ℚ ℝ) (h : ∀ i ≤ m, ytow N r i ∈ K) :
    ∀ v ∈ Sj N r m, v ∈ K := by
  intro v hv
  have : Sj N r m ≤ Subalgebra.toSubmodule K.toSubalgebra := by
    rw [Sj, Submodule.span_le]
    rintro x (rfl | ⟨i, hi, rfl⟩)
    · exact K.one_mem
    · exact h i hi
  exact this hv

theorem rpow_Sj_mem {B : Set ℝ} {m : ℕ} (hr0 : 0 < r) (hrK : r ∈ AC B)
    (hy : ∀ i ≤ m, ytow N r (i + 1) ∈ AC B) : ∀ v ∈ Sj N r m, r ^ v ∈ AC B := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    rcases hx with rfl | ⟨i, hi, rfl⟩
    · rw [Real.rpow_one]; exact hrK
    · exact hy i hi
  | zero => rw [Real.rpow_zero]; exact one_mem _
  | add x y _ _ hx hy => rw [Real.rpow_add hr0]; exact mul_mem hx hy
  | smul q x _ hx =>
    rw [Rat.smul_def, mul_comm, Real.rpow_mul hr0.le]
    exact rpow_rat_mem_AC (Real.rpow_pos_of_pos hr0 _) hx q

/-- The SC count applied to `ln r · S_m`. -/
theorem sc_Sj (hSC : SchanuelConjecture) (hr : 1 < r) (B : Finset ℝ) (m : ℕ)
    (hlog : Real.log r ∈ AC B) (hrB : r ∈ AC B) (hy : ∀ i ≤ m + 1, ytow N r i ∈ AC B) :
    Module.finrank ℚ (Sj N r m) ≤ B.card := by
  have hr0 : 0 < r := by linarith
  have hlog0 : Real.log r ≠ 0 := (Real.log_pos hr).ne'
  let f : ℝ →ₗ[ℚ] ℝ := LinearMap.mulLeft ℚ (Real.log r)
  have hf : Function.Injective f := fun a b hab => mul_left_cancel₀ hlog0 hab
  have h1 := sc_span hSC (f '' (insert 1 (ytow N r '' Set.Iic m))) ((Sj_set_finite m).image _)
    (AC B) (by
    rintro z ⟨v, hv, rfl⟩
    show Real.log r * v ∈ AC B ∧ Real.exp (Real.log r * v) ∈ AC B
    rcases hv with rfl | ⟨i, hi, rfl⟩
    · rw [mul_one, Real.exp_log hr0]; exact ⟨hlog, hrB⟩
    · refine ⟨mul_mem hlog (hy i (by simp at hi; omega)), ?_⟩
      rw [exp_log_mul hr0]; exact hy (i + 1) (by simp at hi; omega))
  rw [Submodule.span_image, ← (Submodule.equivMapOfInjective f hf _).rank_eq] at h1
  have h2 := h1.trans ((trdeg_AC_le _).trans_eq (Cardinal.mk_coe_finset))
  change Module.rank ℚ (Sj N r m) ≤ _ at h2
  rw [← Module.finrank_eq_rank] at h2
  exact_mod_cast h2

/-! ### FT for `r` algebraic (sc-common-core 4.2) -/

theorem no_dep_alg (hSC : SchanuelConjecture) (hr : 1 < r) (halg : IsAlgebraic ℚ r)
    (hnat : ∀ n : ℕ, r ≠ n) (j : ℕ) : ¬ Dependent 1 r j := by
  classical
  intro hj0
  have hex : ∃ j, Dependent 1 r j := ⟨j, hj0⟩
  set j := Nat.find hex with hjdef
  have hj : Dependent 1 r j := Nat.find_spec hex
  have hmin : ∀ i < j, ¬ Dependent 1 r i := fun i hi => Nat.find_min hex hi
  obtain ⟨m, hm⟩ : ∃ m, j = m + 1 := ⟨j - 1, by have := hj.1; omega⟩
  have hdep : ytow 1 r (m + 1) ∈ Sj 1 r m := by
    have := hj.2; rw [hm] at this; simpa using this
  have hcount := finrank_count_A (N := 1) (r := r) m
    (fun i h1 h2 => hmin i (by omega))
  have hy0 : ytow 1 r 0 = r := pow_one r
  have hr0 : 0 < r := by linarith
  by_cases hq : ∃ q : ℚ, r = q
  · obtain ⟨q, rfl⟩ := hq
    have hq1 : 1 < q := by exact_mod_cast hr
    rcases Nat.eq_zero_or_pos m with hm0 | hm0
    · subst hm0
      have h1 : ytow 1 (q : ℝ) 1 ∈ (⊥ : IntermediateField ℚ ℝ) :=
        Sj_le (m := 0) ⊥ (fun i hi => by
          obtain rfl : i = 0 := by omega
          rw [hy0, IntermediateField.mem_bot]; exact ⟨q, rfl⟩) _ hdep
      rw [IntermediateField.mem_bot] at h1
      obtain ⟨s, hs⟩ := h1
      exact rat_rpow_self_not_rat q hq1 hnat s
        (by rw [show (s : ℝ) = algebraMap ℚ ℝ s from rfl, hs]; simp [ytow])
    · set B : Finset ℝ := insert (Real.log q) ((Finset.Icc 2 m).image (ytow 1 (q : ℝ)))
      have hcard : B.card ≤ m := by
        refine (Finset.card_insert_le _ _).trans ?_
        have := Finset.card_image_le (s := Finset.Icc 2 m) (f := ytow 1 (q : ℝ))
        rw [Nat.card_Icc] at this
        omega
      have hrB : (q : ℝ) ∈ AC B := mem_AC_of_isAlgebraic _ halg
      have hlow : ∀ i ≤ m, ytow 1 (q : ℝ) i ∈ AC B := by
        intro i hi
        rcases Nat.lt_or_ge i 2 with h | h
        · interval_cases i
          · rw [hy0]; exact hrB
          · show (q : ℝ) ^ ytow 1 (q : ℝ) 0 ∈ AC B
            rw [hy0]; exact rpow_rat_mem_AC hr0 hrB q
        · exact subset_AC _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
            (Finset.mem_Icc.2 ⟨h, hi⟩)))
      have hsc := sc_Sj hSC hr B m (subset_AC _ (Finset.mem_insert_self _ _)) hrB (fun i hi => by
        rcases Nat.lt_or_ge i (m + 1) with h | h
        · exact hlow i (by omega)
        · obtain rfl : i = m + 1 := by omega
          exact Sj_le _ hlow _ hdep)
      have := finrank_S0_pos (N := 1) (r := q)
      omega
  · have hq' : ∀ q : ℚ, r ≠ q := by simpa using hq
    have h2 := finrank_S0_two (N := 1) (r := r) (fun q e => hq' q (by rw [← hy0, e]))
    set B : Finset ℝ := insert (Real.log r) ((Finset.Icc 1 m).image (ytow 1 r))
    have hcard : B.card ≤ m + 1 := by
      refine (Finset.card_insert_le _ _).trans ?_
      have := Finset.card_image_le (s := Finset.Icc 1 m) (f := ytow 1 r)
      rw [Nat.card_Icc] at this
      omega
    have hrB : r ∈ AC B := mem_AC_of_isAlgebraic _ halg
    have hlow : ∀ i ≤ m, ytow 1 r i ∈ AC B := by
      intro i hi
      rcases Nat.eq_zero_or_pos i with h | h
      · subst h; rw [hy0]; exact hrB
      · exact subset_AC _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
            (Finset.mem_Icc.2 ⟨h, hi⟩)))
    have hsc := sc_Sj hSC hr B m (subset_AC _ (Finset.mem_insert_self _ _)) hrB (fun i hi => by
      rcases Nat.lt_or_ge i (m + 1) with h | h
      · exact hlow i (by omega)
      · obtain rfl : i = m + 1 := by omega
        exact Sj_le _ hlow _ hdep)
    omega

/-! ### FT for `r` transcendental (sc-common-core 4.3) -/

theorem y0_not_rat (hN : 1 ≤ N) (htr : Transcendental ℚ r) (q : ℚ) : ytow N r 0 ≠ q := by
  intro e
  apply htr
  have : IsAlgebraic ℚ (r ^ N) := by
    rw [show r ^ N = ytow N r 0 from rfl, e]; exact isAlgebraic_algebraMap q
  exact this.of_pow hN

/-- Case `j_2 ≥ j + 2` (SC use 2). -/
theorem two_dep_far (hSC : SchanuelConjecture) (hr : 1 < r) (hN : 1 ≤ N)
    (htr : Transcendental ℚ r) (j1 j2 : ℕ) (hd1 : Dependent N r j1) (hd2 : Dependent N r j2)
    (h12 : j1 + 2 ≤ j2) (hmin1 : ∀ i < j1, ¬ Dependent N r i)
    (hmin2 : ∀ i, j1 < i → i < j2 → ¬ Dependent N r i) : False := by
  classical
  have hj1 := hd1.1
  obtain ⟨m, hm⟩ : ∃ m, j2 = m + 1 := ⟨j2 - 1, by omega⟩
  subst hm
  have hr0 : 0 < r := by linarith
  have hcount := finrank_count_B (N := N) (r := r) j1 m (fun i h1 h2 hne => by
    rcases Nat.lt_or_ge i j1 with h | h
    · exact hmin1 i h
    · exact hmin2 i (by omega) (by omega))
  have h2 := finrank_S0_two (y0_not_rat hN htr)
  set B : Finset ℝ := insert (Real.log r) (insert r
    ((Finset.Icc 1 (j1 - 1) ∪ Finset.Icc (j1 + 2) m).image (ytow N r)))
  have hcard : B.card ≤ m := by
    refine (Finset.card_insert_le _ _).trans ?_
    refine Nat.add_le_add_right (Finset.card_insert_le _ _) 1 |>.trans ?_
    have := (Finset.card_image_le (s := Finset.Icc 1 (j1 - 1) ∪ Finset.Icc (j1 + 2) m)
      (f := ytow N r)).trans (Finset.card_union_le _ _)
    rw [Nat.card_Icc, Nat.card_Icc] at this
    omega
  have hrB : r ∈ AC B := subset_AC _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hinB : ∀ i, i ∈ Finset.Icc 1 (j1 - 1) ∪ Finset.Icc (j1 + 2) m → ytow N r i ∈ AC B :=
    fun i hi => subset_AC _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ hi)))
  have hA : ∀ i < j1, ytow N r i ∈ AC B := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h; exact pow_mem hrB N
    · exact hinB i (Finset.mem_union_left _ (Finset.mem_Icc.2 ⟨h, by omega⟩))
  have hdep1 : ytow N r j1 ∈ Sj N r (j1 - 1) := hd1.2
  have hJ : ytow N r j1 ∈ AC B := Sj_le _ (fun i hi => hA i (by omega)) _ hdep1
  have hJ1 : ytow N r (j1 + 1) ∈ AC B := by
    rw [ytow_succ]
    refine rpow_Sj_mem (m := j1 - 1) hr0 hrB (fun k hk => ?_) _ hdep1
    rcases Nat.lt_or_ge (k + 1) j1 with h | h
    · exact hA _ h
    · obtain rfl : k + 1 = j1 := by omega
      exact hJ
  have hall : ∀ i ≤ m, ytow N r i ∈ AC B := by
    intro i hi
    rcases Nat.lt_or_ge i j1 with h | h
    · exact hA i h
    · rcases Nat.eq_or_lt_of_le h with h' | h'
      · subst h'; exact hJ
      · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt h') with h'' | h''
        · rw [← h'']; exact hJ1
        · exact hinB i (Finset.mem_union_right _ (Finset.mem_Icc.2 ⟨by omega, hi⟩))
  have hdep2 : ytow N r (m + 1) ∈ Sj N r m := by
    have := hd2.2; simpa using this
  have hsc := sc_Sj hSC hr B m (subset_AC _ (Finset.mem_insert_self _ _)) hrB (fun i hi => by
    rcases Nat.lt_or_ge i (m + 1) with h | h
    · exact hall i (by omega)
    · obtain rfl : i = m + 1 := by omega
      exact Sj_le _ hall _ hdep2)
  omega

/-! ### Helpers for the case `j_2 = j + 1` (sc-common-core 4.3)

Under SC, `r, ln r, y_1, ..., y_(j-1)` are algebraically independent (SC use 1), hence so are
`y_0, ..., y_(j-1)`. The relation `y_(j+1) = r^(y_j)` becomes the identity
`log D = Σ γ_i log z_i + c_(j-1) log A` between affine forms `A, D` in `z = (y_0, ..., y_(j-1))`.
Instead of the factorial-ring argument of the paper we differentiate this identity (log-derivative)
and classify the resulting quadratic polynomial identities; the outcome is the same list of
cases (`A = N`, or `A = z_i`), each excluded by the injectivity of `j ↦ y_j`. -/

theorem ytow_injective (hr : 1 < r) (hN : 1 ≤ N) (htr : Transcendental ℚ r) :
    Function.Injective (ytow N r) := by
  have h01 : ytow N r 0 ≠ ytow N r 1 := by
    intro e
    have e' : r ^ ((N : ℕ) : ℝ) = r ^ ytow N r 0 := by
      rw [Real.rpow_natCast]; exact e.trans rfl
    have : ((N : ℕ) : ℝ) = ytow N r 0 := by
      apply le_antisymm
      · exact (Real.rpow_le_rpow_left_iff hr).mp e'.le
      · exact (Real.rpow_le_rpow_left_iff hr).mp e'.ge
    exact y0_not_rat hN htr N (by rw [← this]; simp)
  have step : ∀ i, ytow N r i < ytow N r (i + 1) → ytow N r (i + 1) < ytow N r (i + 2) :=
    fun i h => (Real.rpow_lt_rpow_left_iff hr).mpr h
  have step' : ∀ i, ytow N r (i + 1) < ytow N r i → ytow N r (i + 2) < ytow N r (i + 1) :=
    fun i h => (Real.rpow_lt_rpow_left_iff hr).mpr h
  rcases lt_or_gt_of_ne h01 with h | h
  · have : ∀ i, ytow N r i < ytow N r (i + 1) := by
      intro i; induction i with
      | zero => exact h
      | succ i ih => exact step i ih
    exact (strictMono_nat_of_lt_succ this).injective
  · have : ∀ i, ytow N r (i + 1) < ytow N r i := by
      intro i; induction i with
      | zero => exact h
      | succ i ih => exact step' i ih
    exact (strictAnti_nat_of_succ_lt this).injective

theorem mem_Sj_coeffs {m : ℕ} {v : ℝ} (hv : v ∈ Sj N r m) :
    ∃ (c : ℚ) (cs : Fin (m + 1) → ℚ), v = c + ∑ i, (cs i : ℝ) * ytow N r i := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    rcases hx with rfl | ⟨i, hi, rfl⟩
    · exact ⟨1, 0, by simp⟩
    · refine ⟨0, Pi.single ⟨i, by simp at hi; omega⟩ 1, ?_⟩
      rw [Finset.sum_eq_single ⟨i, by simp at hi; omega⟩]
      · simp
      · intro b _ hb; simp [hb]
      · simp
  | zero => exact ⟨0, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, cs, rfl⟩ := hx
    obtain ⟨c', cs', rfl⟩ := hy
    refine ⟨c + c', cs + cs', ?_⟩
    simp only [Pi.add_apply, Rat.cast_add, add_mul, Finset.sum_add_distrib]
    ring
  | smul q x _ hx =>
    obtain ⟨c, cs, rfl⟩ := hx
    refine ⟨q * c, q • cs, ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, Rat.cast_mul, Rat.smul_def, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by ring

/-- If `trdeg ℚ(range x)^alg ≥ #ι`, then the family `x` is algebraically independent. -/
theorem algInd_of_trdeg {ι : Type} [Fintype ι] (x : ι → ℝ)
    (h : (Fintype.card ι : Cardinal) ≤ Algebra.trdeg ℚ (AC (Set.range x))) :
    AlgebraicIndependent ℚ x := by
  classical
  set B := Set.range x
  set K := AC B
  let s : Set K := K.val ⁻¹' B
  have himg : (K.val : K →ₐ[ℚ] ℝ) '' s = B := by
    ext y; constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hy; exact ⟨⟨y, subset_AC B hy⟩, hy, rfl⟩
  haveI : Algebra.IsAlgebraic (Algebra.adjoin ℚ s) K := ⟨fun y => by
    have h1 : IsAlgebraic (Algebra.adjoin ℚ B) (y : ℝ) :=
      IntermediateField.isAlgebraic_adjoin_iff.mp (mem_AC.mp y.2)
    rw [← himg, Algebra.adjoin_image] at h1
    let e := (Algebra.adjoin ℚ s).equivMapOfInjective (K.val : K →ₐ[ℚ] ℝ) Subtype.val_injective
    exact (isAlgebraic_ringHom_iff_of_comp_eq e (K.val : K →ₐ[ℚ] ℝ) Subtype.val_injective
      (by ext; rfl)).mp h1⟩
  obtain ⟨t, hts, hb⟩ := exists_isTranscendenceBasis_subset (R := ℚ) s
  have h2 := hb.lift_cardinalMk_eq_trdeg
  rw [Cardinal.lift_id, Cardinal.lift_id] at h2
  have hsB : Cardinal.mk s = Cardinal.mk B := by
    rw [← himg]; exact (Cardinal.mk_image_eq Subtype.val_injective).symm
  have hBfin : B.Finite := Set.finite_range x
  have hB : B.ncard = (Finset.univ.image x).card := by
    rw [← Set.ncard_coe_finset]; simp [B]
  have hcard_le : (Finset.univ.image x).card ≤ Fintype.card ι := Finset.card_image_le
  have hsfin : s.Finite := hBfin.preimage Subtype.val_injective.injOn
  have htfin : t.Finite := hsfin.subset hts
  have hineq : Fintype.card ι ≤ t.ncard := by
    have : (Fintype.card ι : Cardinal) ≤ t.ncard := by rw [Set.cast_ncard htfin, h2]; exact h
    exact_mod_cast this
  have hineq2 : s.ncard = (Finset.univ.image x).card := by
    have : (s.ncard : Cardinal) = (Finset.univ.image x).card := by
      rw [Set.cast_ncard hsfin, hsB, ← Set.cast_ncard hBfin, hB]
    exact_mod_cast this
  have hst := Set.ncard_le_ncard hts hsfin
  have hts_eq : t = s := Set.eq_of_subset_of_ncard_le hts (by omega) hsfin
  have hinj : Function.Injective x := by
    have : (Finset.univ.image x).card = (Finset.univ : Finset ι).card := by
      rw [Finset.card_univ]; omega
    have := Finset.card_image_iff.mp this
    intro a b hab
    exact this (Finset.mem_coe.2 (Finset.mem_univ a)) (Finset.mem_coe.2 (Finset.mem_univ b)) hab
  have h3 : AlgebraicIndependent ℚ (K.val ∘ (Subtype.val : t → K)) := hb.1.map' K.val.injective
  rw [hts_eq] at h3
  let f : ι → s := fun i => ⟨⟨x i, subset_AC B ⟨i, rfl⟩⟩, ⟨i, rfl⟩⟩
  have hf : Function.Injective f := fun a b hab => hinj (by
    have := congrArg (fun w : s => ((w : K) : ℝ)) hab; exact this)
  exact h3.comp f hf

/-- The SC count applied to `ln r · S_m`, transcendence-degree form. -/
theorem sc_Sj_trdeg (hSC : SchanuelConjecture) (hr : 1 < r) (B : Set ℝ) (m : ℕ)
    (hlog : Real.log r ∈ AC B) (hrB : r ∈ AC B) (hy : ∀ i ≤ m + 1, ytow N r i ∈ AC B) :
    (Module.finrank ℚ (Sj N r m) : Cardinal) ≤ Algebra.trdeg ℚ (AC B) := by
  have hr0 : 0 < r := by linarith
  have hlog0 : Real.log r ≠ 0 := (Real.log_pos hr).ne'
  let f : ℝ →ₗ[ℚ] ℝ := LinearMap.mulLeft ℚ (Real.log r)
  have hf : Function.Injective f := fun a b hab => mul_left_cancel₀ hlog0 hab
  have h1 := sc_span hSC (f '' (insert 1 (ytow N r '' Set.Iic m))) ((Sj_set_finite m).image _)
    (AC B) (by
    rintro z ⟨v, hv, rfl⟩
    show Real.log r * v ∈ AC B ∧ Real.exp (Real.log r * v) ∈ AC B
    rcases hv with rfl | ⟨i, hi, rfl⟩
    · rw [mul_one, Real.exp_log hr0]; exact ⟨hlog, hrB⟩
    · refine ⟨mul_mem hlog (hy i (by simp at hi; omega)), ?_⟩
      rw [exp_log_mul hr0]; exact hy (i + 1) (by simp at hi; omega))
  rw [Submodule.span_image, ← (Submodule.equivMapOfInjective f hf _).rank_eq] at h1
  change Module.rank ℚ (Sj N r m) ≤ _ at h1
  rwa [← Module.finrank_eq_rank] at h1

theorem log_iff_poly {m n : ℕ} (hn : 0 < n) (γ : Fin m → ℚ) (ck : ℚ) (p q : Fin m → ℕ)
    (fp fq : ℕ) (hpq : ∀ i, (n : ℚ) * γ i = p i - q i) (hf : (n : ℚ) * ck = fp - fq)
    (z : Fin m → ℝ) (hz : ∀ i, 0 < z i) {a e : ℝ} (ha : 0 < a) (he : 0 < e) :
    Real.log e = ∑ i, (γ i : ℝ) * Real.log (z i) + ck * Real.log a ↔
      e ^ n * (∏ i, z i ^ q i) * a ^ fq = (∏ i, z i ^ p i) * a ^ fp := by
  have hPq : 0 < ∏ i, z i ^ q i := Finset.prod_pos (fun i _ => pow_pos (hz i) (q i))
  have hPp : 0 < ∏ i, z i ^ p i := Finset.prod_pos (fun i _ => pow_pos (hz i) (p i))
  have hL : 0 < e ^ n * (∏ i, z i ^ q i) * a ^ fq := by positivity
  have hR : 0 < (∏ i, z i ^ p i) * a ^ fp := by positivity
  rw [← Real.log_injOn_pos.eq_iff hL hR]
  have e1 : Real.log (e ^ n * (∏ i, z i ^ q i) * a ^ fq) =
      n * Real.log e + ∑ i, (q i : ℝ) * Real.log (z i) + fq * Real.log a := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hPq.ne',
      Real.log_pow, Real.log_pow, Real.log_prod (fun i _ => (pow_pos (hz i) _).ne')]
    simp [Real.log_pow]
  have e2 : Real.log ((∏ i, z i ^ p i) * a ^ fp) =
      ∑ i, (p i : ℝ) * Real.log (z i) + fp * Real.log a := by
    rw [Real.log_mul hPp.ne' (by positivity), Real.log_pow,
      Real.log_prod (fun i _ => (pow_pos (hz i) _).ne')]
    simp [Real.log_pow]
  have hpqR : ∀ i, (p i : ℝ) = q i + n * γ i := fun i => by
    have := congrArg (fun x : ℚ => (x : ℝ)) (hpq i); push_cast at this; linarith
  have hfR : (fp : ℝ) = fq + n * ck := by
    have := congrArg (fun x : ℚ => (x : ℝ)) hf; push_cast at this; linarith
  have hsum : ∑ i, (p i : ℝ) * Real.log (z i) =
      ∑ i, (q i : ℝ) * Real.log (z i) + n * ∑ i, (γ i : ℝ) * Real.log (z i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [hpqR]; ring
  rw [e1, e2, hsum, hfR]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · intro h; rw [h]; ring
  · intro h
    have : (n : ℝ) * (Real.log e - (∑ i, (γ i : ℝ) * Real.log (z i) + ck * Real.log a)) = 0 := by
      linear_combination h
    have := (mul_eq_zero.mp this).resolve_left hn'.ne'
    linarith

theorem exists_int_mul (x : ℚ) (n : ℕ) (h : x.den ∣ n) : ∃ p q : ℕ, (n : ℚ) * x = p - q := by
  obtain ⟨t, rfl⟩ := h
  have hM : ((x.den * t : ℕ) : ℚ) * x = ((t * x.num : ℤ) : ℚ) := by
    push_cast
    rw [mul_comm (x.den : ℚ), mul_assoc, mul_comm (x.den : ℚ), Rat.mul_den_eq_num]
  refine ⟨(t * x.num).toNat, (-(t * x.num)).toNat, ?_⟩
  rw [hM]
  have := Int.toNat_sub_toNat_neg (t * x.num)
  exact_mod_cast this.symm

theorem exists_clear {m : ℕ} (γ : Fin m → ℚ) (ck : ℚ) :
    ∃ n : ℕ, 0 < n ∧ ∃ p q : Fin m → ℕ, ∃ fp fq : ℕ,
      (∀ i, (n : ℚ) * γ i = p i - q i) ∧ (n : ℚ) * ck = fp - fq := by
  set n := (∏ i, (γ i).den) * ck.den
  have hn : 0 < n := Nat.mul_pos (Finset.prod_pos fun i _ => (γ i).den_pos) ck.den_pos
  have h1 : ∀ i, ∃ p q : ℕ, (n : ℚ) * γ i = p - q := fun i =>
    exists_int_mul _ _ (Dvd.dvd.mul_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _)
  choose p q hpq using h1
  obtain ⟨fp, fq, hf⟩ := exists_int_mul ck n (Dvd.intro_left _ rfl)
  exact ⟨n, hn, p, q, fp, fq, hpq, hf⟩

open Filter Topology in
theorem ev_pos (a b : ℝ) (ha : 0 < a) : ∀ᶠ s in 𝓝 (0:ℝ), 0 < a + s * b := by
  have hc : Continuous (fun s : ℝ => a + s * b) := by continuity
  have := hc.tendsto 0
  simp only [zero_mul, add_zero] at this
  exact this.eventually (lt_mem_nhds ha)

theorem hasDerivAt_log_aff (a b : ℝ) (ha : 0 < a) :
    HasDerivAt (fun s : ℝ => Real.log (a + s * b)) (b / a) 0 := by
  have h1 : HasDerivAt (fun s : ℝ => a + s * b) b 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const b).const_add a
  have := h1.log (by simp; exact ha.ne')
  simpa using this

open Filter Topology in
/-- Log-derivative of the identity `log D = Σ γ_i log z_i + c_k log A` at `v`. -/
theorem deriv_rel {m : ℕ} (γ : Fin m → ℚ) (ck c d : ℚ) (cs ds : Fin m → ℚ) (v : Fin m → ℝ)
    (hv : ∀ i, 0 < v i) (hA : 0 < (c : ℝ) + ∑ i, (cs i : ℝ) * v i)
    (hD : 0 < (d : ℝ) + ∑ i, (ds i : ℝ) * v i)
    (H : ∀ z : Fin m → ℝ, (∀ i, 0 < z i) → 0 < (c : ℝ) + ∑ i, (cs i : ℝ) * z i →
      0 < (d : ℝ) + ∑ i, (ds i : ℝ) * z i →
      Real.log ((d : ℝ) + ∑ i, (ds i : ℝ) * z i) =
        ∑ i, (γ i : ℝ) * Real.log (z i) + ck * Real.log ((c : ℝ) + ∑ i, (cs i : ℝ) * z i))
    (h : Fin m) :
    (ds h : ℝ) * v h * ((c : ℝ) + ∑ i, (cs i : ℝ) * v i) =
      γ h * ((d : ℝ) + ∑ i, (ds i : ℝ) * v i) * ((c : ℝ) + ∑ i, (cs i : ℝ) * v i) +
      ck * cs h * v h * ((d : ℝ) + ∑ i, (ds i : ℝ) * v i) := by
  set Av := (c : ℝ) + ∑ i, (cs i : ℝ) * v i
  set Dv := (d : ℝ) + ∑ i, (ds i : ℝ) * v i
  set e : Fin m → ℝ := Pi.single h 1
  let w : ℝ → Fin m → ℝ := fun s i => v i + s * e i
  have hsum : ∀ (u : Fin m → ℚ) s, ∑ i, (u i : ℝ) * w s i = ∑ i, (u i : ℝ) * v i + s * u h := by
    intro u s
    simp only [w, e, mul_add, Finset.sum_add_distrib]
    congr 1
    simp [Pi.single_apply, mul_comm]
  have hAw : ∀ s, (c : ℝ) + ∑ i, (cs i : ℝ) * w s i = Av + s * cs h := by
    intro s; rw [hsum]; ring
  have hDw : ∀ s, (d : ℝ) + ∑ i, (ds i : ℝ) * w s i = Dv + s * ds h := by
    intro s; rw [hsum]; ring
  let F : ℝ → ℝ := fun s => Real.log (Dv + s * ds h) - ∑ i, (γ i : ℝ) * Real.log (v i + s * e i)
    - ck * Real.log (Av + s * cs h)
  have hF : F =ᶠ[𝓝 0] fun _ => 0 := by
    have h1 : ∀ᶠ s in 𝓝 (0:ℝ), ∀ i, 0 < v i + s * e i :=
      Filter.eventually_all.2 fun i => ev_pos _ _ (hv i)
    filter_upwards [h1, ev_pos Av (cs h) hA, ev_pos Dv (ds h) hD] with s hs hsA hsD
    have := H (w s) hs (by rw [hAw]; exact hsA) (by rw [hDw]; exact hsD)
    rw [hAw, hDw] at this
    simp only [F, this]; ring
  have hs : HasDerivAt (fun s => ∑ i, (γ i : ℝ) * Real.log (v i + s * e i))
      (∑ i, (γ i : ℝ) * (e i / v i)) 0 :=
    HasDerivAt.fun_sum (fun i _ => (hasDerivAt_log_aff (v i) (e i) (hv i)).const_mul (γ i : ℝ))
  have hderiv : HasDerivAt F
      ((ds h : ℝ) / Dv - ∑ i, (γ i : ℝ) * (e i / v i) - ck * (cs h / Av)) 0 :=
    ((hasDerivAt_log_aff _ _ hD).sub hs).sub ((hasDerivAt_log_aff _ _ hA).const_mul (ck : ℝ))
  have h0 : HasDerivAt F 0 0 := (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq hF
  have := hderiv.unique h0
  have hse : ∑ i, (γ i : ℝ) * (e i / v i) = γ h / v h := by
    rw [Finset.sum_eq_single h]
    · simp [e]; ring
    · intro b _ hb; simp [e, hb]
    · simp
  rw [hse] at this
  have hvh := (hv h).ne'
  field_simp at this
  linear_combination this

section Alg

open MvPolynomial

/-- The affine form `c + Σ cs_i X_i`. -/
def affP {m : ℕ} (c : ℚ) (cs : Fin m → ℚ) : MvPolynomial (Fin m) ℚ :=
  C c + ∑ i, C (cs i) * X i

theorem eval_affP {m : ℕ} (c : ℚ) (cs : Fin m → ℚ) (z : Fin m → ℚ) :
    eval z (affP c cs) = c + ∑ i, cs i * z i := by simp [affP]

theorem aeval_affP {m : ℕ} (c : ℚ) (cs : Fin m → ℚ) (z : Fin m → ℝ) :
    aeval z (affP c cs) = (c : ℝ) + ∑ i, (cs i : ℝ) * z i := by simp [affP]

theorem phi_eval {m : ℕ} (h : Fin m) (P : MvPolynomial (Fin m) ℚ) (z : Fin m → ℚ) :
    eval z (aeval (Function.update (X : Fin m → MvPolynomial (Fin m) ℚ) h 0) P) =
      eval (Function.update z h 0) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp, aeval_X]
    congr 1
    by_cases hi : i = h
    · subst hi; simp
    · simp [hi]

theorem sum_single {m : ℕ} (cs : Fin m → ℚ) (i : Fin m) (a : ℚ) :
    ∑ l, cs l * (Pi.single i a : Fin m → ℚ) l = cs i * a := by
  simp [Pi.single_apply]

theorem sum_single2 {m : ℕ} (cs : Fin m → ℚ) (i j : Fin m) (a b : ℚ) :
    ∑ l, cs l * (((Pi.single i a : Fin m → ℚ) + Pi.single j b : Fin m → ℚ) l) =
      cs i * a + cs j * b := by
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, sum_single]

theorem vanish {m : ℕ} (c : ℚ) (cs : Fin m → ℚ) (h : Fin m)
    (H : ∀ z, eval (Function.update z h 0) (affP c cs) = 0) :
    c = 0 ∧ ∀ i, i ≠ h → cs i = 0 := by
  have h0 := H 0
  rw [eval_affP] at h0
  simp at h0
  refine ⟨h0, fun i hi => ?_⟩
  have h1 := H (Pi.single i 1)
  rw [eval_affP, h0, zero_add, Finset.sum_eq_single i] at h1
  · simpa [hi] using h1
  · intro b _ hb; simp [Function.update_apply, hb]
  · simp

theorem affP_zero {m : ℕ} {c : ℚ} {cs : Fin m → ℚ} (hc : c = 0) (hcs : ∀ i, cs i = 0) :
    affP c cs = 0 := by simp [affP, hc, hcs]

/-- The exponents `γ_0 = c/N`, `γ_(i+1) = c_i` of `y_0, y_1, ..., y_k` in `y_(j+1) = r^(y_j)`. -/
def gam {k : ℕ} (N : ℕ) (c : ℚ) (cs : Fin (k + 1) → ℚ) : Fin (k + 1) → ℚ :=
  Fin.cons (c / N) (fun i : Fin k => cs i.castSucc)

theorem gam_zero {k N : ℕ} (c : ℚ) (cs : Fin (k + 1) → ℚ) : gam N c cs 0 = c / N := rfl

theorem gam_succ {k N : ℕ} (c : ℚ) (cs : Fin (k + 1) → ℚ) (i : Fin k) :
    gam N c cs i.succ = cs i.castSucc := rfl

theorem gam_eq_zero {k N : ℕ} {c : ℚ} {cs : Fin (k + 1) → ℚ} (h : Fin (k + 1)) (hc : c = 0)
    (hcs : ∀ i, i ≠ h → cs i = 0) : gam N c cs h = 0 := by
  cases h using Fin.cases with
  | zero => simp [gam_zero, hc]
  | succ i => rw [gam_succ]; exact hcs _ (Fin.castSucc_lt_succ (i := i)).ne

theorem P1 {k N : ℕ} {c d : ℚ} {cs ds : Fin (k + 1) → ℚ} (h : Fin (k + 1))
    (H : X h * (C (ds h) * affP c cs - C (cs (Fin.last k) * cs h) * affP d ds) =
      C (gam N c cs h) * affP d ds * affP c cs) (hγ : gam N c cs h ≠ 0) :
    d = 0 ∧ ∀ i, i ≠ h → ds i = 0 := by
  have := congrArg (aeval (Function.update (X : Fin (k+1) → MvPolynomial (Fin (k+1)) ℚ) h 0)) H
  simp only [map_mul, aeval_X, Function.update_self, zero_mul, aeval_C] at this
  rcases mul_eq_zero.mp this.symm with h1 | h1
  · rcases mul_eq_zero.mp h1 with h2 | h2
    · exact absurd ((map_eq_zero_iff _
        (algebraMap ℚ (MvPolynomial (Fin (k+1)) ℚ)).injective).mp h2) hγ
    · exact vanish d ds h (fun z => by rw [← phi_eval, h2, map_zero])
  · obtain ⟨hc, hcs⟩ := vanish c cs h (fun z => by rw [← phi_eval, h1, map_zero])
    exact absurd (gam_eq_zero h hc hcs) hγ

/-- Classification of the log-derivative identities: `A = N` or `A = X_i`. -/
theorem classify {k N : ℕ} (hN : 1 ≤ N) {c d : ℚ} {cs ds : Fin (k + 1) → ℚ}
    (hA : affP c cs ≠ 0) (hD : affP d ds ≠ 0)
    (H : ∀ h, X h * (C (ds h) * affP c cs - C (cs (Fin.last k) * cs h) * affP d ds) =
      C (gam N c cs h) * affP d ds * affP c cs) :
    (c = N ∧ ∀ i, cs i = 0) ∨ ∃ i, c = 0 ∧ ∀ l, cs l = if l = i then 1 else 0 := by
  have hN0 : (N : ℚ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  set ck := cs (Fin.last k) with hck_def
  have Hev : ∀ (h : Fin (k+1)) (z : Fin (k+1) → ℚ),
      z h * (ds h * (c + ∑ i, cs i * z i) - ck * cs h * (d + ∑ i, ds i * z i)) =
      gam N c cs h * (d + ∑ i, ds i * z i) * (c + ∑ i, cs i * z i) := by
    intro h z
    have := congrArg (eval z) (H h)
    simpa only [map_mul, map_sub, eval_X, eval_C, eval_affP] using this
  have hDnz : ¬ (d = 0 ∧ ∀ i, ds i = 0) := fun ⟨h1, h2⟩ => hD (affP_zero h1 h2)
  have hc0 : gam N c cs 0 = 0 → c = 0 := by
    intro h; rw [gam_zero, div_eq_zero_iff] at h; exact h.resolve_right hN0
  have hgs : ∀ i : Fin k, cs i.castSucc = gam N c cs i.succ := fun i => rfl
  by_cases hck : ck = 0
  · have G : ∀ (h : Fin (k+1)) (z : Fin (k+1) → ℚ),
        z h * ds h = gam N c cs h * (d + ∑ i, ds i * z i) := by
      intro h z
      have h1 : (X h * C (ds h) - C (gam N c cs h) * affP d ds) * affP c cs = 0 := by
        have := H h
        rw [hck, zero_mul, C_0, zero_mul, sub_zero] at this
        rw [sub_mul, ← this]; ring
      have h2 := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hA)
      have := congrArg (eval z) h2
      simpa only [map_mul, eval_X, eval_C, eval_affP] using this
    by_cases hall : ∀ h, gam N c cs h = 0
    · exfalso; apply hA; apply affP_zero (hc0 (hall 0))
      intro i
      cases i using Fin.lastCases with
      | last => exact hck
      | cast i => rw [hgs]; exact hall _
    · push Not at hall
      obtain ⟨h, hγ⟩ := hall
      obtain ⟨hd, hds⟩ := P1 h (H h) hγ
      have hdh : ds h ≠ 0 := fun e => hDnz ⟨hd, fun i => by
        by_cases hi : i = h
        · rw [hi, e]
        · exact hds i hi⟩
      have hsum : ∑ i, ds i * (Pi.single h 1 : Fin (k+1) → ℚ) i = ds h := by
        rw [sum_single, mul_one]
      have hoth : ∀ h', h' ≠ h → gam N c cs h' = 0 := by
        intro h' hh'
        have := G h' (Pi.single h 1)
        rw [hsum, hd, zero_add, Pi.single_apply, if_neg hh', zero_mul] at this
        exact (mul_eq_zero.mp this.symm).resolve_right hdh
      have hone : gam N c cs h = 1 := by
        have := G h (Pi.single h 1)
        rw [hsum, hd, zero_add, Pi.single_eq_same, one_mul] at this
        field_simp at this
        linarith
      clear hds hdh hγ
      cases h using Fin.cases with
      | zero =>
        left
        refine ⟨?_, fun i => ?_⟩
        · rw [gam_zero, div_eq_one_iff_eq hN0] at hone; exact hone
        · cases i using Fin.lastCases with
          | last => exact hck
          | cast i => rw [hgs]; exact hoth _ (Fin.succ_ne_zero i)
      | succ i0 =>
        right
        refine ⟨i0.castSucc, hc0 (hoth 0 (Fin.succ_ne_zero i0).symm), fun l => ?_⟩
        cases l using Fin.lastCases with
        | last => rw [if_neg (Fin.castSucc_lt_last i0).ne']; exact hck
        | cast i =>
          by_cases hi : i = i0
          · subst hi; rw [if_pos rfl, hgs]; exact hone
          · rw [if_neg (fun e => hi (Fin.castSucc_injective _ e)), hgs]
            exact hoth _ (fun e => hi (Fin.succ_injective _ e))
  · by_cases hall : ∀ h, gam N c cs h = 0
    · have hc : c = 0 := hc0 (hall 0)
      have G : C (ds (Fin.last k)) * affP c cs = C (ck * ck) * affP d ds := by
        have := H (Fin.last k); rw [hall, C_0, zero_mul, zero_mul] at this
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (X_ne_zero _))
      have e0 := congrArg (eval 0) G
      have e1 := congrArg (eval (Pi.single (Fin.last k) 1)) G
      simp only [map_mul, eval_C, eval_affP, sum_single] at e0 e1
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, hc] at e0
      have hd : d = 0 := by
        have : ck * ck ≠ 0 := mul_ne_zero hck hck
        have := e0.symm; simp at this; tauto
      have hdl : ds (Fin.last k) ≠ 0 := by
        intro e
        rw [e, C_0, zero_mul] at G
        exact hD ((mul_eq_zero.mp G.symm).resolve_left (by simp [hck]))
      have hck1 : ck = 1 := by
        rw [hc, hd] at e1
        have : ds (Fin.last k) * ck * (1 - ck) = 0 := by linear_combination e1
        have := (mul_eq_zero.mp this).resolve_left (mul_ne_zero hdl hck)
        linarith
      right
      refine ⟨Fin.last k, hc, fun l => ?_⟩
      cases l using Fin.lastCases with
      | last => rw [if_pos rfl]; exact hck1
      | cast i => rw [if_neg (Fin.castSucc_lt_last i).ne, hgs]; exact hall _
    · exfalso
      push Not at hall
      obtain ⟨h, hγ⟩ := hall
      obtain ⟨hd, hds⟩ := P1 h (H h) hγ
      have hdh : ds h ≠ 0 := fun e => hDnz ⟨hd, fun i => by
        by_cases hi : i = h
        · rw [hi, e]
        · exact hds i hi⟩
      have hDz : ∀ z : Fin (k+1) → ℚ, d + ∑ i, ds i * z i = ds h * z h := by
        intro z
        rw [hd, zero_add, Finset.sum_eq_single h (fun b _ hb => by rw [hds b hb, zero_mul])
          (by simp)]
      set g := gam N c cs h with hg
      have K3 : ∀ i, i ≠ h → (1 - g) * (c + cs h + cs i) = ck * cs h := by
        intro i hi
        have := Hev h (Pi.single h 1 + Pi.single i 1)
        rw [hDz, sum_single2] at this
        simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_apply, if_neg hi.symm] at this
        have : ds h * ((1 - g) * (c + cs h + cs i) - ck * cs h) = 0 := by
          linear_combination this
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hdh)
      have K1 : (1 - g) * (c + cs h) = ck * cs h := by
        have := Hev h (Pi.single h 1)
        rw [hDz, sum_single] at this
        simp only [Pi.single_eq_same] at this
        have : ds h * ((1 - g) * (c + cs h) - ck * cs h) = 0 := by linear_combination this
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hdh)
      have K2 : (1 - g) * (c + 2 * cs h) = 2 * (ck * cs h) := by
        have := Hev h (Pi.single h 2)
        rw [hDz, sum_single] at this
        simp only [Pi.single_eq_same] at this
        have : (2 * ds h) * ((1 - g) * (c + 2 * cs h) - 2 * (ck * cs h)) = 0 := by
          linear_combination this
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (mul_ne_zero two_ne_zero hdh))
      by_cases hl : h = Fin.last k
      · have hch : cs h = ck := by rw [hl]
        rw [hch] at K1 K2
        have h1g : 1 - g = ck := by
          have : ck * ((1 - g) - ck) = 0 := by linear_combination K2 - K1
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hck)
        have hc : c = 0 := by
          have : ck * c = 0 := by rw [← h1g]; linear_combination 2 * K1 - K2
          exact (mul_eq_zero.mp this).resolve_left hck
        apply hγ
        refine gam_eq_zero h hc (fun i hi => ?_)
        have := K3 i hi
        rw [hch] at this
        have : ck * cs i = 0 := by rw [← h1g]; linear_combination this - K1
        exact (mul_eq_zero.mp this).resolve_left hck
      · have hg1 : g = 1 := by
          have := K3 (Fin.last k) (Ne.symm hl)
          have : ck * (1 - g) = 0 := by linear_combination this - K1
          have := (mul_eq_zero.mp this).resolve_left hck
          linarith
        have hgl : gam N c cs (Fin.last k) = 0 := by
          by_contra hγl
          obtain ⟨-, hds'⟩ := P1 (Fin.last k) (H (Fin.last k)) hγl
          exact hdh (hds' h hl)
        have := Hev (Fin.last k) (Pi.single (Fin.last k) 1 + Pi.single h 1)
        rw [hDz, hgl, hds _ (Ne.symm hl)] at this
        simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_apply, if_neg hl,
          if_neg (Ne.symm hl)] at this
        have : ck * ck * ds h = 0 := by linear_combination -this
        exact mul_ne_zero (mul_ne_zero hck hck) hdh this

end Alg

/-- Case `j_2 = j + 1`. -/
theorem two_dep_consec (hSC : SchanuelConjecture) (hr : 1 < r) (hN : 1 ≤ N)
    (htr : Transcendental ℚ r) (j : ℕ) (hd1 : Dependent N r j) (hd2 : Dependent N r (j + 1))
    (hmin1 : ∀ i < j, ¬ Dependent N r i) : False := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by have := hd1.1; omega⟩
  have hr0 : 0 < r := by linarith
  have hdep1 : ytow N r (k + 1) ∈ Sj N r k := by have := hd1.2; simpa using this
  have hdep2 : ytow N r (k + 2) ∈ Sj N r k := by
    have h2 : ytow N r (k + 2) ∈ Sj N r (k + 1) := (dep_succ_iff (k + 1)).1 hd2
    have hle : Sj N r (k + 1) ≤ Sj N r k := by
      rw [Sj, Submodule.span_le]
      rintro x (rfl | ⟨i, hi, rfl⟩)
      · exact one_mem_Sj k
      · rcases Nat.lt_or_ge i (k + 1) with h | h
        · exact ytow_mem_Sj (by omega)
        · obtain rfl : i = k + 1 := by simp at hi; omega
          exact hdep1
    exact hle h2
  obtain ⟨c, cs, hAv⟩ := mem_Sj_coeffs hdep1
  obtain ⟨d, ds, hDv⟩ := mem_Sj_coeffs hdep2
  set v : Fin (k + 1) → ℝ := fun i => ytow N r i with hv_def
  have hvpos : ∀ i, 0 < v i := fun i => ytow_pos hr0 _
  -- SC use 1: algebraic independence
  let x : Fin (k + 2) → ℝ := Fin.cons (Real.log r) v
  have hxind : AlgebraicIndependent ℚ x := by
    apply algInd_of_trdeg
    have hlog : Real.log r ∈ AC (Set.range x) := subset_AC _ ⟨0, rfl⟩
    have hyi : ∀ i ≤ k, ytow N r i ∈ AC (Set.range x) := fun i hi =>
      subset_AC _ ⟨(⟨i, by omega⟩ : Fin (k + 1)).succ, rfl⟩
    have hrB : r ∈ AC (Set.range x) := by
      have h0 : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range x)) (r ^ N) :=
        mem_AC.mp (hyi 0 (Nat.zero_le _))
      exact mem_AC.mpr (h0.of_pow hN)
    have hall : ∀ i ≤ k + 1, ytow N r i ∈ AC (Set.range x) := by
      intro i hi
      rcases Nat.lt_or_ge i (k + 1) with h | h
      · exact hyi i (by omega)
      · obtain rfl : i = k + 1 := by omega
        exact Sj_le _ hyi _ hdep1
    have h1 := sc_Sj_trdeg hSC hr _ k hlog hrB hall
    have hcount := finrank_count_A (N := N) (r := r) k (fun i h1 h2 => hmin1 i (by omega))
    have h2 := finrank_S0_two (N := N) (r := r) (y0_not_rat hN htr)
    refine le_trans ?_ h1
    rw [Fintype.card_fin]
    exact_mod_cast (by omega : k + 2 ≤ Module.finrank ℚ (Sj N r k))
  have hvind : AlgebraicIndependent ℚ v := hxind.comp Fin.succ (Fin.succ_injective _)
  have transfer : ∀ P Q : MvPolynomial (Fin (k + 1)) ℚ,
      MvPolynomial.aeval v P = MvPolynomial.aeval v Q → P = Q := fun P Q h =>
    sub_eq_zero.mp (algebraicIndependent_iff.mp hvind (P - Q) (by rw [map_sub, h, sub_self]))
  set γ := gam N c cs with hγ
  set ck := cs (Fin.last k) with hck
  have hAv' : (c : ℝ) + ∑ i, (cs i : ℝ) * v i = ytow N r (k + 1) := hAv.symm
  have hDv' : (d : ℝ) + ∑ i, (ds i : ℝ) * v i = ytow N r (k + 2) := hDv.symm
  -- the relation `log y_(j+1) = Σ γ_i log y_i + c_k log y_j`
  have hlogy : ∀ i : ℕ, Real.log (ytow N r (i + 1)) = ytow N r i * Real.log r := fun i => by
    rw [ytow_succ, Real.log_rpow hr0]
  have hlog0 : Real.log (ytow N r 0) = N * Real.log r := by
    show Real.log (r ^ N) = _; rw [Real.log_pow]
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have e1 : ∑ i, (γ i : ℝ) * Real.log (v i) =
      c * Real.log r + ∑ i : Fin k, (cs i.castSucc : ℝ) * (ytow N r i * Real.log r) := by
    rw [Fin.sum_univ_succ]
    simp only [hγ, gam_zero, gam_succ, v, Fin.val_zero, Fin.val_succ, hlogy, hlog0]
    push_cast
    field_simp
  have e2 : ∑ i, (cs i : ℝ) * v i =
      ∑ i : Fin k, (cs i.castSucc : ℝ) * ytow N r i + ck * ytow N r k := by
    rw [Fin.sum_univ_castSucc]
    simp [v, hck]
  have hlogv : Real.log (ytow N r (k + 2)) =
      ∑ i, (γ i : ℝ) * Real.log (v i) + ck * Real.log (ytow N r (k + 1)) := by
    rw [hlogy (k + 1), hlogy k, e1, ← hAv', e2, add_mul, add_mul, Finset.sum_mul]
    simp only [mul_assoc]
    ring
  obtain ⟨n, hn, p, q, fp, fq, hpq, hf⟩ := exists_clear γ ck
  set Pp : MvPolynomial (Fin (k + 1)) ℚ :=
    affP d ds ^ n * (∏ i, MvPolynomial.X i ^ q i) * affP c cs ^ fq with hPp
  set Qp : MvPolynomial (Fin (k + 1)) ℚ :=
    (∏ i, MvPolynomial.X i ^ p i) * affP c cs ^ fp with hQp
  have hevP : ∀ z : Fin (k + 1) → ℝ, MvPolynomial.aeval z Pp =
      ((d : ℝ) + ∑ i, (ds i : ℝ) * z i) ^ n * (∏ i, z i ^ q i) *
        ((c : ℝ) + ∑ i, (cs i : ℝ) * z i) ^ fq := by
    intro z; simp only [hPp, map_mul, map_pow, map_prod, MvPolynomial.aeval_X, aeval_affP]
  have hevQ : ∀ z : Fin (k + 1) → ℝ, MvPolynomial.aeval z Qp =
      (∏ i, z i ^ p i) * ((c : ℝ) + ∑ i, (cs i : ℝ) * z i) ^ fp := by
    intro z; simp only [hQp, map_mul, map_pow, map_prod, MvPolynomial.aeval_X, aeval_affP]
  have hPQ : Pp = Qp := transfer _ _ (by
    rw [hevP, hevQ, hAv', hDv']
    exact (log_iff_poly hn γ ck p q fp fq hpq hf v hvpos (ytow_pos hr0 _)
      (ytow_pos hr0 _)).mp hlogv)
  have Hz : ∀ z : Fin (k + 1) → ℝ, (∀ i, 0 < z i) → 0 < (c : ℝ) + ∑ i, (cs i : ℝ) * z i →
      0 < (d : ℝ) + ∑ i, (ds i : ℝ) * z i →
      Real.log ((d : ℝ) + ∑ i, (ds i : ℝ) * z i) =
        ∑ i, (γ i : ℝ) * Real.log (z i) + ck * Real.log ((c : ℝ) + ∑ i, (cs i : ℝ) * z i) :=
    fun z hz hA hD => (log_iff_poly hn γ ck p q fp fq hpq hf z hz hA hD).mpr
      (by rw [← hevP, ← hevQ, hPQ])
  have hR : ∀ h, MvPolynomial.X h * (MvPolynomial.C (ds h) * affP c cs -
      MvPolynomial.C (cs (Fin.last k) * cs h) * affP d ds) =
      MvPolynomial.C (gam N c cs h) * affP d ds * affP c cs := by
    intro h
    apply transfer
    have := deriv_rel γ ck c d cs ds v hvpos (hAv' ▸ ytow_pos hr0 _) (hDv' ▸ ytow_pos hr0 _) Hz h
    simp only [map_mul, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, aeval_affP,
      eq_ratCast]
    linear_combination this
  have hAne : affP c cs ≠ 0 := fun h0 => by
    have := congrArg (MvPolynomial.aeval v) h0
    rw [aeval_affP, map_zero, hAv'] at this
    exact (ytow_pos hr0 _).ne' this
  have hDne : affP d ds ≠ 0 := fun h0 => by
    have := congrArg (MvPolynomial.aeval v) h0
    rw [aeval_affP, map_zero, hDv'] at this
    exact (ytow_pos hr0 _).ne' this
  have hinj := ytow_injective hr hN htr
  rcases classify hN hAne hDne hR with ⟨hc, hcs⟩ | ⟨i, hc, hcs⟩
  · have h1 : ytow N r (k + 1) = N := by rw [hAv]; simp [hc, hcs]
    have : ytow N r (k + 2) = ytow N r 0 := by
      show r ^ ytow N r (k + 1) = r ^ N
      rw [h1, Real.rpow_natCast]
    exact absurd (hinj this) (by omega)
  · have h1 : ytow N r (k + 1) = ytow N r i := by
      rw [hAv, hc, Finset.sum_eq_single i]
      · simp [hcs]
      · intro b _ hb; simp [hcs, hb]
      · simp
    have := i.isLt
    exact absurd (hinj h1) (by omega)

theorem at_most_one_T (hSC : SchanuelConjecture) (hr : 1 < r) (hN : 1 ≤ N)
    (htr : Transcendental ℚ r) (i k : ℕ) (hi : Dependent N r i) (hk : Dependent N r k) :
    i = k := by
  classical
  by_contra hne
  have hex : ∃ j, Dependent N r j := ⟨i, hi⟩
  have hmin1 : ∀ l < Nat.find hex, ¬ Dependent N r l := fun l hl => Nat.find_min hex hl
  have hd1 := Nat.find_spec hex
  have hi1 : Nat.find hex ≤ i := Nat.find_min' hex hi
  have hk1 : Nat.find hex ≤ k := Nat.find_min' hex hk
  have hex2 : ∃ l, Nat.find hex < l ∧ Dependent N r l := by
    rcases Nat.eq_or_lt_of_le hi1 with h | h
    · exact ⟨k, by omega, hk⟩
    · exact ⟨i, h, hi⟩
  obtain ⟨h21, hd2⟩ := Nat.find_spec hex2
  have hmin2 : ∀ l, Nat.find hex < l → l < Nat.find hex2 → ¬ Dependent N r l :=
    fun l h1 h2 hd => Nat.find_min hex2 h2 ⟨h1, hd⟩
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt h21) with h | h
  · rw [← h] at hd2
    exact two_dep_consec hSC hr hN htr _ hd1 hd2 hmin1
  · exact two_dep_far hSC hr hN htr _ _ hd1 hd2 h hmin1 hmin2

end FTaux

open FTaux in
/-- Theorem FT. Assume SC, `r > 1`, `N ≥ 1`, and (FT-T) `r` transcendental or (FT-A) `N = 1`, `r` not an
integer. Then at most one index is dependent and `dim S_j ≥ j + 1`; under (FT-A) with `r` algebraic there is
no dependent index. -/
theorem FT (hSC : SchanuelConjecture) {N : ℕ} {r : ℝ} (hr : 1 < r) (hN : 1 ≤ N)
    (h : Transcendental ℚ r ∨ (N = 1 ∧ ∀ n : ℕ, r ≠ n)) :
    (∀ i j, Dependent N r i → Dependent N r j → i = j) ∧
      (∀ j, ((j + 1 : ℕ) : Cardinal) ≤ Module.rank ℚ (Sj N r j)) ∧
      (IsAlgebraic ℚ r → ∀ j, ¬ Dependent N r j) := by
  by_cases htr : Transcendental ℚ r
  · have h1 := at_most_one_T hSC hr hN htr
    refine ⟨h1, fun j => ?_, fun halg => absurd halg htr⟩
    have h2 := finrank_S0_two (y0_not_rat hN htr)
    have h3 : Module.finrank ℚ (Sj N r 0) + j ≤ Module.finrank ℚ (Sj N r j) + 1 := by
      by_cases hex : ∃ k, Dependent N r k
      · obtain ⟨k, hk⟩ := hex
        exact finrank_count_B k j (fun i _ _ hne hd => hne (h1 _ _ hd hk))
      · exact finrank_count_B 0 j (fun i _ _ _ hd => hex ⟨i, hd⟩)
    rw [← Module.finrank_eq_rank]
    exact_mod_cast (show j + 1 ≤ Module.finrank ℚ (Sj N r j) by omega)
  · have halg : IsAlgebraic ℚ r := not_not.mp htr
    obtain ⟨rfl, hnat⟩ := h.resolve_left htr
    have hnd := no_dep_alg hSC hr halg hnat
    refine ⟨fun i _ hi _ => absurd hi (hnd i), fun j => ?_, fun _ => hnd⟩
    have h3 := finrank_count_A (N := 1) (r := r) j (fun i _ _ => hnd i)
    have h4 := finrank_S0_pos (N := 1) (r := r)
    rw [← Module.finrank_eq_rank]
    exact_mod_cast (show j + 1 ≤ Module.finrank ℚ (Sj 1 r j) by omega)

/-- The case used in the chain: `N = 1`, `r ∈ (1, 2)`. -/
theorem FT_one (hSC : SchanuelConjecture) {r : ℝ} (hr : 1 < r) (hr2 : r < 2) (j : ℕ) :
    ((j + 1 : ℕ) : Cardinal) ≤ Module.rank ℚ (Sj 1 r j) := by
  refine (FT hSC hr le_rfl (Or.inr ⟨rfl, fun n hn => ?_⟩)).2.1 j
  subst hn
  have h1 : (1 : ℝ) < n := hr
  have h2 : (n : ℝ) < 2 := hr2
  have h3 : 1 < n := by exact_mod_cast h1
  have h4 : n < 2 := by exact_mod_cast h2
  omega

end

end SEANAT
