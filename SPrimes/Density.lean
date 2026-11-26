import SPrimes.RigidFamilies

namespace SPrimes

open SPCL Finset Filter Topology

section density

variable {k : ℕ} (M : Fin k → ℕ+ → ℕ+)

def fc (c : Fin k → ℕ) (n : ℕ+) : ℕ := ∑ i, c i * (M i n : ℕ)

def rigidSet : Set (Fin k → ℕ) := {c | c ≠ 0 ∧ IsRigid (pf (fc M c))}

variable {M}

lemma exists_ne_zero_of_ne {c : Fin k → ℕ} (hc : c ≠ 0) : ∃ i, c i ≠ 0 := by
  by_contra h; push Not at h; exact hc (funext h)

lemma fc_pos {c : Fin k → ℕ} (hc : c ≠ 0) (n : ℕ+) : 0 < fc M c n := by
  obtain ⟨i, hi⟩ := exists_ne_zero_of_ne hc
  unfold fc
  exact lt_of_lt_of_le (Nat.mul_pos (Nat.pos_of_ne_zero hi) (M i n).pos)
    (Finset.single_le_sum (f := fun i => c i * (M i n : ℕ)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i))

lemma fc_isNatFn (hM : ∀ i, IsNatural (M i)) {c : Fin k → ℕ} (hc : c ≠ 0) :
    IsNatFn (fc M c) := by
  have key : ∀ s : Finset (Fin k), s.Nonempty → (∀ i ∈ s, c i ≠ 0) →
      IsNatFn (fun n => ∑ i ∈ s, c i * (M i n : ℕ)) := by
    intro s hs
    induction hs using Finset.Nonempty.cons_induction with
    | singleton i =>
      intro h
      simpa using (IsNatFn.const' (Nat.pos_of_ne_zero (h i (mem_singleton_self i)))).mul
        (IsNatFn.of_isNatural (hM i))
    | cons i s hi hs ih =>
      intro h
      simp only [sum_cons]
      exact ((IsNatFn.const' (Nat.pos_of_ne_zero (h i (mem_cons_self i s)))).mul
        (IsNatFn.of_isNatural (hM i))).add (ih fun j hj => h j (mem_cons_of_mem hj))
  obtain ⟨i, hi⟩ := exists_ne_zero_of_ne hc
  have heq : fc M c = fun n => ∑ i ∈ univ.filter (fun i => c i ≠ 0), c i * (M i n : ℕ) := by
    funext n
    unfold fc
    rw [Finset.sum_filter_of_ne]
    intro j _ hj h0; rw [h0, zero_mul] at hj; exact hj rfl
  rw [heq]
  exact key _ ⟨i, by simpa using hi⟩ (fun j hj => (mem_filter.mp hj).2)

lemma not_mem_rigidSet {c : Fin k → ℕ} {p : ℕ} (hp : p.Prime)
    (hinf : {n : ℕ+ | p ∣ fc M c n}.Infinite) : c ∉ rigidSet M := by
  rintro ⟨hc, -, -, hfin⟩
  apply (hfin p hp).not_infinite
  convert hinf using 2 with n
  simp only [Set.mem_setOf_eq, pf_val (fc_pos hc)]

theorem prime_dichotomy (hM : ∀ i, IsNatural (M i)) {p : ℕ} (hp : p.Prime) :
    (∀ c, c ∉ rigidSet M) ∨ ∃ μ : Fin k → ZMod p, μ ≠ 0 ∧
      ∀ c : Fin k → ℕ, ∑ i, (c i : ZMod p) * μ i = 0 → c ∉ rigidSet M := by
  have hper : ∀ i, ∃ n₀ T : ℕ+, ∀ n, n₀ ≤ n → (M i (n + T) : ℕ) ≡ M i n [MOD p] :=
    fun i => evPeriodic (hM i) hp.pos
  choose n0 T hT using hper
  set N1 : ℕ+ := ⟨(∑ i, (n0 i : ℕ)) + 1, by omega⟩
  set TT : ℕ+ := ∏ i, T i
  have hN1 : ∀ i, n0 i ≤ N1 := fun i => by
    show (n0 i : ℕ) ≤ (∑ i, (n0 i : ℕ)) + 1
    have := Finset.single_le_sum (f := fun i => (n0 i : ℕ)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
    omega
  have hMper : ∀ i n, N1 ≤ n → (M i (n + TT) : ℕ) ≡ M i n [MOD p] := by
    intro i n hn
    have h := period_mul (g := fun n => (M i n : ℕ)) (hT i) (∏ j ∈ univ.erase i, T j) n
      (le_trans (hN1 i) hn)
    have e : (∏ j ∈ univ.erase i, T j) * T i = TT := by
      rw [mul_comm]; exact Finset.mul_prod_erase univ T (mem_univ i)
    rwa [e] at h
  have hfper : ∀ c n, N1 ≤ n → fc M c (n + TT) ≡ fc M c n [MOD p] := by
    intro c n hn
    rw [← ZMod.natCast_eq_natCast_iff]
    unfold fc; push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr (hMper i n hn)]
  by_cases hall : ∀ i n, N1 ≤ n → p ∣ (M i n : ℕ)
  · left
    intro c
    apply not_mem_rigidSet hp
    refine (Set.Ici_infinite N1).mono fun n hn => ?_
    simp only [Set.mem_setOf_eq]
    unfold fc
    exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (hall i n hn) _
  · right
    push Not at hall
    obtain ⟨i0, np, hnp, hnd⟩ := hall
    refine ⟨fun i => (M i np : ZMod p), fun h0 => hnd ?_, fun c hc => ?_⟩
    · have := congrFun h0 i0
      exact (ZMod.natCast_eq_zero_iff _ _).mp this
    · apply not_mem_rigidSet hp
      have hdiv : p ∣ fc M c np := by
        rw [← ZMod.natCast_eq_zero_iff]; unfold fc; push_cast; exact hc
      have hall' : ∀ j : ℕ+, p ∣ fc M c (np + j * TT) := fun j =>
        ((period_mul (g := fc M c) (hfper c) j np hnp).dvd_iff (dvd_refl p)).mpr hdiv
      have hinj : Function.Injective fun j : ℕ+ => np + j * TT := by
        intro x y hxy
        have : (np : ℕ) + x * TT = np + y * TT := by
          have := congrArg PNat.val hxy; simpa [PNat.add_coe, PNat.mul_coe] using this
        exact PNat.eq (Nat.eq_of_mul_eq_mul_right TT.pos (by omega))
      exact Set.infinite_of_injective_forall_mem hinj hall'

lemma card_hyperplane_compl {p : ℕ} [Fact p.Prime] (μ : Fin k → ZMod p) (hμ : μ ≠ 0) :
    (univ.filter fun x : Fin k → ZMod p => ∑ i, x i * μ i ≠ 0).card = p ^ k - p ^ (k - 1) := by
  classical
  set L : (Fin k → ZMod p) →ₗ[ZMod p] ZMod p :=
    { toFun := fun x => ∑ i, x i * μ i
      map_add' := fun x y => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r x => by simp [Finset.mul_sum, mul_assoc] }
  obtain ⟨i0, hi0⟩ : ∃ i, μ i ≠ 0 := by
    by_contra h; push Not at h; exact hμ (funext h)
  have hsurj : Function.Surjective L := fun t => ⟨Pi.single i0 (t / μ i0), by
    simp [L, Pi.single_apply, div_mul_cancel₀ _ hi0]⟩
  have hrange : Module.finrank (ZMod p) (LinearMap.range L) = 1 := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self]
  have hrn := LinearMap.finrank_range_add_finrank_ker L
  rw [hrange, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
  have hker : Fintype.card (LinearMap.ker L) = p ^ (k - 1) := by
    rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]; congr 1; omega
  have hkerF : (univ.filter fun x : Fin k → ZMod p => ∑ i, x i * μ i = 0).card = p ^ (k - 1) := by
    rw [← hker, Fintype.card_subtype]
    congr 1
    ext x; simp [L, LinearMap.mem_ker]
  have htot : (univ : Finset (Fin k → ZMod p)).card = p ^ k := by
    simp [Finset.card_univ, ZMod.card]
  have := Finset.filter_card_add_filter_neg_card_eq_card
    (s := (univ : Finset (Fin k → ZMod p))) (fun x => ∑ i, x i * μ i = 0)
  rw [hkerF, htot] at this
  simp only [ne_eq]
  omega

lemma card_residue_le {Q H : ℕ} (hQ : 0 < Q) (t : ZMod Q) :
    ((range H).filter fun x : ℕ => ((x : ℕ) : ZMod Q) = t).card ≤ H / Q + 1 := by
  calc ((range H).filter fun x : ℕ => ((x : ℕ) : ZMod Q) = t).card ≤ (range (H / Q + 1)).card := by
        apply Finset.card_le_card_of_injOn (fun x => x / Q)
        · intro x hx
          simp only [coe_filter, mem_range, Set.mem_setOf_eq] at hx
          simp only [coe_range, Set.mem_Iio]
          exact Nat.lt_succ_of_le (Nat.div_le_div_right hx.1.le)
        · intro x hx y hy hxy
          simp only [coe_filter, mem_range, Set.mem_setOf_eq] at hx hy
          have hm : x % Q = y % Q := by
            have := hx.2.trans hy.2.symm
            exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp this
          simp only at hxy
          rw [← Nat.div_add_mod x Q, ← Nat.div_add_mod y Q, hxy, hm]
    _ = H / Q + 1 := card_range _

def box (k H : ℕ) : Finset (Fin k → ℕ) := Fintype.piFinset fun _ => range H

lemma card_box_filter_le {Q H : ℕ} (hQ : 0 < Q) (G : Finset (Fin k → ZMod Q)) :
    ((box k H).filter fun c => (fun i => (c i : ZMod Q)) ∈ G).card ≤ G.card * (H / Q + 1) ^ k := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (s := (box k H).filter fun c => (fun i => (c i : ZMod Q)) ∈ G)
    (f := fun c => fun i => (c i : ZMod Q)) (t := G) (fun c hc => (mem_filter.mp hc).2)]
  calc ∑ r ∈ G, (((box k H).filter fun c => (fun i => (c i : ZMod Q)) ∈ G).filter
        fun c => (fun i => (c i : ZMod Q)) = r).card
      ≤ ∑ _r ∈ G, (H / Q + 1) ^ k := by
        refine Finset.sum_le_sum fun r _ => ?_
        calc _ ≤ (Fintype.piFinset fun i => (range H).filter fun x : ℕ => ((x : ℕ) : ZMod Q) = r i).card := by
              apply Finset.card_le_card
              intro c hc
              simp only [mem_filter, box, Fintype.mem_piFinset] at hc
              simp only [Fintype.mem_piFinset, mem_filter]
              exact fun i => ⟨hc.1.1 i, congrFun hc.2 i⟩
          _ = ∏ i, ((range H).filter fun x : ℕ => ((x : ℕ) : ZMod Q) = r i).card := Fintype.card_piFinset _
          _ ≤ ∏ _i : Fin k, (H / Q + 1) := Finset.prod_le_prod' fun i _ => card_residue_le hQ _
          _ = (H / Q + 1) ^ k := by simp
    _ = G.card * (H / Q + 1) ^ k := by simp

lemma card_good (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (μ : ∀ p : ℕ, Fin k → ZMod p)
    (hμ : ∀ p ∈ P, μ p ≠ 0) [NeZero (∏ p : P, (p : ℕ))] :
    (univ.filter fun r : Fin k → ZMod (∏ p : P, (p : ℕ)) =>
        ∀ p : P, ∑ i, ((r i).cast : ZMod (p : ℕ)) * μ p i ≠ 0).card =
      ∏ p : P, ((p : ℕ) ^ k - (p : ℕ) ^ (k - 1)) := by
  classical
  haveI hNZ : ∀ p : P, NeZero (p : ℕ) := fun p => ⟨(hP p p.2).ne_zero⟩
  have hcop : Pairwise (Function.onFun Nat.Coprime fun p : P => (p : ℕ)) := fun p q hpq =>
    (Nat.coprime_primes (hP p p.2) (hP q q.2)).mpr (fun h => hpq (Subtype.ext h))
  set e := ZMod.prodEquivPi (fun p : P => (p : ℕ)) hcop
  set Φ : (Fin k → ZMod (∏ p : P, (p : ℕ))) ≃ (∀ p : P, Fin k → ZMod (p : ℕ)) :=
    (Equiv.piCongrRight fun _ => e.toEquiv).trans (Equiv.piComm _)
  have hΦ : ∀ r p i, Φ r p i = ((r i).cast : ZMod (p : ℕ)) := by
    intro r p i
    show e (r i) p = _
    rw [ZMod.prodEquivPi_apply, ZMod.castHom_apply]
  set S : ∀ p : P, Finset (Fin k → ZMod (p : ℕ)) := fun p =>
    univ.filter fun x => ∑ i, x i * μ p i ≠ 0
  have hmap : (univ.filter fun r : Fin k → ZMod (∏ p : P, (p : ℕ)) =>
      ∀ p : P, ∑ i, ((r i).cast : ZMod (p : ℕ)) * μ p i ≠ 0).map Φ.toEmbedding =
      Fintype.piFinset S := by
    ext y
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.coe_toEmbedding, Fintype.mem_piFinset, S]
    constructor
    · rintro ⟨r, hr, rfl⟩ p
      have := hr p
      simp only [hΦ]; exact this
    · intro hy
      refine ⟨Φ.symm y, fun p => ?_, Φ.apply_symm_apply y⟩
      have := hy p
      rw [← Φ.apply_symm_apply y] at this
      simp only [hΦ] at this; exact this
  rw [← Finset.card_map Φ.toEmbedding, hmap, Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun p _ => ?_
  haveI : Fact (p : ℕ).Prime := ⟨hP p p.2⟩
  exact card_hyperplane_compl (μ p) (hμ p p.2)

lemma prod_primes_small {δ : ℝ} (hδ : 0 < δ) :
    ∃ Y, ∏ p ∈ Nat.primesBelow Y, (1 - 1 / (p : ℝ)) < δ := by
  have hdiv := (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun n => by
    simp only [Set.indicator]; split_ifs <;> positivity)).mp not_summable_one_div_on_primes
  obtain ⟨Y, hY⟩ := eventually_atTop.mp ((tendsto_atTop.mp hdiv) (-Real.log δ + 1))
  refine ⟨Y, ?_⟩
  have hS : ∑ p ∈ Nat.primesBelow Y, (1 / (p : ℝ)) = ∑ n ∈ range Y,
      Set.indicator {p | p.Prime} (fun n : ℕ => (1 : ℝ) / n) n := by
    rw [Nat.primesBelow, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp [Set.indicator]
  have h1 : ∏ p ∈ Nat.primesBelow Y, (1 - 1 / (p : ℝ)) ≤
      ∏ p ∈ Nat.primesBelow Y, Real.exp (-(1 / (p : ℝ))) := by
    apply Finset.prod_le_prod
    · intro p hp
      have := (Nat.prime_of_mem_primesBelow hp).two_le
      have : (2 : ℝ) ≤ p := by exact_mod_cast this
      rw [sub_nonneg, div_le_one (by linarith)]; linarith
    · intro p _
      have := Real.add_one_le_exp (-(1 / (p : ℝ)))
      linarith
  rw [← Real.exp_sum, Finset.sum_neg_distrib, hS] at h1
  have h2 := hY Y le_rfl
  calc _ ≤ _ := h1
    _ < Real.exp (Real.log δ) := Real.exp_lt_exp.mpr (by linarith)
    _ = δ := Real.exp_log hδ

open scoped Classical in

theorem thm_4_1 (hk : 1 ≤ k) (hM : ∀ i, IsNatural (M i)) :
    Tendsto (fun H : ℕ => ((((box k H).filter fun c => c ∈ rigidSet M).card : ℕ) : ℝ) / (H : ℝ) ^ k)
      atTop (𝓝 0) := by
  classical
  by_cases hA : ∃ p : ℕ, p.Prime ∧ ∀ c, c ∉ rigidSet M
  · obtain ⟨p, -, hR⟩ := hA
    have : ∀ H, ((box k H).filter fun c => c ∈ rigidSet M) = ∅ := fun H => by
      ext c; simp [hR c]
    simp only [this, card_empty, Nat.cast_zero, zero_div]
    exact tendsto_const_nhds
  push Not at hA
  have hB : ∀ p : ℕ, p.Prime → ∃ μ : Fin k → ZMod p, μ ≠ 0 ∧
      ∀ c : Fin k → ℕ, ∑ i, (c i : ZMod p) * μ i = 0 → c ∉ rigidSet M := fun p hp =>
    (prime_dichotomy hM hp).resolve_left fun h => by
      obtain ⟨c, hc⟩ := hA p hp; exact h c hc
  set μ : ∀ p : ℕ, Fin k → ZMod p := fun p =>
    if hp : p.Prime then Classical.choose (hB p hp) else 0
  have hμ : ∀ p : ℕ, p.Prime → μ p ≠ 0 ∧
      ∀ c : Fin k → ℕ, ∑ i, (c i : ZMod p) * μ p i = 0 → c ∉ rigidSet M := fun p hp => by
    simp only [μ, dif_pos hp]; exact Classical.choose_spec (hB p hp)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨Y, hY⟩ := prod_primes_small (δ := ε / 2 ^ k) (by positivity)
  set P := Nat.primesBelow Y
  have hPp : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primesBelow hp
  set Q := ∏ p : P, (p : ℕ)
  have hQ : 0 < Q := Finset.prod_pos fun p _ => (hPp p p.2).pos
  haveI : NeZero Q := ⟨hQ.ne'⟩
  set G := univ.filter fun r : Fin k → ZMod Q => ∀ p : P, ∑ i, ((r i).cast : ZMod (p : ℕ)) * μ p i ≠ 0
  have hG : G.card = ∏ p : P, ((p : ℕ) ^ k - (p : ℕ) ^ (k - 1)) :=
    card_good P hPp μ (fun p hp => (hμ p (hPp p hp)).1)
  refine ⟨Q + 1, fun H hH => ?_⟩
  have hH0 : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)

  have hsub : ((box k H).filter fun c => c ∈ rigidSet M) ⊆
      (box k H).filter fun c => (fun i => (c i : ZMod Q)) ∈ G := by
    intro c hc
    simp only [mem_filter] at hc ⊢
    refine ⟨hc.1, ?_⟩
    simp only [G, mem_filter, mem_univ, true_and]
    intro p h0
    apply (hμ p (hPp p p.2)).2 c _ hc.2
    have hdvd : (p : ℕ) ∣ Q := Finset.dvd_prod_of_mem (fun p : P => (p : ℕ)) (mem_univ p)
    simpa [ZMod.cast_natCast hdvd] using h0
  have hcount := (Finset.card_le_card hsub).trans (card_box_filter_le hQ G)
  rw [hG] at hcount

  set Pr : ℝ := ∏ p ∈ P, (1 - 1 / (p : ℝ)) with hPr
  have hprod : ((∏ p : P, ((p : ℕ) ^ k - (p : ℕ) ^ (k - 1)) : ℕ) : ℝ) = (Q : ℝ) ^ k * Pr := by
    have hQc : (Q : ℝ) = ∏ p : P, ((p : ℕ) : ℝ) := by simp [Q, Nat.cast_prod]
    rw [Nat.cast_prod, hQc, ← Finset.prod_pow, hPr,
      ← Finset.prod_coe_sort P (fun p : ℕ => 1 - 1 / (p : ℝ)), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    have hp2 := (hPp p p.2).two_le
    have hle : (p : ℕ) ^ (k - 1) ≤ (p : ℕ) ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.cast_sub hle]
    have hp0 : ((p : ℕ) : ℝ) ≠ 0 := by
      have : (0 : ℝ) < (p : ℕ) := by exact_mod_cast (by omega : 0 < (p : ℕ))
      exact this.ne'
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    push_cast
    field_simp
    ring
  have hP0 : 0 ≤ Pr := Finset.prod_nonneg fun p hp => by
    have := (hPp p hp).two_le
    have : (2 : ℝ) ≤ p := by exact_mod_cast this
    rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hdivle : ((H / Q + 1 : ℕ) : ℝ) ≤ ((H : ℝ) + Q) / Q := by
    rw [le_div_iff₀ hQ0]
    have : ((H / Q : ℕ) : ℝ) * Q ≤ H := by exact_mod_cast Nat.div_mul_le_self H Q
    push_cast; nlinarith
  have hHQ : (H : ℝ) + Q ≤ 2 * H := by
    have : (Q : ℝ) ≤ H := by exact_mod_cast (by omega : Q ≤ H)
    linarith
  have h1 : ((((box k H).filter fun c => c ∈ rigidSet M).card : ℕ) : ℝ) ≤
      ((Q : ℝ) ^ k * Pr) * ((H / Q + 1 : ℕ) : ℝ) ^ k := by
    rw [← hprod]; exact_mod_cast hcount
  have hb0 : (0 : ℝ) ≤ ((H / Q + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hnum : ((((box k H).filter fun c => c ∈ rigidSet M).card : ℕ) : ℝ) ≤
      2 ^ k * (H : ℝ) ^ k * Pr := by
    calc _ ≤ ((Q : ℝ) ^ k * Pr) * ((H / Q + 1 : ℕ) : ℝ) ^ k := h1
      _ ≤ ((Q : ℝ) ^ k * Pr) * (((H : ℝ) + Q) / Q) ^ k := by gcongr
      _ = Pr * ((H : ℝ) + Q) ^ k := by rw [div_pow]; field_simp
      _ ≤ Pr * (2 * (H : ℝ)) ^ k := by gcongr
      _ = 2 ^ k * (H : ℝ) ^ k * Pr := by rw [mul_pow]; ring
  have hHk : (0 : ℝ) < (H : ℝ) ^ k := pow_pos hH0 k
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hHk]
  calc _ ≤ 2 ^ k * (H : ℝ) ^ k * Pr := hnum
    _ < 2 ^ k * (H : ℝ) ^ k * (ε / 2 ^ k) := by gcongr
    _ = ε * (H : ℝ) ^ k := by field_simp

end density

end SPrimes
