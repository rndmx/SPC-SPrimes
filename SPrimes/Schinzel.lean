import SPrimes.Transfer

namespace SPrimes

open SPCL ArithmeticFunction Polynomial

namespace Expr

def IsPoly : Expr → Prop
  | var => True
  | const _ => True
  | add y z => y.IsPoly ∧ z.IsPoly
  | mul y z => y.IsPoly ∧ z.IsPoly
  | pow _ _ => False

lemma poly_moduli (e : Expr) (he : e.IsPoly) (n : ℕ+) :
    ∀ M, e.Req n M ∧ ∀ M', e.LeafMod n M M' → M' = M := by
  induction e with
  | var => intro M; exact ⟨trivial, fun M' h => h⟩
  | const a => intro M; exact ⟨trivial, fun M' h => h.elim⟩
  | add y z ihy ihz =>
    intro M
    obtain ⟨a1, b1⟩ := ihy he.1 M; obtain ⟨a2, b2⟩ := ihz he.2 M
    exact ⟨⟨a1, a2⟩, fun M' h => h.elim (b1 M') (b2 M')⟩
  | mul y z ihy ihz =>
    intro M
    obtain ⟨a1, b1⟩ := ihy he.1 M; obtain ⟨a2, b2⟩ := ihz he.2 M
    exact ⟨⟨a1, a2⟩, fun M' h => h.elim (b1 M') (b2 M')⟩
  | pow y z _ _ => exact he.elim

lemma req_pow_tower {y z : Expr} (hz : ¬ z.IsConstLeaf) (n : ℕ+) (M : ℕ) :
    (pow y z).Req n M ↔ y.Req n M ∧ z.Req n (carmichael (bPart M (y.val n))) ∧
      ∀ p, p.Prime → p ∣ aPart M (y.val n) →
        M.factorization p ≤ z.val n * (y.val n).factorization p := by
  simp only [Req, if_neg hz]

lemma leafMod_pow_tower {y z : Expr} (hz : ¬ z.IsConstLeaf) (n : ℕ+) (M M' : ℕ) :
    (pow y z).LeafMod n M M' ↔
      y.LeafMod n M M' ∨ z.LeafMod n (carmichael (bPart M (y.val n))) M' := by
  simp only [LeafMod, if_neg hz]

end Expr

open Expr

theorem exists_polyExpr (P : ℕ[X]) (hP : P ≠ 0) :
    ∃ e : Expr, e.IsPoly ∧ ∀ n : ℕ+, e.val n = P.eval (n : ℕ) := by
  refine Polynomial.recOnHorner (M := fun P => P ≠ 0 →
    ∃ e : Expr, e.IsPoly ∧ ∀ n : ℕ+, e.val n = P.eval (n : ℕ)) P ?_ ?_ ?_ hP
  · intro h; exact absurd rfl h
  · intro p a _ ha ih _
    by_cases hp : p = 0
    · subst hp
      exact ⟨const ⟨a, Nat.pos_of_ne_zero ha⟩, trivial, fun n => by simp⟩
    · obtain ⟨e, he, hev⟩ := ih hp
      exact ⟨add e (const ⟨a, Nat.pos_of_ne_zero ha⟩), ⟨he, trivial⟩, fun n => by simp [hev]⟩
  · intro p hp ih _
    obtain ⟨e, he, hev⟩ := ih hp
    exact ⟨mul e var, ⟨he, trivial⟩, fun n => by simp [hev]⟩

lemma eval_le_mul_pow (P : ℕ[X]) {n : ℕ} (hn : 1 ≤ n) :
    P.eval n ≤ P.eval 1 * n ^ P.natDegree := by
  rw [eval_eq_sum_range, eval_eq_sum_range, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  simp only [one_pow, mul_one]
  exact Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right hn (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))

lemma eventually_mul_pow_lt_two_pow (C d : ℕ) : ∃ N, ∀ n ≥ N, C * n ^ d < 2 ^ n := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt d (r := (2 : ℝ)) one_lt_two
  have hε : (0 : ℝ) < 1 / ((C : ℝ) + 1) := by positivity
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp h) _ hε
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  rw [div_lt_div_iff₀ h2 (by positivity)] at h1
  have h3 : ((C * n ^ d : ℕ) : ℝ) < ((2 ^ n : ℕ) : ℝ) := by
    push_cast
    nlinarith [show (0 : ℝ) ≤ (n : ℝ) ^ d by positivity]
  exact_mod_cast h3

lemma finite_eval_eq_one (P : ℕ[X]) (hP : P ≠ 1) : {x : ℕ | P.eval x = 1}.Finite := by
  set Q : ℤ[X] := P.map (Nat.castRingHom ℤ) - 1 with hQdef
  have hQ : Q ≠ 0 := by
    intro h
    apply hP
    apply Polynomial.map_injective (Nat.castRingHom ℤ) Nat.cast_injective
    rw [Polynomial.map_one]; exact sub_eq_zero.mp h
  have hfin := (Polynomial.finite_setOf_isRoot hQ).preimage
    (f := fun x : ℕ => (x : ℤ)) Nat.cast_injective.injOn
  refine hfin.subset ?_
  intro x hx
  simp only [Set.mem_setOf_eq] at hx
  simp only [Set.mem_preimage, Set.mem_setOf_eq, IsRoot, hQdef, eval_sub, eval_one,
    eval_natCast_map]
  rw [Nat.cast_id, hx]; simp

lemma factorization_pred_le {a n s p : ℕ} (ha : 2 ≤ a) (hs1 : 1 ≤ s) (hs : s < 2 ^ (n + 1))
    (hp : p.Prime) (hpa : p ∣ a) : (a ^ a ^ n + s).factorization p ≤ n := by
  set t := s.factorization p
  have ht : t ≤ n := by
    by_contra hcon
    push Not at hcon
    have h1 : p ^ (n + 1) ≤ s :=
      le_trans (Nat.pow_le_pow_right hp.pos hcon) (Nat.ordProj_le p (by omega))
    have h2 : 2 ^ (n + 1) ≤ p ^ (n + 1) := Nat.pow_le_pow_left hp.two_le _
    omega
  have hdvd : p ^ (t + 1) ∣ a ^ a ^ n := by
    have h1 : t + 1 ≤ a ^ n := by
      have : n < 2 ^ n := Nat.lt_two_pow_self
      have : 2 ^ n ≤ a ^ n := Nat.pow_le_pow_left ha n
      omega
    exact (pow_dvd_pow p h1).trans (pow_dvd_pow_of_dvd hpa _)
  have hnd : ¬ p ^ (t + 1) ∣ s := Nat.pow_succ_factorization_not_dvd (by omega) hp
  have hnd' : ¬ p ^ (t + 1) ∣ a ^ a ^ n + s := fun h => hnd ((Nat.dvd_add_right hdvd).mp h)
  by_contra hcon
  push Not at hcon
  exact hnd' ((hp.pow_dvd_iff_le_factorization (by positivity)).mpr (by omega))

def schinzelExpr (A : ℕ+) (e : Expr) : Expr := add (pow (const A) (pow (const A) var)) e

lemma schinzelExpr_val (A : ℕ+) (e : Expr) (n : ℕ+) :
    (schinzelExpr A e).val n = (A : ℕ) ^ (A : ℕ) ^ (n : ℕ) + e.val n := by
  simp [schinzelExpr]

theorem schinzel_step {A : ℕ+} (ha : 2 ≤ (A : ℕ)) {e : Expr} (he : e.IsPoly) (n : ℕ+)
    (hP2 : 2 ≤ e.val n) (hPn : e.val n < 2 ^ ((n : ℕ) + 1))
    (hq : ((schinzelExpr A e).val n).Prime) (k : ℕ) :
    let q := (schinzelExpr A e).val n
    q ∣ (schinzelExpr A e).val
      ⟨n + k * Nat.lcm q (Nat.lcm (q - 1) (carmichael (q - 1))), Nat.add_pos_left n.pos _⟩ := by
  intro q
  set a : ℕ := (A : ℕ) with ha_def
  have hqv : q = a ^ a ^ (n : ℕ) + e.val n := schinzelExpr_val A e n
  have haq : a < q := by
    have : a ≤ a ^ a ^ (n : ℕ) := Nat.le_self_pow (by positivity) a
    omega
  have hqa : ¬ q ∣ a := fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega)
  have hA1 : aPart q a = 1 := by
    unfold aPart
    exact Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqa)
  have hB : bPart q a = q := by unfold bPart; rw [hA1, Nat.div_one]
  have hlq : carmichael q = q - 1 := carmichael_prime hq
  have hnl : ¬ (pow (const A) var).IsConstLeaf := fun h => h
  have hvl : ¬ (var).IsConstLeaf := fun h => h
  set L := Nat.lcm q (Nat.lcm (q - 1) (carmichael (q - 1)))
  obtain ⟨hreqP, hleafP⟩ := e.poly_moduli he n q

  have hreq : (schinzelExpr A e).Req n q := by
    refine ⟨?_, hreqP⟩
    rw [req_pow_tower hnl]
    refine ⟨trivial, ?_, ?_⟩
    · show (pow (const A) var).Req n (carmichael (bPart q a))
      rw [hB, hlq, req_pow_tower hvl]
      refine ⟨trivial, trivial, fun p hp hpA => ?_⟩
      show (q - 1).factorization p ≤ (n : ℕ) * a.factorization p
      have hpa : p ∣ a := prime_dvd_of_dvd_aPart hp hpA
      have hq1 : q - 1 = a ^ a ^ (n : ℕ) + (e.val n - 1) := by omega
      have h1 := factorization_pred_le (n := (n : ℕ)) ha (by omega : 1 ≤ e.val n - 1) (by omega) hp hpa
      rw [← hq1] at h1
      have h2 : 1 ≤ a.factorization p :=
        (hp.dvd_iff_one_le_factorization (by omega)).mp hpa
      nlinarith
    · intro p hp hpA
      exfalso
      have : p ∣ 1 := by
        have := hpA; simp only [val_const] at this; rwa [hA1] at this
      exact hp.one_lt.ne' (Nat.dvd_one.mp this)

  have hleaf : ∀ M', (schinzelExpr A e).LeafMod n q M' → M' ∣ L := by
    intro M' h
    rcases h with h | h
    · rw [leafMod_pow_tower hnl] at h
      rcases h with h | h
      · exact h.elim
      · have h' : (pow (const A) var).LeafMod n (q - 1) M' := by
          have : carmichael (bPart q ((const A).val n)) = q - 1 := by
            simp only [val_const]; rw [hB, hlq]
          rw [← this]; exact h
        rw [leafMod_pow_tower hvl] at h'
        rcases h' with h' | h'
        · exact h'.elim
        · have hM' : M' = carmichael (bPart (q - 1) a) := h'
          rw [hM']
          exact (carmichael_dvd (bPart_dvd _ _)).trans
            ((Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_right _ _))
    · rw [hleafP M' h]; exact Nat.dvd_lcm_left _ _
  have hnm : n ≤ (⟨n + k * L, Nat.add_pos_left n.pos _⟩ : ℕ+) := by
    show (n : ℕ) ≤ n + k * L; omega
  have := (schinzelExpr A e).transfer q n _ hq.pos hnm hreq fun M' hM' => by
    show (n : ℕ) + k * L ≡ n [MOD M']
    exact ((Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mpr
      (by rw [Nat.add_sub_cancel_left]; exact (hleaf M' hM').mul_left k)).symm
  exact (this.dvd_iff (dvd_refl q)).mpr (dvd_refl q)

theorem prop_3_6 {a : ℕ} (ha : 2 ≤ a) {P : ℕ[X]} (hP0 : P ≠ 0) (hP1 : P ≠ 1) :
    ∃ f : ℕ+ → ℕ+, IsNatural f ∧ (∀ n : ℕ+, (f n : ℕ) = a ^ a ^ (n : ℕ) + P.eval (n : ℕ)) ∧
      ∃ n₀ : ℕ+, ∀ n, n₀ ≤ n → (f n : ℕ).Prime → ∀ k : ℕ,
        (f n : ℕ) ∣ (f ⟨n + k * Nat.lcm (f n : ℕ) (Nat.lcm ((f n : ℕ) - 1)
          (carmichael ((f n : ℕ) - 1))), Nat.add_pos_left n.pos _⟩ : ℕ) := by
  obtain ⟨e, he, hev⟩ := exists_polyExpr P hP0
  set A : ℕ+ := ⟨a, by omega⟩
  refine ⟨(schinzelExpr A e).eval, isNatural_eval _, fun n => ?_, ?_⟩
  · have := schinzelExpr_val A e n; rw [hev] at this; exact this
  obtain ⟨N2, hN2⟩ := (finite_eval_eq_one P hP1).bddAbove
  obtain ⟨N3, hN3⟩ := eventually_mul_pow_lt_two_pow (P.eval 1) P.natDegree
  refine ⟨⟨N2 + N3 + 1, by omega⟩, fun n hn hq k => ?_⟩
  have hn' : N2 + N3 + 1 ≤ (n : ℕ) := hn
  have hP1n : 1 ≤ e.val n := e.val_pos n
  have hPne : e.val n ≠ 1 := by
    rw [hev]; intro h
    have := hN2 (show (n : ℕ) ∈ {x : ℕ | P.eval x = 1} from h); omega
  have hPlt : e.val n < 2 ^ ((n : ℕ) + 1) := by
    rw [hev]
    have h1 := eval_le_mul_pow P (n.pos)
    have h2 := hN3 n (by omega)
    have h3 : 2 ^ (n : ℕ) < 2 ^ ((n : ℕ) + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  exact schinzel_step (A := A) ha he n (by omega) hPlt hq k

theorem prop_3_6_composite {a : ℕ} (ha : 2 ≤ a) {P : ℕ[X]} (hP0 : P ≠ 0) (hP1 : P ≠ 1) :
    {n : ℕ+ | ¬ (a ^ a ^ (n : ℕ) + P.eval (n : ℕ)).Prime}.Infinite := by
  obtain ⟨f, -, hfv, n₀, hn₀⟩ := prop_3_6 ha hP0 hP1
  have hsm : StrictMono fun n : ℕ+ => (f n : ℕ) := by
    obtain ⟨e, -, hev⟩ := exists_polyExpr P hP0
    intro m n hmn
    simp only [hfv]
    have h1 : a ^ (m : ℕ) < a ^ (n : ℕ) := Nat.pow_lt_pow_right (by omega) hmn
    have h2 : a ^ a ^ (m : ℕ) < a ^ a ^ (n : ℕ) := Nat.pow_lt_pow_right (by omega) h1
    have h3 : P.eval (m : ℕ) ≤ P.eval (n : ℕ) := by
      rw [← hev, ← hev]; exact e.val_mono hmn.le
    omega
  simp_rw [← hfv]
  by_cases h : ∃ n : ℕ+, n₀ ≤ n ∧ (f n : ℕ).Prime
  · obtain ⟨n, hn, hq⟩ := h
    set q := (f n : ℕ)
    set L := Nat.lcm q (Nat.lcm (q - 1) (carmichael (q - 1)))
    have hL : 0 < L := Nat.lcm_pos hq.pos (Nat.lcm_pos (by have := hq.two_le; omega)
      (carmichael_pos (by have := hq.two_le; omega)))
    let g : ℕ → ℕ+ := fun k => ⟨n + (k + 1) * L, Nat.add_pos_left n.pos _⟩
    have hinj : Function.Injective g := by
      intro x y hxy
      have : (n : ℕ) + (x + 1) * L = n + (y + 1) * L := congrArg PNat.val hxy
      have := Nat.eq_of_mul_eq_mul_right hL (by omega : (x + 1) * L = (y + 1) * L)
      omega
    refine Set.infinite_of_injective_forall_mem hinj fun k hprime => ?_
    have hdvd := hn₀ n hn hq (k + 1)
    have hlt : q < (f (g k) : ℕ) := hsm (show n < g k by
      show (n : ℕ) < n + (k + 1) * L; have : 0 < (k + 1) * L := by positivity
      omega)
    rcases hprime.eq_one_or_self_of_dvd q hdvd with h1 | h1
    · exact hq.ne_one h1
    · omega
  · push Not at h
    exact (Set.Ici_infinite n₀).mono fun n hn => h n hn

end SPrimes
