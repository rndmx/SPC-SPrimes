import SPrimes.InfinityIndex

/-!
# Section 10.3 (paper v65): finite quotients of `(I, +, ×, ∧)`

* `PairRel i₀ P`: the relation `n = n'` or (`n, n' ≥ i₀` and `n ≡ n' (mod P)`).
* `IsCongr r`: `r` is an equivalence relation compatible with `+`, `×`, `∧`.
* Proposition 10.8 (`prop:quot`): `prop_quot` (existence and uniqueness of the pair) and
  `prop_quot_converse`.
* Remarks after it: `pair_index_period`, `IsCongr.apply_natural`, `thm_index_via_quot`,
  `pairRel_refines_iff`, `pairRel_inf`.
* Corollary 10.9 (`cor:sharp`): `cor_sharp`, `cor_sharp_threshold`.
-/

namespace SPrimes

open SPCL ArithmeticFunction

/-- `n + k` for `n ∈ I`, `k ∈ ℕ`. -/
def shift (n : ℕ+) (k : ℕ) : ℕ+ := ⟨(n : ℕ) + k, by have := n.pos; omega⟩

@[simp] lemma shift_coe (n : ℕ+) (k : ℕ) : ((shift n k : ℕ+) : ℕ) = n + k := rfl

/-- The relation of a pair `(i₀, P)` in Proposition 10.8. -/
def PairRel (i₀ P : ℕ) (n n' : ℕ+) : Prop :=
  n = n' ∨ (i₀ ≤ (n : ℕ) ∧ i₀ ≤ (n' : ℕ) ∧ (n : ℕ) ≡ n' [MOD P])

/-- An equivalence relation on `I` compatible with `+`, `×` and `∧`. -/
structure IsCongr (r : ℕ+ → ℕ+ → Prop) : Prop where
  equiv : Equivalence r
  add : ∀ {a a' b b'}, r a a' → r b b' → r (a + b) (a' + b')
  mul : ∀ {a a' b b'}, r a a' → r b b' → r (a * b) (a' * b')
  pow : ∀ {a a' b b'}, r a a' → r b b' → r (a ^ (b : ℕ)) (a' ^ (b' : ℕ))

lemma PairRel.modEq {i₀ P : ℕ} {n n' : ℕ+} (h : PairRel i₀ P n n') : (n : ℕ) ≡ n' [MOD P] := by
  rcases h with rfl | ⟨-, -, h⟩
  · rfl
  · exact h

lemma pairRel_shift_self {i₀ P : ℕ} {n : ℕ+} (h : i₀ ≤ (n : ℕ)) (k : ℕ) :
    PairRel i₀ P n (shift n (k * P)) :=
  Or.inr ⟨h, by simp; omega, by simp [Nat.ModEq, Nat.add_mul_mod_self_right]⟩

lemma shift_ne_self {n : ℕ+} {k : ℕ} (hk : 0 < k) : n ≠ shift n k := by
  intro h; have := congrArg PNat.val h; simp at this; omega

/-! ### Uniqueness of the pair -/

lemma pairRel_eq_of_iff {a Q b R : ℕ} (hQ : 0 < Q) (hR : 0 < R) (ha : 0 < a) (hb : 0 < b)
    (h : ∀ n n', PairRel a Q n n' ↔ PairRel b R n n') : a = b ∧ Q = R := by
  have key : ∀ {a Q b R : ℕ}, 0 < Q → 0 < a →
      (∀ n n', PairRel a Q n n' → PairRel b R n n') → b ≤ a ∧ R ∣ Q := by
    intro a Q b R hQ ha h
    let n : ℕ+ := ⟨a, ha⟩
    have h1 := h n (shift n (1 * Q)) (pairRel_shift_self le_rfl 1)
    rcases h1 with h1 | ⟨h1, -, h2⟩
    · exact absurd h1 (shift_ne_self (by omega))
    · refine ⟨h1, ?_⟩
      have := (Nat.modEq_iff_dvd' (by simp)).mp h2
      simpa [n] using this
  obtain ⟨h1, h2⟩ := key hQ ha fun n n' => (h n n').mp
  obtain ⟨h3, h4⟩ := key hR hb fun n n' => (h n n').mpr
  exact ⟨le_antisymm h3 h1, Nat.dvd_antisymm h4 h2⟩

/-! ### Proposition 10.8, direct part -/

section Direct

variable {r : ℕ+ → ℕ+ → Prop} (hr : IsCongr r)
include hr

lemma IsCongr.shiftRel {a b : ℕ+} (h : r a b) (k : ℕ) : r (shift a k) (shift b k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have e1 : shift a 0 = a := PNat.eq (by simp)
    have e2 : shift b 0 = b := PNat.eq (by simp)
    rw [e1, e2]; exact h
  · have := hr.add h (hr.equiv.refl ⟨k, hk⟩)
    have e1 : shift a k = a + ⟨k, hk⟩ := PNat.eq (by simp)
    have e2 : shift b k = b + ⟨k, hk⟩ := PNat.eq (by simp)
    rw [e1, e2]; exact this

/-- If `r i₀ (i₀ + P)`, then `r n (n + k P)` for all `n ≥ i₀` and `k ≥ 0`. -/
lemma IsCongr.periodic {i₀ : ℕ+} {P : ℕ} (h0 : r i₀ (shift i₀ P)) {n : ℕ+} (hn : i₀ ≤ n) :
    ∀ k, r n (shift n (k * P)) := by
  have base : ∀ m : ℕ+, i₀ ≤ m → r m (shift m P) := by
    intro m hm
    have := hr.shiftRel h0 ((m : ℕ) - i₀)
    have e1 : shift i₀ ((m : ℕ) - i₀) = m := PNat.eq (by simp; have : (i₀ : ℕ) ≤ m := hm; omega)
    have e2 : shift (shift i₀ P) ((m : ℕ) - i₀) = shift m P :=
      PNat.eq (by simp; have : (i₀ : ℕ) ≤ m := hm; omega)
    rwa [e1, e2] at this
  intro k
  induction k with
  | zero =>
    have e : shift n (0 * P) = n := PNat.eq (by simp)
    rw [e]; exact hr.equiv.refl _
  | succ k ih =>
    have hle : i₀ ≤ shift n (k * P) := by
      show (i₀ : ℕ) ≤ n + k * P; have : (i₀ : ℕ) ≤ n := hn; omega
    have := base _ hle
    have e : shift (shift n (k * P)) P = shift n ((k + 1) * P) := PNat.eq (by simp; ring)
    rw [e] at this
    exact hr.equiv.trans ih this

lemma IsCongr.of_modEq {i₀ : ℕ+} {P : ℕ} (h0 : r i₀ (shift i₀ P)) {n n' : ℕ+} (hn : i₀ ≤ n)
    (hn' : i₀ ≤ n') (h : (n : ℕ) ≡ n' [MOD P]) : r n n' := by
  rcases le_total (n : ℕ) n' with hle | hle
  · obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hle).mp h
    have e : n' = shift n (k * P) := PNat.eq (by simp; rw [mul_comm, ← hk]; omega)
    rw [e]; exact hr.periodic h0 hn k
  · obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hle).mp h.symm
    have e : n = shift n' (k * P) := PNat.eq (by simp; rw [mul_comm, ← hk]; omega)
    rw [e]; exact hr.equiv.symm (hr.periodic h0 hn' k)

lemma IsCongr.pow_rel {a a' b b' : ℕ+} (ha : r a a') (hb : r b b') :
    r (a ^ (b : ℕ)) (a' ^ (b' : ℕ)) := hr.pow ha hb

end Direct

lemma exists_rel_lt {r : ℕ+ → ℕ+ → Prop} (hr : Equivalence r) [Finite (Quot r)] :
    ∃ i d : ℕ+, r i (i + d) := by
  obtain ⟨x, y, hxy, hq⟩ := Finite.exists_ne_map_eq_of_infinite (Quot.mk r)
  have hrel : r x y := hr.eqvGen_iff.mp (Quot.eqvGen_exact hq)
  rcases lt_or_gt_of_ne hxy with h | h
  · refine ⟨x, ⟨(y : ℕ) - x, by have : (x : ℕ) < y := h; omega⟩, ?_⟩
    have e : x + ⟨(y : ℕ) - x, by have : (x : ℕ) < y := h; omega⟩ = y :=
      PNat.eq (by simp; have : (x : ℕ) < y := h; omega)
    rw [e]; exact hrel
  · refine ⟨y, ⟨(x : ℕ) - y, by have : (y : ℕ) < x := h; omega⟩, ?_⟩
    have e : y + ⟨(x : ℕ) - y, by have : (y : ℕ) < x := h; omega⟩ = x :=
      PNat.eq (by simp; have : (y : ℕ) < x := h; omega)
    rw [e]; exact hr.symm hrel

/-- Proposition 10.8 (`prop:quot`): a congruence `∼` on `(I, +, ×, ∧)` with finitely many classes is
the relation of a unique pair `(i₀, P)` with `λ(P) ∣ P` and `i₀ ≥ max_q v_q(P)`. -/
theorem prop_quot {r : ℕ+ → ℕ+ → Prop} (hr : IsCongr r) [Finite (Quot r)] :
    ∃! ip : ℕ+ × ℕ+, carmichael (ip.2 : ℕ) ∣ ip.2 ∧ maxv ip.2 ≤ ip.1 ∧
      ∀ n n', r n n' ↔ PairRel ip.1 ip.2 n n' := by
  classical
  have hex : ∃ i : ℕ+, ∃ d : ℕ+, r i (i + d) := exists_rel_lt hr.equiv
  set i₀ := PNat.find hex with hi₀
  have hex2 : ∃ d : ℕ+, r i₀ (i₀ + d) := PNat.find_spec hex
  set P := PNat.find hex2 with hP
  have h0 : r i₀ (shift i₀ P) := by
    have := PNat.find_spec hex2
    have e : i₀ + P = shift i₀ P := PNat.eq (by simp)
    rwa [← e]
  -- the characterization
  have hchar : ∀ n n', r n n' ↔ PairRel i₀ P n n' := by
    intro n n'
    constructor
    · intro h
      by_cases hnn : n = n'
      · exact Or.inl hnn
      right
      -- reduce to `n < n'`
      have main : ∀ n n' : ℕ+, (n : ℕ) < n' → r n n' →
          (i₀ : ℕ) ≤ n ∧ (n : ℕ) ≡ n' [MOD P] := by
        intro n n' hlt h
        have hi : i₀ ≤ n := by
          apply PNat.find_min' hex
          refine ⟨⟨(n' : ℕ) - n, by omega⟩, ?_⟩
          have e : n + ⟨(n' : ℕ) - n, by omega⟩ = n' := PNat.eq (by simp; omega)
          rw [e]; exact h
        refine ⟨hi, ?_⟩
        set s := ((n' : ℕ) - n) % (P : ℕ)
        set q := ((n' : ℕ) - n) / (P : ℕ)
        have hdiv : (n' : ℕ) - n = s + (P : ℕ) * q := (Nat.mod_add_div _ _).symm
        have hsP : s < P := Nat.mod_lt _ P.pos
        -- `r n (n + s)`
        have hns : r n (shift n s) := by
          have hle : i₀ ≤ shift n s := le_trans hi (by show (n : ℕ) ≤ n + s; omega)
          have := hr.periodic h0 hle q
          have e : shift (shift n s) (q * P) = n' := PNat.eq (by simp; rw [mul_comm]; omega)
          rw [e] at this
          exact hr.equiv.trans h (hr.equiv.symm this)
        by_contra hcon
        have hs0 : 0 < s := by
          by_contra hs; apply hcon
          have : s = 0 := by omega
          exact ((Nat.modEq_iff_dvd' hlt.le).mpr (Nat.dvd_of_mod_eq_zero this))
        -- shift to `i₀ + K P`
        set c := (i₀ : ℕ) + (n : ℕ) * P - n
        have hc : (n : ℕ) + c = i₀ + n * P := by
          have : (n : ℕ) ≤ n * P := Nat.le_mul_of_pos_right _ P.pos; omega
        have h1 := hr.shiftRel hns c
        have e1 : shift n c = shift i₀ (n * P) := PNat.eq (by simp; omega)
        have e2 : shift (shift n s) c = shift (shift i₀ s) (n * P) := PNat.eq (by simp; omega)
        rw [e1, e2] at h1
        have h2 := hr.periodic h0 le_rfl n
        have h3 := hr.periodic h0 (show i₀ ≤ shift i₀ s from by
          show (i₀ : ℕ) ≤ i₀ + s; omega) n
        have h4 : r i₀ (shift i₀ s) :=
          hr.equiv.trans (hr.equiv.trans h2 h1) (hr.equiv.symm h3)
        have : P ≤ ⟨s, hs0⟩ := by
          apply PNat.find_min' hex2
          have e : i₀ + ⟨s, hs0⟩ = shift i₀ s := PNat.eq (by simp)
          rw [e]; exact h4
        have : (P : ℕ) ≤ s := this
        omega
      rcases lt_or_gt_of_ne (fun e => hnn (PNat.eq e) : (n : ℕ) ≠ n') with hlt | hlt
      · obtain ⟨h1, h2⟩ := main n n' hlt h
        exact ⟨h1, by have := h2; omega, h2⟩
      · obtain ⟨h1, h2⟩ := main n' n hlt (hr.equiv.symm h)
        exact ⟨by omega, h1, h2.symm⟩
    · rintro (rfl | ⟨h1, h2, h3⟩)
      · exact hr.equiv.refl _
      · exact hr.of_modEq h0 h1 h2 h3
  refine ⟨(i₀, P), ⟨?_, ?_, hchar⟩, ?_⟩
  · -- `λ(P) ∣ P`
    haveI : NeZero (P : ℕ) := ⟨P.ne_zero⟩
    rw [carmichael_eq_exponent' (P : ℕ)]
    refine Monoid.exponent_dvd_of_forall_pow_eq_one fun u => ?_
    set a : ℕ := (u : ZMod P).val + 2 * P
    have ha : 2 ≤ a := by have := P.pos; omega
    have hrel := hr.pow (hr.equiv.refl (⟨a, by omega⟩ : ℕ+)) h0
    rw [hchar] at hrel
    have hne : (⟨a, by omega⟩ : ℕ+) ^ (i₀ : ℕ) ≠ (⟨a, by omega⟩ : ℕ+) ^ ((shift i₀ P : ℕ+) : ℕ) := by
      intro e
      have := congrArg PNat.val e
      simp only [shift_coe] at this
      have := Nat.pow_right_injective ha this
      have := P.pos; omega
    have hmod := hrel.resolve_left hne |>.2.2
    simp only [PNat.pow_coe, PNat.mk_coe, shift_coe] at hmod
    have hz := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
    have hcast : ((a : ℕ) : ZMod P) = (u : ZMod P) := by
      simp [a]
    push_cast [hcast] at hz
    rw [← hcast] at hz
    rw [hcast, pow_add] at hz
    have hu : (u : ZMod P) ^ (i₀ : ℕ) = ((u ^ (i₀ : ℕ) : (ZMod P)ˣ) : ZMod P) := by simp
    rw [hu, ← Units.val_pow_eq_pow_val, ← Units.val_mul] at hz
    exact mul_eq_left.mp (Units.val_injective hz).symm
  · -- `i₀ ≥ max_q v_q(P)`
    refine maxv_le_iff.mpr fun q => ?_
    by_contra hlt
    push Not at hlt
    have hq : q.Prime := by
      by_contra hnp; rw [Nat.factorization_eq_zero_of_not_prime _ hnp] at hlt; omega
    have hrel := hr.pow (hr.equiv.refl (⟨q, hq.pos⟩ : ℕ+)) h0
    rw [hchar] at hrel
    have hne : (⟨q, hq.pos⟩ : ℕ+) ^ (i₀ : ℕ) ≠ (⟨q, hq.pos⟩ : ℕ+) ^ ((shift i₀ P : ℕ+) : ℕ) := by
      intro e
      have := congrArg PNat.val e
      simp only [shift_coe] at this
      have := Nat.pow_right_injective hq.two_le this
      have := P.pos; omega
    have hmod := hrel.resolve_left hne |>.2.2
    simp only [PNat.pow_coe, PNat.mk_coe, shift_coe] at hmod
    have hd : q ^ ((i₀ : ℕ) + 1) ∣ (P : ℕ) :=
      (pow_dvd_pow q hlt).trans (Nat.ordProj_dvd _ _)
    have h1 : q ^ ((i₀ : ℕ) + 1) ∣ q ^ ((i₀ : ℕ) + P) := pow_dvd_pow q (by have := P.pos; omega)
    have h2 : q ^ ((i₀ : ℕ) + 1) ∣ q ^ (i₀ : ℕ) := ((hmod.of_dvd hd).dvd_iff (dvd_refl _)).mpr h1
    have := (Nat.pow_dvd_pow_iff_le_right hq.one_lt).mp h2
    omega
  · rintro ⟨a, Q⟩ ⟨-, -, hQ⟩
    have := pairRel_eq_of_iff Q.pos P.pos a.pos i₀.pos fun n n' => (hQ n n').symm.trans (hchar n n')
    exact Prod.ext (PNat.eq this.1) (PNat.eq this.2)

/-! ### Proposition 10.8, converse -/

/-- Proposition 10.8 (`prop:quot`), converse: every pair `(i₀, P)` with `λ(P) ∣ P` and
`i₀ ≥ max_q v_q(P)` defines a congruence with finitely many classes. -/
theorem prop_quot_converse (i₀ P : ℕ+) (hP : carmichael (P : ℕ) ∣ P) (hi : maxv P ≤ i₀) :
    IsCongr (PairRel i₀ P) ∧ Finite (Quot (PairRel (i₀ : ℕ) P)) := by
  have equiv : Equivalence (PairRel (i₀ : ℕ) P) := by
    refine ⟨fun _ => Or.inl rfl, ?_, ?_⟩
    · rintro x y (rfl | ⟨h1, h2, h3⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨h2, h1, h3.symm⟩
    · rintro x y z (rfl | ⟨h1, h2, h3⟩) (rfl | ⟨h4, h5, h6⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨h4, h5, h6⟩
      · exact Or.inr ⟨h1, h2, h3⟩
      · exact Or.inr ⟨h1, h5, h3.trans h6⟩
  -- a binary operation which is monotone in each argument and compatible with `≡ (mod P)`
  have binop : ∀ (op : ℕ+ → ℕ+ → ℕ+),
      (∀ a b : ℕ+, (a : ℕ) ≤ op a b ∧ (b : ℕ) ≤ op a b) →
      (∀ a a' b b' : ℕ+, (a : ℕ) ≡ a' [MOD P] → (b : ℕ) ≡ b' [MOD P] → (op a b : ℕ) ≡ op a' b' [MOD P]) →
      ∀ {a a' b b'}, PairRel i₀ P a a' → PairRel i₀ P b b' → PairRel i₀ P (op a b) (op a' b') := by
    intro op hmono hcong a a' b b' ha hb
    by_cases hab : a = a' ∧ b = b'
    · obtain ⟨rfl, rfl⟩ := hab; exact Or.inl rfl
    right
    refine ⟨?_, ?_, hcong _ _ _ _ ha.modEq hb.modEq⟩
    · rcases ha with rfl | ⟨h1, -, -⟩
      · rcases hb with rfl | ⟨h1, -, -⟩
        · exact absurd ⟨rfl, rfl⟩ hab
        · exact h1.trans (hmono _ _).2
      · exact h1.trans (hmono _ _).1
    · rcases ha with rfl | ⟨-, h1, -⟩
      · rcases hb with rfl | ⟨-, h1, -⟩
        · exact absurd ⟨rfl, rfl⟩ hab
        · exact h1.trans (hmono _ _).2
      · exact h1.trans (hmono _ _).1
  refine ⟨⟨equiv, ?_, ?_, ?_⟩, ?_⟩
  · exact binop (· + ·) (fun a b => ⟨by simp, by simp⟩)
      (fun a a' b b' h1 h2 => by simpa using h1.add h2)
  · exact binop (· * ·)
      (fun a b => ⟨by simp only [PNat.mul_coe]; exact Nat.le_mul_of_pos_right _ b.pos,
        by simp only [PNat.mul_coe]; exact Nat.le_mul_of_pos_left _ a.pos⟩)
      (fun a a' b b' h1 h2 => by simpa using h1.mul h2)
  · intro a a' b b' ha hb
    have hP0 := P.pos
    -- `a^b ∼ a^{b'}`
    have s1 : PairRel i₀ P (a ^ (b : ℕ)) (a ^ (b' : ℕ)) := by
      rcases hb with rfl | ⟨h1, h2, h3⟩
      · exact Or.inl rfl
      by_cases ha1 : (a : ℕ) = 1
      · have : a = 1 := PNat.eq ha1
        subst this; simp only [one_pow]; exact Or.inl rfl
      have ha2 : 2 ≤ (a : ℕ) := by have := a.pos; omega
      have hge : ∀ c : ℕ+, (i₀ : ℕ) ≤ c → (i₀ : ℕ) ≤ ((a ^ (c : ℕ) : ℕ+) : ℕ) := by
        intro c hc
        simp only [PNat.pow_coe]
        calc (i₀ : ℕ) ≤ c := hc
          _ ≤ 2 ^ (c : ℕ) := (Nat.lt_two_pow_self).le
          _ ≤ (a : ℕ) ^ (c : ℕ) := Nat.pow_le_pow_left ha2 _
      refine Or.inr ⟨hge b h1, hge b' h2, ?_⟩
      simp only [PNat.pow_coe]
      exact pow_modEq_of_ge hP0 a.pos (fun q => (factorization_le_maxv _ q).trans (hi.trans h1))
        (fun q => (factorization_le_maxv _ q).trans (hi.trans h2)) (h3.of_dvd hP)
    -- `a^{b'} ∼ a'^{b'}`
    have s2 : PairRel i₀ P (a ^ (b' : ℕ)) (a' ^ (b' : ℕ)) := by
      rcases ha with rfl | ⟨h1, h2, h3⟩
      · exact Or.inl rfl
      have hge : ∀ c : ℕ+, (i₀ : ℕ) ≤ c → (i₀ : ℕ) ≤ ((c ^ (b' : ℕ) : ℕ+) : ℕ) := by
        intro c hc
        simp only [PNat.pow_coe]
        exact hc.trans (Nat.le_self_pow b'.ne_zero _)
      refine Or.inr ⟨hge a h1, hge a' h2, ?_⟩
      simp only [PNat.pow_coe]
      exact h3.pow _
    exact equiv.trans s1 s2
  · -- finitely many classes: every class meets `{n ≤ i₀ + P}`
    let N : ℕ+ := i₀ + P
    refine Finite.of_surjective (fun x : Set.Iic N => Quot.mk (PairRel (i₀ : ℕ) P) x.1) ?_
    intro c
    induction c using Quot.ind with
    | mk n =>
      by_cases hn : n ≤ N
      · exact ⟨⟨n, hn⟩, rfl⟩
      · have hn' : (N : ℕ) < n := lt_of_not_ge hn
        have hNv : (N : ℕ) = i₀ + P := rfl
        let m : ℕ+ := ⟨(i₀ : ℕ) + ((n : ℕ) - i₀) % P, by have := i₀.pos; omega⟩
        have hm : m ≤ N := by
          show (i₀ : ℕ) + ((n : ℕ) - i₀) % P ≤ N
          have := Nat.mod_lt ((n : ℕ) - i₀) P.pos; omega
        refine ⟨⟨m, hm⟩, Quot.sound (Or.inr ⟨by show (i₀ : ℕ) ≤ i₀ + _; omega, by omega, ?_⟩)⟩
        show (i₀ : ℕ) + ((n : ℕ) - i₀) % P ≡ n [MOD P]
        have e : (n : ℕ) = i₀ + ((n : ℕ) - i₀) := by omega
        conv_rhs => rw [e]
        exact (Nat.mod_modEq _ _).add_left _

/-! ### Remarks after Proposition 10.8 -/

/-- For `m ≥ 2`, the pair `(ι(m), Π(m))` satisfies the conditions of Proposition 10.8, and `Π(m)`
divides every `P` with `m ∣ P` and `λ(P) ∣ P`. -/
theorem pair_index_period {m : ℕ} (hm : 2 ≤ m) :
    1 ≤ iota m ∧ carmichael (period m) ∣ period m ∧ maxv (period m) ≤ iota m ∧
      ∀ P, 0 < P → m ∣ P → carmichael P ∣ P → period m ∣ P := by
  have hm0 : 0 < m := by omega
  refine ⟨?_, carmichael_period_dvd hm0, (iota_eq_maxv_period hm0).ge,
    fun P hP hmP hc => period_dvd_of_closed hP hc hmP⟩
  obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
  have := le_iota hm0 0 q
  have h2 : 1 ≤ m.factorization q := (hq.dvd_iff_one_le_factorization (by omega)).mp hqm
  simp only [lamIt_zero] at this; omega

/-- A congruence is preserved by natural functions: `n ∼ n'` implies `f(n) ∼ f(n')`. -/
theorem IsCongr.apply_natural {r : ℕ+ → ℕ+ → Prop} (hr : IsCongr r) {f : ℕ+ → ℕ+}
    (hf : IsNatural f) {n n' : ℕ+} (h : r n n') : r (f n) (f n') := by
  induction hf with
  | id => exact h
  | const c => exact hr.equiv.refl _
  | add _ _ ih1 ih2 => exact hr.add ih1 ih2
  | mul _ _ ih1 ih2 => exact hr.mul ih1 ih2
  | elev _ _ ih1 ih2 => exact hr.pow ih1 ih2

/-- Theorem 10.3 again, from Proposition 10.8. -/
theorem thm_index_via_quot {f : ℕ+ → ℕ+} (hf : IsNatural f) {m : ℕ} (hm : 2 ≤ m) {n n' : ℕ+}
    (hn : iota m ≤ n) (hn' : iota m ≤ n') (h : (n : ℕ) ≡ n' [MOD period m]) :
    (f n : ℕ) ≡ f n' [MOD m] := by
  obtain ⟨h1, h2, h3, -⟩ := pair_index_period hm
  have hm0 : 0 < m := by omega
  obtain ⟨hc, -⟩ := prop_quot_converse ⟨iota m, h1⟩ ⟨period m, period_pos hm0⟩ h2 h3
  have := hc.apply_natural hf (Or.inr ⟨hn, hn', h⟩ : PairRel (iota m) (period m) n n')
  exact this.modEq.of_dvd (dvd_period_self hm0)

/-- Refinement of the relations of Proposition 10.8. -/
theorem pairRel_refines_iff {i₀ P i₀' P' : ℕ} (hi : 0 < i₀) (hP : 0 < P) :
    (∀ n n', PairRel i₀ P n n' → PairRel i₀' P' n n') ↔ i₀' ≤ i₀ ∧ P' ∣ P := by
  constructor
  · intro h
    let n : ℕ+ := ⟨i₀, hi⟩
    rcases h n (shift n (1 * P)) (pairRel_shift_self le_rfl 1) with h1 | ⟨h1, -, h2⟩
    · exact absurd h1 (shift_ne_self (by omega))
    · refine ⟨h1, ?_⟩
      have := (Nat.modEq_iff_dvd' (by simp)).mp h2
      simpa [n] using this
  · rintro ⟨h1, h2⟩ n n' (rfl | ⟨h3, h4, h5⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨h1.trans h3, h1.trans h4, h5.of_dvd h2⟩

lemma modEq_lcm_iff {a b P Q : ℕ} :
    a ≡ b [MOD P] ∧ a ≡ b [MOD Q] ↔ a ≡ b [MOD Nat.lcm P Q] := by
  rcases le_total a b with h | h
  · simp only [Nat.modEq_iff_dvd' h, Nat.lcm_dvd_iff]
  · simp only [Nat.ModEq.comm (a := a), Nat.modEq_iff_dvd' h, Nat.lcm_dvd_iff]

/-- The intersection of the relations of `(i₀, P)` and `(i₀', P')` is the relation of
`(max(i₀, i₀'), lcm(P, P'))`. -/
theorem pairRel_inf (i₀ P i₀' P' : ℕ) (n n' : ℕ+) :
    (PairRel i₀ P n n' ∧ PairRel i₀' P' n n') ↔ PairRel (max i₀ i₀') (Nat.lcm P P') n n' := by
  constructor
  · rintro ⟨(rfl | ⟨h1, h2, h3⟩), (h | ⟨h4, h5, h6⟩)⟩
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl h
    · exact Or.inr ⟨max_le h1 h4, max_le h2 h5, modEq_lcm_iff.mp ⟨h3, h6⟩⟩
  · rintro (rfl | ⟨h1, h2, h3⟩)
    · exact ⟨Or.inl rfl, Or.inl rfl⟩
    · have := modEq_lcm_iff.mpr h3
      exact ⟨Or.inr ⟨le_of_max_le_left h1, le_of_max_le_left h2, this.1⟩,
        Or.inr ⟨le_of_max_le_right h1, le_of_max_le_right h2, this.2⟩⟩

/-! ### Corollary 10.9 (`cor:sharp`) -/

/-- Composition of natural functions is natural (substitution of an expression for the leaves `n`). -/
theorem isNatural_comp {f g : ℕ+ → ℕ+} (hf : IsNatural f) (hg : IsNatural g) :
    IsNatural (fun n => f (g n)) := by
  induction hf with
  | id => exact hg
  | const c => exact IsNatural.const c
  | add _ _ ih1 ih2 => exact IsNatural.add ih1 ih2
  | mul _ _ ih1 ih2 => exact IsNatural.mul ih1 ih2
  | elev _ _ ih1 ih2 => exact IsNatural.elev ih1 ih2

/-- The relation `n ≈ n'` of the proof of Corollary 10.9. -/
def NatRel (m : ℕ) (n n' : ℕ+) : Prop := ∀ f : ℕ+ → ℕ+, IsNatural f → (f n : ℕ) ≡ f n' [MOD m]

theorem natRel_isCongr (m : ℕ) : IsCongr (NatRel m) := by
  refine ⟨⟨fun _ _ _ => rfl, fun h f hf => (h f hf).symm, fun h1 h2 f hf => (h1 f hf).trans (h2 f hf)⟩,
    ?_, ?_, ?_⟩
  · intro a a' b b' ha hb f hf
    have h1 := ha (fun n => f (n + b)) (isNatural_comp hf (IsNatural.add IsNatural.id (IsNatural.const b)))
    have h2 := hb (fun n => f (a' + n)) (isNatural_comp hf (IsNatural.add (IsNatural.const a') IsNatural.id))
    exact h1.trans h2
  · intro a a' b b' ha hb f hf
    have h1 := ha (fun n => f (n * b)) (isNatural_comp hf (IsNatural.mul IsNatural.id (IsNatural.const b)))
    have h2 := hb (fun n => f (a' * n)) (isNatural_comp hf (IsNatural.mul (IsNatural.const a') IsNatural.id))
    exact h1.trans h2
  · intro a a' b b' ha hb f hf
    have h1 := ha (fun n => f (n ^ (b : ℕ)))
      (isNatural_comp hf (IsNatural.elev (g := fun _ => b) IsNatural.id (IsNatural.const b)))
    have h2 := hb (fun n => f (a' ^ (n : ℕ)))
      (isNatural_comp hf (IsNatural.elev (f := fun _ => a') (IsNatural.const a') IsNatural.id))
    exact h1.trans h2

/-- `≈` contains the relation of `(ι(m), Π(m))` (Theorem 10.3), hence has finitely many classes. -/
theorem natRel_finite {m : ℕ} (hm : 2 ≤ m) : Finite (Quot (NatRel m)) := by
  obtain ⟨h1, h2, h3, -⟩ := pair_index_period hm
  have hm0 : 0 < m := by omega
  have hfin : Finite (Quot (PairRel (iota m) (period m))) :=
    (prop_quot_converse ⟨iota m, h1⟩ ⟨period m, period_pos hm0⟩ h2 h3).2
  refine Finite.of_surjective (α := Quot (PairRel (iota m) (period m)))
    (Quot.factor _ _ fun x y hxy => ?_) ?_
  · rintro f hf
    rcases hxy with rfl | ⟨h4, h5, h6⟩
    · rfl
    · exact thm_index hf hm0 h4 h5 h6
  · intro c
    induction c using Quot.ind with
    | mk n => exact ⟨Quot.mk _ n, rfl⟩

/-- Corollary 10.9 (`cor:sharp`): for `m ≥ 2` and `n ≠ n'`, `f(n) ≡ f(n') (mod m)` for every natural
function `f` iff `n, n' ≥ ι(m)` and `n ≡ n' (mod Π(m))`. -/
theorem cor_sharp {m : ℕ} (hm : 2 ≤ m) {n n' : ℕ+} (hne : n ≠ n') :
    (∀ f : ℕ+ → ℕ+, IsNatural f → (f n : ℕ) ≡ f n' [MOD m]) ↔
      iota m ≤ n ∧ iota m ≤ n' ∧ (n : ℕ) ≡ n' [MOD period m] := by
  have hm0 : 0 < m := by omega
  constructor
  · intro h
    haveI := natRel_finite hm
    obtain ⟨⟨i₀, P⟩, ⟨hPc, hPv, hchar⟩, -⟩ := prop_quot (natRel_isCongr m)
    simp only at hPc hPv hchar
    obtain ⟨hι1, -, -, -⟩ := pair_index_period hm
    -- the identity function gives `m ∣ P`
    have hmP : m ∣ (P : ℕ) := by
      have hr : NatRel m i₀ (shift i₀ (1 * P)) := (hchar _ _).mpr (pairRel_shift_self le_rfl 1)
      have := hr _ IsNatural.id
      have := (Nat.modEq_iff_dvd' (by simp)).mp this
      simpa using this
    have hPi : period m ∣ P := period_dvd_of_closed P.pos hPc hmP
    -- Theorem 10.3: `ι(m) ≈ ι(m) + Π(m)`
    let ι : ℕ+ := ⟨iota m, hι1⟩
    have hrι : NatRel m ι (shift ι (1 * period m)) := fun f hf =>
      thm_index hf hm0 le_rfl (by simp [ι]) (by simp [ι, Nat.ModEq])
    rcases (hchar _ _).mp hrι with he | ⟨h1, -, h3⟩
    · exact absurd he (shift_ne_self (by simpa using period_pos hm0))
    have hPPi : (P : ℕ) ∣ period m := by
      have := (Nat.modEq_iff_dvd' (by simp)).mp h3; simpa [ι] using this
    have hPeq : (P : ℕ) = period m := Nat.dvd_antisymm hPPi hPi
    have hi₀ : (i₀ : ℕ) = iota m := by
      apply le_antisymm h1
      by_contra hlt
      push Not at hlt
      obtain ⟨f, hf, hfn⟩ := prop_optimal hm i₀ hlt
      have hrel : NatRel m i₀ (shift i₀ (iota m * P)) :=
        (hchar _ _).mpr (pairRel_shift_self le_rfl _)
      apply hfn (shift i₀ (iota m * P)) ?_ (hrel f hf).symm
      show iota m ≤ (i₀ : ℕ) + iota m * P
      have := Nat.le_mul_of_pos_right (iota m) P.pos; omega
    rcases (hchar n n').mp h with he | ⟨h1, h2, h3⟩
    · exact absurd he hne
    · exact ⟨hi₀ ▸ h1, hi₀ ▸ h2, hPeq ▸ h3⟩
  · rintro ⟨h1, h2, h3⟩ f hf
    exact thm_index hf hm0 h1 h2 h3

/-- Corollary 10.9, last assertion: a threshold `i` and a period `P` valid for all natural functions
satisfy `i ≥ ι(m)` and `Π(m) ∣ P`. -/
theorem cor_sharp_threshold {m : ℕ} (hm : 2 ≤ m) (i P : ℕ+)
    (h : ∀ f : ℕ+ → ℕ+, IsNatural f → ∀ n n' : ℕ+, i ≤ n → i ≤ n' → (n : ℕ) ≡ n' [MOD P] →
      (f n : ℕ) ≡ f n' [MOD m]) :
    iota m ≤ i ∧ period m ∣ P := by
  have hne : i ≠ shift i (1 * P) := shift_ne_self (by simp)
  have := (cor_sharp hm hne).mp fun f hf => h f hf i _ le_rfl
    (by show (i : ℕ) ≤ i + 1 * P; omega) (by simp [Nat.ModEq])
  obtain ⟨h1, -, h3⟩ := this
  exact ⟨h1, by have := (Nat.modEq_iff_dvd' (by simp)).mp h3; simpa using this⟩

end SPrimes

#print axioms SPrimes.prop_quot
#print axioms SPrimes.prop_quot_converse
#print axioms SPrimes.pair_index_period
#print axioms SPrimes.IsCongr.apply_natural
#print axioms SPrimes.thm_index_via_quot
#print axioms SPrimes.pairRel_refines_iff
#print axioms SPrimes.pairRel_inf
#print axioms SPrimes.cor_sharp
#print axioms SPrimes.cor_sharp_threshold
