import SPrimes.Rigid

namespace SPrimes

open SPCL ArithmeticFunction

namespace Expr

def Req : Expr → ℕ+ → ℕ → Prop
  | var, _, _ => True
  | const _, _, _ => True
  | add y z, n, M => y.Req n M ∧ z.Req n M
  | mul y z, n, M => y.Req n M ∧ z.Req n M
  | pow y z, n, M =>
      if z.IsConstLeaf then y.Req n M else
        y.Req n M ∧ z.Req n (carmichael (bPart M (y.val n))) ∧
          ∀ p, p.Prime → p ∣ aPart M (y.val n) →
            M.factorization p ≤ z.val n * (y.val n).factorization p

def LeafMod : Expr → ℕ+ → ℕ → ℕ → Prop
  | var, _, M, M' => M' = M
  | const _, _, _, _ => False
  | add y z, n, M, M' => y.LeafMod n M M' ∨ z.LeafMod n M M'
  | mul y z, n, M, M' => y.LeafMod n M M' ∨ z.LeafMod n M M'
  | pow y z, n, M, M' =>
      if z.IsConstLeaf then y.LeafMod n M M' else
        y.LeafMod n M M' ∨ z.LeafMod n (carmichael (bPart M (y.val n))) M'

lemma eq_const_of_isConstLeaf {z : Expr} (hz : z.IsConstLeaf) : ∃ c, z = const c := by
  cases z <;> simp only [IsConstLeaf] at hz
  exact ⟨_, rfl⟩

theorem transfer (e : Expr) :
    ∀ (M : ℕ) (n m : ℕ+), 0 < M → n ≤ m → e.Req n M →
      (∀ M', e.LeafMod n M M' → (m : ℕ) ≡ n [MOD M']) → e.val m ≡ e.val n [MOD M] := by
  induction e with
  | var => intro M n m _ _ _ hl; exact hl M rfl
  | const a => intro M n m _ _ _ _; exact Nat.ModEq.refl _
  | add y z ihy ihz =>
    intro M n m hM hnm hreq hl
    simp only [val_add]
    exact (ihy M n m hM hnm hreq.1 fun M' h => hl M' (Or.inl h)).add
      (ihz M n m hM hnm hreq.2 fun M' h => hl M' (Or.inr h))
  | mul y z ihy ihz =>
    intro M n m hM hnm hreq hl
    simp only [val_mul]
    exact (ihy M n m hM hnm hreq.1 fun M' h => hl M' (Or.inl h)).mul
      (ihz M n m hM hnm hreq.2 fun M' h => hl M' (Or.inr h))
  | pow y z ihy ihz =>
    intro M n m hM hnm hreq hl
    simp only [val_pow]
    by_cases hz : z.IsConstLeaf
    · obtain ⟨c, rfl⟩ := eq_const_of_isConstLeaf hz
      simp only [Req, if_pos hz] at hreq
      simp only [LeafMod, if_pos hz] at hl
      simp only [val_const]
      exact (ihy M n m hM hnm hreq hl).pow _
    · simp only [Req, if_neg hz] at hreq
      simp only [LeafMod, if_neg hz] at hl
      obtain ⟨hy, hzr, hR⟩ := hreq
      have hBpos := bPart_pos hM (y.val n)
      have h1 := ihy M n m hM hnm hy fun M' h => hl M' (Or.inl h)
      have h2 := ihz _ n m (carmichael_pos hBpos) hnm hzr fun M' h => hl M' (Or.inr h)
      exact pow_congr_tower hM (y.val_pos n) (y.val_pos m) h1 (z.val_pos n) (z.val_mono hnm)
        h2.symm hR

lemma not_isConst_of_reduced {z : Expr} (hr : z.Reduced) (hz : ¬ z.IsConstLeaf) :
    ¬ z.IsConst := fun h => hz (hr.isConstLeaf_of_isConst h)

theorem chain_moduli (e : Expr) (hr : e.Reduced) (n : ℕ+) (c : ℕ → ℕ) (hc0 : ∀ j, 0 < c j)
    (hcl : ∀ j, carmichael (c j) ∣ c (j + 1)) (hv : ∀ j r, (c j).factorization r ≤ n) :
    ∀ i M, 0 < M → M ∣ c i → e.Req n M ∧ ∀ M', e.LeafMod n M M' → ∃ j, M' ∣ c j := by
  induction e with
  | var => intro i M _ hMc; exact ⟨trivial, fun M' h => ⟨i, h ▸ hMc⟩⟩
  | const a => intro i M _ _; exact ⟨trivial, fun M' h => h.elim⟩
  | add y z ihy ihz =>
    intro i M hM hMc
    obtain ⟨-, hry, hrz⟩ := hr
    obtain ⟨a1, b1⟩ := ihy hry i M hM hMc
    obtain ⟨a2, b2⟩ := ihz hrz i M hM hMc
    exact ⟨⟨a1, a2⟩, fun M' h => h.elim (b1 M') (b2 M')⟩
  | mul y z ihy ihz =>
    intro i M hM hMc
    obtain ⟨-, hry, hrz⟩ := hr
    obtain ⟨a1, b1⟩ := ihy hry i M hM hMc
    obtain ⟨a2, b2⟩ := ihz hrz i M hM hMc
    exact ⟨⟨a1, a2⟩, fun M' h => h.elim (b1 M') (b2 M')⟩
  | pow y z ihy ihz =>
    intro i M hM hMc
    obtain ⟨-, hry, hrz⟩ := hr
    obtain ⟨a1, b1⟩ := ihy hry i M hM hMc
    by_cases hz : z.IsConstLeaf
    · simp only [Req, LeafMod, if_pos hz]; exact ⟨a1, b1⟩
    · simp only [Req, LeafMod, if_neg hz]
      have hBpos := bPart_pos hM (y.val n)
      have hMz : carmichael (bPart M (y.val n)) ∣ c (i + 1) :=
        (carmichael_dvd ((bPart_dvd M _).trans hMc)).trans (hcl i)
      obtain ⟨a2, b2⟩ := ihz hrz (i + 1) _ (carmichael_pos hBpos) hMz
      refine ⟨⟨a1, a2, fun r hr hrA => ?_⟩, fun M' h => h.elim (b1 M') (b2 M')⟩
      have hzn : (n : ℕ) ≤ z.val n := z.le_val (not_isConst_of_reduced hrz hz) n
      have hvM : M.factorization r ≤ (c i).factorization r :=
        (Nat.factorization_le_iff_dvd hM.ne' (hc0 i).ne').mpr hMc r
      have hya : 1 ≤ (y.val n).factorization r :=
        (hr.dvd_iff_one_le_factorization (y.val_pos n).ne').mp (prime_dvd_of_dvd_aPart hr hrA)
      have := hv i r
      nlinarith

end Expr

theorem recurring_chain {f : ℕ+ → ℕ+} (hf : IsNatural f) (n : ℕ+) {p : ℕ} (hp : p.Prime)
    (hpf : p ∣ (f n : ℕ)) (c : ℕ → ℕ) (hc00 : c 0 = p) (hc0 : ∀ j, 0 < c j)
    (hcl : ∀ j, carmichael (c j) ∣ c (j + 1)) (hv : ∀ j r, (c j).factorization r ≤ n)
    {L : ℕ} (hL : ∀ j, c j ∣ L) (k : ℕ) :
    p ∣ (f ⟨n + k * L, Nat.add_pos_left n.pos _⟩ : ℕ) := by
  obtain ⟨e, hr, rfl⟩ := Expr.exists_reduced hf
  obtain ⟨hreq, hleaf⟩ := e.chain_moduli hr n c hc0 hcl hv 0 p hp.pos (hc00 ▸ dvd_refl _)
  have hnm : n ≤ (⟨n + k * L, Nat.add_pos_left n.pos _⟩ : ℕ+) := by
    show (n : ℕ) ≤ n + k * L; omega
  have := e.transfer p n _ hp.pos hnm hreq fun M' hM' => by
    obtain ⟨j, hj⟩ := hleaf M' hM'
    show (n : ℕ) + k * L ≡ n [MOD M']
    exact ((Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mpr
      (by rw [Nat.add_sub_cancel_left]; exact (hj.trans (hL j)).mul_left k)).symm
  exact (this.dvd_iff (dvd_refl p)).mpr hpf

lemma carmichael_iterate_pos {M : ℕ} (hM : 0 < M) (j : ℕ) : 0 < (⇑carmichael)^[j] M := by
  induction j with
  | zero => exact hM
  | succ j ih => rw [Function.iterate_succ_apply']; exact carmichael_pos ih

lemma carmichael_one : carmichael 1 = 1 := by
  have := carmichael_le (M := 1) one_pos
  have := carmichael_pos (M := 1) one_pos
  omega

lemma carmichael_iterate_eq_one {M : ℕ} (hM : 0 < M) {j : ℕ} (hj : M ≤ j) :
    (⇑carmichael)^[j] M = 1 := by
  have key : ∀ j, (⇑carmichael)^[j] M = 1 ∨ (⇑carmichael)^[j] M + j ≤ M := by
    intro j
    induction j with
    | zero => right; simp
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h
      · left; rw [h, carmichael_one]
      · have hpos := carmichael_iterate_pos hM j
        rcases Nat.lt_or_ge 1 ((⇑carmichael)^[j] M) with h1 | h1
        · right; have := carmichael_lt h1; omega
        · left; have : (⇑carmichael)^[j] M = 1 := by omega
          rw [this, carmichael_one]
  rcases key j with h | h
  · exact h
  · have := carmichael_iterate_pos hM j; omega

lemma carmichael_iterate_le {M : ℕ} (hM : 0 < M) (j : ℕ) : (⇑carmichael)^[j + 1] M ≤ carmichael M := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact le_trans (carmichael_le (carmichael_iterate_pos hM _)) ih

def lamL (p : ℕ) : ℕ := (Finset.range p).lcm fun i => (⇑carmichael)^[i] p

lemma carmichael_iterate_dvd_lamL {p : ℕ} (hp : 0 < p) (j : ℕ) :
    (⇑carmichael)^[j] p ∣ lamL p := by
  rcases Nat.lt_or_ge j p with h | h
  · exact Finset.dvd_lcm (Finset.mem_range.mpr h)
  · rw [carmichael_iterate_eq_one hp h]; exact one_dvd _

lemma lamL_pos {p : ℕ} (hp : 0 < p) : 0 < lamL p := by
  apply Nat.pos_of_ne_zero
  intro h
  rw [lamL, Finset.lcm_eq_zero_iff] at h
  obtain ⟨i, -, hi⟩ := h
  exact (carmichael_iterate_pos hp i).ne' hi

lemma factorization_iterate_le {p n : ℕ} (hp : p.Prime) (hpn : p ≤ 2 ^ (n + 1)) {i : ℕ}
    (hi : 1 ≤ i) (r : ℕ) : ((⇑carmichael)^[i] p).factorization r ≤ n := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  set x := (⇑carmichael)^[j + 1] p
  have hx0 : 0 < x := carmichael_iterate_pos hp.pos _
  have hxp : x < 2 ^ (n + 1) := by
    have := carmichael_iterate_le hp.pos j
    rw [carmichael_prime hp] at this
    have := hp.pos; omega
  by_contra hcon
  push Not at hcon
  by_cases hr : r.Prime
  · have h1 : r ^ (n + 1) ≤ x :=
      le_trans (Nat.pow_le_pow_right hr.pos hcon) (Nat.ordProj_le r hx0.ne')
    have h2 : 2 ^ (n + 1) ≤ r ^ (n + 1) := Nat.pow_le_pow_left hr.two_le _
    omega
  · rw [Nat.factorization_eq_zero_of_not_prime _ hr] at hcon; omega

theorem recurring_prime_divisors {f : ℕ+ → ℕ+} (hf : IsNatural f) (n : ℕ+) {p : ℕ}
    (hp : p.Prime) (hpf : p ∣ (f n : ℕ))
    (hv : ∀ i, 1 ≤ i → ∀ r, r.Prime → ((⇑carmichael)^[i] p).factorization r ≤ n) (k : ℕ) :
    p ∣ (f ⟨n + k * lamL p, Nat.add_pos_left n.pos _⟩ : ℕ) := by
  refine recurring_chain hf n hp hpf (fun j => (⇑carmichael)^[j] p) rfl
    (fun j => carmichael_iterate_pos hp.pos j)
    (fun j => by simp only [Function.iterate_succ_apply']; exact dvd_refl _) ?_
    (carmichael_iterate_dvd_lamL hp.pos) k
  intro j r
  by_cases hr : r.Prime
  · rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp only [Function.iterate_zero, id_eq]
      rw [hp.factorization]
      by_cases hrp : p = r
      · subst hrp; simp only [Finsupp.single_eq_same]; exact n.pos
      · rw [Finsupp.single_eq_of_ne (Ne.symm hrp)]; exact Nat.zero_le _
    · exact hv j hj r hr
  · rw [Nat.factorization_eq_zero_of_not_prime _ hr]; exact Nat.zero_le _

theorem recurring_prime_divisors_of_le {f : ℕ+ → ℕ+} (hf : IsNatural f) (n : ℕ+) {p : ℕ}
    (hp : p.Prime) (hpf : p ∣ (f n : ℕ)) (hpn : p ≤ 2 ^ ((n : ℕ) + 1)) (k : ℕ) :
    p ∣ (f ⟨n + k * lamL p, Nat.add_pos_left n.pos _⟩ : ℕ) :=
  recurring_prime_divisors hf n hp hpf (fun _ hi r _ => factorization_iterate_le hp hpn hi r) k

lemma not_rigid_of_progression {f : ℕ+ → ℕ+} {p : ℕ} (hp : p.Prime) {n : ℕ+} {L : ℕ}
    (hL : 0 < L) (h : ∀ k : ℕ, p ∣ (f ⟨n + k * L, Nat.add_pos_left n.pos _⟩ : ℕ)) :
    ¬ IsRigid f := by
  rintro ⟨-, -, hfin⟩
  apply (hfin p hp).not_infinite
  have hinj : Function.Injective (fun k : ℕ => (⟨n + k * L, Nat.add_pos_left n.pos _⟩ : ℕ+)) := by
    intro a b hab
    have : (n : ℕ) + a * L = n + b * L := congrArg PNat.val hab
    exact Nat.eq_of_mul_eq_mul_right hL (by omega)
  exact Set.infinite_of_injective_forall_mem hinj h

theorem recurring_prime_divisors_composite {f : ℕ+ → ℕ+} (hf : IsNatural f)
    (hnc : ¬ ∃ c, ∀ n, f n = c) (n : ℕ+) {p : ℕ} (hp : p.Prime) (hpf : p ∣ (f n : ℕ))
    (hv : ∀ i, 1 ≤ i → ∀ r, r.Prime → ((⇑carmichael)^[i] p).factorization r ≤ n) :
    ¬ IsRigid f ∧ ∀ k : ℕ, 1 ≤ k →
      ¬ (f ⟨n + k * lamL p, Nat.add_pos_left n.pos _⟩ : ℕ).Prime := by
  have hdiv := recurring_prime_divisors hf n hp hpf hv
  refine ⟨not_rigid_of_progression hp (lamL_pos hp.pos) hdiv, fun k hk hprime => ?_⟩
  have hsm := hf.strictMono_of_not_const hnc
  have hlt : f n < f ⟨n + k * lamL p, Nat.add_pos_left n.pos _⟩ := by
    apply hsm
    show (n : ℕ) < n + k * lamL p
    have := lamL_pos hp.pos; have : 0 < k * lamL p := Nat.mul_pos (by omega) this; omega
  have hle : p ≤ (f n : ℕ) := Nat.le_of_dvd (PNat.pos _) hpf
  have hlt' : (f n : ℕ) < f ⟨n + k * lamL p, Nat.add_pos_left n.pos _⟩ := hlt
  rcases hprime.eq_one_or_self_of_dvd p (hdiv k) with h | h
  · exact hp.ne_one h
  · omega

theorem not_rigid_iff_certificate {f : ℕ+ → ℕ+} (hf : IsNatural f)
    (hnc : ¬ ∃ c, ∀ n, f n = c) :
    ¬ IsRigid f ↔ ∃ (n : ℕ+) (p : ℕ), p.Prime ∧ p ≤ 2 ^ ((n : ℕ) + 1) ∧ p ∣ (f n : ℕ) := by
  constructor
  · intro hnr
    have : ¬ ∀ p : ℕ, p.Prime → {n : ℕ+ | p ∣ (f n : ℕ)}.Finite := fun h => hnr ⟨hf, hnc, h⟩
    push Not at this
    obtain ⟨p, hp, hinf⟩ := this
    obtain ⟨n₁, T, -, hT⟩ := dvd_along_progression hf hp hinf
    refine ⟨n₁ + ⟨p, hp.pos⟩ * T, p, hp, ?_, hT _⟩
    have h1 : p ≤ ((n₁ + ⟨p, hp.pos⟩ * T : ℕ+) : ℕ) := by
      rw [PNat.add_coe, PNat.mul_coe]
      have : 1 ≤ (T : ℕ) := T.pos
      show p ≤ (n₁ : ℕ) + p * T
      nlinarith [n₁.pos]
    have h2 : ((n₁ + ⟨p, hp.pos⟩ * T : ℕ+) : ℕ) < 2 ^ (((n₁ + ⟨p, hp.pos⟩ * T : ℕ+) : ℕ) + 1) :=
      lt_trans (Nat.lt_two_pow_self) (Nat.pow_lt_pow_right (by norm_num) (by omega))
    omega
  · rintro ⟨n, p, hp, hpn, hpf⟩
    exact not_rigid_of_progression hp (lamL_pos hp.pos)
      (recurring_prime_divisors_of_le hf n hp hpf hpn)

theorem IsRigid.prime_factor_gt {f : ℕ+ → ℕ+} (hr : IsRigid f) (n : ℕ+) {p : ℕ} (hp : p.Prime)
    (hpf : p ∣ (f n : ℕ)) : 2 ^ ((n : ℕ) + 1) < p := by
  by_contra h
  push Not at h
  exact ((not_rigid_iff_certificate hr.1 hr.2.1).mpr ⟨n, p, hp, h, hpf⟩) hr

namespace Expr

lemma depth_zero_moduli (e : Expr) (hr : e.Reduced) (hd : e.depth = 0) (n : ℕ+) :
    ∀ M, e.Req n M ∧ ∀ M', e.LeafMod n M M' → M' = M := by
  classical
  induction e with
  | var => intro M; exact ⟨trivial, fun M' h => h⟩
  | const a => intro M; exact ⟨trivial, fun M' h => h.elim⟩
  | add y z ihy ihz =>
    intro M
    obtain ⟨-, hry, hrz⟩ := hr
    simp only [depth] at hd
    obtain ⟨a1, b1⟩ := ihy hry (by omega) M
    obtain ⟨a2, b2⟩ := ihz hrz (by omega) M
    exact ⟨⟨a1, a2⟩, fun M' h => h.elim (b1 M') (b2 M')⟩
  | mul y z ihy ihz =>
    intro M
    obtain ⟨-, hry, hrz⟩ := hr
    simp only [depth] at hd
    obtain ⟨a1, b1⟩ := ihy hry (by omega) M
    obtain ⟨a2, b2⟩ := ihz hrz (by omega) M
    exact ⟨⟨a1, a2⟩, fun M' h => h.elim (b1 M') (b2 M')⟩
  | pow y z ihy ihz =>
    intro M
    obtain ⟨-, hry, hrz⟩ := hr
    by_cases hc : z.IsConst
    · have hz : z.IsConstLeaf := hrz.isConstLeaf_of_isConst hc
      simp only [depth, if_pos hc] at hd
      simp only [Req, LeafMod, if_pos hz]
      exact ihy hry hd M
    · simp only [depth, if_neg hc] at hd; omega

lemma depth_one_moduli (e : Expr) (hr : e.Reduced) (hd : e.depth ≤ 1) (n : ℕ+) {p : ℕ}
    (hp : p.Prime) : ∀ M, 0 < M → M ∣ p →
      e.Req n M ∧ ∀ M', e.LeafMod n M M' → M' ∣ p * (p - 1) := by
  classical
  induction e with
  | var => intro M _ hMp; exact ⟨trivial, fun M' h => h ▸ hMp.trans (dvd_mul_right _ _)⟩
  | const a => intro M _ _; exact ⟨trivial, fun M' h => h.elim⟩
  | add y z ihy ihz =>
    intro M hM hMp
    obtain ⟨-, hry, hrz⟩ := hr
    simp only [depth] at hd
    obtain ⟨a1, b1⟩ := ihy hry (by omega) M hM hMp
    obtain ⟨a2, b2⟩ := ihz hrz (by omega) M hM hMp
    exact ⟨⟨a1, a2⟩, fun M' h => h.elim (b1 M') (b2 M')⟩
  | mul y z ihy ihz =>
    intro M hM hMp
    obtain ⟨-, hry, hrz⟩ := hr
    simp only [depth] at hd
    obtain ⟨a1, b1⟩ := ihy hry (by omega) M hM hMp
    obtain ⟨a2, b2⟩ := ihz hrz (by omega) M hM hMp
    exact ⟨⟨a1, a2⟩, fun M' h => h.elim (b1 M') (b2 M')⟩
  | pow y z ihy ihz =>
    intro M hM hMp
    obtain ⟨-, hry, hrz⟩ := hr
    by_cases hc : z.IsConst
    · have hz : z.IsConstLeaf := hrz.isConstLeaf_of_isConst hc
      simp only [depth, if_pos hc] at hd
      simp only [Req, LeafMod, if_pos hz]
      exact ihy hry hd M hM hMp
    · have hz : ¬ z.IsConstLeaf := fun h => hc h.isConst
      simp only [depth, if_neg hc] at hd
      simp only [Req, LeafMod, if_neg hz]
      obtain ⟨a1, b1⟩ := ihy hry (by omega) M hM hMp
      obtain ⟨a2, b2⟩ := z.depth_zero_moduli hrz (by omega) n (carmichael (bPart M (y.val n)))
      have hMz : carmichael (bPart M (y.val n)) ∣ p - 1 := by
        rw [← carmichael_prime hp]; exact carmichael_dvd ((bPart_dvd M _).trans hMp)
      refine ⟨⟨a1, a2, fun r hr hrA => ?_⟩, fun M' h => h.elim (b1 M') fun h' => ?_⟩
      · have hvM : M.factorization r ≤ 1 := by
          have := (Nat.factorization_le_iff_dvd hM.ne' hp.ne_zero).mpr hMp r
          rw [hp.factorization] at this
          by_cases hrp : p = r
          · subst hrp; simpa using this
          · rw [Finsupp.single_eq_of_ne (Ne.symm hrp)] at this; omega
        have hya : 1 ≤ (y.val n).factorization r :=
          (hr.dvd_iff_one_le_factorization (y.val_pos n).ne').mp (prime_dvd_of_dvd_aPart hr hrA)
        have := z.val_pos n
        nlinarith
      · rw [b2 M' h']; exact hMz.trans (dvd_mul_left _ _)

end Expr

theorem depth_le_one_dvd {f : ℕ+ → ℕ+} (hd : HasDepthLE f 1) (n : ℕ+) {p : ℕ} (hp : p.Prime)
    (hpf : p ∣ (f n : ℕ)) (k : ℕ) :
    p ∣ (f ⟨n + k * (p * (p - 1)), Nat.add_pos_left n.pos _⟩ : ℕ) := by
  obtain ⟨e, hr, rfl, hd⟩ := hd
  obtain ⟨hreq, hleaf⟩ := e.depth_one_moduli hr hd n hp p hp.pos (dvd_refl p)
  have hnm : n ≤ (⟨n + k * (p * (p - 1)), Nat.add_pos_left n.pos _⟩ : ℕ+) := by
    show (n : ℕ) ≤ n + k * (p * (p - 1)); omega
  have := e.transfer p n _ hp.pos hnm hreq fun M' hM' => by
    show (n : ℕ) + k * (p * (p - 1)) ≡ n [MOD M']
    exact ((Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mpr
      (by rw [Nat.add_sub_cancel_left]; exact (hleaf M' hM').mul_left k)).symm
  exact (this.dvd_iff (dvd_refl p)).mpr hpf

theorem depth_le_one {f : ℕ+ → ℕ+} (hd : HasDepthLE f 1) (hnc : ¬ ∃ c, ∀ n, f n = c) :
    ¬ IsRigid f ∧ {n : ℕ+ | ¬ (f n : ℕ).Prime}.Infinite := by
  have hf : IsNatural f := by obtain ⟨e, -, rfl, -⟩ := hd; exact Expr.isNatural_eval e
  have hsm := hf.strictMono_of_not_const hnc
  have h2 : 2 ≤ (f 2 : ℕ) := by
    have h12 : f 1 < f 2 := hsm (by decide)
    have : (f 1 : ℕ) < f 2 := h12
    have := (f 1).pos; omega
  obtain ⟨q, hq, hqf⟩ := Nat.exists_prime_and_dvd (show (f 2 : ℕ) ≠ 1 by omega)
  have hq1 : 0 < q * (q - 1) := Nat.mul_pos hq.pos (by have := hq.two_le; omega)
  have hnr : ¬ IsRigid f := not_rigid_of_progression hq hq1 (depth_le_one_dvd hd 2 hq hqf)
  exact ⟨hnr, infinite_composite_of_not_rigid hf hnc hnr⟩

end SPrimes
