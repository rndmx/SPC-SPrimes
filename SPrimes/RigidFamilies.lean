import SPrimes.Rigid

namespace SPrimes

open SPCL ArithmeticFunction Finset Filter

def IsNatFn (g : ℕ+ → ℕ) : Prop := ∃ f : ℕ+ → ℕ+, IsNatural f ∧ ∀ n, (f n : ℕ) = g n

namespace IsNatFn

lemma pos {g : ℕ+ → ℕ} (h : IsNatFn g) (n : ℕ+) : 0 < g n := by
  obtain ⟨f, -, hf⟩ := h; rw [← hf]; exact PNat.pos _

lemma of_isNatural {f : ℕ+ → ℕ+} (hf : IsNatural f) : IsNatFn (fun n => (f n : ℕ)) :=
  ⟨f, hf, fun _ => rfl⟩

lemma id' : IsNatFn (fun n => (n : ℕ)) := ⟨_, IsNatural.id, fun _ => rfl⟩

lemma const' {c : ℕ} (hc : 0 < c) : IsNatFn (fun _ => c) :=
  ⟨fun _ => ⟨c, hc⟩, IsNatural.const _, fun _ => rfl⟩

lemma add {g k : ℕ+ → ℕ} (hg : IsNatFn g) (hk : IsNatFn k) : IsNatFn (fun n => g n + k n) := by
  obtain ⟨f1, h1, e1⟩ := hg; obtain ⟨f2, h2, e2⟩ := hk
  exact ⟨_, h1.add h2, fun n => by simp only [PNat.add_coe, e1, e2]⟩

lemma mul {g k : ℕ+ → ℕ} (hg : IsNatFn g) (hk : IsNatFn k) : IsNatFn (fun n => g n * k n) := by
  obtain ⟨f1, h1, e1⟩ := hg; obtain ⟨f2, h2, e2⟩ := hk
  exact ⟨_, h1.mul h2, fun n => by simp only [PNat.mul_coe, e1, e2]⟩

lemma pow {g k : ℕ+ → ℕ} (hg : IsNatFn g) (hk : IsNatFn k) : IsNatFn (fun n => g n ^ k n) := by
  obtain ⟨f1, h1, e1⟩ := hg; obtain ⟨f2, h2, e2⟩ := hk
  exact ⟨_, h1.elev h2, fun n => by simp only [PNat.pow_coe, e1, e2]⟩

lemma pow_const {g : ℕ+ → ℕ} (hg : IsNatFn g) (c : ℕ) : IsNatFn (fun n => g n ^ c) := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simpa using const' one_pos
  · exact hg.pow (const' hc)

lemma sum_range {g : ℕ → ℕ+ → ℕ} {k : ℕ} (hk : 0 < k) (hg : ∀ i < k, IsNatFn (g i)) :
    IsNatFn (fun n => ∑ i ∈ range k, g i n) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk'
    · simpa using hg 0 (by omega)
    · simp only [sum_range_succ]
      exact (ih hk' fun i hi => hg i (by omega)).add (hg k (by omega))

lemma monotone {g : ℕ+ → ℕ} (hg : IsNatFn g) : Monotone g := by
  obtain ⟨f, hf, e⟩ := hg
  intro a b hab; rw [← e, ← e]; exact_mod_cast hf.monotone hab

end IsNatFn

def pf (g : ℕ+ → ℕ) : ℕ+ → ℕ+ := fun n => Nat.toPNat' (g n)

lemma pf_val {g : ℕ+ → ℕ} (hg : ∀ n, 0 < g n) (n : ℕ+) : (pf g n : ℕ) = g n :=
  PNat.toPNat'_coe (hg n)

lemma IsNatFn.isNatural_pf {g : ℕ+ → ℕ} (hg : IsNatFn g) : IsNatural (pf g) := by
  obtain ⟨f, hf, e⟩ := id hg
  have : pf g = f := funext fun n => PNat.eq (by rw [pf_val hg.pos, e])
  rw [this]; exact hf

def Phi (r x y : ℕ) : ℕ := ∑ i ∈ range r, x ^ i * y ^ (r - 1 - i)

lemma Phi_cast {R : Type*} [CommRing R] (r x y : ℕ) :
    ((Phi r x y : ℕ) : R) = ∑ i ∈ range r, (x : R) ^ i * (y : R) ^ (r - 1 - i) := by
  simp [Phi]

lemma Phi_two (x y : ℕ) : Phi 2 x y = x + y := by
  simp [Phi, sum_range_succ]; ring

lemma Phi_one_one (r : ℕ) : Phi r 1 1 = r := by simp [Phi]

def phiFn (r : ℕ) (X Y h : ℕ+ → ℕ+) (n : ℕ+) : ℕ :=
  Phi r ((X n : ℕ) ^ (h n : ℕ)) ((Y n : ℕ) ^ (h n : ℕ))

lemma phiFn_isNatFn {r : ℕ} (hr : 0 < r) {X Y h : ℕ+ → ℕ+} (hX : IsNatural X)
    (hY : IsNatural Y) (hh : IsNatural h) : IsNatFn (phiFn r X Y h) := by
  unfold phiFn Phi
  refine IsNatFn.sum_range hr fun i _ => ?_
  have hXh := (IsNatFn.of_isNatural hX).pow (IsNatFn.of_isNatural hh)
  have hYh := (IsNatFn.of_isNatural hY).pow (IsNatFn.of_isNatural hh)
  exact (hXh.pow_const i).mul (hYh.pow_const (r - 1 - i))

lemma phiFn_pos {r : ℕ} (hr : 0 < r) (X Y h : ℕ+ → ℕ+) (n : ℕ+) : 0 < phiFn r X Y h n := by
  unfold phiFn Phi
  apply Finset.sum_pos (fun i _ => by positivity) ⟨0, Finset.mem_range.mpr hr⟩

theorem r_dvd_Phi_iff {r : ℕ} (hr : r.Prime) (a b : ℕ) : r ∣ Phi r a b ↔ a ≡ b [MOD r] := by
  haveI : Fact r.Prime := ⟨hr⟩
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_natCast_iff, Phi_cast]
  constructor
  · intro h
    by_contra hab
    have hsub : ((a : ZMod r) - b) ≠ 0 := sub_ne_zero.mpr hab
    have key := geom_sum₂_mul (a : ZMod r) (b : ZMod r) r
    rw [h, zero_mul, ← sub_pow_char] at key
    exact hsub (pow_eq_zero_iff hr.ne_zero |>.mp key.symm)
  · intro hab
    rw [hab]
    have : ∀ i ∈ range r, (b : ZMod r) ^ i * (b : ZMod r) ^ (r - 1 - i) = (b : ZMod r) ^ (r - 1) := by
      intro i hi
      rw [← pow_add]; congr 1; have := Finset.mem_range.mp hi; omega
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ZMod.natCast_self, zero_mul]

theorem prime_dvd_Phi {r : ℕ} (hr : r.Prime) {x y H : ℕ} (hcop : Nat.Coprime x y) (hH : 0 < H)
    {p : ℕ} (hp : p.Prime) (hpr : p ≠ r) (hpF : p ∣ Phi r (x ^ H) (y ^ H)) :
    p ≡ 1 [MOD r ^ (H.factorization r + 1)] := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Fact r.Prime := ⟨hr⟩
  have hF0 : ((Phi r (x ^ H) (y ^ H) : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hpF
  rw [Phi_cast] at hF0
  push_cast at hF0

  have hy : (y : ZMod p) ≠ 0 := by
    intro hy0
    have hsum : ∑ i ∈ range r, ((x : ZMod p) ^ H) ^ i * ((y : ZMod p) ^ H) ^ (r - 1 - i) =
        ((x : ZMod p) ^ H) ^ (r - 1) := by
      rw [Finset.sum_eq_single (r - 1)]
      · simp
      · intro i hi hne
        have : 0 < r - 1 - i := by have := Finset.mem_range.mp hi; omega
        rw [hy0, zero_pow hH.ne', zero_pow this.ne', mul_zero]
      · intro h; exact absurd (Finset.mem_range.mpr (by have := hr.pos; omega)) h
    rw [hsum] at hF0
    have hx0 : (x : ZMod p) = 0 := pow_eq_zero_iff hH.ne' |>.mp (pow_eq_zero_iff
      (by have := hr.two_le; omega) |>.mp hF0)
    have h1 : p ∣ x := (ZMod.natCast_eq_zero_iff _ _).mp hx0
    have h2 : p ∣ y := (ZMod.natCast_eq_zero_iff _ _).mp hy0
    have hg := Nat.dvd_gcd h1 h2
    rw [hcop.gcd_eq_one] at hg
    exact hp.one_lt.ne' (Nat.dvd_one.mp hg)

  set θ : ZMod p := (x : ZMod p) * (y : ZMod p)⁻¹ with hθ
  set u := θ ^ H with hu
  have hxeq : (x : ZMod p) ^ H = u * (y : ZMod p) ^ H := by
    rw [hu, hθ, mul_pow, inv_pow, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hy), mul_one]
  have hsum0 : ∑ i ∈ range r, u ^ i = 0 := by
    have : ∑ i ∈ range r, ((x : ZMod p) ^ H) ^ i * ((y : ZMod p) ^ H) ^ (r - 1 - i) =
        ((y : ZMod p) ^ H) ^ (r - 1) * ∑ i ∈ range r, u ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hxeq, mul_pow, mul_assoc, ← pow_add]
      have : i + (r - 1 - i) = r - 1 := by have := Finset.mem_range.mp hi; omega
      rw [this, mul_comm]
    rw [this] at hF0
    exact (mul_eq_zero.mp hF0).resolve_left (pow_ne_zero _ (pow_ne_zero _ hy))
  have hur : u ^ r = 1 := by
    have := geom_sum_mul u r
    rw [hsum0, zero_mul] at this
    exact (sub_eq_zero.mp this.symm)
  have hu1 : u ≠ 1 := by
    intro h1
    rw [h1] at hsum0
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsum0
    have : p ∣ r := (ZMod.natCast_eq_zero_iff _ _).mp hsum0
    exact hpr ((Nat.prime_dvd_prime_iff_eq hp hr).mp this)
  have hou : orderOf u = r := orderOf_eq_prime hur hu1
  have hθ0 : θ ≠ 0 := by
    intro h0; rw [hu, h0, zero_pow hH.ne'] at hu1; exact hu1 (by
      exfalso; rw [hu, h0, zero_pow hH.ne'] at hur; rw [zero_pow hr.ne_zero] at hur
      exact zero_ne_one hur)
  set o := orderOf θ
  have hop : o ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one hθ0
  have hopos : 0 < o := Nat.pos_of_dvd_of_pos hop (by have := hp.two_le; omega)
  have hoHr : o ∣ H * r := by
    apply orderOf_dvd_of_pow_eq_one; rw [pow_mul]; exact hur
  have hoH : ¬ o ∣ H := fun h => hu1 (by rw [hu]; exact orderOf_dvd_iff_pow_eq_one.mp h)
  have hro : r ^ (H.factorization r + 1) ∣ o := by
    by_contra hcon
    apply hoH
    rw [← Nat.factorization_le_iff_dvd hopos.ne' hH.ne']
    intro q
    have h1 := (Nat.factorization_le_iff_dvd hopos.ne' (Nat.mul_pos hH hr.pos).ne').mpr hoHr q
    rw [Nat.factorization_mul hH.ne' hr.ne_zero, Finsupp.add_apply, hr.factorization] at h1
    by_cases hq : r = q
    · subst hq
      have : ¬ H.factorization r + 1 ≤ o.factorization r := fun h =>
        hcon ((hr.pow_dvd_iff_le_factorization hopos.ne').mpr h)
      omega
    · rw [Finsupp.single_eq_of_ne (Ne.symm hq)] at h1; omega
  exact ((Nat.modEq_iff_dvd' hp.one_le).mpr (hro.trans hop)).symm

lemma tendsto_of_factorization {h : ℕ+ → ℕ+} {r : ℕ}
    (hv : Tendsto (fun n => (h n : ℕ).factorization r) atTop atTop) :
    Tendsto (fun n => (h n : ℕ)) atTop atTop :=
  tendsto_atTop_mono (fun n => (Nat.factorization_lt r (h n).ne_zero).le) hv

theorem phiFn_isRigid {r : ℕ} (hr : r.Prime) {X Y h : ℕ+ → ℕ+} (hX : IsNatural X)
    (hY : IsNatural Y) (hh : IsNatural h) (hcop : ∀ n, Nat.Coprime (X n) (Y n))
    (hv : Tendsto (fun n => (h n : ℕ).factorization r) atTop atTop)
    (hev : ∀ᶠ n in atTop, ¬ r ∣ phiFn r X Y h n) : IsRigid (pf (phiFn r X Y h)) := by
  have hFnat := phiFn_isNatFn hr.pos hX hY hh
  have hval : ∀ n, (pf (phiFn r X Y h) n : ℕ) = phiFn r X Y h n := pf_val (phiFn_pos hr.pos _ _ _)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨hFnat.isNatural_pf, ?_, fun p hp => ?_⟩
  ·
    rintro ⟨c, hc⟩
    have hconst : ∀ n, phiFn r X Y h n = c := fun n => by rw [← hval, hc]
    by_cases hXY : (∀ n, X n = 1) ∧ (∀ n, Y n = 1)
    · have : phiFn r X Y h N = r := by simp [phiFn, hXY.1, hXY.2, Phi_one_one]
      have hN' := hN N le_rfl
      rw [this] at hN'
      exact hN' (dvd_refl r)
    · have : ∃ n₁, 2 ≤ (X n₁ : ℕ) ∨ 2 ≤ (Y n₁ : ℕ) := by
        by_contra hcon
        push Not at hcon
        apply hXY
        exact ⟨fun n => PNat.coe_eq_one_iff.mp (by have := (hcon n).1; have := (X n).pos; omega),
          fun n => PNat.coe_eq_one_iff.mp (by have := (hcon n).2; have := (Y n).pos; omega)⟩
      obtain ⟨n₁, hn₁⟩ := this
      obtain ⟨M, hM⟩ := eventually_atTop.mp
        ((tendsto_atTop.mp (tendsto_of_factorization hv)) (c + 1))
      set n := max n₁ M
      have hH : c + 1 ≤ (h n : ℕ) := hM n (le_max_right _ _)
      have hXm : (X n₁ : ℕ) ≤ X n := by exact_mod_cast hX.monotone (le_max_left n₁ M)
      have hYm : (Y n₁ : ℕ) ≤ Y n := by exact_mod_cast hY.monotone (le_max_left n₁ M)
      have hbig : 2 ^ (h n : ℕ) ≤ phiFn r X Y h n := by
        unfold phiFn Phi
        rcases hn₁ with h2 | h2
        · have hle := Finset.single_le_sum (f := fun i => ((X n : ℕ) ^ (h n : ℕ)) ^ i *
            ((Y n : ℕ) ^ (h n : ℕ)) ^ (r - 1 - i)) (fun i _ => Nat.zero_le _)
            (Finset.mem_range.mpr (show r - 1 < r by have := hr.pos; omega))
          simp only [Nat.sub_self, pow_zero, mul_one] at hle
          refine le_trans ?_ hle
          calc 2 ^ (h n : ℕ) ≤ (X n : ℕ) ^ (h n : ℕ) := Nat.pow_le_pow_left (by omega) _
            _ ≤ ((X n : ℕ) ^ (h n : ℕ)) ^ (r - 1) :=
              Nat.le_self_pow (by have := hr.two_le; omega) _
        · have hle := Finset.single_le_sum (f := fun i => ((X n : ℕ) ^ (h n : ℕ)) ^ i *
            ((Y n : ℕ) ^ (h n : ℕ)) ^ (r - 1 - i)) (fun i _ => Nat.zero_le _)
            (Finset.mem_range.mpr hr.pos)
          simp only [pow_zero, one_mul, Nat.sub_zero] at hle
          refine le_trans ?_ hle
          calc 2 ^ (h n : ℕ) ≤ (Y n : ℕ) ^ (h n : ℕ) := Nat.pow_le_pow_left (by omega) _
            _ ≤ ((Y n : ℕ) ^ (h n : ℕ)) ^ (r - 1) :=
              Nat.le_self_pow (by have := hr.two_le; omega) _
      have : (h n : ℕ) < 2 ^ (h n : ℕ) := Nat.lt_two_pow_self
      rw [hconst n] at hbig
      omega
  ·
    by_cases hpr : p = r
    · subst hpr
      apply (Set.finite_Iio N).subset
      intro n hn
      by_contra hcon
      simp only [Set.mem_Iio, not_lt] at hcon
      exact hN n hcon (by rw [← hval]; exact hn)
    · obtain ⟨M, hM⟩ := eventually_atTop.mp ((tendsto_atTop.mp hv) p)
      apply (Set.finite_Iio M).subset
      intro n hn
      by_contra hcon
      simp only [Set.mem_Iio, not_lt] at hcon
      have hpF : p ∣ phiFn r X Y h n := by rw [← hval]; exact hn
      have h1 := prime_dvd_Phi hr (hcop n) (h n).pos hp hpr hpF
      have h2 : r ^ ((h n : ℕ).factorization r + 1) ∣ p - 1 :=
        (Nat.modEq_iff_dvd' hp.one_le).mp h1.symm
      have h3 : r ^ ((h n : ℕ).factorization r + 1) ≤ p - 1 :=
        Nat.le_of_dvd (by have := hp.two_le; omega) h2
      have h4 : p ≤ (h n : ℕ).factorization r := hM n hcon
      have h5 : p < r ^ p := Nat.lt_pow_self hr.one_lt
      have h6 : r ^ p ≤ r ^ ((h n : ℕ).factorization r + 1) :=
        Nat.pow_le_pow_right hr.pos (by omega)
      omega

theorem rigid_two {X Y h : ℕ+ → ℕ+} (hX : IsNatural X) (hY : IsNatural Y) (hh : IsNatural h)
    (hcop : ∀ n, Nat.Coprime (X n) (Y n))
    (hv : Tendsto (fun n => (h n : ℕ).factorization 2) atTop atTop)
    (hodd : ∀ n, ¬ 2 ∣ (X n : ℕ) + Y n) :
    IsRigid (pf (fun n => (X n : ℕ) ^ (h n : ℕ) + (Y n : ℕ) ^ (h n : ℕ))) := by
  have heq : (fun n => (X n : ℕ) ^ (h n : ℕ) + (Y n : ℕ) ^ (h n : ℕ)) = phiFn 2 X Y h := by
    funext n; simp only [phiFn, Phi_two]
  rw [heq]
  refine phiFn_isRigid Nat.prime_two hX hY hh hcop hv (Eventually.of_forall fun n hdvd => ?_)
  apply hodd n
  rw [phiFn, r_dvd_Phi_iff Nat.prime_two] at hdvd
  have h1 : (X n : ℕ) ^ (h n : ℕ) % 2 = (X n : ℕ) % 2 := by
    rw [Nat.pow_mod]; rcases Nat.mod_two_eq_zero_or_one (X n : ℕ) with h | h <;> rw [h] <;> simp
  have h2 : (Y n : ℕ) ^ (h n : ℕ) % 2 = (Y n : ℕ) % 2 := by
    rw [Nat.pow_mod]; rcases Nat.mod_two_eq_zero_or_one (Y n : ℕ) with h | h <;> rw [h] <;> simp
  have : (X n : ℕ) % 2 = (Y n : ℕ) % 2 := by rw [← h1, ← h2]; exact hdvd
  omega

end SPrimes
