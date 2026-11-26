import SPrimes.RigidFamilies

namespace SPrimes

open SPCL ArithmeticFunction Finset Filter

lemma tendsto_pnat_coe : Tendsto (fun n : ℕ+ => (n : ℕ)) atTop atTop := by
  apply tendsto_atTop.mpr; intro b
  exact eventually_atTop.mpr ⟨⟨b + 1, by omega⟩, fun n hn => by
    have : b + 1 ≤ (n : ℕ) := hn; omega⟩

lemma tendsto_factorization_pow {r : ℕ} (hr : r.Prime) :
    Tendsto (fun n : ℕ+ => (((⟨r, hr.pos⟩ : ℕ+) ^ (n : ℕ) : ℕ+) : ℕ).factorization r)
      atTop atTop := by
  simpa [PNat.pow_coe, hr.factorization_pow] using tendsto_pnat_coe

theorem rigid_pow_two_add {X Y : ℕ+ → ℕ+} (hX : IsNatural X) (hY : IsNatural Y)
    (hcop : ∀ n, Nat.Coprime (X n) (Y n)) (hodd : ∀ n, ¬ 2 ∣ (X n : ℕ) + Y n) :
    IsRigid (pf (fun n => (X n : ℕ) ^ 2 ^ (n : ℕ) + (Y n : ℕ) ^ 2 ^ (n : ℕ))) := by
  have := rigid_two (h := fun n => (2 : ℕ+) ^ (n : ℕ)) hX hY
    (IsNatural.elev (IsNatural.const 2) IsNatural.id) hcop
    (tendsto_factorization_pow Nat.prime_two) hodd
  simpa [PNat.pow_coe] using this

theorem rigid_pow_two_add_one {X : ℕ+ → ℕ+} (hX : IsNatural X)
    (heven : ∀ n, 2 ∣ (X n : ℕ)) : IsRigid (pf (fun n => (X n : ℕ) ^ 2 ^ (n : ℕ) + 1)) := by
  have := rigid_pow_two_add (Y := fun _ => 1) hX (IsNatural.const 1)
    (fun n => Nat.coprime_one_right _) (fun n h => by
      have := heven n; simp only [PNat.one_coe] at h; omega)
  simpa using this

theorem fermat_comp_isRigid {g : ℕ+ → ℕ+} (hg : IsNatural g) (hnc : ¬ ∃ c, ∀ n, g n = c) :
    IsRigid (pf (fun n => 2 ^ 2 ^ (g n : ℕ) + 1)) := by
  have hv : Tendsto (fun n => (((2 : ℕ+) ^ (g n : ℕ) : ℕ+) : ℕ).factorization 2) atTop atTop := by
    simp only [PNat.pow_coe, PNat.val_ofNat, Nat.prime_two.factorization_pow,
      Finsupp.single_eq_same]
    exact tendsto_atTop_mono (fun n => by exact_mod_cast hg.le_apply hnc n) tendsto_pnat_coe
  have := rigid_two (X := fun _ => 2) (Y := fun _ => 1) (h := fun n => (2 : ℕ+) ^ (g n : ℕ))
    (IsNatural.const 2) (IsNatural.const 1)
    (IsNatural.elev (IsNatural.const 2) hg) (fun n => by decide) hv (fun n => by decide)
  simpa [PNat.pow_coe] using this

theorem six_isRigid : IsRigid (pf (fun n => 6 ^ 2 ^ (n : ℕ) + 1)) := by
  simpa using rigid_pow_two_add_one (X := fun _ => 6) (IsNatural.const 6) (fun _ => by decide)

theorem two_three_isRigid : IsRigid (pf (fun n => 2 ^ 2 ^ (n : ℕ) + 3 ^ 2 ^ (n : ℕ))) := by
  simpa using rigid_pow_two_add (X := fun _ => 2) (Y := fun _ => 3) (IsNatural.const 2)
    (IsNatural.const 3) (fun _ => by decide) (fun _ => by decide)

theorem m_isRigid : IsRigid (pf (fun n => (2 * (n : ℕ)) ^ 2 ^ (n : ℕ) + 1)) := by
  simpa using rigid_pow_two_add_one (X := fun n => 2 * n)
    (IsNatural.mul (IsNatural.const 2) IsNatural.id) (fun n => by simp)

theorem u_isRigid : IsRigid (pf (fun n => (4 * (n : ℕ) + 2) ^ 2 ^ (n : ℕ) + 1)) := by
  have := rigid_pow_two_add_one (X := fun n => 4 * n + 2)
    (IsNatural.add (IsNatural.mul (IsNatural.const 4) IsNatural.id) (IsNatural.const 2))
    (fun n => by simp only [PNat.add_coe, PNat.mul_coe, PNat.val_ofNat]; omega)
  simpa using this

theorem v_isRigid : IsRigid (pf (fun n => ((n : ℕ) ^ 2 + n) ^ 2 ^ (n : ℕ) + 1)) := by
  have := rigid_pow_two_add_one (X := fun n => n ^ 2 + n)
    (IsNatural.add (IsNatural.elev IsNatural.id (IsNatural.const 2)) IsNatural.id)
    (fun n => by
      simp only [PNat.add_coe, PNat.pow_coe]
      have : (n : ℕ) ^ 2 + n = n * (n + 1) := by ring
      rw [this]; exact Nat.even_mul_succ_self _ |>.two_dvd)
  simpa using this

theorem w_isRigid :
    IsRigid (pf (fun n => (n : ℕ) ^ 2 ^ (n : ℕ) + ((n : ℕ) + 1) ^ 2 ^ (n : ℕ))) := by
  have hc : ∀ n : ℕ+, Nat.Coprime ((n : ℕ+) : ℕ) ((n + 1 : ℕ+) : ℕ) := fun n => by
    rw [PNat.add_coe, PNat.one_coe]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have ho : ∀ n : ℕ+, ¬ 2 ∣ ((n : ℕ+) : ℕ) + ((n + 1 : ℕ+) : ℕ) := fun n => by
    rw [PNat.add_coe, PNat.one_coe]; omega
  have := rigid_pow_two_add (X := fun n => n) (Y := fun n => n + 1) IsNatural.id
    (IsNatural.add IsNatural.id (IsNatural.const 1)) hc ho
  simpa using this

theorem h_isRigid : IsRigid (pf (fun n => (2 + 2 ^ (n : ℕ)) ^ 2 ^ (n : ℕ) + 1)) := by
  have := rigid_pow_two_add_one (X := fun n => 2 + 2 ^ (n : ℕ))
    (IsNatural.add (IsNatural.const 2) (IsNatural.elev (IsNatural.const 2) IsNatural.id))
    (fun n => by
      simp only [PNat.add_coe, PNat.pow_coe, PNat.val_ofNat]
      exact dvd_add (dvd_refl 2) (dvd_pow_self 2 n.ne_zero))
  simpa using this

theorem g_isRigid : IsRigid (pf (fun n => (2 ^ ((n : ℕ) + 1) + 4) ^ 2 ^ (n : ℕ) + 1)) := by
  have := rigid_pow_two_add_one (X := fun n => 2 ^ ((n + 1 : ℕ+) : ℕ) + 4)
    (IsNatural.add (IsNatural.elev (IsNatural.const 2)
      (IsNatural.add IsNatural.id (IsNatural.const 1))) (IsNatural.const 4))
    (fun n => by
      simp only [PNat.add_coe, PNat.pow_coe, PNat.val_ofNat, PNat.one_coe]
      exact dvd_add (dvd_pow_self 2 (by omega)) (by norm_num))
  simpa using this

theorem phi_const_isRigid {r : ℕ} (hr : r.Prime) (X : ℕ+) (hX : ¬ (X : ℕ) ≡ 1 [MOD r])
    {h : ℕ+ → ℕ+} (hh : IsNatural h) (hhv : ∀ n, (h n : ℕ) = r ^ (n : ℕ)) :
    IsRigid (pf (phiFn r (fun _ => X) (fun _ => 1) h)) := by
  haveI : Fact r.Prime := ⟨hr⟩
  have hv : Tendsto (fun n => (h n : ℕ).factorization r) atTop atTop := by
    simpa [hhv, hr.factorization_pow] using tendsto_pnat_coe
  refine phiFn_isRigid hr (IsNatural.const X) (IsNatural.const 1) hh
    (fun _ => Nat.coprime_one_right _) hv (Eventually.of_forall fun n hdvd => hX ?_)
  rw [phiFn, r_dvd_Phi_iff hr, hhv n] at hdvd
  simp only [PNat.one_coe, one_pow] at hdvd
  rw [← ZMod.natCast_eq_natCast_iff] at hdvd ⊢
  push_cast at hdvd ⊢
  rwa [ZMod.pow_card_pow] at hdvd

theorem phi3_two_isRigid :
    IsRigid (pf (phiFn 3 (fun _ => 2) (fun _ => 1) (fun n => (3 : ℕ+) ^ (n : ℕ)))) :=
  phi_const_isRigid Nat.prime_three 2 (by decide)
    (IsNatural.elev (IsNatural.const 3) IsNatural.id) (fun n => by simp [PNat.pow_coe])

theorem phi3_three_isRigid :
    IsRigid (pf (phiFn 3 (fun _ => 3) (fun _ => 1) (fun n => (3 : ℕ+) ^ (n : ℕ)))) :=
  phi_const_isRigid Nat.prime_three 3 (by decide)
    (IsNatural.elev (IsNatural.const 3) IsNatural.id) (fun n => by simp [PNat.pow_coe])

theorem phi5_two_isRigid :
    IsRigid (pf (phiFn 5 (fun _ => 2) (fun _ => 1) (fun n => (5 : ℕ+) ^ (n : ℕ)))) :=
  phi_const_isRigid (by norm_num) 2 (by decide)
    (IsNatural.elev (IsNatural.const 5) IsNatural.id) (fun n => by simp [PNat.pow_coe])

theorem thm_5_2 {a K h : ℕ+ → ℕ+} (ha : IsNatural a) (hK : IsNatural K) (hh : IsNatural h)
    (haev : ∀ n, 2 ∣ (a n : ℕ)) (hKev : ∀ n, 2 ∣ (K n : ℕ))
    (hv : Tendsto (fun n => (h n : ℕ).factorization 2) atTop atTop) :
    let D : ℕ+ → ℕ := fun n => (a n : ℕ) ^ (h n : ℕ) + 1
    let f : ℕ+ → ℕ := fun n => ((a n : ℕ) + K n * D n) ^ (h n : ℕ) + 1
    IsRigid (pf f) ∧ ∀ n, D n ∣ f n ∧ 1 < D n ∧ D n < f n := by
  intro D f
  have hD : IsNatFn D :=
    ((IsNatFn.of_isNatural ha).pow (IsNatFn.of_isNatural hh)).add (IsNatFn.const' one_pos)
  obtain ⟨Dp, hDp, eD⟩ := hD
  set X : ℕ+ → ℕ+ := fun n => a n + K n * Dp n
  have hX : IsNatural X := ha.add (hK.mul hDp)
  have hXv : ∀ n, (X n : ℕ) = a n + K n * D n := fun n => by
    simp only [X, PNat.add_coe, PNat.mul_coe, eD]
  refine ⟨?_, fun n => ⟨?_, ?_, ?_⟩⟩
  · have := rigid_two (Y := fun _ => 1) hX (IsNatural.const 1) hh
      (fun _ => Nat.coprime_one_right _) hv (fun n hdvd => by
        rw [hXv] at hdvd; simp only [PNat.one_coe] at hdvd
        have := haev n; have := hKev n
        have : 2 ∣ (K n : ℕ) * D n := dvd_mul_of_dvd_left (hKev n) _
        omega)
    have heq : (fun n => (X n : ℕ) ^ (h n : ℕ) + ((fun _ => (1 : ℕ+)) n : ℕ) ^ (h n : ℕ)) = f := by
      funext n; simp only [hXv, PNat.one_coe, one_pow, f]
    rw [heq] at this; exact this
  · have hmod : (a n : ℕ) + K n * D n ≡ a n [MOD D n] := by
      have : (K n : ℕ) * D n ≡ 0 [MOD D n] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
      simpa using (Nat.ModEq.refl (a n : ℕ)).add this
    have := (hmod.pow (h n : ℕ)).add_right 1
    exact (this.dvd_iff (dvd_refl _)).mpr (dvd_refl _)
  · have h2 : 2 ≤ (a n : ℕ) := Nat.le_of_dvd (a n).pos (haev n)
    have : 1 ≤ (a n : ℕ) ^ (h n : ℕ) := Nat.one_le_pow _ _ (a n).pos
    show 1 < (a n : ℕ) ^ (h n : ℕ) + 1; omega
  · show (a n : ℕ) ^ (h n : ℕ) + 1 < ((a n : ℕ) + K n * D n) ^ (h n : ℕ) + 1
    have h1 : (a n : ℕ) < a n + K n * D n := by
      have : 0 < (K n : ℕ) * D n := Nat.mul_pos (K n).pos (by show 0 < (a n : ℕ) ^ (h n : ℕ) + 1; positivity)
      omega
    have := Nat.pow_lt_pow_left h1 (h n).ne_zero
    omega

theorem fermat_dvd_example (n : ℕ) : 2 ^ 2 ^ n + 1 ∣ (2 * (2 ^ 2 ^ n + 1) + 2) ^ 2 ^ n + 1 := by
  have hmod : 2 * (2 ^ 2 ^ n + 1) + 2 ≡ 2 [MOD 2 ^ 2 ^ n + 1] := by
    have : 2 * (2 ^ 2 ^ n + 1) ≡ 0 [MOD 2 ^ 2 ^ n + 1] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
    simpa using this.add_right 2
  have := (hmod.pow (2 ^ n)).add_right 1
  exact (this.dvd_iff (dvd_refl _)).mpr (dvd_refl _)

theorem prop_5_3_aux {α β : ℕ} (hα : 1 ≤ α) (hcop : Nat.Coprime (Nat.gcd α β) (α / Nat.gcd α β))
    {h : ℕ+ → ℕ+} :
    {n : ℕ+ | ¬ ((α * (n : ℕ) + β) ^ (h n : ℕ) + 1).Prime}.Infinite := by
  set g := Nat.gcd α β with hg
  set α' := α / g
  set β' := β / g
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hαg : α = g * α' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left α β)).symm
  have hβg : β = g * β' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right α β)).symm
  have hα'0 : 0 < α' := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hαg; omega
  have hcop' : Nat.Coprime β' α' := by
    have := Nat.coprime_div_gcd_div_gcd (m := α) (n := β) hg0
    exact this.symm
  set k := 1 + 2 * carmichael α'
  have hk3 : 3 ≤ k := by have := carmichael_pos hα'0; omega
  have hkodd : Odd k := ⟨carmichael α', by omega⟩

  let s : ℕ → ℕ := fun t => β' + α' * (t + 2)
  have hs2 : ∀ t, 2 ≤ s t := by
    intro t
    have : α' * (t + 2) ≥ 2 := by nlinarith
    show 2 ≤ β' + α' * (t + 2)
    exact le_trans this (Nat.le_add_left _ _)
  have hsβ : ∀ t, s t ≡ β' [MOD α'] := fun t => by
    simp only [s]
    have : α' * (t + 2) ≡ 0 [MOD α'] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
    simpa using (Nat.ModEq.refl β').add this
  have hscop : ∀ t, Nat.Coprime (s t) α' := fun t => by
    show Nat.gcd (s t) α' = 1
    rw [(hsβ t).gcd_eq]; exact hcop'
  have hcongr : ∀ t, g ^ (k - 1) * s t ^ k ≡ β' [MOD α'] := by
    intro t
    have h1 : g ^ (k - 1) ≡ 1 [MOD α'] := by
      have : k - 1 = carmichael α' * 2 := by omega
      rw [this, pow_mul]
      simpa using (pow_carmichael_modEq hcop).pow 2
    have h2 : s t ^ k ≡ s t [MOD α'] := by
      have : k = carmichael α' * 2 + 1 := by omega
      rw [this, pow_succ, pow_mul]
      simpa using ((pow_carmichael_modEq (hscop t)).pow 2).mul_right (s t)
    have h3 := h1.mul h2
    rw [one_mul] at h3
    exact h3.trans (hsβ t)
  have hge : ∀ t, α' + β' ≤ g ^ (k - 1) * s t ^ k := by
    intro t
    have h1 : s t ≤ s t ^ k := Nat.le_self_pow (by omega) _
    have h2 : s t ≤ g ^ (k - 1) * s t ^ k :=
      le_trans h1 (Nat.le_mul_of_pos_left _ (pow_pos hg0 _))
    have : α' + β' ≤ s t := by simp only [s]; nlinarith
    omega
  let nn : ℕ → ℕ := fun t => (g ^ (k - 1) * s t ^ k - β') / α'
  have hnn : ∀ t, α' * nn t + β' = g ^ (k - 1) * s t ^ k := by
    intro t
    have hd : α' ∣ g ^ (k - 1) * s t ^ k - β' :=
      (Nat.modEq_iff_dvd' (by have := hge t; omega)).mp (hcongr t).symm
    simp only [nn]
    rw [Nat.mul_div_cancel' hd]; have := hge t; omega
  have hnnpos : ∀ t, 0 < nn t := by
    intro t
    have h1 := hnn t; have h2 := hge t
    have h3 : α' ≤ α' * nn t := by omega
    exact Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at h3; omega
  have hbase : ∀ t, α * nn t + β = (g * s t) ^ k := by
    intro t
    rw [hαg, hβg, mul_assoc, ← mul_add, hnn t, mul_pow, ← mul_assoc, ← pow_succ']
    congr 2; omega
  let N : ℕ → ℕ+ := fun t => ⟨nn t, hnnpos t⟩
  have hmono : StrictMono nn := by
    intro t₁ t₂ ht
    have h1 : s t₁ < s t₂ := by simp only [s]; nlinarith
    have h2 : g ^ (k - 1) * s t₁ ^ k < g ^ (k - 1) * s t₂ ^ k :=
      Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h1 (by omega)) (pow_pos hg0 _)
    have e1 := hnn t₁; have e2 := hnn t₂
    by_contra hle; push Not at hle
    have : α' * nn t₂ ≤ α' * nn t₁ := Nat.mul_le_mul_left _ hle
    omega
  refine Set.infinite_of_injective_forall_mem (f := N) (fun a b hab => hmono.injective
    (congrArg PNat.val hab)) fun t hprime => ?_
  simp only [Set.mem_setOf_eq, N, PNat.mk_coe] at hprime
  rw [hbase t, ← pow_mul, mul_comm k, pow_mul] at hprime
  set B := (g * s t) ^ (h ⟨nn t, hnnpos t⟩ : ℕ)
  have hB2 : 2 ≤ B := by
    have : 2 ≤ g * s t := le_trans (hs2 t) (Nat.le_mul_of_pos_left _ hg0)
    exact le_trans this (Nat.le_self_pow (h _).ne_zero _)
  have hdvd : B + 1 ∣ B ^ k + 1 := by simpa using hkodd.nat_add_dvd_pow_add_pow B 1
  have hlt : B + 1 < B ^ k + 1 := by
    have : B < B ^ k :=
      calc B < B ^ 2 := by nlinarith
        _ ≤ B ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  rcases hprime.eq_one_or_self_of_dvd _ hdvd with h1 | h1 <;> omega

theorem prop_5_3 {α β : ℕ} (hα : 1 ≤ α) (hcop : Nat.Coprime (Nat.gcd α β) (α / Nat.gcd α β))
    {h : ℕ+ → ℕ+} (_hh : IsNatural h) (_hnc : ¬ ∃ c, ∀ n, h n = c) :
    {n : ℕ+ | ¬ ((α * (n : ℕ) + β) ^ (h n : ℕ) + 1).Prime}.Infinite :=
  prop_5_3_aux hα hcop

theorem m_composite_of_pow {n c k : ℕ} (hn : 1 ≤ n) (hk : Odd k) (hk3 : 3 ≤ k)
    (hc : 2 * n = c ^ k) : ¬ ((2 * n) ^ 2 ^ n + 1).Prime := by
  intro hprime
  rw [hc, ← pow_mul, mul_comm, pow_mul] at hprime
  set B := c ^ 2 ^ n
  have hc2 : 2 ≤ c := by
    by_contra h; push Not at h
    have : c ^ k ≤ 1 ^ k := Nat.pow_le_pow_left (by omega) k
    rw [one_pow] at this; omega
  have hB2 : 2 ≤ B := le_trans hc2 (Nat.le_self_pow (by positivity) _)
  have hdvd : B + 1 ∣ B ^ k + 1 := by simpa using hk.nat_add_dvd_pow_add_pow B 1
  have hlt : B + 1 < B ^ k + 1 := by
    have : B < B ^ k := by
      calc B < B ^ 2 := by nlinarith
        _ ≤ B ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  rcases hprime.eq_one_or_self_of_dvd _ hdvd with h1 | h1 <;> omega

theorem m_composite_cube (t : ℕ) (ht : 1 ≤ t) :
    ¬ ((2 * (4 * t ^ 3)) ^ 2 ^ (4 * t ^ 3) + 1).Prime :=
  m_composite_of_pow (c := 2 * t) (by have := Nat.one_le_pow 3 t ht; omega) ⟨1, rfl⟩ le_rfl
    (by ring)

theorem m_one_prime : ((2 * 1) ^ 2 ^ 1 + 1).Prime := by norm_num
theorem m_two_prime : ((2 * 2) ^ 2 ^ 2 + 1).Prime := by norm_num

theorem m_not_product {g k : ℕ+ → ℕ+} (hg : IsNatural g) (hk : IsNatural k)
    (hgc : ¬ ∃ c, ∀ n, g n = c) (hkc : ¬ ∃ c, ∀ n, k n = c)
    (hm : ∀ n : ℕ+, (g n : ℕ) * k n = (2 * (n : ℕ)) ^ 2 ^ (n : ℕ) + 1) : False := by
  have g12 : g 1 < g 2 := hg.strictMono_of_not_const hgc (by decide)
  have k12 : k 1 < k 2 := hk.strictMono_of_not_const hkc (by decide)
  have g2 : 2 ≤ (g 2 : ℕ) := by have : (g 1 : ℕ) < g 2 := g12; have := (g 1).pos; omega
  have k2 : 2 ≤ (k 2 : ℕ) := by have : (k 1 : ℕ) < k 2 := k12; have := (k 1).pos; omega
  have h2 := hm 2
  have hp : ((g 2 : ℕ) * k 2).Prime := by rw [h2]; exact m_two_prime
  rcases Nat.prime_mul_iff.mp hp with ⟨_, h⟩ | ⟨h, _⟩ <;> omega

theorem prop_5_3_not_applicable : ¬ Nat.Coprime (Nat.gcd 4 2) (4 / Nat.gcd 4 2) := by decide

theorem prop_5_5 {X Y : ℕ+ → ℕ+} (hX : IsNatural X) (hY : IsNatural Y) :
    IsNatFn (fun n => (Y n : ℕ) ^ ((X n : ℕ) + Y n) + X n) ∧
    ∀ n, ((X n : ℕ) + Y n).Prime →
      ((X n : ℕ) + Y n ∣ (Y n : ℕ) ^ ((X n : ℕ) + Y n) + X n) ∧
      (2 ≤ (Y n : ℕ) → (X n : ℕ) + Y n < (Y n : ℕ) ^ ((X n : ℕ) + Y n) + X n ∧
        ¬ ((Y n : ℕ) ^ ((X n : ℕ) + Y n) + X n).Prime) := by
  refine ⟨((IsNatFn.of_isNatural hY).pow ((IsNatFn.of_isNatural hX).add
    (IsNatFn.of_isNatural hY))).add (IsNatFn.of_isNatural hX), fun n hq => ?_⟩
  set q := (X n : ℕ) + Y n
  haveI : Fact q.Prime := ⟨hq⟩
  have hdvd : q ∣ (Y n : ℕ) ^ q + X n := by
    rw [← ZMod.natCast_eq_zero_iff]; push_cast
    rw [ZMod.pow_card]
    have : ((q : ℕ) : ZMod q) = 0 := ZMod.natCast_self q
    simp only [q] at this; push_cast at this; rw [add_comm]; exact this
  refine ⟨hdvd, fun hY2 => ?_⟩
  have hlt : q < (Y n : ℕ) ^ q + X n := by
    have h1 : q < 2 ^ q := Nat.lt_two_pow_self
    have h2 : 2 ^ q ≤ (Y n : ℕ) ^ q := Nat.pow_le_pow_left hY2 _
    omega
  refine ⟨hlt, fun hp => ?_⟩
  rcases hp.eq_one_or_self_of_dvd q hdvd with h | h
  · exact hq.ne_one h
  · omega

end SPrimes
