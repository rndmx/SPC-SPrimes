import SEANAT.TheoremEMain
import SEANAT.PureCase

/-!
# The main theorem: under Schanuel's conjecture, different natural functions have different spectra
(Theorem 14.1 of the paper, Section 14.7)
-/

namespace SEANAT

noncomputable section

section MainHelpers

open Natfunbasis

/-- Values at positive integers are positive integers. -/
theorem value_nat_aux (e : UnaryExpr) (m : ℕ) (hm : 0 < m) :
    ∃ n : ℕ, 1 ≤ n ∧ value (NaturalFunction.ofExpr e) m = n := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  induction e with
  | one => exact ⟨1, le_rfl, by show value 1 m = _; rw [value_one' hm']; simp⟩
  | var x => exact ⟨m, hm, value_input hm'⟩
  | add a b ha hb =>
    obtain ⟨na, ha1, ha⟩ := ha; obtain ⟨nb, hb1, hb⟩ := hb
    refine ⟨na + nb, by omega, ?_⟩
    rw [NaturalFunction.ofExpr_add, value_add _ _ hm', ha, hb]; push_cast; ring
  | mul a b ha hb =>
    obtain ⟨na, ha1, ha⟩ := ha; obtain ⟨nb, hb1, hb⟩ := hb
    refine ⟨na * nb, Nat.one_le_iff_ne_zero.mpr (by positivity), ?_⟩
    rw [NaturalFunction.ofExpr_mul, value_mul _ _ hm', ha, hb]; push_cast; ring
  | pow a b ha hb =>
    obtain ⟨na, ha1, ha⟩ := ha; obtain ⟨nb, hb1, hb⟩ := hb
    refine ⟨na ^ nb, Nat.one_le_pow _ _ ha1, ?_⟩
    rw [NaturalFunction.ofExpr_pow, value_pow _ _ hm', ha, hb, Real.rpow_natCast]; push_cast; ring

theorem value_nat (f : NatFun) (m : ℕ) (hm : 0 < m) : ∃ n : ℕ, 1 ≤ n ∧ value f m = n := by
  rw [← NormalForm.ofExpr_representative f]; exact value_nat_aux _ m hm

theorem one_le_value_two (f : NatFun) : 1 ≤ value f 2 := by
  obtain ⟨n, hn, h⟩ := value_nat f 2 (by norm_num)
  have h' : value f 2 = n := by simpa using h
  rw [h']; exact_mod_cast hn

theorem one_le_value_one (f : NatFun) : 1 ≤ value f 1 := by
  obtain ⟨n, hn, h⟩ := value_nat f 1 (by norm_num)
  have h' : value f 1 = n := by simpa using h
  rw [h']; exact_mod_cast hn

theorem xpow_inj {a b : NatFun} (h : input ^ a = input ^ b) : a = b :=
  eq_of_value_eq_gt_one fun s hs ↦ by
    have hs0 : (0:ℝ) < s := by linarith
    have := congrArg (fun f : NatFun ↦ value f s) h
    simp only [value_pow _ _ hs0, value_input hs0] at this
    exact (Real.rpow_right_inj hs0 hs.ne').1 this

theorem xpow_mul_xpow (a b : NatFun) : input ^ a * input ^ b = input ^ (a + b) :=
  eq_of_value_eq fun s hs ↦ by
    rw [value_mul _ _ hs, value_pow _ _ hs, value_pow _ _ hs, value_pow _ _ hs, value_add _ _ hs,
      value_input hs, Real.rpow_add hs]

theorem xpow_pow (a b : NatFun) : (input ^ a) ^ b = input ^ (a * b) :=
  eq_of_value_eq fun s hs ↦ by
    rw [value_pow _ _ hs, value_pow _ _ hs, value_pow _ _ hs, value_mul _ _ hs,
      value_input hs, Real.rpow_mul hs.le]

theorem one_pow' (b : NatFun) : (1 : NatFun) ^ b = 1 :=
  eq_of_value_eq fun s hs ↦ by rw [value_pow _ _ hs, value_one' hs, Real.one_rpow]

theorem value_xpow_one (b : NatFun) : value (input ^ b) 1 = 1 := by
  rw [value_pow _ _ one_pos, value_input one_pos, Real.one_rpow]

theorem xpow_ne_one (c : NatFun) : input ^ c ≠ 1 := by
  intro h
  have := congrArg (fun f : NatFun ↦ value f 2) h
  simp only [value_pow _ _ (show (0:ℝ) < 2 by norm_num), value_input (show (0:ℝ) < 2 by norm_num),
    value_one' (show (0:ℝ) < 2 by norm_num)] at this
  have := Real.one_lt_rpow (show (1:ℝ) < 2 by norm_num) (by linarith [one_le_value_two c] :
    0 < value c 2)
  linarith

theorem nat_mul_eq_one {f g : NatFun} (h : value f 1 * value g 1 = 1) :
    value f 1 = 1 ∧ value g 1 = 1 := by
  obtain ⟨n, hn, hf⟩ := value_nat f 1 (by norm_num)
  obtain ⟨m, hm, hg⟩ := value_nat g 1 (by norm_num)
  simp only [Nat.cast_one] at hf hg
  rw [hf, hg] at h ⊢
  have : n * m = 1 := by exact_mod_cast h
  obtain ⟨rfl, rfl⟩ := mul_eq_one.mp this
  simp

theorem nat_pow_eq_one {f g : NatFun} (h : value f 1 ^ value g 1 = 1) : value f 1 = 1 := by
  obtain ⟨n, hn, hf⟩ := value_nat f 1 (by norm_num)
  obtain ⟨m, hm, hg⟩ := value_nat g 1 (by norm_num)
  simp only [Nat.cast_one] at hf hg
  rw [hf, hg, Real.rpow_natCast] at h
  rw [hf]
  have : n ^ m = 1 := by exact_mod_cast h
  have := (pow_eq_one_iff.mp this).resolve_right (by omega)
  simp [this]

/-- A natural function with value `1` at `1` is `1` or `x^b`. -/
theorem value_one_aux (e : UnaryExpr) (h : value (NaturalFunction.ofExpr e) 1 = 1) :
    NaturalFunction.ofExpr e = 1 ∨ ∃ b : NatFun, NaturalFunction.ofExpr e = input ^ b := by
  induction e with
  | one => exact Or.inl rfl
  | var x =>
    right; refine ⟨1, eq_of_value_eq fun s hs ↦ ?_⟩
    show value input s = value (input ^ (1 : NatFun)) s
    rw [value_pow _ _ hs, value_one' hs, Real.rpow_one]
  | add a b ha hb =>
    exfalso
    rw [NaturalFunction.ofExpr_add, value_add _ _ one_pos] at h
    linarith [one_le_value_one (NaturalFunction.ofExpr a), one_le_value_one (NaturalFunction.ofExpr b)]
  | mul a b ha hb =>
    rw [NaturalFunction.ofExpr_mul] at h ⊢
    rw [value_mul _ _ one_pos] at h
    obtain ⟨h1, h2⟩ := nat_mul_eq_one h
    rcases ha h1 with ha | ⟨c, hc⟩
    · rw [ha, one_mul]; exact hb h2
    · rcases hb h2 with hb | ⟨d, hd⟩
      · rw [hb, mul_one, hc]; exact Or.inr ⟨c, rfl⟩
      · rw [hc, hd, xpow_mul_xpow]; exact Or.inr ⟨_, rfl⟩
  | pow a b ha hb =>
    rw [NaturalFunction.ofExpr_pow] at h ⊢
    rw [value_pow _ _ one_pos] at h
    rcases ha (nat_pow_eq_one h) with ha | ⟨c, hc⟩
    · rw [ha, one_pow']; exact Or.inl rfl
    · rw [hc, xpow_pow]; exact Or.inr ⟨_, rfl⟩

theorem value_one_eq_one {f : NatFun} (h : value f 1 = 1) :
    f = 1 ∨ ∃ b : NatFun, f = input ^ b := by
  rw [← NormalForm.ofExpr_representative f] at h ⊢; exact value_one_aux _ h

theorem subExpr_one {g : NatFun} (h : SubExpr g 1) : g = 1 := by
  rcases subExpr_eq_or_lt h with h | h
  · exact h
  · rw [value_one' (by norm_num)] at h; linarith [one_le_value_two g]

/-- Sub-expressions of `x^b`. -/
theorem subExpr_xpow {g h : NatFun} (hgh : SubExpr g h) : ∀ b : NatFun, h = input ^ b →
    (2 ≤ value g 1 → SubExpr g b) ∧ (∀ c : NatFun, g = input ^ c → SubExpr c b) := by
  induction hgh with
  | refl f =>
    intro b hb
    refine ⟨fun h2 ↦ ?_, fun c hc ↦ ?_⟩
    · rw [hb, value_xpow_one] at h2; norm_num at h2
    · rw [xpow_inj (hc.symm.trans hb)]; exact SubExpr.refl _
  | @trans g m h hgm hmh ih1 ih2 =>
    intro b hb
    obtain ⟨n, hn, hmv⟩ := value_nat m 1 (by norm_num)
    simp only [Nat.cast_one] at hmv
    rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | hn2
    · rcases value_one_eq_one (by simpa using hmv) with hm1 | ⟨c', hc'⟩
      · subst hm1
        have hg1 := subExpr_one hgm
        subst hg1
        refine ⟨fun h2 ↦ ?_, fun c hc ↦ absurd hc.symm (xpow_ne_one c)⟩
        rw [value_one' one_pos] at h2; norm_num at h2
      · have hcb := (ih2 b hb).2 c' hc'
        refine ⟨fun h2 ↦ ((ih1 c' hc').1 h2).trans hcb, fun c hc ↦ ((ih1 c' hc').2 c hc).trans hcb⟩
    · have h2m : 2 ≤ value m 1 := by rw [hmv]; exact_mod_cast hn2
      have hmb := (ih2 b hb).1 h2m
      refine ⟨fun _ ↦ hgm.trans hmb, fun c hc ↦ ?_⟩
      have : SubExpr c g := hc ▸ SubExpr.powExp c input input_ne_one
      exact (this.trans hgm).trans hmb
  | add g u =>
    intro b hb
    exfalso
    have := congrArg (fun f : NatFun ↦ value f 1) hb
    simp only [value_add _ _ one_pos, value_xpow_one] at this
    linarith [one_le_value_one g, one_le_value_one u]
  | mul g u =>
    intro b hb
    have := congrArg (fun f : NatFun ↦ value f 1) hb
    simp only [value_mul _ _ one_pos, value_xpow_one] at this
    obtain ⟨h1, h2⟩ := nat_mul_eq_one this
    refine ⟨fun h ↦ by rw [h1] at h; norm_num at h, fun c hc ↦ ?_⟩
    rcases value_one_eq_one h2 with hu | ⟨d, hd⟩
    · rw [hu, mul_one, hc] at hb
      rw [xpow_inj hb]; exact SubExpr.refl _
    · rw [hc, hd, xpow_mul_xpow] at hb
      rw [← xpow_inj hb]; exact SubExpr.add c d
  | powBase g u =>
    intro b hb
    have := congrArg (fun f : NatFun ↦ value f 1) hb
    simp only [value_xpow_one] at this
    rw [value_pow _ _ one_pos] at this
    have h1 := nat_pow_eq_one this
    refine ⟨fun h ↦ by rw [h1] at h; norm_num at h, fun c hc ↦ ?_⟩
    rw [hc, xpow_pow] at hb
    rw [← xpow_inj hb]; exact SubExpr.mul c u
  | powExp g u hu =>
    intro b hb
    have := congrArg (fun f : NatFun ↦ value f 1) hb
    simp only [value_xpow_one] at this
    rw [value_pow _ _ one_pos] at this
    have h1 := nat_pow_eq_one this
    rcases value_one_eq_one h1 with hu1 | ⟨d, hd⟩
    · exact absurd hu1 hu
    rw [hd, xpow_pow] at hb
    have hb' := xpow_inj hb
    subst hb'
    have hg : SubExpr g (d * g) := mul_comm g d ▸ SubExpr.mul g d
    refine ⟨fun _ ↦ hg, fun c hc ↦ ?_⟩
    have : SubExpr c g := hc ▸ SubExpr.powExp c input input_ne_one
    exact this.trans hg

theorem subExpr_towerOn_of {g a : NatFun} (hg : 2 ≤ value g 1) :
    ∀ i, SubExpr g (towerOn a i) → SubExpr g a
  | 0, h => h
  | i + 1, h => subExpr_towerOn_of hg i ((subExpr_xpow h (towerOn a i) rfl).1 hg)

theorem decomp_aux : ∀ n : ℕ, ∀ f : NatFun, value f 2 = n →
    ∃ a i, (2 ≤ value a 1 ∨ a = 1) ∧ f = towerOn a i := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro f hf
    obtain ⟨m, hm, hfm⟩ := value_nat f 1 (by norm_num)
    simp only [Nat.cast_one] at hfm
    rcases (show m = 1 ∨ 2 ≤ m by omega) with rfl | hm2
    · rcases value_one_eq_one (by simpa using hfm) with h1 | ⟨b, hb⟩
      · exact ⟨1, 0, Or.inr rfl, h1⟩
      · obtain ⟨k, -, hk⟩ := value_nat b 2 (by norm_num)
        have hk' : value b 2 = k := by simpa using hk
        have hlt : k < n := by
          have h2 : value f 2 = 2 ^ value b 2 := by
            rw [hb, value_pow _ _ (by norm_num), value_input (by norm_num)]
          have := lt_two_rpow (value b 2)
          rw [← h2, hf, hk'] at this
          exact_mod_cast this
        obtain ⟨a, i, ha, hbi⟩ := ih k hlt b hk'
        exact ⟨a, i + 1, ha, by rw [hb, hbi]; rfl⟩
    · exact ⟨f, 0, Or.inl (by rw [hfm]; exact_mod_cast hm2), rfl⟩

/-- Every natural function is `T_i(a)` with `a(1) ≥ 2` or `a = 1`. -/
theorem decomp (f : NatFun) : ∃ a i, (2 ≤ value a 1 ∨ a = 1) ∧ f = towerOn a i := by
  obtain ⟨n, -, hn⟩ := value_nat f 2 (by norm_num)
  exact decomp_aux n f (by simpa using hn)

end MainHelpers

/-- Constant `G`: `Sp(c) ⊆ (0, c]`-type size argument (no SC). -/
theorem constCase {G : NatFun} (hG : ∃ c : ℕ, ∀ s, 0 < s → value G s = c) :
    Sp G ≠ Sp (input ^ G) := by
  obtain ⟨c, hc⟩ := hG
  have hc1 : (1:ℝ) ≤ c := by rw [← hc 1 one_pos]; exact one_le_value_one G
  set r : ℝ := c + 1 with hr
  have hr0 : 0 < r := by linarith
  have hr1 : 1 < r := by linarith
  intro hsp
  have hmem : r ∈ Sp (input ^ G) := by
    refine ⟨hr0, (G + 1) ^ G, fun he ↦ ?_, ?_⟩
    · have := congrArg (fun f : NatFun ↦ value f 1) he
      simp only [value_pow _ _ one_pos, value_add _ _ one_pos, value_one' one_pos,
        value_input one_pos, Real.one_rpow, hc 1 one_pos] at this
      have := Real.one_lt_rpow (show (1:ℝ) < c + 1 by linarith) (by linarith : (0:ℝ) < c)
      linarith
    · rw [value_pow _ _ hr0, value_pow _ _ hr0, value_add _ _ hr0, value_one' hr0,
        value_input hr0, hc r hr0]
  rw [← hsp] at hmem
  obtain ⟨-, g, hg, hv⟩ := hmem
  rw [hc r hr0] at hv
  rcases value_trichotomy g hr1 with ⟨d, hd⟩ | rfl | hlt
  · apply hg
    have hdc : (d:ℝ) = c := by rw [← hd r hr0, hv]
    exact eq_of_value_eq fun s hs ↦ by rw [hd s hs, hc s hs, hdc]
  · rw [value_input hr0] at hv; linarith
  · linarith

/-- `Sp(G) ≠ Sp(x^G)` for every `G`. -/
theorem step (hSC : SchanuelConjecture) (G : NatFun) : Sp G ≠ Sp (input ^ G) := by
  by_cases hc : ∃ c : ℕ, ∀ s, 0 < s → value G s = c
  · exact constCase hc
  · by_cases hp : IsPure G
    · exact pureCase hSC hp hc
    · exact theoremG hSC hp

/-- Reduction (Section 14.7, with Theorem E'): to `Sp(G) ≠ Sp(x^G)`. -/
theorem cor2 (hSC : SchanuelConjecture) (hstep : ∀ G : NatFun, Sp G ≠ Sp (input ^ G))
    {f f' : NatFun} (h : f ≠ f') : Sp f ≠ Sp f' := by
  intro heq
  -- By Theorem E', equal spectra have the same sub-expressions g with g(1) ≥ 2.
  have key : ∀ {F F' : NatFun}, Sp F = Sp F' → ∀ g, 2 ≤ value g 1 → SubExpr g F' → SubExpr g F := by
    intro F F' hFF g hg hgF
    by_contra hn
    exact theoremE hSC hg hn ((Sp_mono hgF).trans hFF.symm.subset)
  obtain ⟨a, i, ha, rfl⟩ := decomp f
  obtain ⟨b, j, hb, rfl⟩ := decomp f'
  have hS : ∀ {a b : NatFun} {i j : ℕ}, Sp (towerOn a i) = Sp (towerOn b j) →
      ∀ g, 2 ≤ value g 1 → SubExpr g a → SubExpr g b := by
    intro a b i j hab g hg hga
    exact subExpr_towerOn_of hg j
      (key hab.symm g hg (hga.trans (subExpr_towerOn a (Nat.zero_le i))))
  have hab : a = b := by
    rcases ha with ha | rfl
    · have h1 := hS heq a ha (SubExpr.refl a)
      rcases hb with hb | rfl
      · exact SubExpr.antisymm h1 (hS heq.symm b hb (SubExpr.refl b))
      · have := subExpr_one h1
        subst this
        rw [value_one' one_pos] at ha
    · rcases hb with hb | rfl
      · have := subExpr_one (hS heq.symm b hb (SubExpr.refl b))
        subst this
        rw [value_one' one_pos] at hb
      · rfl
  subst hab
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact chain hstep a hij heq
  · exact h rfl
  · exact chain hstep a hij heq.symm

/-- **Main theorem.** Under Schanuel's conjecture, two different natural functions have different spectra. -/
theorem spectrum_injective (hSC : SchanuelConjecture) {f f' : NatFun} (h : f ≠ f') : Sp f ≠ Sp f' :=
  cor2 hSC (step hSC) h

end

end SEANAT
