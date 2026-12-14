import SEANAT.Interface

/-!
# Spectra, sub-expressions, monotonicity (Section 14.1.2 of the paper)
-/

namespace SEANAT

noncomputable section

/-- `Sp(f)`: the points `r > 0` where some `g ≠ f` takes the value `f(r)`. -/
def Sp (f : NatFun) : Set ℝ := {r | 0 < r ∧ ∃ g : NatFun, g ≠ f ∧ value g r = value f r}

/-- The sub-expression relation `g < f` (Section 14.1.2): smallest reflexive transitive relation with
`g < g + u`, `g < g u`, `g < g^u`, `g < u^g` (`u ≠ 1`). -/
inductive SubExpr : NatFun → NatFun → Prop
  | refl (f : NatFun) : SubExpr f f
  | trans {a b c : NatFun} : SubExpr a b → SubExpr b c → SubExpr a c
  | add (g u : NatFun) : SubExpr g (g + u)
  | mul (g u : NatFun) : SubExpr g (g * u)
  | powBase (g u : NatFun) : SubExpr g (g ^ u)
  | powExp (g u : NatFun) (hu : u ≠ 1) : SubExpr g (u ^ g)

/-! ### Helper lemmas on real values -/

section Helpers

open Natfunbasis

theorem value_one' {r : ℝ} (hr : 0 < r) : value 1 r = 1 :=
  (value_of_ofExpr (e := .one) rfl hr).trans rfl

/-- Real values on `r > 0` determine a natural function. -/
theorem eq_of_value_eq {f g : NatFun} (h : ∀ r : ℝ, 0 < r → value f r = value g r) : f = g :=
  P_injective (eq_of_evalAt_eq (fun r hr ↦ by
    rw [← value_eq_evalAt f hr, ← value_eq_evalAt g hr, h r hr]))

theorem value_analytic (f : NatFun) :
    ∃ F : ℝ → ℝ, AnalyticOnNhd ℝ F (Set.Ioi 0) ∧ ∀ r, 0 < r → value f r = F r := by
  obtain ⟨F, hF, hFe⟩ := Wilkie.UnaryExpr.evalReal_isPositiveAnalytic (NormalForm.representative f)
  exact ⟨F, hF, fun r hr ↦ (value_rep f hr).trans (hFe ⟨r, hr⟩)⟩

/-- Real values on `r > 1` determine a natural function (identity theorem). -/
theorem eq_of_value_eq_gt_one {f g : NatFun} (h : ∀ r : ℝ, 1 < r → value f r = value g r) :
    f = g := by
  obtain ⟨F, hF, hFf⟩ := value_analytic f
  obtain ⟨G, hG, hGg⟩ := value_analytic g
  have hev : F =ᶠ[nhds 2] G := by
    filter_upwards [Ioi_mem_nhds (show (1:ℝ) < 2 by norm_num)] with r hr
    have hr' : (1:ℝ) < r := hr
    rw [← hFf r (by linarith), ← hGg r (by linarith), h r hr']
  have := hF.eqOn_of_preconnected_of_eventuallyEq hG isPreconnected_Ioi
    (show (2:ℝ) ∈ Set.Ioi 0 by norm_num) hev
  exact eq_of_value_eq fun r hr ↦ by rw [hFf r hr, hGg r hr, this hr]

theorem lt_two_rpow (y : ℝ) : y < (2:ℝ) ^ y := by
  rcases lt_or_ge y 0 with hy | hy
  · exact hy.trans (Real.rpow_pos_of_pos (by norm_num) _)
  · set n := ⌊y⌋₊
    have h1 : y < n + 1 := Nat.lt_floor_add_one y
    have h2 : (n:ℝ) + 1 ≤ (2:ℝ) ^ (n:ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast Nat.lt_two_pow_self
    have h3 : (2:ℝ) ^ (n:ℝ) ≤ (2:ℝ) ^ y :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le hy)
    linarith

def IsConstFun (f : NatFun) : Prop := ∃ c : ℕ, ∀ s, 0 < s → value f s = c

def Tri (f : NatFun) (r : ℝ) : Prop := IsConstFun f ∨ f = input ∨ r < value f r

theorem IsConstFun.one_le {f : NatFun} (h : IsConstFun f) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ s, 0 < s → value f s = c := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, ?_, hc⟩
  have := value_pos f (r := 1) one_pos
  rw [hc 1 one_pos] at this
  exact_mod_cast this

theorem Tri.one_le {f : NatFun} {r : ℝ} (hr : 1 < r) (h : Tri f r) : 1 ≤ value f r := by
  rcases h with h | rfl | h
  · obtain ⟨c, hc1, hc⟩ := h.one_le
    rw [hc r (by linarith)]; exact_mod_cast hc1
  · rw [value_input (by linarith)]; linarith
  · linarith

theorem Tri.le_of_not_const {f : NatFun} {r : ℝ} (hr : 1 < r) (h : Tri f r)
    (hc : ¬ IsConstFun f) : r ≤ value f r := by
  rcases h with h | rfl | h
  · exact absurd h hc
  · rw [value_input (by linarith)]
  · exact h.le

theorem Tri.eq_one {f : NatFun} {r : ℝ} (hr : 1 < r) (h : Tri f r) (h1 : value f r = 1) :
    f = 1 := by
  rcases h with h | rfl | h
  · obtain ⟨c, -, hc⟩ := h.one_le
    have : (c:ℝ) = 1 := by rw [← hc r (by linarith), h1]
    exact eq_of_value_eq fun s hs ↦ by rw [hc s hs, value_one' hs, this]
  · rw [value_input (by linarith)] at h1; linarith
  · linarith

theorem tri_one {r : ℝ} : Tri 1 r := Or.inl ⟨1, fun s hs ↦ by rw [value_one' hs]; simp⟩

theorem tri_add_left {a b : NatFun} {r : ℝ} (hr : 1 < r) (ha : Tri a r) (hna : ¬ IsConstFun a) :
    Tri (a + b) r := by
  right; right
  rw [value_add _ _ (by linarith)]
  have := ha.le_of_not_const hr hna
  have := value_pos b (show 0 < r by linarith)
  linarith

theorem tri_add {a b : NatFun} {r : ℝ} (hr : 1 < r) (ha : Tri a r) (hb : Tri b r) :
    Tri (a + b) r := by
  by_cases hna : IsConstFun a
  · by_cases hnb : IsConstFun b
    · obtain ⟨c, hc⟩ := hna; obtain ⟨d, hd⟩ := hnb
      exact Or.inl ⟨c + d, fun s hs ↦ by rw [value_add _ _ hs, hc s hs, hd s hs]; push_cast; ring⟩
    · rw [add_comm]; exact tri_add_left hr hb hnb
  · exact tri_add_left hr ha hna

theorem tri_mul_left {a b : NatFun} {r : ℝ} (hr : 1 < r) (ha : Tri a r) (hna : ¬ IsConstFun a)
    (hb : Tri b r) : Tri (a * b) r := by
  have h1 := hb.one_le hr
  rcases h1.lt_or_eq with h1 | h1
  · right; right
    rw [value_mul _ _ (by linarith)]
    have := ha.le_of_not_const hr hna
    nlinarith
  · rw [hb.eq_one hr h1.symm, mul_one]; exact ha

theorem tri_mul {a b : NatFun} {r : ℝ} (hr : 1 < r) (ha : Tri a r) (hb : Tri b r) :
    Tri (a * b) r := by
  by_cases hna : IsConstFun a
  · by_cases hnb : IsConstFun b
    · obtain ⟨c, hc⟩ := hna; obtain ⟨d, hd⟩ := hnb
      exact Or.inl ⟨c * d, fun s hs ↦ by rw [value_mul _ _ hs, hc s hs, hd s hs]; push_cast; ring⟩
    · rw [mul_comm]; exact tri_mul_left hr hb hnb ha
  · exact tri_mul_left hr ha hna hb

theorem tri_pow {a b : NatFun} {r : ℝ} (hr : 1 < r) (ha : Tri a r) (hb : Tri b r) :
    Tri (a ^ b) r := by
  have hr0 : 0 < r := by linarith
  by_cases hna : IsConstFun a
  · obtain ⟨c, hc1, hc⟩ := hna.one_le
    rcases hc1.lt_or_eq with hc1 | hc1
    · by_cases hnb : IsConstFun b
      · obtain ⟨d, hd⟩ := hnb
        exact Or.inl ⟨c ^ d, fun s hs ↦ by
          rw [value_pow _ _ hs, hc s hs, hd s hs, Real.rpow_natCast]; push_cast; ring⟩
      · right; right
        rw [value_pow _ _ hr0, hc r hr0]
        have h2 : (2:ℝ) ≤ c := by exact_mod_cast hc1
        have := hb.le_of_not_const hr hnb
        have := lt_two_rpow (value b r)
        have : (2:ℝ) ^ value b r ≤ (c:ℝ) ^ value b r :=
          Real.rpow_le_rpow (by norm_num) h2 (by linarith)
        linarith
    · exact Or.inl ⟨1, fun s hs ↦ by
        rw [value_pow _ _ hs, hc s hs, ← hc1]; simp⟩
  · have h1 := hb.one_le hr
    have ha1 := ha.le_of_not_const hr hna
    rcases h1.lt_or_eq with h1 | h1
    · right; right
      rw [value_pow _ _ hr0]
      have : value a r ^ (1:ℝ) < value a r ^ value b r :=
        Real.rpow_lt_rpow_of_exponent_lt (by linarith) h1
      rw [Real.rpow_one] at this
      linarith
    · have hb1 := hb.eq_one hr h1.symm
      have : a ^ b = a := by
        subst hb1
        exact eq_of_value_eq fun s hs ↦ by rw [value_pow _ _ hs, value_one' hs, Real.rpow_one]
      rw [this]; exact ha

theorem tri_ofExpr (e : UnaryExpr) {r : ℝ} (hr : 1 < r) : Tri (NaturalFunction.ofExpr e) r := by
  induction e with
  | one => exact tri_one
  | var x => exact Or.inr (Or.inl rfl)
  | add a b ha hb => rw [NaturalFunction.ofExpr_add]; exact tri_add hr ha hb
  | mul a b ha hb => rw [NaturalFunction.ofExpr_mul]; exact tri_mul hr ha hb
  | pow a b ha hb => rw [NaturalFunction.ofExpr_pow]; exact tri_pow hr ha hb

theorem tri (f : NatFun) {r : ℝ} (hr : 1 < r) : Tri f r := by
  rw [← NormalForm.ofExpr_representative f]; exact tri_ofExpr _ hr

/-- For `u ≠ 1` and `r > 1`: `u(r) ≥ min(2, r)`. -/
theorem le_value_of_ne_one {u : NatFun} (hu : u ≠ 1) {r : ℝ} (hr : 1 < r) :
    min 2 r ≤ value u r := by
  rcases tri u hr with h | rfl | h
  · obtain ⟨c, hc1, hc⟩ := h.one_le
    rcases hc1.lt_or_eq with hc1 | hc1
    · rw [hc r (by linarith)]
      have : (2:ℝ) ≤ c := by exact_mod_cast hc1
      exact (min_le_left _ _).trans this
    · exact absurd (eq_of_value_eq fun s hs ↦ by rw [hc s hs, value_one' hs, ← hc1]; simp) hu
  · rw [value_input (by linarith)]; exact min_le_right _ _
  · exact (min_le_right _ _).trans h.le

theorem one_lt_value_of_ne_one {u : NatFun} (hu : u ≠ 1) {r : ℝ} (hr : 1 < r) :
    1 < value u r := by
  have := le_value_of_ne_one hu hr
  have : 1 < min 2 r := lt_min (by norm_num) hr
  linarith

theorem two_le_value_of_ne_one {u : NatFun} (hu : u ≠ 1) : 2 ≤ value u 2 := by
  have := le_value_of_ne_one hu (show (1:ℝ) < 2 by norm_num)
  simpa using this

theorem input_ne_one : input ≠ 1 := by
  intro h
  have := congrArg (fun f : NatFun ↦ value f 2) h
  simp only [value_input (show (0:ℝ) < 2 by norm_num), value_one' (show (0:ℝ) < 2 by norm_num)] at this
  norm_num at this

theorem subExpr_eq_or_lt {g f : NatFun} (h : SubExpr g f) : g = f ∨ value g 2 < value f 2 := by
  have h2 : (0:ℝ) < 2 := by norm_num
  induction h with
  | refl f => exact Or.inl rfl
  | trans _ _ ih1 ih2 =>
    rcases ih1 with rfl | h1
    · exact ih2
    · rcases ih2 with rfl | h2
      · exact Or.inr h1
      · exact Or.inr (h1.trans h2)
  | add g u =>
    right; rw [value_add _ _ h2]; linarith [value_pos u h2]
  | mul g u =>
    by_cases hu : u = 1
    · left; rw [hu, mul_one]
    · right; rw [value_mul _ _ h2]
      have := two_le_value_of_ne_one hu
      have := value_pos g h2
      nlinarith
  | powBase g u =>
    by_cases hu : u = 1
    · left; subst hu
      exact eq_of_value_eq fun s hs ↦ by rw [value_pow _ _ hs, value_one' hs, Real.rpow_one]
    by_cases hg : g = 1
    · left; subst hg
      exact eq_of_value_eq fun s hs ↦ by rw [value_pow _ _ hs, value_one' hs, Real.one_rpow]
    · right; rw [value_pow _ _ h2]
      have hu2 := two_le_value_of_ne_one hu
      have hg2 := two_le_value_of_ne_one hg
      have : value g 2 ^ (1:ℝ) < value g 2 ^ value u 2 :=
        Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by linarith)
      rwa [Real.rpow_one] at this
  | powExp g u hu =>
    right; rw [value_pow _ _ h2]
    have hu2 := two_le_value_of_ne_one hu
    have := lt_two_rpow (value g 2)
    have : (2:ℝ) ^ value g 2 ≤ value u 2 ^ value g 2 :=
      Real.rpow_le_rpow (by norm_num) hu2 (value_pos g h2).le
    linarith

end Helpers

/-- (0.6b) antisymmetry. -/
theorem SubExpr.antisymm {f g : NatFun} (h₁ : SubExpr f g) (h₂ : SubExpr g f) : f = g := by
  rcases subExpr_eq_or_lt h₁ with h | h
  · exact h
  · rcases subExpr_eq_or_lt h₂ with h' | h'
    · exact h'.symm
    · exact absurd (h.trans h') (lt_irrefl _)

/-- Spectra grow along sub-expressions. -/
theorem Sp_mono {g f : NatFun} (h : SubExpr g f) : Sp g ⊆ Sp f := by
  induction h with
  | refl f => exact le_rfl
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | add g u =>
    rintro r ⟨hr, k, hk, hv⟩
    refine ⟨hr, k + u, fun he ↦ hk (eq_of_value_eq fun s hs ↦ ?_), ?_⟩
    · have := congrArg (fun f : NatFun ↦ value f s) he
      simp only [value_add _ _ hs] at this
      linarith
    · rw [value_add _ _ hr, value_add _ _ hr, hv]
  | mul g u =>
    rintro r ⟨hr, k, hk, hv⟩
    refine ⟨hr, k * u, fun he ↦ hk (eq_of_value_eq fun s hs ↦ ?_), ?_⟩
    · have := congrArg (fun f : NatFun ↦ value f s) he
      simp only [value_mul _ _ hs] at this
      exact mul_right_cancel₀ (value_pos u hs).ne' this
    · rw [value_mul _ _ hr, value_mul _ _ hr, hv]
  | powBase g u =>
    rintro r ⟨hr, k, hk, hv⟩
    refine ⟨hr, k ^ u, fun he ↦ hk (eq_of_value_eq fun s hs ↦ ?_), ?_⟩
    · have := congrArg (fun f : NatFun ↦ value f s) he
      simp only [value_pow _ _ hs] at this
      exact (Real.rpow_left_inj (value_pos k hs).le (value_pos g hs).le
        (value_pos u hs).ne').1 this
    · rw [value_pow _ _ hr, value_pow _ _ hr, hv]
  | powExp g u hu =>
    rintro r ⟨hr, k, hk, hv⟩
    refine ⟨hr, u ^ k, fun he ↦ hk (eq_of_value_eq_gt_one fun s hs ↦ ?_), ?_⟩
    · have hs0 : 0 < s := by linarith
      have := congrArg (fun f : NatFun ↦ value f s) he
      simp only [value_pow _ _ hs0] at this
      exact (Real.rpow_right_inj (value_pos u hs0) (one_lt_value_of_ne_one hu hs).ne').1 this
    · rw [value_pow _ _ hr, value_pow _ _ hr, hv]

/-- For `r > 1`, a natural function is constant, or `x`, or `> r`. -/
theorem value_trichotomy (f : NatFun) {r : ℝ} (hr : 1 < r) :
    (∃ c : ℕ, ∀ s, 0 < s → value f s = c) ∨ f = input ∨ r < value f r := tri f hr

/-- The tower of exponentials `T_l(g)`: `T_0(g) = g`, `T_(l+1)(g) = x^(T_l(g))`. -/
def towerOn (g : NatFun) : ℕ → NatFun
  | 0 => g
  | l + 1 => input ^ towerOn g l

theorem subExpr_towerOn (g : NatFun) {i j : ℕ} (hij : i ≤ j) :
    SubExpr (towerOn g i) (towerOn g j) := by
  induction j, hij using Nat.le_induction with
  | base => exact SubExpr.refl _
  | succ j _ ih => exact ih.trans (SubExpr.powExp _ _ input_ne_one)

/-- Chain lemma (no SC). -/
theorem chain (hstep : ∀ G : NatFun, Sp G ≠ Sp (input ^ G)) (g : NatFun) {i j : ℕ} (hij : i < j) :
    Sp (towerOn g i) ≠ Sp (towerOn g j) := by
  intro heq
  have h1 : Sp (towerOn g i) ⊆ Sp (towerOn g (i + 1)) :=
    Sp_mono (subExpr_towerOn g (Nat.le_succ i))
  have h2 : Sp (towerOn g (i + 1)) ⊆ Sp (towerOn g j) := Sp_mono (subExpr_towerOn g hij)
  apply hstep (towerOn g i)
  exact h1.antisymm (heq ▸ h2)

end

end SEANAT
