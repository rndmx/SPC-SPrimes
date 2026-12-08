import SPrimes.AroundProblemBoxData

/-!
# The set `𝓑` of Section 13 ("A computation") is the list `boxPolys`

`boxSetB` is the set `𝓑` of the paper: polynomials `Q ∈ ℤ[y]` of degree `1`, `2` or `3` with
coefficients in `{-3,…,3}`, positive leading coefficient, content `1`, irreducible in `ℚ[y]`,
`Q ≠ y`, and `Q(t) > 0` for every real `t ≥ 1`.

`boxSetB_eq` : `𝓑 = {polyOfList l | l ∈ boxPolys}`, and `boxSetB_ncard` : `|𝓑| = 555`.
Each of the `1197` coefficient lists of the box is decided by a kernel-checked certificate:
* members: no rational root (rational root theorem: numerator and denominator in `{-3,…,3}`),
  and positivity on `[1, ∞)` by a Pólya certificate (`(1+x)^k Q(1+x)` has non-negative
  coefficients and positive constant term, `k ≤ 11`);
* non-members: content `> 1`, or `Q = y`, or a rational root with degree `≥ 2`, or
  `Q(1) ≤ 0`, or `Q(2) ≤ 0`.
`box_main_B` is `box_main` quantified over `𝓑`.
-/

namespace SPrimes

open Polynomial

/-- The set `𝓑` of Section 13. -/
def boxSetB : Set ℤ[X] :=
  {Q | 1 ≤ Q.natDegree ∧ Q.natDegree ≤ 3 ∧ (∀ i, -3 ≤ Q.coeff i ∧ Q.coeff i ≤ 3) ∧
    0 < Q.leadingCoeff ∧ Q.content = 1 ∧ Irreducible (Q.map (Int.castRingHom ℚ)) ∧ Q ≠ X ∧
    ∀ t : ℝ, 1 ≤ t → 0 < aeval t Q}

/-! ### Coefficients, degree, content of `polyOfList` -/

lemma coeff_polyOfList (l : List ℤ) (i : ℕ) : (polyOfList l).coeff i = l.getD i 0 := by
  induction l generalizing i with
  | nil => simp [polyOfList]
  | cons a l ih =>
    cases i with
    | zero => simp [polyOfList]
    | succ i => rw [polyOfList, coeff_add, coeff_C, coeff_X_mul, ih]; simp

lemma getD_zero_or_mem (l : List ℤ) (i : ℕ) : l.getD i 0 = 0 ∨ l.getD i 0 ∈ l := by
  by_cases h : i < l.length
  · right; simp [h, List.getElem_mem]
  · left; simp [h]

lemma natDegree_polyOfList {l : List ℤ} {n : ℕ} (hl : l.length = n + 1) (hlast : l.getD n 0 ≠ 0) :
    (polyOfList l).natDegree = n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [coeff_polyOfList]
    have : n < i := by exact_mod_cast hi
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show l.length ≤ i by omega),
      Option.getD_none]
  · rwa [coeff_polyOfList]

/-- The gcd of a list of integers. -/
def listGcd (l : List ℤ) : ℕ := l.foldr (fun a g => Int.gcd a g) 0

lemma listGcd_dvd (l : List ℤ) : ∀ a ∈ l, (listGcd l : ℤ) ∣ a := by
  induction l with
  | nil => simp
  | cons b l ih =>
    intro a ha
    simp only [listGcd, List.foldr_cons] at *
    rcases List.mem_cons.mp ha with rfl | ha
    · exact Int.gcd_dvd_left _ _
    · exact (Int.gcd_dvd_right _ _).trans (ih a ha)

lemma dvd_listGcd {d : ℤ} (l : List ℤ) (h : ∀ a ∈ l, d ∣ a) : d ∣ (listGcd l : ℤ) := by
  induction l with
  | nil => simp [listGcd]
  | cons b l ih =>
    simp only [listGcd, List.foldr_cons] at *
    exact Int.dvd_coe_gcd (h b (by simp)) (ih fun a ha => h a (by simp [ha]))

lemma content_polyOfList_eq_one {l : List ℤ} (h : listGcd l = 1) : (polyOfList l).content = 1 := by
  have hd : (polyOfList l).content ∣ (listGcd l : ℤ) := dvd_listGcd l fun a ha => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    have := content_dvd_coeff (p := polyOfList l) i
    rwa [coeff_polyOfList, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      Option.getD_some] at this
  rw [h, Nat.cast_one] at hd
  rw [← normalize_content]
  exact normalize_eq_one.mpr (isUnit_of_dvd_one hd)

lemma content_polyOfList_ne_one {l : List ℤ} (h : listGcd l ≠ 1) : (polyOfList l).content ≠ 1 := by
  intro hc
  have : (listGcd l : ℤ) ∣ (polyOfList l).content := by
    rw [dvd_content_iff_C_dvd, C_dvd_iff_dvd_coeff]
    intro i
    rw [coeff_polyOfList]
    rcases getD_zero_or_mem l i with h0 | hm
    · rw [h0]; exact dvd_zero _
    · exact listGcd_dvd l _ hm
  rw [hc] at this
  have h1 := Int.eq_one_of_dvd_one (Int.natCast_nonneg _) this
  exact h (by exact_mod_cast h1)

/-! ### Evaluation -/

/-- Horner evaluation of a coefficient list in a commutative ring. -/
def evalK {K : Type*} [CommRing K] : List ℤ → K → K
  | [], _ => 0
  | a :: l, x => (a : K) + x * evalK l x

lemma aeval_polyOfList {K : Type*} [CommRing K] (l : List ℤ) (x : K) :
    aeval x (polyOfList l) = evalK l x := by
  induction l with
  | nil => simp [polyOfList, evalK]
  | cons a l ih => simp [polyOfList, evalK, ih]

lemma evalK_intCast {K : Type*} [CommRing K] (l : List ℤ) (k : ℤ) :
    evalK l (k : K) = ((hornerZ l k : ℤ) : K) := by
  induction l with
  | nil => simp [evalK, hornerZ]
  | cons a l ih => simp [evalK, hornerZ, ih]

/-! ### Pólya certificates for positivity on `[1, ∞)` -/

def addL : List ℤ → List ℤ → List ℤ
  | [], m => m
  | a :: l, [] => a :: l
  | a :: l, b :: m => (a + b) :: addL l m

lemma evalK_addL {K : Type*} [CommRing K] (l m : List ℤ) (x : K) :
    evalK (addL l m) x = evalK l x + evalK m x := by
  induction l generalizing m with
  | nil => simp [addL, evalK]
  | cons a l ih =>
    cases m with
    | nil => simp [addL, evalK]
    | cons b m => simp [addL, evalK, ih]; ring

/-- Multiplication by `1 + x`. -/
def mul1 (l : List ℤ) : List ℤ := addL l (0 :: l)

lemma evalK_mul1 {K : Type*} [CommRing K] (l : List ℤ) (x : K) :
    evalK (mul1 l) x = (1 + x) * evalK l x := by
  simp [mul1, evalK_addL, evalK]; ring

/-- Taylor shift `Q(y) ↦ Q(1 + x)`. -/
def shiftL : List ℤ → List ℤ
  | [] => []
  | a :: l => addL [a] (mul1 (shiftL l))

lemma evalK_shiftL {K : Type*} [CommRing K] (l : List ℤ) (x : K) :
    evalK (shiftL l) x = evalK l (1 + x) := by
  induction l with
  | nil => simp [shiftL, evalK]
  | cons a l ih => simp [shiftL, evalK_addL, evalK_mul1, ih, evalK]

lemma evalK_iterate_mul1 {K : Type*} [CommRing K] (k : ℕ) (l : List ℤ) (x : K) :
    evalK (mul1^[k] l) x = (1 + x) ^ k * evalK l x := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', evalK_mul1, ih]; ring

lemma evalK_nonneg (l : List ℤ) (hl : ∀ a ∈ l, 0 ≤ a) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ evalK l x := by
  induction l with
  | nil => simp [evalK]
  | cons a l ih =>
    simp only [evalK]
    have ha : (0 : ℝ) ≤ a := by exact_mod_cast hl a (by simp)
    have := ih fun b hb => hl b (by simp [hb])
    positivity

def posHead : List ℤ → Bool
  | [] => false
  | a :: l => decide (0 < a) && l.all fun c => decide (0 ≤ c)

lemma evalK_pos_of_posHead {l : List ℤ} (h : posHead l = true) {x : ℝ} (hx : 0 ≤ x) :
    0 < evalK l x := by
  cases l with
  | nil => simp [posHead] at h
  | cons a l =>
    simp only [posHead, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    simp only [evalK]
    have ha : (0 : ℝ) < a := by exact_mod_cast h.1
    have := evalK_nonneg l (fun c hc => h.2 c hc) hx
    positivity

/-- Pólya certificate: `(1+x)^k Q(1+x)` has non-negative coefficients and positive constant
term for some `k < 12`. -/
def polyaOK (l : List ℤ) : Bool := (List.range 12).any fun k => posHead (mul1^[k] (shiftL l))

lemma polyaOK_sound {l : List ℤ} (h : polyaOK l = true) {t : ℝ} (ht : 1 ≤ t) : 0 < evalK l t := by
  simp only [polyaOK, List.any_eq_true] at h
  obtain ⟨k, -, hk⟩ := h
  have := evalK_pos_of_posHead hk (x := t - 1) (by linarith)
  rw [evalK_iterate_mul1, evalK_shiftL, show 1 + (t - 1) = t by ring] at this
  exact pos_of_mul_pos_right this (by positivity)

/-! ### Rational roots -/

/-- The homogenization `q^d Q(p/q)`, for `d = 1, 2, 3`. -/
def homog : List ℤ → ℤ → ℤ → ℤ
  | [a, b], p, q => a * q + b * p
  | [a, b, c], p, q => a * q ^ 2 + b * p * q + c * p ^ 2
  | [a, b, c, e], p, q => a * q ^ 3 + b * p * q ^ 2 + c * p ^ 2 * q + e * p ^ 3
  | _, _, _ => 1

lemma homog_cast {l : List ℤ} (hl : 2 ≤ l.length ∧ l.length ≤ 4) (p q : ℤ) (hq : q ≠ 0) :
    ((homog l p q : ℤ) : ℚ) = (q : ℚ) ^ (l.length - 1) * evalK l ((p : ℚ) / q) := by
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  match l, hl with
  | [], h => simp at h
  | [_], h => simp at h
  | [a, b], _ => simp [homog, evalK]; field_simp; try ring
  | [a, b, c], _ => simp [homog, evalK]; field_simp; try ring
  | [a, b, c, e], _ => simp [homog, evalK]; field_simp; try ring
  | _ :: _ :: _ :: _ :: _ :: _, h => simp at h; omega

/-- The integers `-3, …, 3`. -/
def R3 : List ℤ := [-3, -2, -1, 0, 1, 2, 3]

lemma mem_R3 {a : ℤ} (h1 : -3 ≤ a) (h2 : a ≤ 3) : a ∈ R3 := by
  simp only [R3, List.mem_cons, List.not_mem_nil, or_false]; omega

/-- No rational root: `Q(0) ≠ 0` and `q^d Q(p/q) ≠ 0` for `p, q ∈ {-3,…,3}`, `q ≠ 0`. -/
def noRatRoot (l : List ℤ) : Bool :=
  decide (l.getD 0 0 ≠ 0) && R3.all fun p => R3.all fun q => decide (q = 0) || decide (homog l p q ≠ 0)

def hasRatRoot (l : List ℤ) : Bool :=
  R3.any fun p => R3.any fun q => decide (q ≠ 0) && decide (homog l p q = 0)

lemma natAbs_le_three_of_dvd {n a : ℤ} (h : n ∣ a) (ha : a ≠ 0) (h1 : -3 ≤ a) (h2 : a ≤ 3) :
    -3 ≤ n ∧ n ≤ 3 := by
  have := Int.natAbs_le_of_dvd_ne_zero h ha
  omega

/-- Well-formed lists of the box: length `2..4`, coefficients in `{-3,…,3}`, last one `> 0`. -/
def boxShape (l : List ℤ) : Bool :=
  decide (2 ≤ l.length ∧ l.length ≤ 4) && l.all (fun a => decide (-3 ≤ a ∧ a ≤ 3)) &&
    decide (0 < l.getD (l.length - 1) 0)

lemma boxShape_facts {l : List ℤ} (h : boxShape l = true) :
    2 ≤ l.length ∧ l.length ≤ 4 ∧ (∀ a ∈ l, -3 ≤ a ∧ a ≤ 3) ∧ 0 < l.getD (l.length - 1) 0 ∧
    (polyOfList l).natDegree = l.length - 1 ∧
    (polyOfList l).leadingCoeff = l.getD (l.length - 1) 0 := by
  simp only [boxShape, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨h2, h4⟩, hc⟩, hl⟩ := h
  have hd := natDegree_polyOfList (l := l) (n := l.length - 1) (by omega) hl.ne'
  refine ⟨h2, h4, hc, hl, hd, ?_⟩
  rw [leadingCoeff, hd, coeff_polyOfList]

lemma map_natDegree (Q : ℤ[X]) : (Q.map (Int.castRingHom ℚ)).natDegree = Q.natDegree :=
  natDegree_map_eq_of_injective (RingHom.injective_int _) Q

lemma isRoot_map_iff (Q : ℤ[X]) (x : ℚ) : (Q.map (Int.castRingHom ℚ)).IsRoot x ↔ aeval x Q = 0 := by
  rw [IsRoot, eval_map, aeval_def, algebraMap_int_eq]

/-! ### Members -/

def memberCheck (l : List ℤ) : Bool :=
  boxShape l && (listGcd l == 1) && (l != [0, 1]) && (l.length == 2 || noRatRoot l) && polyaOK l

lemma polyOfList_ne_X {l : List ℤ} (hb : boxShape l = true) (h : l ≠ [0, 1]) : polyOfList l ≠ X := by
  intro hX
  obtain ⟨h2, h4, -, -, hd, -⟩ := boxShape_facts hb
  rw [hX, natDegree_X] at hd
  match l, h2, hd, hX with
  | [a, b], _, _, hX =>
    have h0 := congrArg (fun P => P.coeff 0) hX
    have h1 := congrArg (fun P => P.coeff 1) hX
    simp [coeff_polyOfList] at h0 h1
    exact h (by rw [h0, h1])
  | [], h2, _, _ => simp at h2
  | [_], h2, _, _ => simp at h2
  | _ :: _ :: _ :: _, _, hd, _ => simp at hd

theorem memberCheck_sound {l : List ℤ} (h : memberCheck l = true) : polyOfList l ∈ boxSetB := by
  simp only [memberCheck, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨hb, hg⟩, hX⟩, hroot⟩, hpos⟩ := h
  obtain ⟨h2, h4, hc, hl, hd, hlc⟩ := boxShape_facts hb
  refine ⟨by omega, by omega, fun i => ?_, by rw [hlc]; exact hl, content_polyOfList_eq_one hg,
    ?_, polyOfList_ne_X hb hX, fun t ht => by rw [aeval_polyOfList]; exact polyaOK_sound hpos ht⟩
  · rw [coeff_polyOfList]
    rcases getD_zero_or_mem l i with h0 | hm
    · rw [h0]; omega
    · exact hc _ hm
  · rcases hroot with hlen | hnr
    · apply irreducible_of_degree_eq_one
      rw [degree_eq_natDegree, map_natDegree, hd]
      · rw [hlen]; rfl
      · intro h0; have := congrArg natDegree h0; rw [map_natDegree, hd, natDegree_zero] at this
        omega
    · apply irreducible_of_degree_le_three_of_not_isRoot
      · rw [map_natDegree, hd, Finset.mem_Icc]; omega
      intro x hx
      rw [isRoot_map_iff] at hx
      simp only [noRatRoot, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        Bool.or_eq_true] at hnr
      obtain ⟨h0, hall⟩ := hnr
      have hn := num_dvd_of_is_root (A := ℤ) hx
      have hden := den_dvd_of_is_root (A := ℤ) hx
      rw [coeff_polyOfList] at hn
      rw [hlc] at hden
      have hc0 : -3 ≤ l.getD 0 0 ∧ l.getD 0 0 ≤ 3 := by
        rcases getD_zero_or_mem l 0 with h0' | hm
        · exact absurd h0' h0
        · exact hc _ hm
      have hcd : -3 ≤ l.getD (l.length - 1) 0 ∧ l.getD (l.length - 1) 0 ≤ 3 := by
        rcases getD_zero_or_mem l (l.length - 1) with h0' | hm
        · omega
        · exact hc _ hm
      obtain ⟨hn1, hn2⟩ := natAbs_le_three_of_dvd hn h0 hc0.1 hc0.2
      obtain ⟨hd1, hd2⟩ := natAbs_le_three_of_dvd hden hl.ne' hcd.1 hcd.2
      have hden0 : (IsFractionRing.den ℤ x : ℤ) ≠ 0 :=
        nonZeroDivisors.coe_ne_zero _
      have hq := hall _ (mem_R3 hn1 hn2) _ (mem_R3 hd1 hd2)
      rcases hq with hq | hq
      · exact hden0 hq
      apply hq
      have hcast := homog_cast ⟨h2, h4⟩ (IsFractionRing.num ℤ x) _ hden0
      have hx' : x = (IsFractionRing.num ℤ x : ℚ) / (IsFractionRing.den ℤ x : ℤ) := by
        have := IsFractionRing.mk'_num_den' (A := ℤ) x
        simpa using this.symm
      rw [← hx', ← aeval_polyOfList, hx, mul_zero] at hcast
      exact_mod_cast hcast

/-! ### Non-members -/

def refute (l : List ℤ) : Bool :=
  (listGcd l != 1) || (l == [0, 1]) || (decide (3 ≤ l.length) && hasRatRoot l) ||
    decide (hornerZ l 1 ≤ 0) || decide (hornerZ l 2 ≤ 0)

theorem refute_sound {l : List ℤ} (hb : boxShape l = true) (h : refute l = true) :
    polyOfList l ∉ boxSetB := by
  obtain ⟨h2, h4, hc, hl, hd, hlc⟩ := boxShape_facts hb
  rintro ⟨-, -, -, -, hcont, hirr, hX, hpos⟩
  simp only [refute, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, Bool.and_eq_true,
    decide_eq_true_eq] at h
  rcases h with (((hg | rfl) | ⟨h3, hr⟩) | h1) | h2'
  · exact content_polyOfList_ne_one hg hcont
  · exact hX (by simp [polyOfList])
  · simp only [hasRatRoot, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨p, -, q, -, hq, hh⟩ := hr
    have hcast := homog_cast ⟨h2, h4⟩ p q hq
    rw [hh, Int.cast_zero, eq_comm, mul_eq_zero] at hcast
    have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq
    rcases hcast with hc' | hc'
    · exact hq' (pow_eq_zero_iff'.mp hc').1
    have hroot : ((polyOfList l).map (Int.castRingHom ℚ)).IsRoot ((p : ℚ) / q) := by
      rw [isRoot_map_iff, aeval_polyOfList]; exact hc'
    have := degree_eq_one_of_irreducible_of_root hirr hroot
    rw [degree_eq_natDegree, map_natDegree, hd] at this
    · have : l.length - 1 = 1 := by exact_mod_cast this
      omega
    · intro h0; have := congrArg natDegree h0; rw [map_natDegree, hd, natDegree_zero] at this
      omega
  · have := hpos 1 le_rfl
    rw [aeval_polyOfList, show (1 : ℝ) = ((1 : ℤ) : ℝ) by simp, evalK_intCast] at this
    have : (0 : ℤ) < hornerZ l 1 := by exact_mod_cast this
    omega
  · have := hpos 2 (by norm_num)
    rw [aeval_polyOfList, show (2 : ℝ) = ((2 : ℤ) : ℝ) by simp, evalK_intCast] at this
    have : (0 : ℤ) < hornerZ l 2 := by exact_mod_cast this
    omega

/-! ### The box: every coefficient list is a member of `boxPolys` or refuted -/

def boxCheck (l : List ℤ) : Bool := boxPolys.contains l || refute l

/-- The integers `1, 2, 3`. -/
def P3 : List ℤ := [1, 2, 3]

lemma mem_P3 {a : ℤ} (h1 : 0 < a) (h2 : a ≤ 3) : a ∈ P3 := by
  simp only [P3, List.mem_cons, List.not_mem_nil, or_false]; omega

theorem box_deg1 : (R3.all fun a => P3.all fun b => boxCheck [a, b]) = true := by
  decide +kernel

theorem box_deg2 : (R3.all fun a => R3.all fun b => P3.all fun c => boxCheck [a, b, c]) = true := by
  decide +kernel

theorem box_deg3 : (R3.all fun a => R3.all fun b => R3.all fun c => P3.all fun e =>
    boxCheck [a, b, c, e]) = true := by
  decide +kernel

/-- Every polynomial of the list passes the membership certificate. -/
theorem boxPolys_members : boxPolys.all memberCheck = true := by
  decide +kernel

lemma polyOfList_coeffs (Q : ℤ[X]) (n : ℕ) (hn : Q.natDegree ≤ n) :
    polyOfList ((List.range (n + 1)).map Q.coeff) = Q := by
  ext i
  rw [coeff_polyOfList]
  by_cases hi : i < n + 1
  · simp [List.getD_eq_getElem?_getD, hi]
  · have hlen : ((List.range (n + 1)).map Q.coeff).length ≤ i := by simp; omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen, Option.getD_none]
    exact (coeff_eq_zero_of_natDegree_lt (p := Q) (by omega)).symm

theorem boxSetB_subset {Q : ℤ[X]} (hQ : Q ∈ boxSetB) : ∃ l ∈ boxPolys, polyOfList l = Q := by
  have hQ' := hQ
  obtain ⟨h1, h3, hc, hlc, -⟩ := hQ'
  have key : ∀ l, polyOfList l = Q → boxShape l = true → boxCheck l = true →
      l ∈ boxPolys := by
    intro l hl hb hcc
    simp only [boxCheck, Bool.or_eq_true] at hcc
    rcases hcc with h | h
    · simpa using h
    · exact absurd (hl ▸ hQ) (refute_sound hb h)
  rw [leadingCoeff] at hlc
  have r3 := fun i => mem_R3 (hc i).1 (hc i).2
  obtain hn | hn | hn : Q.natDegree = 1 ∨ Q.natDegree = 2 ∨ Q.natDegree = 3 := by omega
  · have hl := polyOfList_coeffs Q 1 hn.le
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
      List.map_append] at hl
    rw [hn] at hlc
    refine ⟨_, key _ hl ?_ ?_, hl⟩
    · simp [boxShape, hc, hlc]
    · exact List.all_eq_true.mp (List.all_eq_true.mp box_deg1 _ (r3 0)) _
        (mem_P3 hlc (hc 1).2)
  · have hl := polyOfList_coeffs Q 2 hn.le
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
      List.cons_append] at hl
    rw [hn] at hlc
    refine ⟨_, key _ hl ?_ ?_, hl⟩
    · simp [boxShape, hc, hlc]
    · exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp box_deg2 _ (r3 0)) _
        (r3 1)) _ (mem_P3 hlc (hc 2).2)
  · have hl := polyOfList_coeffs Q 3 hn.le
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
      List.cons_append] at hl
    rw [hn] at hlc
    refine ⟨_, key _ hl ?_ ?_, hl⟩
    · simp [boxShape, hc, hlc]
    · exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
        (List.all_eq_true.mp box_deg3 _ (r3 0)) _ (r3 1)) _ (r3 2)) _ (mem_P3 hlc (hc 3).2)

/-- **The set `𝓑` of Section 13 is the list `boxPolys`.** -/
theorem boxSetB_eq : boxSetB = {Q | ∃ l ∈ boxPolys, polyOfList l = Q} :=
  Set.ext fun _ => ⟨boxSetB_subset, by
    rintro ⟨l, hl, rfl⟩
    exact memberCheck_sound (List.all_eq_true.mp boxPolys_members l hl)⟩

lemma polyOfList_inj {l l' : List ℤ} (hb : boxShape l = true) (hb' : boxShape l' = true)
    (h : polyOfList l = polyOfList l') : l = l' := by
  obtain ⟨h2, -, -, -, hd, -⟩ := boxShape_facts hb
  obtain ⟨h2', -, -, -, hd', -⟩ := boxShape_facts hb'
  have hlen : l.length = l'.length := by
    have := congrArg natDegree h; rw [hd, hd'] at this; omega
  apply List.ext_getElem hlen
  intro i hi hi'
  have := congrArg (fun P => P.coeff i) h
  simpa [coeff_polyOfList, List.getD_eq_getElem?_getD, hi, hi'] using this

/-- `𝓑` has `555` elements. -/
theorem boxSetB_ncard : boxSetB.ncard = 555 := by
  have hbox : ∀ l ∈ boxPolys, boxShape l = true := fun l hl => by
    have := List.all_eq_true.mp boxPolys_members l hl
    simp only [memberCheck, Bool.and_eq_true] at this
    exact this.1.1.1.1
  have hnd : (boxPolys.map polyOfList).Nodup :=
    boxPolys_facts.2.1.map_on fun l hl l' hl' h => polyOfList_inj (hbox l hl) (hbox l' hl') h
  have : boxSetB = ((boxPolys.map polyOfList).toFinset : Set ℤ[X]) := by
    rw [boxSetB_eq]; ext Q; simp
  rw [this, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd, List.length_map,
    boxPolys_facts.1]

/-- **The computation of Section 13, over `𝓑`.** For every `Q ∈ 𝓑` and every
`(b, r) ∈ {2,3,5,6,10} × {2,3,5}`, either `Q = Φ_d` with `r ∣ d`, `Φ_d(ω) = 1` and the map
`Φ_d(b^(r^n))` is rigid, or a prime divides `Q(b^(r^n))` for infinitely many `n`. -/
theorem box_main_B {Q : ℤ[X]} (hQ : Q ∈ boxSetB) {b r : ℕ} (hbr : (b, r) ∈ boxPairs) :
    (∃ d, ∃ _ : Fact r.Prime, r ∣ d ∧ Q = cyclotomic d ℤ ∧
      aeval (omega r b) (cyclotomic d ℤ) = 1 ∧ IsRigidMap (cycMap r b d)) ∨
    ∃ q : ℕ, q.Prime ∧ {n : ℕ+ | (q : ℤ) ∣ Q.eval ((b : ℤ) ^ r ^ (n : ℕ))}.Infinite := by
  obtain ⟨l, hl, rfl⟩ := boxSetB_subset hQ
  obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hl
  have := box_main row hrow hbr
  by_cases hs : (row.1, b, r) ∈ survivors
  · exact Or.inl (this.1 hs)
  · exact Or.inr (this.2 hs)

end SPrimes

#print axioms SPrimes.boxSetB_eq
#print axioms SPrimes.boxSetB_ncard
#print axioms SPrimes.box_main_B
