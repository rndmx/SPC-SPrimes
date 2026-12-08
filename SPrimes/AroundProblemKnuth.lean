import SPrimes.AroundProblemBasic

/-!
# Knuth arrows (paper v44, Section 13, paragraph "Knuth arrows")

`knuthTower b N = b ↑↑ N` (`b ↑↑ 0 = 1`, `b ↑↑ (N+1) = b ^ (b ↑↑ N)`, so `b ↑↑ 1 = b`).

* `knuthTower_eventually_const`: for `m ≥ 1`, `b ↑↑ N mod m` is constant for large `N` (`k = 2`).
* `knuthTower_add_not_natural`: `n ↦ b ↑↑ n + c` is not a natural function (`b ≥ 2`), via the
  growth bound `natural_le_iter` (every natural function is eventually `≤ T_j(n)`).
* `knuthTower_add_one_rigid`: for even `b`, `n ↦ b ↑↑ n + 1` is rigid (Remark `rem:rigmap`).
* `fermat_knuth`: `2 ↑↑ (n+2) + 1 = F_{2 ↑↑ n}`.
* `knuth_nonrigid`: for `b ∈ {2,3,5,6,10}`, `1 ≤ c ≤ 12`, `(b, c)` not among the six exceptions,
  a prime divides `b ↑↑ N + c` for all large `N` (kernel-checked certificates), so the map is
  not rigid; `knuth_1619`, `knuth_5501` are the two examples of the paper.
-/

namespace SPrimes

open Filter SPCL ArithmeticFunction

/-- `b ↑↑ N`. -/
def knuthTower (b : ℕ) : ℕ → ℕ
  | 0 => 1
  | N + 1 => b ^ knuthTower b N

lemma knuthTower_succ (b N : ℕ) : knuthTower b (N + 1) = b ^ knuthTower b N := rfl

lemma knuthTower_pos {b : ℕ} (hb : 1 ≤ b) (N : ℕ) : 0 < knuthTower b N := by
  cases N with
  | zero => simp [knuthTower]
  | succ N => exact pow_pos (by omega) _

lemma le_knuthTower {b : ℕ} (hb : 2 ≤ b) (N : ℕ) : N + 1 ≤ knuthTower b (N + 1) := by
  induction N with
  | zero => simp [knuthTower]; omega
  | succ N ih =>
    rw [knuthTower_succ]
    have h1 : knuthTower b (N + 1) < 2 ^ knuthTower b (N + 1) := Nat.lt_two_pow_self
    have h2 : 2 ^ knuthTower b (N + 1) ≤ b ^ knuthTower b (N + 1) := Nat.pow_le_pow_left hb _
    omega

lemma le_knuthTower' {b : ℕ} (hb : 2 ≤ b) (N : ℕ) : N ≤ knuthTower b N := by
  cases N with
  | zero => simp
  | succ N => exact le_knuthTower hb N

/-! ### Residues modulo `m` are eventually constant -/

theorem knuthTower_eventually_const {b : ℕ} (hb : 2 ≤ b) :
    ∀ m : ℕ, 0 < m → ∃ n₀ r : ℕ, ∀ N, n₀ ≤ N → knuthTower b N % m = r := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    rcases Nat.lt_or_ge 1 m with h1 | h1
    · obtain ⟨n₁, r₁, hr₁⟩ := ih (carmichael m) (carmichael_lt h1) (carmichael_pos hm)
      set n₂ := max n₁ m
      refine ⟨n₂ + 1, knuthTower b (n₂ + 1) % m, fun N hN => ?_⟩
      obtain ⟨K, rfl⟩ : ∃ K, N = K + 1 := ⟨N - 1, by omega⟩
      rw [knuthTower_succ, knuthTower_succ]
      have hfac : ∀ X, m ≤ X → ∀ p, m.factorization p ≤ X := fun X hX p =>
        le_trans (Nat.factorization_lt p hm.ne').le hX
      have hK1 : m ≤ knuthTower b K := le_trans (by omega) (le_knuthTower' hb K)
      have hK2 : m ≤ knuthTower b n₂ := le_trans (by omega) (le_knuthTower' hb n₂)
      exact pow_modEq_of_ge hm (by omega) (hfac _ hK1) (hfac _ hK2)
        ((hr₁ K (by omega)).trans (hr₁ n₂ (by omega)).symm)
    · refine ⟨0, 0, fun N _ => ?_⟩
      have : m = 1 := by omega
      subst this; exact Nat.mod_one _

/-! ### `b ↑↑ n + c` is not a natural function -/

/-- `T_0(n) = n`, `T_{j+1}(n) = 2 ^ T_j(n)`. -/
def iterT : ℕ → ℕ → ℕ
  | 0, n => n
  | j + 1, n => 2 ^ iterT j n

lemma le_iterT (j n : ℕ) : n ≤ iterT j n := by
  induction j with
  | zero => simp [iterT]
  | succ j ih => exact le_trans ih (Nat.lt_two_pow_self).le

lemma iterT_mono_right (j : ℕ) {n m : ℕ} (h : n ≤ m) : iterT j n ≤ iterT j m := by
  induction j with
  | zero => simpa [iterT]
  | succ j ih => exact Nat.pow_le_pow_right (by norm_num) ih

lemma iterT_mono_left {j j' : ℕ} (h : j ≤ j') (n : ℕ) : iterT j n ≤ iterT j' n := by
  induction j', h using Nat.le_induction with
  | base => exact le_rfl
  | succ j' _ ih => exact le_trans ih (Nat.lt_two_pow_self).le

lemma sq_le_two_pow {t : ℕ} (ht : 4 ≤ t) : t * t ≤ 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
    rw [pow_succ]
    nlinarith

/-- Every natural function is eventually bounded by some `T_j`. -/
theorem expr_le_iterT (e : Expr) : ∃ j n₀ : ℕ, ∀ n : ℕ+, n₀ ≤ (n : ℕ) → e.val n ≤ iterT j n := by
  induction e with
  | var => exact ⟨0, 0, fun n _ => by simp [Expr.val, Expr.eval, iterT]⟩
  | const a => exact ⟨0, a, fun n hn => by simpa [Expr.val, Expr.eval, iterT] using hn⟩
  | add y z ihy ihz =>
    obtain ⟨j1, n1, h1⟩ := ihy; obtain ⟨j2, n2, h2⟩ := ihz
    refine ⟨max j1 j2 + 1, max (max n1 n2) 4, fun n hn => ?_⟩
    have ha := (h1 n (by omega)).trans (iterT_mono_left (le_max_left j1 j2) n)
    have hb := (h2 n (by omega)).trans (iterT_mono_left (le_max_right j1 j2) n)
    have h4 : 4 ≤ iterT (max j1 j2) n := le_trans (by omega) (le_iterT _ n)
    have := sq_le_two_pow h4
    simp only [Expr.val_add, iterT]
    nlinarith
  | mul y z ihy ihz =>
    obtain ⟨j1, n1, h1⟩ := ihy; obtain ⟨j2, n2, h2⟩ := ihz
    refine ⟨max j1 j2 + 1, max (max n1 n2) 4, fun n hn => ?_⟩
    have ha := (h1 n (by omega)).trans (iterT_mono_left (le_max_left j1 j2) n)
    have hb := (h2 n (by omega)).trans (iterT_mono_left (le_max_right j1 j2) n)
    have h4 : 4 ≤ iterT (max j1 j2) n := le_trans (by omega) (le_iterT _ n)
    have := sq_le_two_pow h4
    simp only [Expr.val_mul, iterT]
    exact le_trans (Nat.mul_le_mul ha hb) this
  | pow y z ihy ihz =>
    obtain ⟨j1, n1, h1⟩ := ihy; obtain ⟨j2, n2, h2⟩ := ihz
    refine ⟨max j1 j2 + 2, max (max n1 n2) 4, fun n hn => ?_⟩
    set t := iterT (max j1 j2) n
    have ha : y.val n ≤ t := (h1 n (by omega)).trans (iterT_mono_left (le_max_left j1 j2) n)
    have hb : z.val n ≤ t := (h2 n (by omega)).trans (iterT_mono_left (le_max_right j1 j2) n)
    have h4 : 4 ≤ t := le_trans (by omega) (le_iterT _ n)
    simp only [Expr.val_pow, iterT]
    calc y.val n ^ z.val n ≤ t ^ t :=
          le_trans (Nat.pow_le_pow_left ha _) (Nat.pow_le_pow_right (by omega) hb)
      _ ≤ (2 ^ t) ^ t := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
      _ = 2 ^ (t * t) := by rw [← pow_mul]
      _ ≤ 2 ^ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (sq_le_two_pow h4)

theorem natural_le_iterT {f : ℕ+ → ℕ+} (hf : IsNatural f) :
    ∃ j n₀ : ℕ, ∀ n : ℕ+, n₀ ≤ (n : ℕ) → (f n : ℕ) ≤ iterT j n := by
  obtain ⟨e, rfl⟩ := Expr.exists_expr hf
  exact expr_le_iterT e

lemma iterT_knuthTower (j m : ℕ) : iterT j (knuthTower 2 m) = knuthTower 2 (m + j) := by
  induction j with
  | zero => simp [iterT]
  | succ j ih => rw [iterT, ih]; rfl

lemma knuthTower_two_ge (k : ℕ) : 2 ^ k ≤ knuthTower 2 (k + 1) := by
  rw [knuthTower_succ]; exact Nat.pow_le_pow_right (by norm_num) (le_knuthTower' le_rfl k)

lemma knuthTower_mono_base {b : ℕ} (hb : 2 ≤ b) (N : ℕ) : knuthTower 2 N ≤ knuthTower b N := by
  induction N with
  | zero => simp [knuthTower]
  | succ N ih =>
    rw [knuthTower_succ, knuthTower_succ]
    exact le_trans (Nat.pow_le_pow_right (by norm_num) ih) (Nat.pow_le_pow_left hb _)

lemma two_mul_le_two_pow (m : ℕ) : 2 * m ≤ 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ]; have : 1 ≤ 2 ^ m := Nat.one_le_two_pow; omega

/-- `n ↦ b ↑↑ n + c` is not a natural function (`b ≥ 2`, `c ≥ 0`). -/
theorem knuthTower_add_not_natural {b : ℕ} (hb : 2 ≤ b) (c : ℕ) :
    ¬ ∃ f : ℕ+ → ℕ+, IsNatural f ∧ ∀ n : ℕ+, (f n : ℕ) = knuthTower b n + c := by
  rintro ⟨f, hf, hfe⟩
  obtain ⟨j, n₀, hj⟩ := natural_le_iterT hf
  -- choose k with 2^k ≥ k + j + 2 and n = k + j + 2 ≥ n₀
  set k := n₀ + j + 4
  set n : ℕ := k + j + 2
  have hk : k + j + 2 ≤ 2 ^ k := by
    have := two_mul_le_two_pow k
    omega
  have hnpos : 0 < n := by omega
  have h1 := hj ⟨n, hnpos⟩ (by simp [n, k]; omega)
  rw [hfe] at h1
  simp only [PNat.mk_coe] at h1
  -- T_j(n) ≤ T_j(2↑↑(k+1)) = 2↑↑(k+1+j) < 2↑↑(k+j+2) ≤ b↑↑n
  have h2 : iterT j n ≤ knuthTower 2 (k + 1 + j) := by
    rw [← iterT_knuthTower]
    exact iterT_mono_right j (le_trans hk (knuthTower_two_ge k))
  have h3 : knuthTower 2 (k + 1 + j) < knuthTower 2 (k + 1 + j + 1) := by
    rw [knuthTower_succ (2 : ℕ) (k + 1 + j)]; exact Nat.lt_two_pow_self
  have h4 : knuthTower 2 n ≤ knuthTower b n := knuthTower_mono_base hb n
  have e : k + 1 + j + 1 = n := by simp [n]; omega
  rw [e] at h3
  omega

/-! ### Rigidity of `b ↑↑ n + 1` for even `b` -/

theorem knuthTower_add_one_rigid {b : ℕ} (hb : 2 ≤ b) (heven : 2 ∣ b) :
    IsRigidMap (fun n : ℕ+ => knuthTower b n + 1) := by
  refine ⟨?_, fun p hp => ?_⟩
  · apply tendsto_atTop_mono (fun (n : ℕ+) => (le_knuthTower' hb n).trans (Nat.le_succ _))
    apply tendsto_atTop.mpr; intro B
    exact eventually_atTop.mpr ⟨⟨B + 1, by omega⟩, fun n hn => by
      have : B + 1 ≤ (n : ℕ) := hn; omega⟩
  · apply (Set.finite_Iio (⟨p + 3, by omega⟩ : ℕ+)).subset
    intro n hn
    show (n : ℕ) < p + 3
    by_contra hlt
    obtain ⟨m, hm⟩ : ∃ m, (n : ℕ) = m + 2 := ⟨(n : ℕ) - 2, by omega⟩
    have hn : p ∣ knuthTower b (m + 2) + 1 := by rw [← hm]; exact hn
    set H := knuthTower b (m + 1)
    have hHpos : 0 < H := knuthTower_pos (by omega) _
    have hdvd : p ∣ Phi 2 (b ^ H) (1 ^ H) := by
      rw [Phi_two, one_pow]; exact hn
    have hp2 : p ≠ 2 := by
      rintro rfl
      have : 2 ∣ b ^ H := dvd_pow heven hHpos.ne'
      have h' : 2 ∣ knuthTower b (m + 2) := this
      omega
    have hmod := prime_dvd_Phi Nat.prime_two (Nat.coprime_one_right b) hHpos hp hp2 hdvd
    have hv : m ≤ H.factorization 2 := by
      have hb2 : 1 ≤ b.factorization 2 :=
        (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp heven
      show m ≤ (b ^ knuthTower b m).factorization 2
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      have := le_knuthTower' hb m
      nlinarith
    have h3 : 2 ^ (H.factorization 2 + 1) ∣ p - 1 :=
      (Nat.modEq_iff_dvd' hp.one_le).mp hmod.symm
    have h4 := Nat.le_of_dvd (by have := hp.two_le; omega) h3
    have h5 : 2 ^ (m + 1) ≤ 2 ^ (H.factorization 2 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h6 : m + 1 < 2 ^ (m + 1) := Nat.lt_two_pow_self
    omega

/-- For `b = 2` the values are Fermat numbers: `2 ↑↑ (n+2) + 1 = F_{2 ↑↑ n}`. -/
theorem fermat_knuth (n : ℕ) : knuthTower 2 (n + 2) + 1 = 2 ^ 2 ^ knuthTower 2 n + 1 := rfl

/-! ### Certificates for `b ↑↑ N + c` -/

/-- Modular exponentiation with fuel (`b ^ e % m` for `e < 2 ^ fuel`). -/
def knPowMod (b m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | fuel + 1, e =>
    if e = 0 then 1 % m else
      if e % 2 = 0 then knPowMod b m fuel (e / 2) * knPowMod b m fuel (e / 2) % m
      else knPowMod b m fuel (e / 2) * knPowMod b m fuel (e / 2) % m * b % m

lemma knPowMod_eq (b m : ℕ) : ∀ fuel e, e < 2 ^ fuel → knPowMod b m fuel e = b ^ e % m := by
  intro fuel
  induction fuel with
  | zero => intro e he; simp at he; subst he; simp [knPowMod]
  | succ fuel ih =>
    intro e he
    have h2 : e / 2 < 2 ^ fuel := by rw [pow_succ] at he; omega
    simp only [knPowMod]
    split_ifs with h0 h1
    · subst h0; simp
    · rw [ih _ h2, ← Nat.mul_mod, ← pow_add]
      congr 2; omega
    · rw [ih _ h2, ← Nat.mul_mod, Nat.mod_mul_mod, ← pow_add, ← pow_succ]
      congr 2; omega

/-- Computable `bPart`. -/
def bPartC (M b : ℕ) : ℕ := M / Nat.gcd M (knPowMod b M 64 M)

lemma bPartC_eq {M b : ℕ} (hM : M < 2 ^ 64) : bPartC M b = bPart M b := by
  unfold bPartC bPart aPart
  rw [knPowMod_eq _ _ _ _ hM, Nat.gcd_comm M (b ^ M % M), ← Nat.gcd_rec, Nat.gcd_comm]

/-- Residue of `b ↑↑ N` modulo the head of the chain, for large `N`. -/
def chainRes (b : ℕ) : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | M :: M' :: rest => knPowMod b M 64 (chainRes b (M' :: rest) + M' * M)

def chainOk (b : ℕ) : List ℕ → Bool
  | [] => false
  | [M] => M == 1
  | M :: M' :: rest =>
    decide (0 < M) && decide (0 < M') && decide (M < 2 ^ 64) && decide (M' < 2 ^ 64) &&
      decide (chainRes b (M' :: rest) + M' * M < 2 ^ 64) &&
      (knPowMod b (bPartC M b) 64 M' == 1 % bPartC M b) && chainOk b (M' :: rest)

/-- `b ^ X ≡ b ^ X' (mod M)` if `X ≡ X' (mod E)`, `X, X' ≥ M` and `b ^ E ≡ 1` modulo the part of
`M` prime to `b`. -/
lemma pow_modEq_of_cert {M b E X X' : ℕ} (hM : 0 < M) (hb : 0 < b)
    (hE : b ^ E ≡ 1 [MOD bPart M b]) (hX : M ≤ X) (hX' : M ≤ X') (h : X ≡ X' [MOD E]) :
    b ^ X ≡ b ^ X' [MOD M] := by
  rw [← aPart_mul_bPart M b]
  refine (Nat.modEq_and_modEq_iff_modEq_mul (coprime_aPart_bPart hM hb)).mp ⟨?_, ?_⟩
  · have hA : ∀ Y, M ≤ Y → aPart M b ∣ b ^ Y := by
      intro Y hY
      apply dvd_of_factorization_le (aPart_pos hM b) (pow_pos hb Y)
      intro p hp hpA
      have hpb := prime_dvd_of_dvd_aPart hp hpA
      rw [factorization_aPart hM hb hp hpb, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      have h1 := Nat.factorization_lt p hM.ne'
      have h2 : 1 ≤ b.factorization p := (hp.dvd_iff_one_le_factorization hb.ne').mp hpb
      nlinarith
    exact (Nat.modEq_zero_iff_dvd.mpr (hA X hX)).trans (Nat.modEq_zero_iff_dvd.mpr (hA X' hX')).symm
  · have key : ∀ Y, b ^ Y ≡ b ^ (Y % E) [MOD bPart M b] := by
      intro Y
      conv_lhs => rw [← Nat.div_add_mod Y E, pow_add, pow_mul]
      calc (b ^ E) ^ (Y / E) * b ^ (Y % E) ≡ 1 ^ (Y / E) * b ^ (Y % E) [MOD bPart M b] :=
            (hE.pow _).mul_right _
        _ = b ^ (Y % E) := by rw [one_pow, one_mul]
    have hXX : X % E = X' % E := h
    calc b ^ X ≡ b ^ (X % E) [MOD bPart M b] := key X
      _ = b ^ (X' % E) := by rw [hXX]
      _ ≡ b ^ X' [MOD bPart M b] := (key X').symm

theorem chainOk_sound {b : ℕ} (hb : 2 ≤ b) :
    ∀ (rest : List ℕ) (M : ℕ), chainOk b (M :: rest) = true →
      ∃ n₀, ∀ N, n₀ ≤ N → knuthTower b N % M = chainRes b (M :: rest) := by
  intro rest
  induction rest with
  | nil =>
    intro M h
    simp only [chainOk, beq_iff_eq] at h
    subst h
    exact ⟨0, fun N _ => by simp [chainRes, Nat.mod_one]⟩
  | cons M' rest ih =>
    intro M h
    simp only [chainOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨hM, hM'⟩, hM64⟩, hM'64⟩, hX64⟩, hcert⟩, hok⟩ := h
    obtain ⟨n₁, hn₁⟩ := ih M' hok
    refine ⟨max n₁ M + 1, fun N hN => ?_⟩
    obtain ⟨K, rfl⟩ : ∃ K, N = K + 1 := ⟨N - 1, by omega⟩
    set r' := chainRes b (M' :: rest)
    have hK := hn₁ K (by omega)
    have hr' : r' < M' := by rw [← hK]; exact Nat.mod_lt _ hM'
    have hE : b ^ M' ≡ 1 [MOD bPart M b] := by
      rw [bPartC_eq hM64] at hcert
      rw [knPowMod_eq _ _ _ _ hM'64] at hcert
      exact hcert
    have hX : M ≤ knuthTower b K := le_trans (by omega) (le_knuthTower' hb K)
    have hX' : M ≤ r' + M' * M := le_trans (Nat.le_mul_of_pos_left M hM') (Nat.le_add_left _ _)
    have hmod : knuthTower b K ≡ r' + M' * M [MOD M'] := by
      show knuthTower b K % M' = (r' + M' * M) % M'
      rw [hK, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr']
    have := pow_modEq_of_cert hM (by omega) hE hX hX' hmod
    rw [knuthTower_succ]
    simp only [chainRes]
    rw [knPowMod_eq _ _ _ _ hX64]
    exact this

def knuthCert (b c p : ℕ) (ch : List ℕ) : Bool :=
  (ch.head? == some p) && chainOk b ch && ((chainRes b ch + c) % p == 0) && decide (1 < p)

theorem knuthCert_sound {b c p : ℕ} {ch : List ℕ} (hb : 2 ≤ b) (h : knuthCert b c p ch = true) :
    ∃ n₀, ∀ N, n₀ ≤ N → p ∣ knuthTower b N + c := by
  simp only [knuthCert, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hhead, hok⟩, hres⟩, _⟩ := h
  rcases ch with _ | ⟨M, rest⟩
  · simp at hhead
  · simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    obtain ⟨n₀, hn₀⟩ := chainOk_sound hb rest M hok
    refine ⟨n₀, fun N hN => Nat.dvd_of_mod_eq_zero ?_⟩
    rw [Nat.add_mod, hn₀ N hN, Nat.add_mod_mod]; exact hres

theorem not_rigidMap_of_eventually_dvd {g : ℕ+ → ℕ} {p : ℕ} (hp : 1 < p) {n₀ : ℕ}
    (h : ∀ n : ℕ+, n₀ ≤ (n : ℕ) → p ∣ g n) : ¬ IsRigidMap g := by
  intro hrig
  have hq := Nat.minFac_prime (show p ≠ 1 by omega)
  have hinf : {n : ℕ+ | p.minFac ∣ g n}.Infinite :=
    infinite_of_progression (N := ⟨n₀ + 1, by omega⟩) one_pos fun k =>
      (Nat.minFac_dvd p).trans (h _ (by simp only [PNat.mk_coe]; omega))
  exact hinf (hrig.2 _ hq)

/-- Certificates `(b, c, p, chain)`. -/
def knuthTable : List (ℕ × ℕ × ℕ × List ℕ) :=
  [(2, 2, 2, [2, 1]),
    (2, 4, 2, [2, 1]),
    (2, 5, 3, [3, 2, 1]),
    (2, 6, 2, [2, 1]),
    (2, 7, 1619, [1619, 1618, 404, 100, 20, 4, 1]),
    (2, 8, 2, [2, 1]),
    (2, 9, 5, [5, 4, 1]),
    (2, 10, 2, [2, 1]),
    (2, 11, 3, [3, 2, 1]),
    (2, 12, 2, [2, 1]),
    (3, 1, 2, [2, 1]),
    (3, 2, 11, [11, 5, 4, 2, 1]),
    (3, 3, 2, [2, 1]),
    (3, 5, 2, [2, 1]),
    (3, 6, 3, [3, 1]),
    (3, 7, 2, [2, 1]),
    (3, 8, 5, [5, 4, 2, 1]),
    (3, 9, 2, [2, 1]),
    (3, 10, 17, [17, 16, 4, 2, 1]),
    (3, 11, 2, [2, 1]),
    (3, 12, 3, [3, 1]),
    (5, 1, 2, [2, 1]),
    (5, 2, 37, [37, 36, 6, 2, 1]),
    (5, 3, 2, [2, 1]),
    (5, 4, 3, [3, 2, 1]),
    (5, 5, 2, [2, 1]),
    (5, 6, 31, [31, 3, 2, 1]),
    (5, 7, 2, [2, 1]),
    (5, 8, 13, [13, 4, 1]),
    (5, 9, 2, [2, 1]),
    (5, 10, 3, [3, 2, 1]),
    (5, 11, 2, [2, 1]),
    (5, 12, 197, [197, 196, 42, 6, 2, 1]),
    (6, 2, 2, [2, 1]),
    (6, 3, 3, [3, 1]),
    (6, 4, 2, [2, 1]),
    (6, 5, 263, [263, 131, 130, 12, 1]),
    (6, 6, 2, [2, 1]),
    (6, 8, 2, [2, 1]),
    (6, 9, 3, [3, 1]),
    (6, 10, 2, [2, 1]),
    (6, 11, 47, [47, 23, 11, 10, 1]),
    (6, 12, 2, [2, 1]),
    (10, 2, 2, [2, 1]),
    (10, 3, 7, [7, 6, 1]),
    (10, 4, 2, [2, 1]),
    (10, 5, 3, [3, 1]),
    (10, 6, 2, [2, 1]),
    (10, 7, 53, [53, 13, 6, 1]),
    (10, 8, 2, [2, 1]),
    (10, 9, 5501, [5501, 5500, 2, 1]),
    (10, 10, 2, [2, 1]),
    (10, 11, 3, [3, 1]),
    (10, 12, 2, [2, 1])]

theorem knuthTable_ok : knuthTable.all (fun e => knuthCert e.1 e.2.1 e.2.2.1 e.2.2.2) = true := by
  decide +kernel

/-- The six pairs without a certificate. -/
def knuthExceptions : List (ℕ × ℕ) := [(2, 1), (6, 1), (10, 1), (2, 3), (3, 4), (6, 7)]

theorem knuthTable_complete :
    ([2, 3, 5, 6, 10].all fun b => (List.range' 1 12).all fun c =>
      knuthExceptions.contains (b, c) || knuthTable.any (fun e => e.1 == b && e.2.1 == c)) = true ∧
    knuthTable.all (fun e => decide (e.2.2.1 < 200000)) = true := by
  decide +kernel

/-- For `b ∈ {2,3,5,6,10}`, `1 ≤ c ≤ 12`, `(b, c)` not one of the six exceptions, some `p > 1`
(with `p < 2·10⁵`) divides `b ↑↑ N + c` for all large `N`; hence the map is not rigid. -/
theorem knuth_nonrigid {b c : ℕ} (hb : b ∈ [2, 3, 5, 6, 10]) (hc1 : 1 ≤ c) (hc : c ≤ 12)
    (hexc : (b, c) ∉ knuthExceptions) :
    ∃ p, 1 < p ∧ p < 200000 ∧ (∃ n₀, ∀ N, n₀ ≤ N → p ∣ knuthTower b N + c) ∧
      ¬ IsRigidMap (fun n : ℕ+ => knuthTower b n + c) := by
  have hb2 : 2 ≤ b := by simp at hb; omega
  have hmem : ∃ e ∈ knuthTable, e.1 = b ∧ e.2.1 = c := by
    have := List.all_eq_true.mp knuthTable_complete.1 b hb
    have := List.all_eq_true.mp this c (List.mem_range'_1.mpr ⟨hc1, by omega⟩)
    simp only [Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true, Bool.and_eq_true,
      beq_iff_eq] at this
    rcases this with h | h
    · exact absurd h hexc
    · exact h
  obtain ⟨⟨b', c', p, ch⟩, he, rfl, rfl⟩ := hmem
  have hcert := List.all_eq_true.mp knuthTable_ok _ he
  have hlt := List.all_eq_true.mp knuthTable_complete.2 _ he
  simp only [decide_eq_true_eq] at hlt
  have hp : 1 < p := by
    simp only [knuthCert, Bool.and_eq_true, decide_eq_true_eq] at hcert; exact hcert.2
  obtain ⟨n₀, hn₀⟩ := knuthCert_sound hb2 hcert
  exact ⟨p, hp, hlt, ⟨n₀, hn₀⟩, not_rigidMap_of_eventually_dvd hp (fun n hn => hn₀ n hn)⟩

theorem knuth_1619 : Nat.Prime 1619 ∧ ∃ n₀, ∀ N, n₀ ≤ N → 1619 ∣ knuthTower 2 N + 7 :=
  ⟨by norm_num, knuthCert_sound le_rfl (c := 7) (ch := [1619, 1618, 404, 100, 20, 4, 1])
    (by decide +kernel)⟩

theorem knuth_5501 : Nat.Prime 5501 ∧ ∃ n₀, ∀ N, n₀ ≤ N → 5501 ∣ knuthTower 10 N + 9 :=
  ⟨by norm_num, knuthCert_sound (by norm_num) (c := 9) (ch := [5501, 5500, 2, 1])
    (by decide +kernel)⟩

end SPrimes

#print axioms SPrimes.knuthTower_eventually_const
#print axioms SPrimes.knuthTower_add_not_natural
#print axioms SPrimes.knuthTower_add_one_rigid
#print axioms SPrimes.knuth_nonrigid
#print axioms SPrimes.knuth_1619
#print axioms SPrimes.knuth_5501
