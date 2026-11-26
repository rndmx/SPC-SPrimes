import Mathlib
import SPCL

namespace SPrimes

open SPCL ArithmeticFunction

inductive Expr
  | var
  | const (a : ℕ+)
  | add (y z : Expr)
  | mul (y z : Expr)
  | pow (y z : Expr)

namespace Expr

def eval : Expr → ℕ+ → ℕ+
  | var, n => n
  | const a, _ => a
  | add y z, n => y.eval n + z.eval n
  | mul y z, n => y.eval n * z.eval n
  | pow y z, n => y.eval n ^ (z.eval n : ℕ)

def val (e : Expr) (n : ℕ+) : ℕ := (e.eval n : ℕ)

@[simp] lemma val_var (n : ℕ+) : var.val n = n := rfl
@[simp] lemma val_const (a n : ℕ+) : (const a).val n = a := rfl
@[simp] lemma val_add (y z : Expr) (n : ℕ+) : (add y z).val n = y.val n + z.val n :=
  PNat.add_coe _ _
@[simp] lemma val_mul (y z : Expr) (n : ℕ+) : (mul y z).val n = y.val n * z.val n :=
  PNat.mul_coe _ _
@[simp] lemma val_pow (y z : Expr) (n : ℕ+) : (pow y z).val n = y.val n ^ z.val n :=
  PNat.pow_coe _ _

lemma val_pos (e : Expr) (n : ℕ+) : 0 < e.val n := PNat.pos _

theorem isNatural_eval (e : Expr) : IsNatural e.eval := by
  induction e with
  | var => exact IsNatural.id
  | const a => exact IsNatural.const a
  | add y z hy hz => exact IsNatural.add hy hz
  | mul y z hy hz => exact IsNatural.mul hy hz
  | pow y z hy hz => exact IsNatural.elev hy hz

theorem exists_expr {f : ℕ+ → ℕ+} (hf : IsNatural f) : ∃ e : Expr, e.eval = f := by
  induction hf with
  | id => exact ⟨var, rfl⟩
  | const c => exact ⟨const c, rfl⟩
  | add _ _ ih1 ih2 =>
    obtain ⟨e1, rfl⟩ := ih1; obtain ⟨e2, rfl⟩ := ih2; exact ⟨add e1 e2, rfl⟩
  | mul _ _ ih1 ih2 =>
    obtain ⟨e1, rfl⟩ := ih1; obtain ⟨e2, rfl⟩ := ih2; exact ⟨mul e1 e2, rfl⟩
  | elev _ _ ih1 ih2 =>
    obtain ⟨e1, rfl⟩ := ih1; obtain ⟨e2, rfl⟩ := ih2; exact ⟨pow e1 e2, rfl⟩

theorem isNatural_iff (f : ℕ+ → ℕ+) : IsNatural f ↔ ∃ e : Expr, e.eval = f :=
  ⟨exists_expr, fun ⟨e, he⟩ => he ▸ isNatural_eval e⟩

def IsConst (e : Expr) : Prop := ∃ c, ∀ n, e.eval n = c

def Reduced : Expr → Prop
  | var => True
  | const _ => True
  | add y z => ¬ (add y z).IsConst ∧ y.Reduced ∧ z.Reduced
  | mul y z => ¬ (mul y z).IsConst ∧ y.Reduced ∧ z.Reduced
  | pow y z => ¬ (pow y z).IsConst ∧ y.Reduced ∧ z.Reduced

noncomputable def reduce : Expr → Expr
  | var => var
  | const a => const a
  | add y z => by
      classical exact if (add y z).IsConst then const ((add y z).eval 1) else add y.reduce z.reduce
  | mul y z => by
      classical exact if (mul y z).IsConst then const ((mul y z).eval 1) else mul y.reduce z.reduce
  | pow y z => by
      classical exact if (pow y z).IsConst then const ((pow y z).eval 1) else pow y.reduce z.reduce

theorem eval_reduce (e : Expr) : e.reduce.eval = e.eval := by
  classical
  induction e with
  | var => rfl
  | const a => rfl
  | add y z hy hz =>
    simp only [reduce]
    split_ifs with h
    · obtain ⟨c, hc⟩ := h
      funext n
      have h1 := hc 1; have hn := hc n; simp only [eval] at h1 hn ⊢; rw [h1, hn]
    · funext n; simp only [eval, hy, hz]
  | mul y z hy hz =>
    simp only [reduce]
    split_ifs with h
    · obtain ⟨c, hc⟩ := h
      funext n
      have h1 := hc 1; have hn := hc n; simp only [eval] at h1 hn ⊢; rw [h1, hn]
    · funext n; simp only [eval, hy, hz]
  | pow y z hy hz =>
    simp only [reduce]
    split_ifs with h
    · obtain ⟨c, hc⟩ := h
      funext n
      have h1 := hc 1; have hn := hc n; simp only [eval] at h1 hn ⊢; rw [h1, hn]
    · funext n; simp only [eval, hy, hz]

theorem reduced_reduce (e : Expr) : e.reduce.Reduced := by
  classical
  induction e with
  | var => trivial
  | const a => trivial
  | add y z hy hz =>
    simp only [reduce]
    split_ifs with h
    · trivial
    · refine ⟨?_, hy, hz⟩
      intro ⟨c, hc⟩; apply h; refine ⟨c, fun n => ?_⟩
      have := hc n; simp only [eval, eval_reduce] at this; simpa [eval] using this
  | mul y z hy hz =>
    simp only [reduce]
    split_ifs with h
    · trivial
    · refine ⟨?_, hy, hz⟩
      intro ⟨c, hc⟩; apply h; refine ⟨c, fun n => ?_⟩
      have := hc n; simp only [eval, eval_reduce] at this; simpa [eval] using this
  | pow y z hy hz =>
    simp only [reduce]
    split_ifs with h
    · trivial
    · refine ⟨?_, hy, hz⟩
      intro ⟨c, hc⟩; apply h; refine ⟨c, fun n => ?_⟩
      have := hc n; simp only [eval, eval_reduce] at this; simpa [eval] using this

theorem exists_reduced {f : ℕ+ → ℕ+} (hf : IsNatural f) :
    ∃ e : Expr, e.Reduced ∧ e.eval = f := by
  obtain ⟨e, rfl⟩ := exists_expr hf
  exact ⟨e.reduce, reduced_reduce e, eval_reduce e⟩

def IsConstLeaf : Expr → Prop
  | const _ => True
  | _ => False

instance : DecidablePred IsConstLeaf := fun e => by
  cases e <;> simp only [IsConstLeaf] <;> infer_instance

lemma IsConstLeaf.isConst {z : Expr} (h : z.IsConstLeaf) : z.IsConst := by
  cases z <;> simp only [IsConstLeaf] at h
  exact ⟨_, fun _ => rfl⟩

lemma Reduced.isConstLeaf_of_isConst {z : Expr} (hr : z.Reduced) (hc : z.IsConst) :
    z.IsConstLeaf := by
  cases z with
  | var =>
    obtain ⟨c, hc⟩ := hc
    have h1 := hc 1; have h2 := hc 2
    simp only [eval] at h1 h2; rw [← h2] at h1; exact absurd h1 (by decide)
  | const a => trivial
  | add y z => exact absurd hc hr.1
  | mul y z => exact absurd hc hr.1
  | pow y z => exact absurd hc hr.1

noncomputable def depth : Expr → ℕ
  | var => 0
  | const _ => 0
  | add y z => max y.depth z.depth
  | mul y z => max y.depth z.depth
  | pow y z => by classical exact if z.IsConst then y.depth else max y.depth (z.depth + 1)

end Expr

def HasDepthLE (f : ℕ+ → ℕ+) (d : ℕ) : Prop :=
  ∃ e : Expr, e.Reduced ∧ e.eval = f ∧ e.depth ≤ d

theorem _root_.SPCL.IsNatural.monotone {f : ℕ+ → ℕ+} (hf : IsNatural f) : Monotone f :=
  (isNatural_constOrStrictMono hf).monotone

theorem _root_.StrictMono.le_pnat {f : ℕ+ → ℕ+} (hf : StrictMono f) (n : ℕ+) : n ≤ f n := by
  induction n using PNat.recOn with
  | one => exact one_le
  | succ n ih =>
    have : f n < f (n + 1) := hf (PNat.lt_add_right n 1)
    have h1 : (n : ℕ) ≤ f n := ih
    have h2 : (f n : ℕ) < f (n + 1) := this
    show ((n + 1 : ℕ+) : ℕ) ≤ f (n + 1)
    rw [PNat.add_coe, PNat.one_coe]; omega

theorem _root_.SPCL.IsNatural.le_apply {f : ℕ+ → ℕ+} (hf : IsNatural f) (hnc : ¬ ∃ c, ∀ n, f n = c)
    (n : ℕ+) : n ≤ f n :=
  (hf.strictMono_of_not_const hnc).le_pnat n

namespace Expr

lemma val_mono (e : Expr) {m n : ℕ+} (h : n ≤ m) : e.val n ≤ e.val m := by
  have := (isNatural_eval e).monotone h
  exact_mod_cast this

lemma le_val (e : Expr) (hnc : ¬ e.IsConst) (n : ℕ+) : (n : ℕ) ≤ e.val n := by
  have := (isNatural_eval e).le_apply hnc n
  exact_mod_cast this

end Expr

def aPart (M a : ℕ) : ℕ := Nat.gcd M (a ^ M)

def bPart (M a : ℕ) : ℕ := M / aPart M a

lemma aPart_dvd (M a : ℕ) : aPart M a ∣ M := Nat.gcd_dvd_left _ _

lemma aPart_pos {M : ℕ} (hM : 0 < M) (a : ℕ) : 0 < aPart M a := Nat.gcd_pos_of_pos_left _ hM

lemma aPart_mul_bPart (M a : ℕ) : aPart M a * bPart M a = M :=
  Nat.mul_div_cancel' (aPart_dvd M a)

lemma bPart_dvd (M a : ℕ) : bPart M a ∣ M := Dvd.intro_left _ (aPart_mul_bPart M a)

lemma bPart_pos {M : ℕ} (hM : 0 < M) (a : ℕ) : 0 < bPart M a :=
  Nat.pos_of_ne_zero fun h => by
    have := aPart_mul_bPart M a; rw [h, mul_zero] at this; omega

lemma prime_dvd_of_dvd_aPart {M a p : ℕ} (hp : p.Prime) (h : p ∣ aPart M a) : p ∣ a :=
  hp.dvd_of_dvd_pow ((h.trans (Nat.gcd_dvd_right _ _)))

lemma factorization_aPart {M a p : ℕ} (hM : 0 < M) (ha : 0 < a) (hp : p.Prime) (hpa : p ∣ a) :
    (aPart M a).factorization p = M.factorization p := by
  unfold aPart
  rw [Nat.factorization_gcd hM.ne' (pow_pos ha M).ne', Finsupp.inf_apply,
    Nat.factorization_pow]
  have h1 : M.factorization p < M := Nat.factorization_lt p hM.ne'
  have h2 : 1 ≤ a.factorization p := (hp.dvd_iff_one_le_factorization ha.ne').mp hpa
  simp only [Finsupp.smul_apply, smul_eq_mul]
  exact inf_eq_left.mpr (by nlinarith)

lemma coprime_bPart {M a : ℕ} (hM : 0 < M) (ha : 0 < a) : Nat.Coprime (bPart M a) a := by
  rw [Nat.coprime_comm, Nat.Coprime, ← Nat.coprime_iff_gcd_eq_one]
  apply Nat.coprime_of_dvd
  intro p hp hpa hpB
  have hB := bPart_pos hM a
  have hfac := factorization_aPart hM ha hp hpa
  have hmul := aPart_mul_bPart M a
  have : M.factorization p = (aPart M a).factorization p + (bPart M a).factorization p := by
    conv_lhs => rw [← hmul]
    rw [Nat.factorization_mul (aPart_pos hM a).ne' hB.ne']; rfl
  have h1 : 1 ≤ (bPart M a).factorization p := (hp.dvd_iff_one_le_factorization hB.ne').mp hpB
  omega

lemma coprime_aPart_bPart {M a : ℕ} (hM : 0 < M) (ha : 0 < a) :
    Nat.Coprime (aPart M a) (bPart M a) := by
  apply Nat.coprime_of_dvd
  intro p hp hpA hpB
  have hpa := prime_dvd_of_dvd_aPart hp hpA
  have := Nat.Coprime.coprime_dvd_left hpB (coprime_bPart hM ha)
  exact hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd this hpa)

theorem aPart_largest {M a d : ℕ} (hM : 0 < M) (ha : 0 < a) (hdM : d ∣ M)
    (hd : ∀ p, p.Prime → p ∣ d → p ∣ a) : d ∣ aPart M a := by
  have hd0 : d ≠ 0 := fun h => by rw [h] at hdM; exact hM.ne' (zero_dvd_iff.mp hdM)
  apply Nat.dvd_gcd hdM
  rw [← Nat.factorization_le_iff_dvd hd0 (pow_pos ha M).ne']
  intro p
  by_cases hp : p.Prime
  · by_cases hpd : p ∣ d
    · rw [Nat.factorization_pow]
      have h1 := (Nat.factorization_le_iff_dvd hd0 hM.ne').mpr hdM p
      have h2 : M.factorization p < M := Nat.factorization_lt p hM.ne'
      have h3 : 1 ≤ a.factorization p :=
        (hp.dvd_iff_one_le_factorization ha.ne').mp (hd p hp hpd)
      simp only [Finsupp.smul_apply, smul_eq_mul]
      nlinarith
    · rw [Nat.factorization_eq_zero_of_not_dvd hpd]; exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; exact Nat.zero_le _

lemma aPart_prime_factors (M a : ℕ) : ∀ p, p.Prime → p ∣ aPart M a → p ∣ a :=
  fun _ hp h => prime_dvd_of_dvd_aPart hp h

lemma pow_carmichael_modEq {a M : ℕ} (h : Nat.Coprime a M) : a ^ carmichael M ≡ 1 [MOD M] := by
  have := congrArg Units.val (pow_carmichael (ZMod.unitOfCoprime a h))
  simp only [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one] at this
  rw [← ZMod.natCast_eq_natCast_iff]; push_cast; exact this

lemma pow_modEq_of_modEq_carmichael {a M X X' : ℕ} (h : Nat.Coprime a M)
    (hX : X ≡ X' [MOD carmichael M]) : a ^ X ≡ a ^ X' [MOD M] := by
  have key : ∀ Y, a ^ Y ≡ a ^ (Y % carmichael M) [MOD M] := by
    intro Y
    conv_lhs => rw [← Nat.div_add_mod Y (carmichael M), pow_add, pow_mul]
    calc (a ^ carmichael M) ^ (Y / carmichael M) * a ^ (Y % carmichael M)
        ≡ 1 ^ (Y / carmichael M) * a ^ (Y % carmichael M) [MOD M] :=
          ((pow_carmichael_modEq h).pow _).mul_right _
      _ = a ^ (Y % carmichael M) := by rw [one_pow, one_mul]
  exact (key X).trans (hX ▸ (key X').symm)

lemma dvd_of_factorization_le {A N : ℕ} (hA : 0 < A) (hN : 0 < N)
    (h : ∀ p, p.Prime → p ∣ A → A.factorization p ≤ N.factorization p) : A ∣ N := by
  rw [← Nat.factorization_le_iff_dvd hA.ne' hN.ne']
  intro p
  by_cases hp : p.Prime
  · by_cases hpA : p ∣ A
    · exact h p hp hpA
    · rw [Nat.factorization_eq_zero_of_not_dvd hpA]; exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; exact Nat.zero_le _

theorem pow_congr_tower {M a b X X' : ℕ} (hM : 0 < M) (ha : 0 < a) (hb : 0 < b)
    (hab : b ≡ a [MOD M]) (hX1 : 1 ≤ X) (hXX' : X ≤ X')
    (hlam : X ≡ X' [MOD carmichael (bPart M a)])
    (hreq : ∀ p, p.Prime → p ∣ aPart M a → M.factorization p ≤ X * a.factorization p) :
    b ^ X' ≡ a ^ X [MOD M] := by
  have hsplit := aPart_mul_bPart M a
  have hcop := coprime_aPart_bPart hM ha
  rw [← hsplit]
  refine (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨?_, ?_⟩
  ·
    have hApos := aPart_pos hM a
    have hAa : aPart M a ∣ a ^ X := by
      apply dvd_of_factorization_le hApos (pow_pos ha X)
      intro p hp hpA
      rw [factorization_aPart hM ha hp (prime_dvd_of_dvd_aPart hp hpA), Nat.factorization_pow]
      simpa using hreq p hp hpA
    have hAb : aPart M a ∣ b ^ X' := by
      apply dvd_of_factorization_le hApos (pow_pos hb X')
      intro p hp hpA
      have hpa := prime_dvd_of_dvd_aPart hp hpA
      rw [factorization_aPart hM ha hp hpa, Nat.factorization_pow]
      simp only [Finsupp.smul_apply, smul_eq_mul]
      set e := M.factorization p
      set t := min e (a.factorization p)
      have hta : p ^ t ∣ a :=
        (pow_dvd_pow p (min_le_right _ _)).trans (Nat.ordProj_dvd a p)
      have htM : p ^ t ∣ M :=
        (pow_dvd_pow p (min_le_left _ _)).trans (Nat.ordProj_dvd M p)
      have htb : p ^ t ∣ b := ((hab.of_dvd htM).dvd_iff (dvd_refl _)).mpr hta
      have hvb : t ≤ b.factorization p := (hp.pow_dvd_iff_le_factorization hb.ne').mp htb
      have hreq' := hreq p hp hpA
      rcases min_choice e (a.factorization p) with h | h
      · have ht : t = e := h
        rw [ht] at hvb; nlinarith
      · have ht : t = a.factorization p := h
        rw [ht] at hvb; nlinarith
    exact (Nat.modEq_zero_iff_dvd.mpr hAb).trans (Nat.modEq_zero_iff_dvd.mpr hAa).symm
  ·
    have hcopB : Nat.Coprime a (bPart M a) := (coprime_bPart hM ha).symm
    have hb' : b ≡ a [MOD bPart M a] := hab.of_dvd (bPart_dvd M a)
    calc b ^ X' ≡ a ^ X' [MOD bPart M a] := hb'.pow _
      _ ≡ a ^ X [MOD bPart M a] := (pow_modEq_of_modEq_carmichael hcopB hlam).symm

end SPrimes
