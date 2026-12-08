import SPrimes.InfinityBurnside

/-!
# Evaluation at `Z/p`-sets (paper v68, Section 10, Proposition `prop:burnside`), the paper's route

For a group `G` of prime order `p` (here `G = Z/p`, written multiplicatively) and a finite `G`-set `X`,
`τ(X)` is the number of elements and `φ(X)` the number of fixed points.

* `card_eq_phi_add`: `τ(X) = φ(X) + p · #(free orbits)`, hence `τ(X) ≡ φ(X) (mod p)` (`tau_modEq_phi`).
* `phi_sum`, `phi_prod`: disjoint unions and products add and multiply `φ` (and `τ`).
* `tau_maps`, `phi_maps`: formula (eq:burnside) for the set `Y^X` of all maps with the conjugation
  action, `τ(Y^X) = τ(Y)^τ(X)`, `φ(Y^X) = φ(Y)^φ(X) τ(Y)^((τ(X) - φ(X))/p)`: a fixed point is an
  equivariant map (`fixed_conj_iff`), determined by its values on orbit representatives
  (`equivariantEquiv`), a fixed point of `Y` on a fixed orbit and any point of `Y` on a free orbit.
* `Expr.zpEval p E n`: the `Z/p`-set obtained by evaluating `E` on `{1, …, n} ⊔ Z/p` (`n` fixed points, one
  free orbit), reading `+, ×, ^` as disjoint union, product, set of maps, constants as trivial `Z/p`-sets.
* `zpEval_tau_phi`: by induction on `E` and (eq:burnside), the `Z/p`-set at a node has `τ_x(n)` elements
  and `φ_x(n)` fixed points (`Expr.tauPhi` of `InfinityBurnside`, the numbers of the proposition).
* `zpEval_tau`: `τ(n) = f(n + p)`.
* `prop_burnside_Zp`: Proposition `prop:burnside`, derived from the evaluation and the formula.
-/

noncomputable section

namespace SPrimes.ZpSets

open MulAction

section General

variable {G : Type} [Group G]

/-- `φ(X)`, the number of fixed points of a `G`-set. -/
def phi (G : Type) [Group G] (X : Type) [MulAction G X] : ℕ :=
  Nat.card {x : X // ∀ g : G, g • x = x}

/-- For `G` of prime order, a point is fixed by `G` or has trivial stabilizer. -/
lemma dichotomy [Fact (Nat.card G).Prime] {X : Type} [MulAction G X] (x : X) :
    (∀ g : G, g • x = x) ∨ (∀ g : G, g • x = x → g = 1) := by
  rcases (stabilizer G x).eq_bot_or_eq_top_of_prime_card with h | h
  · right; intro g hg
    have : g ∈ stabilizer G x := hg
    rw [h] at this; exact (Subgroup.mem_bot).1 this
  · left; intro g
    have : g ∈ stabilizer G x := by rw [h]; trivial
    exact this

variable {X : Type} [MulAction G X]

/-- An orbit is fixed when its representative is a fixed point. -/
def FixedOrbit (ω : orbitRel.Quotient G X) : Prop := ∀ g : G, g • ω.out = ω.out

lemma exists_smul_out (x : X) :
    ∃ g : G, g • (Quotient.mk'' x : orbitRel.Quotient G X).out = x := by
  have h := Quotient.mk_out' (s₁ := orbitRel G X) x
  rw [orbitRel_apply] at h
  obtain ⟨g, hg⟩ := h
  exact ⟨g⁻¹, by rw [← hg]; simp⟩

lemma mk_smul (h : G) (x : X) :
    (Quotient.mk'' (h • x) : orbitRel.Quotient G X) = Quotient.mk'' x :=
  Quotient.sound' ((orbitRel_apply).2 (mem_orbit x h))

lemma out_mk_fixed (x : X) (hx : ∀ g : G, g • x = x) :
    (Quotient.mk'' x : orbitRel.Quotient G X).out = x := by
  obtain ⟨a, ha⟩ := exists_smul_out (G := G) x
  have h2 : (Quotient.mk'' x : orbitRel.Quotient G X).out = a⁻¹ • x := by
    rw [eq_inv_smul_iff]; exact ha
  rw [h2, hx]

/-- Fixed orbits correspond to fixed points. -/
lemma card_fixedOrbit :
    Nat.card {ω : orbitRel.Quotient G X // FixedOrbit ω} = phi G X := by
  unfold phi
  refine Nat.card_congr
    { toFun := fun ω => ⟨ω.1.out, ω.2⟩
      invFun := fun x => ⟨Quotient.mk'' x.1, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro g
    show g • (Quotient.mk'' x.1 : orbitRel.Quotient G X).out = (Quotient.mk'' x.1 : orbitRel.Quotient G X).out
    rw [out_mk_fixed x.1 x.2]; exact x.2 g
  · intro ω; exact Subtype.ext (Quotient.out_eq' ω.1)
  · intro x
    apply Subtype.ext
    exact out_mk_fixed x.1 x.2

lemma card_orbit_fixed (ω : orbitRel.Quotient G X) (h : FixedOrbit ω) :
    Nat.card (orbit G ω.out) = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun a b => ?_⟩, ⟨⟨ω.out, mem_orbit_self _⟩⟩⟩
  obtain ⟨g, hg⟩ := a.2
  obtain ⟨g', hg'⟩ := b.2
  simp only at hg hg'
  apply Subtype.ext
  rw [← hg, ← hg', h g, h g']

variable [Fact (Nat.card G).Prime]

instance (priority := 100) finite_of_fact : Finite G :=
  Nat.finite_of_card_ne_zero (Fact.out : (Nat.card G).Prime).ne_zero

lemma free_of_not_fixed (ω : orbitRel.Quotient G X) (h : ¬ FixedOrbit ω) :
    ∀ g : G, g • ω.out = ω.out → g = 1 := by
  rcases dichotomy (G := G) ω.out with h' | h'
  · exact absurd h' h
  · exact h'

lemma card_orbit_free (ω : orbitRel.Quotient G X) (h : ¬ FixedOrbit ω) :
    Nat.card (orbit G ω.out) = Nat.card G := by
  have hfree := free_of_not_fixed ω h
  have hinj : Function.Injective (fun g : G => g • ω.out) := by
    intro a b hab
    have : (b⁻¹ * a) • ω.out = ω.out := by
      simp only at hab; rw [mul_smul, hab, inv_smul_smul]
    have := hfree _ this
    rw [inv_mul_eq_one] at this; exact this.symm
  exact (Nat.card_congr (Equiv.ofInjective _ hinj)).symm

/-- `τ(X) = φ(X) + p · #(free orbits)`. -/
theorem card_eq_phi_add [Finite X] :
    Nat.card X = phi G X +
      Nat.card G * Nat.card {ω : orbitRel.Quotient G X // ¬ FixedOrbit ω} := by
  classical
  haveI : Fintype (orbitRel.Quotient G X) := Fintype.ofFinite _
  rw [Nat.card_congr (selfEquivSigmaOrbits G X), Nat.card_sigma,
    ← (Equiv.sumCompl (fun ω : orbitRel.Quotient G X => FixedOrbit ω)).sum_comp,
    Fintype.sum_sum_type]
  simp only [Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr]
  rw [Finset.sum_congr rfl
      (fun (a : {ω : orbitRel.Quotient G X // FixedOrbit ω}) _ => card_orbit_fixed a.1 a.2),
    Finset.sum_congr rfl
      (fun (b : {ω : orbitRel.Quotient G X // ¬ FixedOrbit ω}) _ => card_orbit_free b.1 b.2)]
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, Fintype.card_eq_nat_card]
  rw [card_fixedOrbit, mul_comm]

/-- `τ(X) ≡ φ(X) (mod p)`. -/
theorem tau_modEq_phi [Finite X] : Nat.card X ≡ phi G X [MOD Nat.card G] := by
  rw [Nat.ModEq, card_eq_phi_add (G := G) (X := X)]
  exact Nat.add_mul_mod_self_left (phi G X) (Nat.card G) _

omit [Fact (Nat.card G).Prime] in
theorem phi_le [Finite X] : phi G X ≤ Nat.card X :=
  Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

/-! ### Maps `X → Y` with the conjugation action -/

omit [Fact (Nat.card G).Prime] in
/-- The conjugation action on `Y^X`: `(g • F)(x) = g • F(g⁻¹ • x)`. -/
abbrev conjAct (X Y : Type) [MulAction G X] [MulAction G Y] : MulAction G (X → Y) where
  smul g F := fun x => g • F (g⁻¹ • x)
  one_smul F := by funext x; show (1 : G) • F ((1 : G)⁻¹ • x) = F x; simp
  mul_smul g h F := by
    funext x
    show (g * h) • F ((g * h)⁻¹ • x) = g • (h • F (h⁻¹ • (g⁻¹ • x)))
    rw [mul_smul, mul_inv_rev, mul_smul]

variable {Y : Type} [MulAction G Y]

omit [Fact (Nat.card G).Prime] in
/-- A fixed point of `Y^X` is an equivariant map. -/
lemma fixed_conj_iff (F : X → Y) :
    (∀ g : G, (conjAct X Y).smul g F = F) ↔ ∀ (g : G) (x : X), F (g • x) = g • F x := by
  constructor
  · intro h g x
    have := congrFun (h g) (g • x)
    change g • F (g⁻¹ • g • x) = F (g • x) at this
    rw [inv_smul_smul] at this; exact this.symm
  · intro h g; funext x
    change g • F (g⁻¹ • x) = F x
    rw [← h, smul_inv_smul]

omit [Fact (Nat.card G).Prime] in
lemma equivariant_aux (s : orbitRel.Quotient G X → Y)
    (hs : ∀ ω (g : G), g • ω.out = ω.out → g • s ω = s ω) (h : G) (x : X) (a b : G)
    (ha : a • (Quotient.mk'' x : orbitRel.Quotient G X).out = x)
    (hb : b • (Quotient.mk'' (h • x) : orbitRel.Quotient G X).out = h • x) :
    b • s (Quotient.mk'' (h • x)) = h • a • s (Quotient.mk'' x) := by
  rw [mk_smul] at hb ⊢
  set o := (Quotient.mk'' x : orbitRel.Quotient G X).out with ho
  have hc : ((h * a)⁻¹ * b) • o = o := by
    rw [mul_smul, hb, ← ha, ← mul_smul h a, inv_smul_smul]
  have := hs _ _ hc
  rw [mul_smul, inv_smul_eq_iff] at this
  rw [this, mul_smul]

omit [Fact (Nat.card G).Prime] in
lemma equivariant_aux2 (s : orbitRel.Quotient G X → Y)
    (hs : ∀ ω (g : G), g • ω.out = ω.out → g • s ω = s ω) (ω : orbitRel.Quotient G X) (c : G)
    (hc : c • (Quotient.mk'' ω.out : orbitRel.Quotient G X).out = ω.out) :
    c • s (Quotient.mk'' ω.out) = s ω := by
  have h1 : (Quotient.mk'' ω.out : orbitRel.Quotient G X) = ω := Quotient.out_eq' ω
  rw [h1] at hc ⊢
  exact hs ω c hc

omit [Fact (Nat.card G).Prime] in
/-- Equivariant maps are determined by their values on orbit representatives. -/
def equivariantEquiv :
    {F : X → Y // ∀ (g : G) (x : X), F (g • x) = g • F x} ≃
      {s : orbitRel.Quotient G X → Y //
        ∀ ω (g : G), g • ω.out = ω.out → g • s ω = s ω} where
  toFun F := ⟨fun ω => F.1 ω.out, fun ω g hg => by rw [← F.2, hg]⟩
  invFun s := ⟨fun x => Classical.choose (exists_smul_out (G := G) x) • s.1 (Quotient.mk'' x),
    fun h x => equivariant_aux s.1 s.2 h x _ _ (Classical.choose_spec (exists_smul_out (G := G) x))
      (Classical.choose_spec (exists_smul_out (G := G) (h • x)))⟩
  left_inv F := by
    apply Subtype.ext; funext x
    have ha := Classical.choose_spec (exists_smul_out (G := G) x)
    show Classical.choose (exists_smul_out (G := G) x) •
      F.1 (Quotient.mk'' x : orbitRel.Quotient G X).out = F.1 x
    rw [← F.2, ha]
  right_inv s := by
    apply Subtype.ext; funext ω
    exact equivariant_aux2 s.1 s.2 ω _ (Classical.choose_spec (exists_smul_out (G := G) ω.out))

omit [Fact (Nat.card G).Prime] in
lemma card_T_fixed (ω : orbitRel.Quotient G X) (h : FixedOrbit ω) :
    Nat.card {y : Y // ∀ g : G, g • ω.out = ω.out → g • y = y} = phi G Y :=
  Nat.card_congr (Equiv.subtypeEquivRight (fun y => ⟨fun hy g => hy g (h g), fun hy g _ => hy g⟩))

lemma card_T_free (ω : orbitRel.Quotient G X) (h : ¬ FixedOrbit ω) :
    Nat.card {y : Y // ∀ g : G, g • ω.out = ω.out → g • y = y} = Nat.card Y :=
  Nat.card_congr (Equiv.subtypeUnivEquiv
    (fun y g hg => by rw [free_of_not_fixed ω h g hg, one_smul]))

/-- Formula (eq:burnside), the number of equivariant maps. -/
theorem card_equivariant [Finite X] :
    Nat.card {F : X → Y // ∀ (g : G) (x : X), F (g • x) = g • F x} =
      phi G Y ^ phi G X * Nat.card Y ^ ((Nat.card X - phi G X) / Nat.card G) := by
  classical
  haveI : Fintype (orbitRel.Quotient G X) := Fintype.ofFinite _
  rw [Nat.card_congr ((equivariantEquiv (G := G)).trans (Equiv.subtypePiEquivPi
    (β := fun _ => Y) (p := fun (ω : orbitRel.Quotient G X) (y : Y) => ∀ g : G, g • ω.out = ω.out → g • y = y))), Nat.card_pi,
    ← (Equiv.sumCompl (fun ω : orbitRel.Quotient G X => FixedOrbit ω)).prod_comp,
    Fintype.prod_sum_type]
  simp only [Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr]
  rw [Finset.prod_congr rfl
      (fun (a : {ω : orbitRel.Quotient G X // FixedOrbit ω}) _ => card_T_fixed (Y := Y) a.1 a.2),
    Finset.prod_congr rfl
      (fun (b : {ω : orbitRel.Quotient G X // ¬ FixedOrbit ω}) _ => card_T_free (Y := Y) b.1 b.2)]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_eq_nat_card]
  rw [card_fixedOrbit]
  congr 2
  have := card_eq_phi_add (G := G) (X := X)
  have hp : 0 < Nat.card G := (Fact.out : (Nat.card G).Prime).pos
  rw [this, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ hp]

/-- Formula (eq:burnside) for `φ(Y^X)` with the conjugation action. -/
theorem phi_maps [Finite X] :
    @phi G _ (X → Y) (conjAct X Y) =
      phi G Y ^ phi G X * Nat.card Y ^ ((Nat.card X - phi G X) / Nat.card G) := by
  rw [← card_equivariant]
  unfold phi
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun F => fixed_conj_iff F))

omit [Fact (Nat.card G).Prime] in
/-- Formula (eq:burnside) for `τ(Y^X)`. -/
theorem tau_maps [Finite X] : Nat.card (X → Y) = Nat.card Y ^ Nat.card X := Nat.card_fun

omit [Fact (Nat.card G).Prime] in
theorem phi_sum [Finite X] [Finite Y] : phi G (X ⊕ Y) = phi G X + phi G Y := by
  unfold phi
  rw [Nat.card_congr Equiv.subtypeSum, Nat.card_sum]
  congr 1
  · exact Nat.card_congr (Equiv.subtypeEquivRight (fun x => by simp [Sum.smul_inl]))
  · exact Nat.card_congr (Equiv.subtypeEquivRight (fun x => by simp [Sum.smul_inr]))

omit [Fact (Nat.card G).Prime] in
theorem phi_prod [Finite X] [Finite Y] : phi G (X × Y) = phi G X * phi G Y := by
  unfold phi
  rw [← Nat.card_prod]
  refine Nat.card_congr ((Equiv.subtypeEquivRight (fun c => ?_)).trans
    (Equiv.subtypeProdEquivProd (p := fun x : X => ∀ g : G, g • x = x)
      (q := fun y : Y => ∀ g : G, g • y = y)))
  simp only [Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, forall_and]

end General

/-! ### Finite `G`-sets -/

/-- A finite set with an action of `G`. -/
structure GSet (G : Type) [Group G] where
  α : Type
  [fin : Finite α]
  [act : MulAction G α]

attribute [instance] GSet.fin GSet.act

variable {G : Type} [Group G]

/-- The trivial action. -/
abbrev trivAct (G α : Type) [Group G] : MulAction G α where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- A finite set with trivial action (constants of the paper). -/
def GSet.triv (G : Type) [Group G] (n : ℕ) : GSet G := @GSet.mk G _ (Fin n) _ (trivAct G (Fin n))

/-- `G` acting on itself (one free orbit). -/
def GSet.reg (G : Type) [Group G] [Finite G] : GSet G := ⟨G⟩

def GSet.sum (A B : GSet G) : GSet G := ⟨A.α ⊕ B.α⟩
def GSet.prod (A B : GSet G) : GSet G := ⟨A.α × B.α⟩
/-- The set `Y^X` of all maps `X → Y`, with `G` acting by conjugation. -/
def GSet.maps (X Y : GSet G) : GSet G := @GSet.mk G _ (X.α → Y.α) _ (conjAct X.α Y.α)

/-- `τ`, the number of elements. -/
def GSet.tau (A : GSet G) : ℕ := Nat.card A.α
/-- `φ`, the number of fixed points. -/
def GSet.phi (A : GSet G) : ℕ := ZpSets.phi G A.α

lemma GSet.tau_sum (A B : GSet G) : (A.sum B).tau = A.tau + B.tau := Nat.card_sum
lemma GSet.phi_sum (A B : GSet G) : (A.sum B).phi = A.phi + B.phi := ZpSets.phi_sum
lemma GSet.tau_prod (A B : GSet G) : (A.prod B).tau = A.tau * B.tau := Nat.card_prod _ _
lemma GSet.phi_prod (A B : GSet G) : (A.prod B).phi = A.phi * B.phi := ZpSets.phi_prod
lemma GSet.tau_maps (A B : GSet G) : (A.maps B).tau = B.tau ^ A.tau := Nat.card_fun
lemma GSet.phi_maps [Fact (Nat.card G).Prime] (A B : GSet G) :
    (A.maps B).phi = B.phi ^ A.phi * B.tau ^ ((A.tau - A.phi) / Nat.card G) :=
  ZpSets.phi_maps (X := A.α) (Y := B.α)
lemma GSet.triv_tau (n : ℕ) : (GSet.triv G n).tau = n := by
  show Nat.card (Fin n) = n; simp
lemma GSet.triv_phi (n : ℕ) : (GSet.triv G n).phi = n := by
  have : Nat.card {x : (GSet.triv G n).α // ∀ g : G, g • x = x} = Nat.card (GSet.triv G n).α :=
    Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ _ => rfl))
  exact this.trans (GSet.triv_tau n)
lemma GSet.reg_tau [Finite G] : (GSet.reg G).tau = Nat.card G := rfl
lemma GSet.reg_phi [Finite G] [Nontrivial G] : (GSet.reg G).phi = 0 := by
  show Nat.card {x : G // ∀ g : G, g • x = x} = 0
  haveI : IsEmpty {x : G // ∀ g : G, g • x = x} := ⟨fun x => by
    obtain ⟨g, hg⟩ := exists_ne (1 : G)
    have h := x.2 g
    rw [smul_eq_mul] at h
    exact hg (mul_right_cancel (h.trans (one_mul _).symm))⟩
  exact Nat.card_of_isEmpty

/-- The group `Z/p`, written multiplicatively. -/
abbrev Zp (p : ℕ) := Multiplicative (ZMod p)

lemma card_Zp (p : ℕ) [NeZero p] : Nat.card (Zp p) = p := by
  show Nat.card (ZMod p) = p
  rw [Nat.card_eq_fintype_card, ZMod.card]

instance instNeZero (p : ℕ) [Fact p.Prime] : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩

instance instFactCard (p : ℕ) [Fact p.Prime] : Fact (Nat.card (Zp p)).Prime :=
  ⟨by rw [card_Zp]; exact Fact.out⟩

end SPrimes.ZpSets

namespace SPrimes.Expr

open SPrimes.ZpSets

/-- Evaluation of the expression `E` on the `Z/p`-set `{1, …, n} ⊔ Z/p`: `+, ×, ^` are read as disjoint
union, product and set of maps, constants as sets with trivial action. -/
def zpEval (p : ℕ) [NeZero p] : Expr → ℕ → GSet (Zp p)
  | var, n => (GSet.triv (Zp p) n).sum (GSet.reg (Zp p))
  | const a, _ => GSet.triv (Zp p) a
  | add y z, n => (y.zpEval p n).sum (z.zpEval p n)
  | mul y z, n => (y.zpEval p n).prod (z.zpEval p n)
  | pow y z, n => GSet.maps (z.zpEval p n) (y.zpEval p n)

end SPrimes.Expr

namespace SPrimes.ZpSets

open SPrimes

variable {p : ℕ} [Fact p.Prime]

/-- The paper's induction: the `Z/p`-set attached to a node `x` has `τ_x(n)` elements and `φ_x(n)` fixed
points. -/
theorem zpEval_tau_phi (E : Expr) (n : ℕ) :
    (E.zpEval p n).tau = (E.tauPhi p n).1 ∧ (E.zpEval p n).phi = (E.tauPhi p n).2 := by
  induction E with
  | var =>
    simp only [Expr.zpEval, Expr.tauPhi, GSet.tau_sum, GSet.phi_sum, GSet.triv_tau, GSet.triv_phi,
      GSet.reg_tau, GSet.reg_phi, card_Zp, Nat.add_zero, and_self]
  | const a => exact ⟨GSet.triv_tau _, GSet.triv_phi _⟩
  | add y z ihy ihz =>
    simp only [Expr.zpEval, Expr.tauPhi, GSet.tau_sum, GSet.phi_sum, ihy.1, ihy.2, ihz.1, ihz.2,
      and_self]
  | mul y z ihy ihz =>
    simp only [Expr.zpEval, Expr.tauPhi, GSet.tau_prod, GSet.phi_prod, ihy.1, ihy.2, ihz.1, ihz.2,
      and_self]
  | pow y z ihy ihz =>
    simp only [Expr.zpEval, Expr.tauPhi, GSet.tau_maps, GSet.phi_maps, card_Zp, ihy.1, ihy.2, ihz.1,
      ihz.2, and_self]

/-- `τ(n) = f(n + p)`: the number of elements of the evaluation. -/
theorem zpEval_tau (E : Expr) (n : ℕ+) :
    (E.zpEval p n).tau = E.val ⟨n + p, by have := n.pos; omega⟩ := by
  induction E with
  | var =>
    simp only [Expr.zpEval, GSet.tau_sum, GSet.triv_tau, GSet.reg_tau, card_Zp]; rfl
  | const a => exact GSet.triv_tau _
  | add y z ihy ihz => rw [Expr.zpEval, GSet.tau_sum, Expr.val_add, ihy, ihz]
  | mul y z ihy ihz => rw [Expr.zpEval, GSet.tau_prod, Expr.val_mul, ihy, ihz]
  | pow y z ihy ihz => rw [Expr.zpEval, GSet.tau_maps, Expr.val_pow, ihy, ihz]

end SPrimes.ZpSets

namespace SPrimes

open ZpSets

/-- Proposition 10.14 (`prop:burnside`), by the paper's route: evaluation of `E` on the `Z/p`-set
`{1, …, n} ⊔ Z/p` and formula (eq:burnside). At the root `τ(n) = f(n + p)` and `f(n + p) ≡ φ(n) (mod p)`;
`τ - φ` is a non-negative multiple of `p`. -/
theorem prop_burnside_Zp {p : ℕ} (hp : p.Prime) (E : Expr) (n : ℕ+) :
    (E.tauPhi p n).1 = E.val ⟨n + p, by have := n.pos; omega⟩ ∧
    E.val ⟨n + p, by have := n.pos; omega⟩ ≡ (E.tauPhi p n).2 [MOD p] ∧
    (E.tauPhi p n).2 ≤ (E.tauPhi p n).1 ∧ p ∣ (E.tauPhi p n).1 - (E.tauPhi p n).2 := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨h1, h2⟩ := zpEval_tau_phi (p := p) E n
  have h3 := zpEval_tau (p := p) E n
  have hmod : (E.zpEval p n).tau ≡ (E.zpEval p n).phi [MOD p] := by
    have := tau_modEq_phi (G := Zp p) (X := (E.zpEval p n).α)
    rwa [card_Zp] at this
  have hle : (E.zpEval p n).phi ≤ (E.zpEval p n).tau := phi_le
  rw [h1, h2] at hmod hle
  rw [h1] at h3
  exact ⟨h3, h3 ▸ hmod, hle, (Nat.modEq_iff_dvd' hle).mp hmod.symm⟩

end SPrimes

#print axioms SPrimes.ZpSets.card_equivariant
#print axioms SPrimes.ZpSets.phi_maps
#print axioms SPrimes.ZpSets.zpEval_tau_phi
#print axioms SPrimes.prop_burnside_Zp
