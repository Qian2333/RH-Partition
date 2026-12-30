import Lib.PadicHodge.Crystalline.HodgeTateForms

noncomputable section

namespace New.Period

section HodgeFrame

open Matrix nonZeroDivisors BdRPlus IsDiscreteValuationRing IsScalarTower Finset RingHom Function
  Units Filter algebraMap

variable {p : ℕ} [ThePrime p] {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Type*} [CommRing A]
  [Algebra A (PadicAlgCl p)] [Algebra A BdR] [IsScalarTower A (PadicAlgCl p) BdR]

noncomputable def hodgeMatrix (W : Matrix ι ι BdRPlus) (k : ι → ℤ) : Matrix ι ι BdR :=
  W.map (↑) * diagonal fun i ↦ ((tUnit ^ k i : BdRˣ) : BdR)

def IsHodgeTateFrame (N P : Matrix ι ι ℂ_[p]) (k : ι → ℤ) (g : Gp p) : Prop :=
  ∀ j : ι, N *ᵥ (g • P.col j) = ((cyclotomicGp g ^ (-k j) : ℤ_[p]ˣ) : ℤ_[p]) • P.col j

omit [DecidableEq ι] in

lemma IsHodgeTateFrame.mulVec_twist {N P : Matrix ι ι ℂ_[p]} {k : ι → ℤ} {g : Gp p}
    (h_frame : IsHodgeTateFrame N P k g) (w : ι → ℂ_[p]) :
    P *ᵥ (fun j : ι ↦ ((cyclotomicGp g ^ (-k j) : ℤ_[p]ˣ) : ℤ_[p]) • g • w j) =
      N *ᵥ (g • (P *ᵥ w)) := by sorry

structure IsHodgeFrame {Γ : Type*} [Group Γ] [OverGp Γ p] (F : Filter Γ) (N : Γ → Matrix ι ι A)
    (U : Matrix ι ι BdR) (Y : SpecialLinearGroup ι (PadicAlgCl p)) (W : Matrix ι ι BdRPlus)
    (k : ι → ℤ) : Prop where

  isUnit : IsUnit W

  eventually_map_eq : ∀ᶠ g : Γ in F, (Y : Matrix ι ι (PadicAlgCl p)).map (toGp g) = Y

  mul_map_eq : U * (Y : Matrix ι ι (PadicAlgCl p)).map (↑) = hodgeMatrix W k

  eventually_mul_smul_eq :
    ∀ᶠ g : Γ in F, (N g).map (↑) * toGp g • hodgeMatrix W k = hodgeMatrix W k

  norm_le_one : ∀ i l : ι, ‖Y i l‖ ≤ 1

lemma isHodgeTateFrame_of_hodgeMatrix {W : Matrix ι ι BdRPlus} {k : ι → ℤ} {N : Matrix ι ι A}
    {g : Gp p} (h_inv : N.map (↑) * g • hodgeMatrix W k = hodgeMatrix W k) :
    IsHodgeTateFrame (N.map fun a : A ↦ ((a : PadicAlgCl p) : ℂ_[p])) (W.map thetaBdR) k g := by sorry

lemma exists_eq_hodgeMatrix (U : Matrix ι ι BdR) :
    ∃ (W : Matrix ι ι BdRPlus) (k : ι → ℤ), U = hodgeMatrix W k := by sorry

lemma _root_.Matrix.det_eq_mul_det_updateCol_of_mulVec_eq_smul_of_apply_eq_one {n R : Type*}
    [Fintype n] [DecidableEq n] [CommRing R] {W : Matrix n n R} {a V : n → R} {c : R} {i : n}
    (h_mulVec : W *ᵥ a = c • V) (h_one : a i = 1) :
    W.det = c * (W.updateCol i V).det := by sorry

lemma hodgeMatrix_mul_map_updateCol {W : Matrix ι ι BdRPlus} {k : ι → ℤ} {i : ι}
    {a : ι → PadicAlgCl p} {V : ι → BdRPlus} (h_supp : ∀ x : ι, k x = k i ∨ a x = 0)
    (hV : ∀ m : ι, (W *ᵥ (↑) ∘ a) m = tPeriod * V m) :
    hodgeMatrix W k * (updateCol 1 i a).map (↑) =
      hodgeMatrix (W.updateCol i V) (k + Pi.single i 1) := by sorry

lemma exists_isHodgeFrame (Γ : Type*) [Group Γ] [OverGp Γ p] {F : Filter Γ} (hF : nearOne Γ ≤ F)
    {U : Matrix ι ι BdR} {N : Γ → Matrix ι ι A} (hU : IsUnit U)
    (hU_inv : ∀ᶠ g : Γ in F, (N g).map ((↑) : A → BdR) * U.map (fun x : BdR ↦ toGp g • x) = U) :
    ∃ (Y : SpecialLinearGroup ι (PadicAlgCl p)) (W : Matrix ι ι BdRPlus) (k : ι → ℤ),
      IsHodgeFrame F N U Y W k := by sorry

end HodgeFrame

section HodgeTateFrame

open Filter Finset Matrix Module Submodule LinearMap

variable {p : ℕ} [ThePrime p]
  {Γ R T : Type*} [Group Γ] [CommRing R] [AddCommGroup T] [Module R T] [Algebra ℤ_[p] R]
  [Algebra.IsAlgebraic ℤ_[p] R] [OverGp Γ p] {ρ : Representation R Γ T}
  {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Basis ι R T)

lemma inv_mul_apply_of_isHodgeTateFrame {N : Matrix ι ι ℂ_[p]} {k : ι → ℤ} {g : Gp p}
    {P : GL ι ℂ_[p]} (h_frame : IsHodgeTateFrame N P k g) (i l : ι) :
    ((P⁻¹ : GL ι ℂ_[p]) * N : Matrix ι ι ℂ_[p]) i l =
      ((cyclotomicGp g ^ (-k i) : ℤ_[p]ˣ) : ℤ_[p]) • g • P⁻¹ i l := by sorry

lemma hasJumps_of_rows {γ : R →ₐ[ℤ_[p]] ℂ_[p]} (Q : GL ι ℂ_[p]) (k : ι → ℤ)
    (h_rows : ∀ᶠ g : Γ in nearOne Γ, ∀ i l : ι,
      ((Q : Matrix ι ι ℂ_[p]) * ((ρ g).toMatrix e e).map γ) i l =
        ((χ g ^ (-k i) : ℤ_[p]ˣ) : ℤ_[p]) • toGp g • Q i l) :
    HasJumps ρ γ (univ.val.map k) ∧
    ∃ b : Basis ι ℂ_[p] (T →ₛₗ[(γ : R →+* ℂ_[p])] ℂ_[p]),
      (∀ i : ι, b i ∈ hodgeTateMaps ρ γ (k i)) ∧ ∀ i l : ι, b i (e l) = Q i l := by sorry

variable [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T]

omit [Algebra.IsAlgebraic ℤ_[p] R] in

lemma IsPotentiallyCrystalline.top_le_span_fixed (h : IsPotentiallyCrystalline ρ)
    (δ : R →ₐ[ℤ_[p]] PadicAlgCl p) :
    ⊤ ≤ span BdR {v : ι → BdR | ∀ᶠ g : Γ in nearOne Γ,
      (((ρ g).toMatrix e e).map δ).map (algebraMap (PadicAlgCl p) BdR) *ᵥ toGp g • v = v} := by sorry

lemma IsPotentiallyCrystalline.exists_isHodgeTateFrame (h : IsPotentiallyCrystalline ρ)
    (γ : R →ₐ[ℤ_[p]] ℂ_[p]) :
    ∃ P : GL ι ℂ_[p], ∃ k : ι → ℤ,

      (∀ᶠ g : Γ in nearOne Γ,
        IsHodgeTateFrame (((ρ g).toMatrix e e).map γ) (P : Matrix ι ι ℂ_[p]) k (toGp g)) ∧

      HasJumps ρ γ (univ.val.map k) ∧

      ∃ b : Basis ι ℂ_[p] (T →ₛₗ[(γ : R →+* ℂ_[p])] ℂ_[p]),
        (∀ i : ι, b i ∈ hodgeTateMaps ρ γ (k i)) ∧ ∀ i l : ι, b i (e l) = P⁻¹ i l := by sorry

lemma IsPotentiallyCrystalline.exists_hasJumps (h : IsPotentiallyCrystalline ρ) [Free R T]
    [Module.Finite R T] (γ : R →ₐ[ℤ_[p]] ℂ_[p]) :
    ∃ J : Multiset ℤ, J.card = finrank R T ∧ HasJumps ρ γ J := by sorry

end HodgeTateFrame

section Jumps

open LinearEquiv Filter Module Submodule LinearMap Finset hodgeTateMaps Algebra
  RingHomClass Fintype Finite IsAlgebraic Matrix

section

variable {p : ℕ} [ThePrime p]
  {Γ R T T' R' ι κ : Type*} [Group Γ] [CommRing R] [AddCommGroup T] [Module R T] [Algebra ℤ_[p] R]
  [AddCommGroup T'] [OverGp Γ p]
  {ρ ρ' : Representation R Γ T} [CommRing R'] [Module R' T'] [Algebra ℤ_[p] R']
  {σ : Representation R' Γ T'} {γ' : R' →ₐ[ℤ_[p]] ℂ_[p]} {φ : R' →+* R} {u : ℤ}
  {γ : R →ₐ[ℤ_[p]] ℂ_[p]}

def hodgeTateMaps.pull [RingHomCompTriple φ (toRingHom γ) γ'] (i : T' →ₛₗ[φ] T)
    (hi : ∀ᶠ g : Γ in nearOne Γ, ∀ x : T', i (σ g x) = ρ g (i x)) :
    hodgeTateMaps ρ γ u →ₗ[PadicAlgCl p] hodgeTateMaps σ γ' u where
  toFun f :=
    ⟨f.val ∘ₛₗ i, fun x ↦ by
      filter_upwards [hi, f.property (i x)] with g h_equiv h_weight
      simpa [h_equiv] using h_weight⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma jump_baseChange {φ : R →ₐ[ℤ_[p]] R'} (f : T →ₛₗ[toRingHom φ] T') (b : Basis ι R T)
    (b' : Basis ι R' T') (hb : ∀ i : ι, f (b i) = b' i)
    (hf : ∀ᶠ g : Γ in nearOne Γ, ∀ x : T, f (ρ g x) = σ g (f x)) [Algebra.IsAlgebraic ℤ_[p] R'] :
    jump σ γ' u = jump ρ (γ'.comp φ) u := by sorry

lemma jump_twist_of_period (a : Γ → R) {v : ℤ} {y : ℂ_[p]} (hy : y ≠ 0)
    (h_period : ∀ᶠ g : Γ in nearOne Γ, γ (a g) * y = (χ g ^ (-v)).val • toGp g • y)
    (h_twist : ∀ (g : Γ) (x : T), ρ' g x = a g • ρ g x) :
    jump ρ' γ (u + v) = jump ρ γ u := by sorry

variable [Module.Finite R T]

lemma jump_eq_zero_iff : jump ρ γ u = 0 ↔ ∀ f ∈ hodgeTateMaps ρ γ u, f = 0 := by sorry

lemma exists_jump_bound : ∃ a : ℕ, ∀ k : ℤ, jump ρ γ k ≠ 0 → -a ≤ k ∧ k ≤ a := by sorry

variable [Algebra.IsAlgebraic ℤ_[p] R] [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T] [Free R T]

lemma jump_eq_of_pairing [Module R T'] {σ : Representation R Γ T'} (hρ : IsPotentiallyCrystalline ρ)
    (b : T' ≃ₗ[R] T →ₗ[R] R) (c : ℤ)
    (h_equiv : ∀ (g : Γ) (x : T') (y : T), b (σ g x) (ρ g y) = (χ g ^ c).val • b x y) :
    jump σ γ u = jump ρ γ (-u - c) := by sorry

lemma hasJumps_of_cyclotomicGp_zpow (c : ℤ) (h : ∀ (g : Γ) (x : T), ρ g x = (χ g ^ c).val • x) :
    HasJumps ρ γ (Multiset.replicate (finrank R T) (-c)) := by sorry

omit [Module.Finite R T] [Algebra.IsAlgebraic ℤ_[p] R] [Free R T] in

lemma jump_twist_cyclotomicGp (c : ℤ)
    (h_twist : ∀ (g : Γ) (x : T), ρ' g x = (χ g ^ c).val • ρ g x) :
    jump ρ' γ (u - c) = jump ρ γ u := by sorry

end

section

variable {p : ℕ} [ThePrime p]
  {Γ R T T' R' ι κ : Type*} [Group Γ] [CommRing R] [AddCommGroup T] [Module R T] [Algebra ℤ_[p] R]
  [AddCommGroup T'] [OverGp Γ p]
  {ρ ρ' : Representation R Γ T} [CommRing R'] [Module R' T'] [Algebra ℤ_[p] R']
  {σ : Representation R' Γ T'} {γ' : R' →ₐ[ℤ_[p]] ℂ_[p]} {φ : R' →+* R} {u : ℤ}
  {γ : R →ₐ[ℤ_[p]] ℂ_[p]} [Module.Finite R T]
  [Algebra.IsAlgebraic ℤ_[p] R] [Free R T] [IsDomain R] [Fintype κ]
  {S : ι → Type _} [∀ i, AddCommGroup (S i)] [∀ i, Module R (S i)] [∀ i, Module ℤ_[p] (S i)]
  [∀ i, IsScalarTower ℤ_[p] R (S i)] [∀ i, Free R (S i)] [∀ i, Module.Finite R (S i)]
  {τ : ∀ i : ι, Representation R Γ (S i)} (h_potCrys : ∀ i : ι, IsPotentiallyCrystalline (τ i))
  (e : Basis κ R' T') {δ : ι → R →ₐ[ℤ_[p]] ℂ_[p]} [∀ i, RingHomCompTriple φ (toRingHom (δ i)) γ']
  (f : ∀ i : ι, T' →ₛₗ[φ] S i)
  (h_equiv : ∀ i : ι, ∀ᶠ g : Γ in nearOne Γ, ∀ x : T', f i (σ g x) = τ i g (f i x))
  (h_indep :
    LinearIndependent ℂ_[p] fun (a : κ) (l : Σ i : ι, Fin (finrank R (S i))) ↦
      δ l.fst ((finBasis R (S l.fst)).coord l.snd (f l.fst (e a))))

include h_indep in
omit [Algebra.IsAlgebraic ℤ_[p] R] [∀ i, Module ℤ_[p] (S i)] [∀ i, IsScalarTower ℤ_[p] R (S i)] in

lemma top_le_span_pullback {m : ι → Type _}
    (b : ∀ i : ι, Basis (m i) ℂ_[p] (S i →ₛₗ[toRingHom (δ i)] ℂ_[p])) :
    ⊤ ≤ span ℂ_[p] (Set.range fun y : Sigma m ↦ b y.fst y.snd ∘ₛₗ f y.fst) := by sorry

include h_indep h_potCrys h_equiv in

lemma exists_jump_of_linearIndependent : jump σ γ' u ≠ 0 → ∃ i : ι, jump (τ i) (δ i) u ≠ 0 := by sorry

include h_potCrys in

lemma exists_jump_of_jointly_injective [Fintype ι] (f : ∀ i : ι, T →ₗ[R] S i)
    (hf : ∀ (i : ι) (g : Γ) (x : T), f i (ρ g x) = τ i g (f i x))
    (h_inj : ∀ x : T, (∀ i : ι, f i x = 0) → x = 0) :
    jump ρ γ u ≠ 0 → ∃ i : ι, jump (τ i) γ u ≠ 0 := by sorry

variable [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T] [Module ℤ_[p] T'] [FaithfulSMul ℤ_[p] R]
  (f : ∀ i : ι, T' →ₗ[ℤ_[p]] S i) (e : Basis κ ℤ_[p] T')

lemma linearIndependent_algHom_coord (h_inj : ∀ x : T', (∀ i : ι, f i x = 0) → x = 0) :
    LinearIndependent ℂ_[p]
      fun (a : κ) (l : Σ i : ι × (R →ₐ[ℤ_[p]] ℂ_[p]), Fin (finrank R (S i.fst))) ↦
        l.fst.snd ((finBasis R (S l.fst.fst)).coord l.snd (f l.fst.fst (e a))) := by sorry

def asSemilinear (i : ι × κ) : T' →ₛₗ[algebraMap ℤ_[p] R] S i.fst := ⟨f i.fst, by simp⟩

instance : RingHomCompTriple (algebraMap (ℤ_[p]) R) (toRingHom γ) (toRingHom (ofId ℤ_[p] ℂ_[p])) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicHodge.Crystalline.HodgeTateJumps.1268488401._hygCtx._hyg.5", "R", "inst._@.Lib.PadicHodge.Crystalline.HodgeTateJumps.1268488401._hygCtx._hyg.18", "inst._@.Lib.PadicHodge.Crystalline.HodgeTateJumps.1268488401._hygCtx._hyg.28", "γ"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

variable [Module.Finite ℤ_[p] R]

instance : Fintype (R →ₐ[ℤ_[p]] ℂ_[p]) := ofFinite _

@[simp]
lemma card_algHom_eq_finrank : Fintype.card (R →ₐ[ℤ_[p]] ℂ_[p]) = finrank ℤ_[p] R := by sorry

open scoped Classical in

lemma IsPotentiallyCrystalline.sum_jump_eq_jump_overZp (h : IsPotentiallyCrystalline ρ) :

    (∀ u : ℤ, ∑ γ : R →ₐ[ℤ_[p]] ℂ_[p], jump ρ γ u = jump (overZp ρ) (ofId ℤ_[p] ℂ_[p]) u) ∧

    ∀ (ζ : R) (w : ℂ_[p]) (u : ℤ) (F : Set (T →ₛₗ[toRingHom (ofId ℤ_[p] ℂ_[p])] ℂ_[p])),
      (∀ f ∈ F,
        f ∈ hodgeTateMaps (overZp ρ) (ofId ℤ_[p] ℂ_[p]) u ∧
        ∀ t : T, f (ζ • t) = w * f t) →
      finrank ℂ_[p] (span ℂ_[p] F) ≤ ∑ γ : R →ₐ[ℤ_[p]] ℂ_[p] with γ ζ = w, jump ρ γ u := by sorry

end

end Jumps

end New.Period

end
