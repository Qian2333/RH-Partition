import Lib.Adelic.Unitary.ComponentsAndBlockSums
import Lib.LocalGL.Green.CuspidalFunctions
import Lib.LocalGL.Shintani.CosetRootChoice

namespace New

section CharacterLifts

open Finset Matrix GeneralLinearGroup Hall SemidirectProduct Function Fintype Submodule

variable (k k' Z : Type*)
  {k₀ R : Type*} [Field k] [Field k'] [Field k₀] [Algebra k k'] [Finite k] [Algebra k₀ k']
  [Finite k'] [Finite k₀] [CommSemiring Z] [Algebra Z ℂ] [CommRing R] [Algebra R ℂ]
  {F G : Hall k} {F' G' : Hall k'} {σ : Gal(k'/k)}
  (n : Type*) [Fintype n] [DecidableEq n]

noncomputable def galActionGL : Gal(k'/k) →* MulAut (GL n k') :=
  MonoidHom.mk' (fun σ ↦ Units.mapEquiv σ.mapMatrix.toMulEquiv) (by tauto)

abbrev GalSemidirect : Type _ := GL n k' ⋊[galActionGL k k' n] Gal(k'/k)

variable {k k' n} (Φ : GalSemidirect k k' n → ℂ) (X : Hall k₀)

variable (k₀) in

abbrev HasFixedField (σ : Gal(k'/k)) : Prop := Set.range (algebraMap k₀ k') = fixedPoints σ

def DescendsTo : Prop :=
  ∀ σ : Gal(k'/k), HasFixedField k₀ σ →
    DescendsOnCoset rightHom σ (fun γ : GL n k₀ ↦ inl (γ.map (algebraMap k₀ k'))) Φ X.evalGL

variable (F F' n)

def HasCommonLift : Prop :=
  ∃ Φ ∈ virtualChars Z (GalSemidirect k k' n), DescendsTo Φ F ∧ DescendsTo Φ F'

def Lift : Prop := ∀ m : ℕ, HasCommonLift Z F F' (Fin m)

end CharacterLifts

section CharacterLifts

open Finset Matrix GeneralLinearGroup Hall SemidirectProduct Function Fintype Submodule

variable {k k' Z : Type*} {k₀ R : Type*} [Field k] [Field k'] [Field k₀] [Algebra k k']
  [Algebra k₀ k'] [Finite k₀] [CommSemiring Z] [Algebra Z ℂ] [CommRing R] [Algebra R ℂ]
  {F G : Hall k} {F' G' : Hall k'} {σ : Gal(k'/k)} {n : Type*} [Fintype n] [DecidableEq n]
  {Φ : GalSemidirect k k' n → ℂ} (X : Hall k₀)

private lemma reindexGL_comp_galActionGL {n' : Type*} [Fintype n'] [DecidableEq n'] (e : n ≃ n')
    (τ : Gal(k'/k)) :
    (reindexGL e).toMonoidHom.comp (galActionGL k k' n τ).toMonoidHom =
      (galActionGL k k' n' (MonoidHom.id Gal(k'/k) τ)).toMonoidHom.comp (reindexGL e).toMonoidHom := by sorry

omit [Finite k₀] in

lemma descendsTo_comp_reindexGL {n' : Type*} [Fintype n'] [DecidableEq n'] (e : n ≃ n')
    {Ψ : GalSemidirect k k' n' → ℂ} {X : Hall k₀} (hΨ : DescendsTo Ψ X) :
    DescendsTo
    (Ψ ∘ SemidirectProduct.map (reindexGL e).toMonoidHom (MonoidHom.id Gal(k'/k))
      (reindexGL_comp_galActionGL e))
      X := by sorry

lemma Lift.hasCommonLift [Finite k'] (h : Lift Z F F') (n : Type*) [Fintype n] [DecidableEq n] :
    HasCommonLift Z F F' n := by sorry

lemma isClassFunction_evalGL : IsClassFunction (F.evalGL (n := n)) := by sorry

private lemma evalGL_sub (X Y : Hall k₀) (γ : GL n k₀) :
    (X - Y).evalGL γ = X.evalGL γ - Y.evalGL γ := by sorry

private lemma evalGL_mulMoebius (X : Hall k₀) (γ : GL n k₀) :
    X.mulMoebius.evalGL γ = X.evalGL γ * moebius.evalGL γ := by sorry

omit [Finite k₀] in

private lemma DescendsTo.of_evalGL_eq {X Y : Hall k₀} (h_desc : DescendsTo Φ X)
    (h_eq : ∀ γ : GL n k₀, X.evalGL γ = Y.evalGL γ) : DescendsTo Φ Y := by sorry

private lemma evalGL_moebius_add_one_sub_constOne_pow_mul {m : ℕ} (γ : GL (Fin m) k₀) :
    (moebius + (1 - constOne) ^ (m + 1) * -moebius : Hall k₀).evalGL γ =
      (moebius : Hall k₀).evalGL γ := by sorry

private lemma moebius_add_one_sub_constOne_pow_succ_mul (N : ℕ) :
    (moebius + (1 - constOne) ^ (N + 1) * -moebius : Hall k₀) =
      (moebius + (1 - constOne) ^ N * -moebius) -
        (constOne * (moebius + (1 - constOne) ^ N * -moebius) - 1) := by sorry

lemma exists_isRootChoice_GL [Finite k'] (hσ : HasFixedField k₀ σ) :
    ∃ r : GL n k₀ → GalSemidirect k k' n,

      IsRootChoice rightHom σ (inl.comp (GeneralLinearGroup.map (algebraMap k₀ k'))) r ∧

      ∀ (B : Subalgebra k' (Matrix n n k')) (γ : GL n k₀),
        (γ.map (algebraMap k₀ k')).val ∈ B → (r γ).left.val ∈ B := by sorry

@[simp]
lemma DescendsTo.iff_comp_inl_eq_evalGL :
    DescendsTo Φ F' ↔ (fun g : GL n k' ↦ Φ (inl g)) = F'.evalGL := by sorry

lemma Lift.exists_lift_of_descendsTo [Finite k']
    (h : ∀ m : ℕ, ∃ Φ ∈ virtualChars Z (GalSemidirect k k' (Fin m)), DescendsTo Φ F) :
    ∃ G : Hall k', Lift Z F G := by sorry

lemma hasCommonLift_of_gal_trivial [Finite k'] (h_triv : ∀ σ : Gal(k'/k), σ = 1)
    (h : F'.evalGL ∈ virtualChars Z (GL n k'))
    (h_ev : ∀ g : GL n k, F'.evalGL (g.map (algebraMap k k')) = F.evalGL g) :
    HasCommonLift Z F F' n := by sorry

lemma Lift.rankPart_of_hasCommonLift {m : ℕ} (h : HasCommonLift Z F F' (Fin m)) :
    Lift Z (rankPart m F) (rankPart m F') := by sorry

lemma Lift.lift_constOne : Lift Z (constOne : Hall k) (constOne : Hall k') := by sorry

@[simp]
lemma Lift.one : Lift (k := k) (k' := k') Z 1 1 := by sorry

variable [Finite k] [Finite k']

lemma Lift.evalGL_mem_virtualChars (h : Lift Z F G) : F.evalGL ∈ virtualChars Z (GL n k) := by sorry

lemma Lift.sub (h : Lift R F F') (h' : Lift R G G') : Lift R (F - G) (F' - G') := by sorry

omit [Finite k] in

lemma DescendsTo.induceClassFn_parabolic {ι : Type*} [Fintype ι] [LinearOrder ι] {b : n → ι}
    {P : Subgroup (GalSemidirect k k' n)}
    (hP : ∀ s : GalSemidirect k k' n, s ∈ P ↔ s.left ∈ parabolic b)
    (β : ∀ i : ι, P →* GalSemidirect k k' {j // b j = i})
    (hβ : ∀ (i : ι) (s : P),
      β i s = ⟨blockHom b i ⟨(s : GalSemidirect k k' n).left, (hP s).mp s.property⟩,
        (s : GalSemidirect k k' n).right⟩)
    {Ψ : ∀ i : ι, GalSemidirect k k' {j // b j = i} → ℂ}
    (hΨ : ∀ i : ι, Ψ i ∈ virtualChars Z (GalSemidirect k k' {j // b j = i})) {Y : ι → Hall k₀}
    (hY : ∀ i : ι, DescendsTo (Ψ i) (Y i)) :
    DescendsTo (induceClassFn rightHom P.subtype (∏ i : ι, Ψ i ∘ β i))
      (∏ i : ι, (Y i).rankPart (Nat.card {j // b j = i})) := by sorry

lemma sum_evalGL_prod_rankPart {m : ℕ} (γ : GL (Fin m) k) :
    ∑ a ∈ Iic m,
        (∏ i : Bool, rankPart (Nat.card {j : Fin m // decide (j.val < a) = i}) (cond i F G)).evalGL
          γ =
      (F * G).evalGL γ := by sorry

lemma Lift.mul (h : Lift Z F F') (h' : Lift Z G G') : Lift Z (F * G) (F' * G') := by sorry

lemma Lift.mulMoebius (h : Lift R F F') : Lift R F.mulMoebius F'.mulMoebius := by sorry

lemma Lift.rankPart_mulMoebius_mul_constOne {m : ℕ} (h : Lift R F F') :
    Lift R ((-1 : ℂ) ^ m • rankPart m (F.mulMoebius * constOne))
      ((-1 : ℂ) ^ m • rankPart m (F'.mulMoebius * constOne)) := by sorry

omit [Finite k] in

lemma exists_norm_char_semidirect {S : Type*} [Monoid S] [Finite S] (α : Gal(k'/k) →* MulAut Sˣ)
    (ν : S →* ℂ) :
    ∃ ϑ : Sˣ ⋊[α] Gal(k'/k) → ℂ,

      IsChar ϑ ∧

      (∀ s : Sˣ ⋊[α] Gal(k'/k), ϑ s = ∏ τ : Gal(k'/k), ν (α τ s.left)) ∧

      ∀ σ : Gal(k'/k), HasFixedField k σ →
        DescendsOnCoset rightHom σ inl ϑ fun u : Sˣ ↦ ν u.val := by sorry

end CharacterLifts

section GreenLift

open Module Hall ComplexConjugate SemidirectProduct Algebra TensorProduct LinearMap FiniteField

attribute [local instance low] Fintype.ofFinite

variable (k k' : Type*) {K L : Type*}
  {m : ℕ} [Field k] [Field k'] [Algebra k k'] [Finite k'] [Field K] [IsAlgClosed K]
  [Algebra k K] [Algebra k' K] [IsScalarTower k k' K]
  (θ : MulChar K ℂ) [Field L] [Finite L] [Algebra k L]

lemma simClassOf_leftMulMatrix {A : Type*} [Ring A] [Algebra k A] [Finite A] (b : Basis (Fin m) k A)
    (t : A) :
    simClassOf (leftMulMatrix b t).toLin' = simClassOf (mulLeft k t) := by sorry

omit [Finite k'] [Finite L] in

private lemma basis_repr_congr_one_apply (b : Basis (Fin m) k L) (σ : Gal(k'/k))
    (x : k' ⊗[k] L) (j : Fin m) :
    (basis k' b).repr (Algebra.TensorProduct.congr σ (1 : Gal(L/k)) x) j =
      σ ((basis k' b).repr x j) := by sorry

private lemma mem_range_unitsMap_includeRight_iff {σ : Gal(k'/k)} (hσ : HasFixedField k σ)
    (x : (k' ⊗[k] L)ˣ) :
    x ∈ (Units.map (includeRight : L →ₐ[k] k' ⊗[k] L).toRingHom.toMonoidHom).range ↔
      Algebra.TensorProduct.congr σ (1 : Gal(L/k)) x.val = x.val := by sorry

omit [IsAlgClosed K] in

private lemma descendsTo_induceClassFn_greenCuspidal_mulMoebius [Finite k] (hrank : finrank k L = m)
    (φ : k' ⊗[k] L →ₐ[k'] K) (b : Basis (Fin m) k L) {β : Gal(k'/k) →* MulAut (k' ⊗[k] L)ˣ}
    (hβ_val : ∀ (τ : Gal(k'/k)) (u : (k' ⊗[k] L)ˣ),
      (β τ u : k' ⊗[k] L) = Algebra.TensorProduct.congr τ (1 : Gal(L/k)) u)
    (h_comp : ∀ τ : Gal(k'/k),
      (Units.map (leftMulMatrix (basis k' b)).toMonoidHom).comp (β τ).toMonoidHom =
        (galActionGL k k' (Fin m) τ).toMonoidHom.comp
          (Units.map (leftMulMatrix (basis k' b)).toMonoidHom))
    {ρ : (k' ⊗[k] L)ˣ ⋊[β] Gal(k'/k) →* GalSemidirect k k' (Fin m)}
    (hρ : ρ = SemidirectProduct.map (Units.map (leftMulMatrix (basis k' b)).toMonoidHom)
      (MonoidHom.id Gal(k'/k)) h_comp)
    {ϑ : (k' ⊗[k] L)ˣ ⋊[β] Gal(k'/k) → ℂ} (hϑ_char : IsChar ϑ)
    (hϑ_descends : ∀ σ : Gal(k'/k), HasFixedField k σ →
      DescendsOnCoset rightHom σ inl ϑ fun u : (k' ⊗[k] L)ˣ ↦ θ (φ u.val)) :
    DescendsTo (induceClassFn rightHom ρ ϑ) (greenCuspidal k θ).mulMoebius := by sorry

omit [IsAlgClosed K] [Algebra k K] [IsScalarTower k k' K] in

private lemma descendsTo_induceClassFn_of_rankInner_eq (φ : k' ⊗[k] L →ₐ[k'] K)
    (B : Basis (Fin m) k' (k' ⊗[k] L)) {β : Gal(k'/k) →* MulAut (k' ⊗[k] L)ˣ}
    (hβ_val : ∀ (τ : Gal(k'/k)) (u : (k' ⊗[k] L)ˣ),
      (β τ u : k' ⊗[k] L) = Algebra.TensorProduct.congr τ (1 : Gal(L/k)) u)
    (h_comp : ∀ τ : Gal(k'/k),
      (Units.map (leftMulMatrix B).toMonoidHom).comp (β τ).toMonoidHom =
        (galActionGL k k' (Fin m) τ).toMonoidHom.comp (Units.map (leftMulMatrix B).toMonoidHom))
    {ρ : (k' ⊗[k] L)ˣ ⋊[β] Gal(k'/k) →* GalSemidirect k k' (Fin m)}
    (hρ : ρ = SemidirectProduct.map (Units.map (leftMulMatrix B).toMonoidHom)
      (MonoidHom.id Gal(k'/k)) h_comp)
    {ϑ : (k' ⊗[k] L)ˣ ⋊[β] Gal(k'/k) → ℂ} (hϑ_char : IsChar ϑ)
    (hϑ_eq_prod : ∀ s : (k' ⊗[k] L)ˣ ⋊[β] Gal(k'/k), ϑ s = ∏ τ : Gal(k'/k), θ (φ (β τ s.left)))
    (X : Hall k')
    (hX : ∀ Y : Hall k',
      rankInner m X Y =
        finMean fun t : (k' ⊗[k] L)ˣ ↦
          conj (θ (φ (∏ τ : Gal(k'/k),
              Algebra.TensorProduct.map τ.toAlgHom (AlgHom.id k L) t.val))) *
            Y (simClassOf (mulLeft k' t.val))) :
    DescendsTo (induceClassFn rightHom ρ ϑ) X := by sorry

variable [Finite k]

omit [IsAlgClosed K] in

lemma exists_torus_induced_descendsTo (hrank : finrank k L = m) (φ : k' ⊗[k] L →ₐ[k'] K) :
    ∃ Φ : GalSemidirect k k' (Fin m) → ℂ,

      IsChar Φ ∧

      DescendsTo Φ (greenCuspidal k θ).mulMoebius ∧

      ∀ X : Hall k',
        (∀ Y : Hall k',
          rankInner m X Y =
            finMean fun t : (k' ⊗[k] L)ˣ ↦
              conj (θ (φ (∏ τ : Gal(k'/k),
                  Algebra.TensorProduct.map τ.toAlgHom (AlgHom.id k L) t.val))) *
                Y (simClassOf (mulLeft k' t.val))) →
        DescendsTo Φ X := by sorry

lemma exists_lift_brauerLift : ∃ B : Hall k', Lift ℤ (brauerLift k θ) B := by sorry

end GreenLift

end New
