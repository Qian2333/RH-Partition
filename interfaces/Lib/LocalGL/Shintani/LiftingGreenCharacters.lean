import Lib.LocalGL.Green.LabelCharacters

namespace New

open MonoidAlgebra Representation Finset Fintype Matrix

attribute [local instance low] Fintype.ofFinite

variable {k n V ι : Type*} [Field k] [Fintype n] [DecidableEq n] [AddCommGroup V] [Module ℂ V]

lemma sum_evalGL_prod_eq_zero_iff [Finite k]
    [LinearOrder ι] (b : n → ι) [Fintype ι] {F : ι → Hall k}
    (hF : ∀ a : ι, Lift ℕ (F a) (F a)) (A : GL n k → Module.End ℂ V) {v : V}
    (hA_mul : ∀ g x : GL n k, A g (A x v) = A (g * x) v) :
    ∑ᶠ g : GL n k,
        star ((∏ a : ι, (F a).rankPart (Fintype.card {i // b i = a})).evalGL g) • A g v = 0 ↔
      ∀ y : GL n k,
        ∑ᶠ p : parabolic b, star (∏ a : ι, (F a).evalGL (blockHom b a p)) • A (p * y) v = 0 := by sorry

@[simp]
lemma evalGL_detChar (χ : MulChar k ℂ) (g : GL n k) : (detChar χ).evalGL g = χ g.val.det := by sorry

end New

section TorusLift

namespace New

open Polynomial Module Finset Hall ComplexConjugate LinearMap Algebra TensorProduct
  FiniteField Function Fin IntermediateField IsGalois Units minpoly Nat

attribute [local instance low] Fintype.ofFinite

variable {k L K : Type*} {r : ℕ}
  (k' : Type*) [Field k] [Field k'] [Algebra k k'] [Finite k] [Finite k'] [Field L]
  [Algebra k L] [Field K] [Algebra k K] [Algebra k' K] [IsScalarTower k k' K]
  (T : MulChar K ℂ) [IsFaithfulMulChar K T] {P : k[X]} {x : K}

omit [IsScalarTower k k' K] in

lemma natDegree_dvd_iff_of_common_root (hP : Irreducible P) {S : k'[X]} (hS : Irreducible S)
    {z : K} (hzS : Polynomial.aeval z S = 0) (hzP : Polynomial.aeval z P = 0) (n : ℕ) :
    S.natDegree ∣ n ↔ P.natDegree ∣ finrank k k' * n := by sorry

lemma exists_rankInner_labelChar_eq_finMean (hP : Irreducible P) (hx : Polynomial.aeval x P = 0)
    (hx_int : IsIntegral k' x) [FiniteDimensional k' k'⟮x⟯] [Finite k'⟮x⟯] {n : ℕ} {c : k'[X]}
    (hc : IsLabel n c) (h_dvd : c ∣ P.map (algebraMap k k')) :
    ∃ b : ℕ, ∃ a : Fin b → ℕ,

      (∀ z : K, Polynomial.aeval z c = 0 → ∃ j : Fin b, ∃ v < finrank k' k'⟮x⟯,
        a j < P.natDegree ∧ z ^ Nat.card k' ^ v = x ^ Nat.card k ^ a j) ∧

      b * finrank k' k'⟮x⟯ = n ∧

      ∀ B : Hall k',
        (-1) ^ n * rankInner n (labelChar T c) (mulMoebius B) =
          finMean fun u : Fin b → k'⟮x⟯ˣ ↦
            (∏ j : Fin b, conj (thetaChar T (Nat.card k'⟮x⟯) (x ^ Nat.card k ^ a j) (u j))) *
              B (simClassOf (LinearMap.mulLeft k' fun j : Fin b ↦ (u j).val)) := by sorry

private lemma bijective_frobeniusAlgEquivOfAlgebraic_pow_of_roots (hP : Irreducible P)
    (hx : Polynomial.aeval x P = 0) [FiniteDimensional k' k'⟮x⟯] {g s : ℕ} {a : Fin g → ℕ}
    (roots : ∀ z : K, Polynomial.aeval z (P.map (algebraMap k k')) = 0 →
      ∃ j : Fin g, ∃ v < finrank k' k'⟮x⟯,
        a j < P.natDegree ∧ z ^ Nat.card k' ^ v = x ^ Nat.card k ^ a j)
    (hg : g * finrank k' k'⟮x⟯ = P.natDegree)
    (hs : finrank k k' * finrank k' k'⟮x⟯ = P.natDegree * s) :
    Bijective fun i : Fin g × Fin s ↦
      frobeniusAlgEquivOfAlgebraic k k' ^ (a i.1 + P.natDegree * i.2) := by sorry

private lemma conj_thetaChar_prod_eq_prod_conj_thetaChar (hP : Irreducible P)
    (hP_coeff : P.coeff 0 ≠ 0) (hx : Polynomial.aeval x P = 0) [FiniteDimensional k' k'⟮x⟯]
    [Finite k'⟮x⟯] {g s : ℕ} {a : Fin g → ℕ}
    (hs : finrank k k' * finrank k' k'⟮x⟯ = P.natDegree * s)
    (χ : ℕ → k' ⊗[k] L →ₐ[k'] k'⟮x⟯)
    (frob_bij : Bijective fun i : Fin g × Fin s ↦
      frobeniusAlgEquivOfAlgebraic k k' ^ (a i.1 + P.natDegree * i.2))
    (χ_frob : ∀ (i : Fin g × Fin s) (t : k' ⊗[k] L),
      χ 0 (map (frobeniusAlgEquivOfAlgebraic k k' ^ (a i.1 + P.natDegree * i.2)).toAlgHom
          (.id k L) t) =
        (frobeniusAlgEquivOfAlgebraic k k'⟮x⟯ ^ (a i.1 + P.natDegree * i.2)) (χ (a i.1) t))
    (t : (k' ⊗[k] L)ˣ) :
    conj (thetaChar T (.card k ^ P.natDegree) x
        (k'⟮x⟯.val.comp (χ 0) (∏ τ : Gal(k'/k), map τ.toAlgHom (.id k L) (t : k' ⊗[k] L)))) =
      ∏ j : Fin g, conj (thetaChar T (.card k'⟮x⟯) (x ^ .card k ^ a j) (χ (a j) t)) := by sorry

lemma exists_isChar_descendsTo_labelChar [Finite L] (hP : Irreducible P) (hP_label : IsLabel r P)
    (hx : Polynomial.aeval x P = 0) (hL_rank : finrank k L = r) :
    ∃ Φ : GalSemidirect k k' (Fin r) → ℂ,

      IsChar Φ ∧

      DescendsTo Φ (greenCuspidal k (thetaChar T (Nat.card k ^ r) x)).mulMoebius ∧

      DescendsTo Φ ((-1 : ℂ) ^ r • (labelChar T (P.map (algebraMap k k'))).mulMoebius) := by sorry

end New

end TorusLift

namespace New

open Module Polynomial Finset Matrix Hall FiniteField Finite SemidirectProduct Subgroup Function
  Subalgebra IsScalarTower

variable {k k' n K : Type*} {r : ℕ} [Field k] [Field k'] [Algebra k k'] [Finite k] [Finite k']
  [Fintype n] [DecidableEq n] [Field K] [Algebra k K] [Algebra k' K] (hp : (finrank k k').Prime)
  (T : MulChar K ℂ) [IsFaithfulMulChar K T] {c : k[X]}

private lemma lift_brauerLift_pow_of_forall_eq_one [Algebra k' k']
    (h_gal : ∀ τ : Gal(k'/k'), τ = 1) {a : ℕ}
    (h_roots : ∀ P : k'[X], (P.map (algebraMap k' k')).aroots K =
      (P.aroots K).map fun y : K ↦ y ^ a)
    (η : K → ℂ) : Lift ℂ (brauerLift k' fun y : K ↦ η (y ^ a)) (brauerLift k' η) := by sorry

private lemma lift_labelChar_map_of_forall_eq_one [Algebra k' k']
    (h_gal : ∀ τ : Gal(k'/k'), τ = 1) {a : ℕ} [NeZero a]
    (h_roots : ∀ P : k'[X], (P.map (algebraMap k' k')).aroots K =
      (P.aroots K).map fun y : K ↦ y ^ a)
    (h_irr : ∀ P : k'[X], Irreducible P → Irreducible (P.map (algebraMap k' k')))
    {c : k'[X]} (hc : IsLabel r c) :
    Lift ℂ (labelChar T (c.map (algebraMap k' k'))) (labelChar T c) := by sorry

private lemma evalGL_map_eq_of_lift [Algebra k' k'] {F F' : Hall k'} (h_lift : Lift ℂ F F')
    (h_surj : Function.Surjective (algebraMap k' k')) (g : GL n k') :
    F'.evalGL (g.map (algebraMap k' k')) = F.evalGL g := by sorry

lemma evalGL_labelChar_map (σ : Gal(k'/k)) {c : k'[X]} (hc : IsLabel r c) (g : GL n k') :
    (labelChar T c).evalGL (g.map σ) = (labelChar T (c.map σ)).evalGL g := by sorry

lemma lift_detChar [IsScalarTower k k' K] {χ : MulChar k ℂ} {χ' : MulChar k' ℂ}
    (h_name : (charName T χ' : k') = algebraMap k k' (charName T χ)) :
    Lift ℕ (detChar χ) (detChar χ') := by sorry

private lemma rankInner_greenCuspidal_mulMoebius_brauerLift {P : k[X]} {m : ℕ} (hL : IsLabel m P)
    (h_not_root_one : ¬P.IsRoot 1) {θ : K → ℂ}
    (h_labelChar_eq : labelChar T P = (-1 : ℂ) ^ m • rankPart m (greenCuspidal k θ)) :
    rankInner m (greenCuspidal k θ).mulMoebius (brauerLift k θ) = 1 := by sorry

private lemma rankInner_neg_one_pow_smul_mulMoebius_labelChar {c : k'[X]} {m : ℕ} (hc : IsLabel m c)
    (hc_one : c.eval 1 ≠ 0) (B : Hall k') :
    rankInner m ((-1 : ℂ) ^ m • (labelChar T c).mulMoebius) B =
      rankInner m (labelChar T c) ((-1 : ℂ) ^ m • rankPart m (B.mulMoebius * constOne)) := by sorry

private lemma labelChar_map_evalGL_galActionGL {P : k[X]} {m : ℕ}
    (hL' : IsLabel m (P.map (algebraMap k k'))) (σ : Gal(k'/k)) (g : GL (Fin m) k') :
    (labelChar T (P.map (algebraMap k k'))).evalGL (galActionGL k k' (Fin m) σ g) =
      (labelChar T (P.map (algebraMap k k'))).evalGL g := by sorry

variable [IsScalarTower k k' K]

include hp

omit [Finite k] [Finite k'] in

lemma hasFixedField_iff_ne_one {σ : Gal(k'/k)} : HasFixedField k σ ↔ σ ≠ 1 := by sorry

lemma DescendsTo.card_mul_classInner {F G : Hall k} {Φ Ψ : GalSemidirect k k' n → ℂ}
    (hΦ : IsClassFunction Φ) (hΨ : IsClassFunction Ψ)
    (hΦF : DescendsTo Φ F) (hΨG : DescendsTo Ψ G) :
    Nat.card Gal(k'/k) * classInner Φ Ψ =
      classInner (Φ ∘ inl) (Ψ ∘ inl) + (Nat.card Gal(k'/k) - 1) * rankInner (Nat.card n) F G := by sorry

private lemma lift_labelChar_of_not_isRoot_one {P : k[X]} {m : ℕ} [NeZero m] (hL : IsLabel m P)
    (h_not_root_one : ¬P.IsRoot 1) {θ : MulChar K ℂ}
    (h_labelChar_eq : labelChar T P = (-1 : ℂ) ^ m • rankPart m (greenCuspidal k θ))
    {J : GalSemidirect k k' (Fin m) → ℂ} (hJ : IsChar J)
    (hJ_down : DescendsTo J (greenCuspidal k θ).mulMoebius)
    (hJ_up : DescendsTo J ((-1 : ℂ) ^ m • (labelChar T (P.map (algebraMap k k'))).mulMoebius)) :
    Lift ℕ (labelChar T P) (labelChar T (P.map (algebraMap k k'))) := by sorry

lemma shintani_lift_labelChar (hc : IsLabel r c) :
    Lift ℕ (labelChar T c) (labelChar T (c.map (algebraMap k k'))) := by sorry

end New
