import Lib.Shimura.CongruenceRelation.KernelReduction

namespace New.Variety

open Algebra Polynomial AlgebraicGeometry CategoryTheory Fintype IsAlgClosed LinearMap minpoly
  specOver Module Submodule RingHom TrivSqZeroExt Ideal Quotient FiniteField IsLocalRing
  CartesianMonoidalCategory

variable {E : Type} [Field E] [CMBase E] {D : PEL E}
  {k : Type} [Field k] [IsAlgClosed k]
  {Z : Scheme} {σ : Z ⟶ Spec (CommRingCat.of (NumberField.RingOfIntegers E))}
  {Y : ThetaFamily D Z σ} {x : ThetaObject Y (Spec ⟨k⟩)}

attribute [local instance low] Fintype.ofFinite in

lemma mem_powers_card_of_isLinearMap_pow (F : Type*) {i : ℕ} [Field F] [Finite F] [Algebra F k]
    (h_lin : IsLinearMap F fun a : k ↦ a ^ i) :
    i ∈ Submonoid.powers (Nat.card F) := by sorry

lemma exists_local_universal_point {p : NumberField.RingOfIntegers E} (hp : x.baseHom p = 0)
    (hp₀ : p ≠ 0) :
    _root_.Finite (placeTorsion x k) ∧
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra k B) (_ : IsLocalRing B) (u : placeTorsion x B),
      (∀ {C : Type} [CommRing C] [Algebra k C],
        Function.Injective fun ψ : B →ₐ[k] C ↦ placeTorsionMap ψ u) ∧
      ∀ {C : Type} [CommRing C] [Algebra k C] [IsLocalRing C] (π : C →ₐ[k] k)
          (y : placeTorsion x C),
        placeTorsionMap π y = 0 → ∃ ψ : B →ₐ[k] C, placeTorsionMap ψ u = y := by sorry

lemma adjoin_eq_top_and_exists_algHom_eq_smul {B : Type*} [CommRing B] [Algebra k B] (z : B →ₐ[k] k)
    {τ : B} {N : ℕ} (hN : τ ^ N = 0) (h_dvd : ∀ b : B, z b = 0 → τ ∣ b) :
    k[τ] = ⊤ ∧ ∀ a : k, ∃ σ : B →ₐ[k] B, σ τ = a • τ := by sorry

omit [IsAlgClosed k] in

lemma exists_dual_mul_eq {B : Type*} [CommRing B] [Algebra k B] [IsLocalRing B] (z : B →ₐ[k] k)
    {t : B} (ht : t ≠ 0) :
    ∃ γ : Dual k B, ∀ b : B, γ (t * b) = z b := by sorry

lemma eq_zero_of_dvd_cofactor {B : Type*} [CommRing B] {τ b : B} {N : ℕ} (hN : τ ^ N = 0)
    (h_dvd : ∀ (i : ℕ) (g : B), b = τ ^ i * g → τ ^ i ≠ 0 → τ ∣ g) :
    b = 0 := by sorry

structure IsLocalParameter (L : k →+ (specOver k (DualNumber k) ⟶ x.groupScheme)) (N : ℕ)
    {B : Type} [CommRing B] [Algebra k B] (u : placeTorsion x B) (s : B →ₐ[k] TrivSqZeroExt k k)
    (τ : B) : Prop where

  injective : ∀ {C : Type} [CommRing C] [Algebra k C],
    Function.Injective fun ψ : B →ₐ[k] C ↦ placeTorsionMap ψ u

  exists_map_eq : ∀ {C : Type} [CommRing C] [Algebra k C] [IsLocalRing C] (π : C →ₐ[k] k)
    (y : placeTorsion x C), placeTorsionMap π y = 0 → ∃ ψ : B →ₐ[k] C, placeTorsionMap ψ u = y

  val_eq : (placeTorsionMap s u).val = L 1

  val_map_eq : ∀ a : k,
    (placeTorsionMap (TrivSqZeroExt.map (a • LinearMap.id)) (placeTorsionMap s u)).val = L a

  fst_eq_zero : (s τ).fst = 0

  snd_ne_zero : (s τ).snd ≠ 0

  pow_eq_zero : τ ^ N = 0

  dvd_of_fst_eq_zero : ∀ b : B, (s b).fst = 0 → τ ∣ b

  exists_lift : ∀ a : k, ∃ y : placeTorsion x B, (placeTorsionMap s y).val = L a

lemma exists_isLocalParameter {p : NumberField.RingOfIntegers E} (hp : x.baseHom p = 0)
    (hp₀ : p ≠ 0) {L : k →+ (specOver k (DualNumber k) ⟶ x.groupScheme)} (hL_ne : L 1 ≠ 0)
    (hL_fst : ∀ m : k, specOver.map (fstHom k k k) ≫ L m = 0)
    (hL_smul : ∀ (a : NumberField.RingOfIntegers E) (m : k),
      a • L m = L (((algebraMap k k).comp x.baseHom) a * m))
    (hL_map : ∀ m : k,
      specOver.map (AlgHom.restrictScalars k (TrivSqZeroExt.map (m • LinearMap.id))) ≫ L 1 = L m)
    {T : Type} (ν : T → placeTorsion x k)
    (h_param : ∀ (B : Type) [CommRing B] [IsLocalRing B] [Algebra k B] (z : placeTorsion x B)
      (π : B →ₐ[k] k), ∃ t : B, π t = 0 ∧ t ^ Nat.card {t' : T // ν t' = placeTorsionMap π z} = 0 ∧
        (placeTorsionMap π z = 0 → ∀ (C : Type) [CommRing C] [Algebra k C] (G : B →ₐ[k] C),
          G t = 0 → placeTorsionMap G z = 0)) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra k B) (_ : IsLocalRing B) (u : placeTorsion x B)
      (s : B →ₐ[k] TrivSqZeroExt k k) (τ : B),
      IsLocalParameter L (Nat.card {t' : T // ν t' = 0}) u s τ := by sorry

lemma pow_eq_div_of_isLocalParameter {L : k →+ (specOver k (DualNumber k) ⟶ x.groupScheme)}
    (hL_fst : ∀ m : k, specOver.map (fstHom k k k) ≫ L m = 0)
    {N : ℕ} {B : Type} [CommRing B] [Algebra k B] [IsLocalRing B] {u : placeTorsion x B}
    {s : B →ₐ[k] TrivSqZeroExt k k} {τ : B} (hT : IsLocalParameter L N u s τ) {i : ℕ}
    {γ : Dual k B} (hγ : ∀ b : B, γ (τ ^ i * b) = (s b).fst)
    {W : Type*} [AddCommGroup W] [Module k W]
    (f : ∀ (C : Type) [CommRing C] [Algebra k C] [IsLocalRing C],
      placeTorsion x C →ₛₗ[x.baseHom] W →ₗ[k] C)
    (hf : ∀ {C C' : Type} [CommRing C] [Algebra k C] [CommRing C'] [Algebra k C'] [IsLocalRing C]
      [IsLocalRing C'] (ψ : C →ₐ[k] C') (z : ↥(placeTorsion x C)) (l : W),
      f C' (placeTorsionMap ψ z) l = ψ (f C z l))
    {l : W} {g : B} (h_factor : f B u l = τ ^ i * g) (hg : (s g).fst ≠ 0) {y : placeTorsion x B}
    {a : k} (hy : (placeTorsionMap s y).val = L a) :
    a ^ i = γ (f B y l) / (s g).fst := by sorry

lemma apply_eq_zero_of_apply_universal_eq_zero {B : Type} [CommRing B] [Algebra k B] [IsLocalRing B]
    {u : placeTorsion x B}
    (h_fac : ∀ {C : Type} [CommRing C] [Algebra k C] [IsLocalRing C] (π : C →ₐ[k] k)
      (y : placeTorsion x C), placeTorsionMap π y = 0 → ∃ ψ : B →ₐ[k] C, placeTorsionMap ψ u = y)
    {W : Type*} [AddCommGroup W] [Module k W]
    (f : ∀ (C : Type) [CommRing C] [Algebra k C] [IsLocalRing C],
      placeTorsion x C →ₛₗ[x.baseHom] W →ₗ[k] C)
    (hf : ∀ {C C' : Type} [CommRing C] [Algebra k C] [CommRing C'] [Algebra k C'] [IsLocalRing C]
      [IsLocalRing C'] (ψ : C →ₐ[k] C') (z : ↥(placeTorsion x C)) (l : W),
      f C' (placeTorsionMap ψ z) l = ψ (f C z l))
    {l : W} (h_zero : f B u l = 0) (h_const : ∀ y : placeTorsion x k, f k y l = 0)
    (C : Type) [CommRing C] [Algebra k C] [IsLocalRing C] [Module.Finite k C]
    (y : placeTorsion x C) :
    f C y l = 0 := by sorry

lemma eq_zero_of_isLocalParameter (h_ker : RingHom.ker x.baseHom ≠ ⊥)
    {L : k →+ (specOver k (DualNumber k) ⟶ x.groupScheme)}
    (hL_fst : ∀ m : k, specOver.map (fstHom k k k) ≫ L m = 0)
    (hL_smul : ∀ (a : NumberField.RingOfIntegers E) (m : k),
      a • L m = L (((algebraMap k k).comp x.baseHom) a * m))
    {N : ℕ} {B : Type} [CommRing B] [Algebra k B] [IsLocalRing B] {u : placeTorsion x B}
    {s : B →ₐ[k] TrivSqZeroExt k k} {τ : B} (hT : IsLocalParameter L N u s τ)
    {γ : ℕ → Dual k B} (hγ : ∀ i : ℕ, τ ^ i ≠ 0 → ∀ b : B, γ i (τ ^ i * b) = (s b).fst)
    {W : Type*} [AddCommGroup W] [Module k W]
    (f : ∀ (C : Type) [CommRing C] [Algebra k C] [IsLocalRing C],
      placeTorsion x C →ₛₗ[x.baseHom] W →ₗ[k] C)
    (hf : ∀ {C C' : Type} [CommRing C] [Algebra k C] [CommRing C'] [Algebra k C'] [IsLocalRing C]
      [IsLocalRing C'] (ψ : C →ₐ[k] C') (z : ↥(placeTorsion x C)) (l : W),
      f C' (placeTorsionMap ψ z) l = ψ (f C z l))
    (hf_tangent : ∀ z : placeTorsion x (TrivSqZeroExt k k),
      specOver.map (fstHom k k k) ≫ z.val = 0 → f (TrivSqZeroExt k k) z = 0)
    (h_sep : ∀ l : W,
      (∀ (C : Type) [CommRing C] [Algebra k C] [IsLocalRing C] [Module.Finite k C]
        (z : ↥(placeTorsion x C)), f C z l = 0) → l = 0)
    {l : W} (h_const : ∀ y : placeTorsion x k, f k y l = 0)
    (h_coeff_zero : ∀ j : ℕ, 0 < j →
      τ ^ Nat.card (NumberField.RingOfIntegers E ⧸ RingHom.ker x.baseHom) ^ j ≠ 0 →
      γ (Nat.card (NumberField.RingOfIntegers E ⧸ RingHom.ker x.baseHom) ^ j) (f B u l) = 0) :
    l = 0 := by sorry

lemma finrank_le_of_placeTorsion (hw : D.IsGoodAt (RingHom.ker x.baseHom)) {V : ValuationSubring ℂ}
    {φ : V →+* k} {y : ThetaObject Y (Spec (CommRingCat.of V))}
    (hy : x.IsPullbackAlong (specMap φ) y) (h_full : y.FullLevelStructure) {W : Type*}
    [AddCommGroup W] [Module k W]
    (f : ∀ (C : Type) [CommRing C] [Algebra k C] [IsLocalRing C],
      placeTorsion x C →ₛₗ[x.baseHom] W →ₗ[k] C)
    (hf : ∀ {C C' : Type} [CommRing C] [Algebra k C] [CommRing C'] [Algebra k C'] [IsLocalRing C]
      [IsLocalRing C'] (ψ : C →ₐ[k] C') (z : ↥(placeTorsion x C)) (l : W),
      f C' (placeTorsionMap ψ z) l = ψ (f C z l))
    (hf_tangent : ∀ z : placeTorsion x (TrivSqZeroExt k k),
      specOver.map (fstHom k k k) ≫ z.val = 0 → f (TrivSqZeroExt k k) z = 0)
    (h_sep : ∀ l : W,
      (∀ (C : Type) [CommRing C] [Algebra k C] [IsLocalRing C] [Module.Finite k C]
        (z : ↥(placeTorsion x C)), f C z l = 0) → l = 0) :
    Module.finrank k W ≤ Fintype.card D.Index - 1 := by sorry

end New.Variety
