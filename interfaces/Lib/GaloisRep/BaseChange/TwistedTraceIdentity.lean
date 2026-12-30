import Lib.Adelic.AutomorphicForms.HeckeEigenforms
import Lib.Adelic.Landherr
import Lib.GaloisRep.BaseChange.GlobalRoot
import Lib.Shimura.TraceFormula.DefiniteTrace

section MoveCounting

open Set Finsupp

def New.IsSampleTotal {P A : Type*} (M : P → P → Set A) (F : P → ℂ) (c a : ℂ) : Prop :=
  ∃ w : P →₀ ℂ,
    a = lift ℂ ℂ P F w ∧
    ∀ y : P, (∀ x : P, ∀ g ∈ M x y, F x ≠ 0) → lift ℂ ℂ P (fun x ↦ (M x y).ncard) w = c

lemma New.IsSampleTotal.mul_eq_mul_of_bijOn {P Q A B : Type*} {c d a b : ℂ} {M : P → P → Set A}
    {N : Q → Q → Set B} {F : P → ℂ} (F' : Q → ℂ) (h_tot : IsSampleTotal M F c a)
    (h_tot' : IsSampleTotal N F' d b) (m : P → Q) (S : Set P)
    (hF_supp : ∀ x : P, F x ≠ 0 → x ∈ S)
    (hF'_eq : ∀ x ∈ S, ∀ y : Q, ∀ g ∈ N y (m x), F' y = F x)
    (h_bij : ∀ y : Q, F' y ≠ 0 →
      ∃ (z : P) (J : A → B), ∀ x : P, BijOn J (M x z) {g ∈ N y (m x) | x ∈ S}) :
    b * c = d * a := by sorry

end MoveCounting

section TwistedTraceSum

open Subgroup LinearMap New.Variety DoubleCoset New.HasFiniteType Finset

variable {E n : Type} [Field E] [New.CMType E] [Fintype n] [DecidableEq n]
  (V : New.Space E n 1) (κ : New.Weight E)

private lemma New.Space.compLeft_comp_funLeft_mem_forms (σ : Gf E n ≃* Gf E n)
    (hσ_cont : Continuous σ.symm) (τ : U V.J ≃* U V.J)
    (hτ : ∀ γ : U V.J, V.embFin (τ γ) = σ (V.embFin γ))
    (s : (WeylIndex n κ.fst → ℂ) →ₗ[ℂ] WeylIndex n κ.fst → ℂ)
    (hs : ∀ γ : U V.J, s * V.weightRep κ.fst κ.snd γ = V.weightRep κ.fst κ.snd (τ γ) * s)
    {ψ : Gf E n → WeylIndex n κ.fst → ℂ} (hψ : ψ ∈ V.forms κ) :
    (s.compLeft (Gf E n) ∘ₗ funLeft ℂ (WeylIndex n κ.fst → ℂ) σ.symm) ψ ∈ V.forms κ := by sorry

private lemma New.Space.restrict_compLeft_comp_funLeft_mem_levelSpace {L : Subgroup (Gf E n)}
    (σ : Gf E n ≃* Gf E n) (hσ : L.comap σ = L)
    (s : (WeylIndex n κ.fst → ℂ) →ₗ[ℂ] WeylIndex n κ.fst → ℂ)
    (h_forms : ∀ x ∈ V.forms κ,
      (s.compLeft (Gf E n) ∘ₗ funLeft ℂ (WeylIndex n κ.fst → ℂ) σ.symm) x ∈ V.forms κ)
    {ψ : V.forms κ} (hψ : ψ ∈ levelSpace (V.formTranslation κ) L) :
    ((s.compLeft (Gf E n) ∘ₗ funLeft ℂ (WeylIndex n κ.fst → ℂ) σ.symm).restrict h_forms) ψ ∈
      levelSpace (V.formTranslation κ) L := by sorry

open Classical in

private lemma New.Space.sum_inv_card_classAut_mul_card_eq_relIndex {L J : Subgroup (Gf E n)}
    [HasFiniteType V.Γf L] [HasFiniteType V.Γf J] (hJ : L ≤ J)
    (S : Gf E n → Gf E n → Finset (U V.J))
    (h_card : ∀ g h : Gf E n, #(S g h) =
      if DoubleCoset.mk V.Γf J g = DoubleCoset.mk V.Γf J h then Nat.card (classAut V.Γf J g) else 0)
    (x : Gf E n) :
    ∑ i : DoubleCoset.Quotient V.Γf L,
      (((Nat.card (classAut V.Γf L i.out) : ℚ)⁻¹ : ℚ) : ℂ) * #(S x i.out) = L.relIndex J := by sorry

private lemma New.Space.range_domRestrict_levelSpace_eq_coindV_inf {L : Subgroup (Gf E n)}
    (hL_open : L.IsOpen) :
    LinearMap.range ((V.forms κ).subtype.domRestrict (levelSpace (V.formTranslation κ) L)) =
      (V.weightRep κ.fst κ.snd).coindV V.embFin ⊓ Submodule.pi (∅ : Set (Gf E n)) ⊥ ⊓
        levelSpace (rightRegular ℂ (Gf E n) (WeylIndex n κ.fst → ℂ)) L := by sorry

lemma New.Space.isSampleTotal_twisted_trace {K L : Subgroup (Gf E n)} (σ : Gf E n ≃* Gf E n)
    (hσ_cont : Continuous σ.symm) (hK : K ≤ stdLevel E n) (hL : L ≤ K) (hL_open : L.IsOpen)
    (hσ : L.comap σ = L) (τ : U V.J ≃* U V.J) :
    let j := V.embFin
    let ρ := V.weightRep κ.fst κ.snd
    (∀ γ : U V.J, j (τ γ) = σ (j γ)) →
    ∀ s : (WeylIndex n κ.fst → ℂ) →ₗ[ℂ] WeylIndex n κ.fst → ℂ,
      (∀ γ : U V.J, s * ρ γ = ρ (τ γ) * s) →
      ∃ c ≠ (0 : ℂ), ∃ (h : ∀ x ∈ V.forms κ,
        (s.compLeft (Gf E n) ∘ₗ funLeft ℂ (WeylIndex n κ.fst → ℂ) σ.symm) x ∈ V.forms κ)
        (h' : ∀ x ∈ levelSpace (V.formTranslation κ) L,
          ((s.compLeft (Gf E n) ∘ₗ funLeft ℂ (WeylIndex n κ.fst → ℂ) σ.symm).restrict h)
            x ∈ levelSpace (V.formTranslation κ) L),
        ∀ {φ : Gf E n → ℂ} {T : Module.End ℂ (levelSpace (V.formTranslation κ) L)},
        IsOperatorOf (V.formTranslation κ) L T φ →
        IsSampleTotal

          (fun p q : Gf E n × U V.J ↦
            {g : U V.J | q.fst⁻¹ * j g * p.fst ∈ K ∧ g⁻¹ * q.snd * τ g = p.snd})

          (fun y : Gf E n × U V.J ↦
            φ (y.fst⁻¹ * j y.snd * σ y.fst) * (ρ y.snd * s).trace ℂ (WeylIndex n κ.fst → ℂ)) c

          ((T *
              ((s.compLeft (Gf E n) ∘ₗ funLeft ℂ (WeylIndex n κ.fst → ℂ) σ.symm).restrict
                h).restrict h').trace ℂ (levelSpace (V.formTranslation κ) L)) := by sorry

end TwistedTraceSum

section BaseChangeWeight

open NumberField Matrix ComplexEmbedding ComplexConjugate Finset Module Fin RingHom Equiv Function

variable {E E' n : Type} [Field E] [Field E'] [Algebra E E'] [IsGalois E E'] [Fintype n]
    {σ : Gal(E'/E)}

noncomputable def New.Weight.baseChange (κ : Weight E) : Weight E' :=
  (fun u ↦ κ.1 (u.comap (algebraMap E E')), fun u ↦ κ.2 (u.comap (algebraMap E E')))

lemma New.exists_trace_mul_weightRep_eq_of_twistedNorm_eq [DecidableEq n] (hσ : σ ≠ 1)
    [hp : Fact (finrank E E').Prime] [CMType E] [hCM : CMTypeOver E E'] (κ : Weight E) :
    let j : U (1 : Matrix n n E) →* U (1 : Matrix n n E') :=
      U.map (algebraMap E E') (map_star_CM (algebraMap E E')) (map_one (algebraMap E E').mapMatrix)
    let ω : U (1 : Matrix n n E') →* U (1 : Matrix n n E') := U.mapEnd (map_star_CM σ)
    let ρ : Representation ℂ (U (stdSpace E' n).J) (WeylIndex n κ.baseChange.fst → ℂ) :=
      (stdSpace E' n).weightRep κ.baseChange.fst κ.baseChange.snd
    ∃ s : (WeylIndex n κ.baseChange.fst → ℂ) →ₗ[ℂ] WeylIndex n κ.baseChange.fst → ℂ,

      (∀ δ : U (stdSpace E' n).J, s * ρ δ = ρ (ω δ) * s) ∧

      ∀ (δ : U (1 : Matrix n n E')) (γ : U (1 : Matrix n n E)),
        twistedNorm ω (Module.finrank E E') δ = j γ →
        (s * ρ δ).trace ℂ (WeylIndex n κ.baseChange.fst → ℂ) =
          ((stdSpace E n).weightRep κ.fst κ.snd γ).trace ℂ (WeylIndex n κ.fst → ℂ) := by sorry

end BaseChangeWeight

section TwistedTraceIdentity

open Matrix Polynomial Module Function New U Space

attribute [local implicit_reducible] stdSpace

lemma New.twistedNorm_inv_mul_mul_galoisGf {E E' n : Type*} [Field E] [CMType E] [Field E']
    [Algebra E E']
    [Fintype n] [DecidableEq n] {σ : Gal(E'/E)} [CMTypeOver E E'] [IsGalois E E'] (x δ : Gf E' n) :
    twistedNorm (galoisGf σ) (finrank E E') (x⁻¹ * δ * galoisGf σ x) =
      x⁻¹ * twistedNorm (galoisGf σ) (finrank E E') δ * x := by sorry

private lemma New.exists_isUnit_aeval_and_isRootQuotient_le {E E' n : Type} [Field E] [CMType E]
    [Field E'] [Algebra E E'] [Fintype n] [DecidableEq n] {σ : Gal(E'/E)} (hσ : σ ≠ 1)
    {μ : (𝔸f E)ˣ →* ℂˣ} [CMTypeOver E E'] [IsStep (E := E) E' μ] {δ : U (1 : Matrix n n E')}
    (h_fixed : σ • (δ : Matrix n n E').charpoly = (δ : Matrix n n E').charpoly)
    {z : (𝔸f E')[X]} (hz : IsNormRoot n (adeleMap σ) (finrank E E') 1 (kerCompNorm E' μ)
      ((δ : Matrix n n E').charpoly.map (algebraMap E' (𝔸f E'))) z) :
    let e : U (1 : Matrix n n E') →* Gf E' n :=
      U.map (algebraMap E' (𝔸f E')) (fun x : E' ↦ (star_algebraMap_finAdele x).symm)
        (map_one (algebraMap E' (𝔸f E')).mapMatrix)
    ∃ (z₀ : E'[X]) (b : (𝔸f E')[X]), ∀ ν : U (1 : Matrix n n E'),
      (ν : Matrix n n E').charpoly = (δ : Matrix n n E').charpoly →
        let x : (𝔸f E')[X] := z₀.map (algebraMap E' (𝔸f E')) * (b.map (adeleMap ↑σ) * z)
        IsUnit (aeval (e ν : Matrix n n (𝔸f E')) x) ∧
          IsRootQuotient (e ν) x ≤ IsRootQuotient (e ν) b := by sorry

lemma New.exists_isRootQuotient_of_isNormRoot {E E' n : Type} [Field E] [CMType E] [Field E']
  [Algebra E E']
    [Fintype n] [DecidableEq n] {σ : Gal(E'/E)} (hσ : σ ≠ 1) {μ : (𝔸f E)ˣ →* ℂˣ} [CMTypeOver E E']
    [IsStep (E := E) E' μ] {C : E'[X] → Prop} {z : E'[X] → (𝔸f E')[X]}
    (hC : ∀ P : E'[X], C P → σ • P = P) (hz : ∀ P : E'[X], C P →
      IsNormRoot n (adeleMap σ) (finrank E E') 1 (kerCompNorm E' μ) (P.map (algebraMap E' (𝔸f E')))
        (z P)) :
    let e : U (1 : Matrix n n E') →* Gf E' n :=
      U.map (algebraMap E' (𝔸f E')) (fun x : E' ↦ (star_algebraMap_finAdele x).symm)
        (map_one (algebraMap E' (𝔸f E')).mapMatrix)
    let ω : U (1 : Matrix n n E') →* U (1 : Matrix n n E') := U.mapEnd (map_star_CM σ)
    let q (δ : U (1 : Matrix n n E')) : E'[X] := (δ : Matrix n n E').charpoly
    ∃ (A : U (1 : Matrix n n E') → U (1 : Matrix n n E')) (B : U (1 : Matrix n n E') → Gf E' n),
      (∀ {ν ν' : U (1 : Matrix n n E')} (g : U (1 : Matrix n n E')), C (q ν) → SemiconjBy g ν ν' →
        C (q ν') ∧ A ν' = g * A ν * g⁻¹ ∧ B ν' = e g * B ν * (e g)⁻¹) ∧
      ∀ {ν δ : U (1 : Matrix n n E')}, C (q ν) → SemiconjBy δ (ω ν) ν → ∃ r : Gf E' n,
        IsUnit (aeval (e ν : Matrix n n (𝔸f E')) (z (q ν))) ∧
        IsRootQuotient (e ν) (z (q ν)) r ∧
        r⁻¹ * e δ = (B ν)⁻¹ * e (A ν * δ) * galoisGf σ (B ν) := by sorry

section MatchingRoots

variable {E E' n : Type} [Field E] [CMType E] [Field E'] [Algebra E E'] [Fintype n] [DecidableEq n]
  [CMTypeOver E E']

private structure New.IsBaseChangeMaps (σ : Gal(E'/E))
    (j : U (1 : Matrix n n E) →* U (1 : Matrix n n E'))
    (ω : U (1 : Matrix n n E') →* U (1 : Matrix n n E')) (e : U (1 : Matrix n n E') →* Gf E' n) :
    Prop where
  j_injective : Injective j
  e_injective : Injective e
  map_apply_eq_galoisGf (δ : U (1 : Matrix n n E')) : e (ω δ) = galoisGf σ (e δ)
  map_apply_eq_baseChangeGf (γ : U (1 : Matrix n n E)) :
    e (j γ) = baseChangeGf ((stdSpace E n).embFin γ)
  map_apply_eq_self (γ : U (1 : Matrix n n E)) : ω (j γ) = j γ
  galoisGf_baseChangeGf (g : Gf E n) : galoisGf σ (baseChangeGf g) = baseChangeGf g

  exists_baseChangeGf_eq (g : Gf E' n) : galoisGf σ g = g → ∃ k : Gf E n, baseChangeGf k = g

  exists_j_eq (δ : U (1 : Matrix n n E')) : ω δ = δ → ∃ γ : U (1 : Matrix n n E), j γ = δ

  exists_ω_eq_inv_mul (s : U (1 : Matrix n n E')) (u : Gf E' n) :
    e s = u * (galoisGf σ u)⁻¹ → twistedNorm ω (finrank E E') s = 1 →
      ∃ g : U (1 : Matrix n n E'), ω g = s⁻¹ * g

private structure New.IsMatchingRoots (σ : Gal(E'/E)) (K : Subgroup (Gf E' n)) (f : Gf E n → ℂ)
    (φ : U (1 : Matrix n n (𝔸f E')) → ℂ) (j : U (1 : Matrix n n E) →* U (1 : Matrix n n E'))
    (ω : U (1 : Matrix n n E') →* U (1 : Matrix n n E')) (e : U (1 : Matrix n n E') →* Gf E' n)
    (Good : U (1 : Matrix n n E') → Prop) (A : U (1 : Matrix n n E') → U (1 : Matrix n n E'))
    (B : U (1 : Matrix n n E') → Gf E' n) : Prop where
  apply_inv_mul_mul_galoisGf (k : Gf E' n) (hk : k ∈ K) (δ : Gf E' n) :
    φ (k⁻¹ * δ * galoisGf σ k) = φ δ
  good_of_apply_ne_zero (x : Gf E n) (γ : U (1 : Matrix n n E)) :
    f (x⁻¹ * (stdSpace E n).embFin γ * x) ≠ 0 → Good (j γ)
  good_twistedNorm (x : Gf E' n) (δ : U (1 : Matrix n n E')) :
    φ (x⁻¹ * e δ * galoisGf σ x) ≠ 0 → Good (twistedNorm ω (finrank E E') δ)
  good_and_conj_of_semiconjBy {ν ν' : U (1 : Matrix n n E')} (g : U (1 : Matrix n n E')) :
    Good ν → SemiconjBy g ν ν' →
    Good ν' ∧ A ν' = g * A ν * g⁻¹ ∧ B ν' = e g * B ν * (e g)⁻¹
  map_twistedNorm_eq {ν δ : U (1 : Matrix n n E')} : Good ν → SemiconjBy δ (ω ν) ν →
    e (twistedNorm ω (finrank E E') δ) =
      e ν * ((B ν)⁻¹ * e (twistedNorm ω (finrank E E') (A ν * δ)) * B ν)
  exists_inv_mul_eq {ν δ : U (1 : Matrix n n E')} : Good ν → SemiconjBy δ (ω ν) ν →
    ∃ r : Gf E' n, r⁻¹ * e δ = (B ν)⁻¹ * e (A ν * δ) * galoisGf σ (B ν) ∧
      ∀ y : Gf E' n,
        (∀ g : Gf E n, baseChangeGf g = y⁻¹ * e ν * y →
          twistedNorm (galoisGf σ) (finrank E E') (y⁻¹ * r * y) = y⁻¹ * e ν * y →
          f g = φ (y⁻¹ * r * y)) ∧
        ∀ δ' : Gf E' n, twistedNorm (galoisGf σ) (finrank E E') δ' = y⁻¹ * e ν * y → φ δ' ≠ 0 →
          (y⁻¹ * r * y)⁻¹ * δ' ∈ K

variable {σ : Gal(E'/E)} {j : U (1 : Matrix n n E) →* U (1 : Matrix n n E')}
  {ω : U (1 : Matrix n n E') →* U (1 : Matrix n n E')} {e : U (1 : Matrix n n E') →* Gf E' n}
  {K : Subgroup (Gf E' n)} {f : Gf E n → ℂ} {φ : U (1 : Matrix n n (𝔸f E')) → ℂ}
  {Good : U (1 : Matrix n n E') → Prop} {A : U (1 : Matrix n n E') → U (1 : Matrix n n E')}
  {B : U (1 : Matrix n n E') → Gf E' n}

private lemma New.smul_charpoly_eq_of_semiconjBy {ν δ : U (1 : Matrix n n E')}
    (hν : SemiconjBy δ (U.mapEnd (map_star_CM σ) ν) ν) :
    σ • (ν : Matrix n n E').charpoly = (ν : Matrix n n E').charpoly := by sorry

private lemma New.isBaseChangeMaps (μ : (𝔸f E)ˣ →* ℂˣ) [IsStep (E := E) E' μ] (hσ : σ ≠ 1) :
    let j : U (1 : Matrix n n E) →* U (1 : Matrix n n E') :=
      U.map (algebraMap E E') (map_star_CM (algebraMap E E')) (map_one (algebraMap E E').mapMatrix)
    let ω : U (1 : Matrix n n E') →* U (1 : Matrix n n E') := U.mapEnd (map_star_CM σ)
    let e : U (1 : Matrix n n E') →* Gf E' n :=
      U.map (algebraMap E' (𝔸f E')) (fun x : E' ↦ (star_algebraMap_finAdele x).symm)
        (map_one (algebraMap E' (𝔸f E')).mapMatrix)
    New.IsBaseChangeMaps σ j ω e := by sorry

private lemma New.IsBaseChangeMaps.twistedNorm_conj [IsGalois E E']
    (H : New.IsBaseChangeMaps σ j ω e) (x : Gf E' n) (δ : U (1 : Matrix n n E')) :
    twistedNorm (galoisGf σ) (finrank E E') (x⁻¹ * e δ * galoisGf σ x) =
      x⁻¹ * e (twistedNorm ω (finrank E E') δ) * x := by sorry

private lemma New.IsBaseChangeMaps.semiconjBy_twistedNorm [IsGalois E E']
    (H : New.IsBaseChangeMaps σ j ω e) (δ : U (1 : Matrix n n E')) :
    SemiconjBy δ (ω (twistedNorm ω (finrank E E') δ)) (twistedNorm ω (finrank E E') δ) := by sorry

private lemma New.IsMatchingRoots.commute_inv (R : New.IsMatchingRoots σ K f φ j ω e Good A B)
    {ν : U (1 : Matrix n n E')} (h_good : Good ν) : Commute (A ν)⁻¹ ν := by sorry

private lemma New.IsMatchingRoots.semiconjBy_inv (R : New.IsMatchingRoots σ K f φ j ω e Good A B)
    (H : New.IsBaseChangeMaps σ j ω e) {γ : U (1 : Matrix n n E)} (h_good : Good (j γ)) :
    SemiconjBy (A (j γ))⁻¹ (ω (j γ)) (j γ) := by sorry

private lemma New.IsMatchingRoots.commute_map (R : New.IsMatchingRoots σ K f φ j ω e Good A B)
    {ν : U (1 : Matrix n n E')} (h_good : Good ν) : Commute (B ν) (e ν) := by sorry

private lemma New.IsMatchingRoots.twistedNorm_inv (R : New.IsMatchingRoots σ K f φ j ω e Good A B)
    (H : New.IsBaseChangeMaps σ j ω e) {γ : U (1 : Matrix n n E)} (h_good : Good (j γ)) :
    twistedNorm ω (finrank E E') (A (j γ))⁻¹ = j γ := by sorry

private lemma New.IsMatchingRoots.apply_inv_mul_embFin_mul_eq [IsGalois E E']
    (R : New.IsMatchingRoots σ K f φ j ω e Good A B) (H : New.IsBaseChangeMaps σ j ω e)
    (x : Gf E n) (γ : U (1 : Matrix n n E)) (h_good : Good (j γ)) :
    f (x⁻¹ * (stdSpace E n).embFin γ * x) =
      φ (((B (j γ))⁻¹ * baseChangeGf x)⁻¹ * e (A (j γ))⁻¹ *
        galoisGf σ ((B (j γ))⁻¹ * baseChangeGf x)) := by sorry

private lemma New.exists_isMatchingRoots (hσ : σ ≠ 1) {μ : (𝔸f E)ˣ →* ℂˣ} [IsStep (E := E) E' μ]
    (h_pair : IsMatchingPair (adeleMap_star σ) (finrank E E') 1 (kerCompNorm E' μ) baseChangeGf K f
      φ) :
    let e : U (1 : Matrix n n E') →* Gf E' n :=
      U.map (algebraMap E' (𝔸f E')) (fun x : E' ↦ (star_algebraMap_finAdele x).symm)
        (map_one (algebraMap E' (𝔸f E')).mapMatrix)
    let ω : U (1 : Matrix n n E') →* U (1 : Matrix n n E') := U.mapEnd (map_star_CM σ)
    ∀ _h_maps : New.IsBaseChangeMaps σ j ω e,
      ∃ (Good : U (1 : Matrix n n E') → Prop) (A : U (1 : Matrix n n E') → U (1 : Matrix n n E'))
        (B : U (1 : Matrix n n E') → Gf E' n), New.IsMatchingRoots σ K f φ j ω e Good A B := by sorry

private lemma New.IsMatchingRoots.exists_bijOn_of_ne_zero [IsGalois E E']
    (hK_split : ∀ s ∈ K,
      twistedNorm (galoisGf σ) (finrank E E') s = 1 → ∃ t ∈ K, galoisGf σ t = s⁻¹ * t)
    (H : New.IsBaseChangeMaps σ j ω e) (R : New.IsMatchingRoots σ K f φ j ω e Good A B)
    (τ : U (1 : Matrix n n E') ≃* U (1 : Matrix n n E'))
    (hτ : ∀ g : U (1 : Matrix n n E'), τ g = ω g)
    (m : Gf E n × U (1 : Matrix n n E) → Gf E' n × U (1 : Matrix n n E'))
    (hm : ∀ p : Gf E n × U (1 : Matrix n n E),
      m p = ((B (j p.snd))⁻¹ * baseChangeGf p.fst, (A (j p.snd))⁻¹))
    {x : Gf E' n} {δ : U (1 : Matrix n n E')} (hφ : φ (x⁻¹ * e δ * galoisGf σ x) ≠ 0) :
    ∃ (z : Gf E n × U (1 : Matrix n n E)) (J : U (1 : Matrix n n E) → U (1 : Matrix n n E')),
      ∀ p : Gf E n × U (1 : Matrix n n E),
        Set.BijOn J
          {a : U (1 : Matrix n n E) |
            z.fst⁻¹ * (stdSpace E n).embFin a * p.fst ∈ K.comap baseChangeGf ∧
              a⁻¹ * z.snd * a = p.snd}
          {g ∈ {g : U (1 : Matrix n n E') |
            (m p).fst⁻¹ * e g * x ∈ K ∧ g⁻¹ * (m p).snd * τ g = δ} | Good (j p.snd)} := by sorry

end MatchingRoots

lemma New.twisted_trace_identity {E E' n : Type} [Field E] [CMType E] [Field E'] [Algebra E E']
    [Fintype n] [DecidableEq n] {σ : Gal(E'/E)} (hσ : σ ≠ 1) {μ : (𝔸f E)ˣ →* ℂˣ} [CMTypeOver E E']
    [IsStep (E := E) E' μ] (κ : Weight E) {K L : Subgroup (Gf E' n)} (hK : K ≤ stdLevel E' n)
    (hL : L ≤ K) (hL_open : L.IsOpen) (hL_σ : L.comap (galoisGf σ) = L)
    (hK_split : ∀ s ∈ K,
      twistedNorm (galoisGf σ) (finrank E E') s = 1 → ∃ t ∈ K, galoisGf σ t = s⁻¹ * t) :
    ∃ c ≠ (0 : ℂ), ∃ t : End ℂ ((stdSpace E' n).forms κ.baseChange),

      (∀ (g : Gf E' n) (ψ : (stdSpace E' n).forms κ.baseChange),
        t ((stdSpace E' n).formTranslation κ.baseChange g ψ) =
          (stdSpace E' n).formTranslation κ.baseChange (galoisGf σ g) (t ψ)) ∧

      ∃ ht : ∀ x ∈ levelSpace ((stdSpace E' n).formTranslation κ.baseChange) L,
        t x ∈ levelSpace ((stdSpace E' n).formTranslation κ.baseChange) L,

        ∀ (f : Gf E n → ℂ) (φ : U (1 : Matrix n n (𝔸f E')) → ℂ),
        IsMatchingPair (adeleMap_star σ) (finrank E E') 1 (kerCompNorm E' μ) baseChangeGf K f φ →
        ∀ (T : End ℂ (levelSpace ((stdSpace E n).formTranslation κ) (L.comap baseChangeGf)))
          (T' : End ℂ (levelSpace ((stdSpace E' n).formTranslation κ.baseChange) L)),
          IsOperatorOf ((stdSpace E n).formTranslation κ) (L.comap baseChangeGf) T f →
          IsOperatorOf ((stdSpace E' n).formTranslation κ.baseChange) L T' φ →
          (T' * t.restrict ht).trace ℂ
              (levelSpace ((stdSpace E' n).formTranslation κ.baseChange) L) =
            c * T.trace ℂ
              (levelSpace ((stdSpace E n).formTranslation κ) (L.comap baseChangeGf)) := by sorry

end TwistedTraceIdentity
