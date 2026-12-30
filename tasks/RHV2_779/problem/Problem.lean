import Lib.GaloisRep.TaylorWiles
import New.Congruences.GaloisRepresentations.RowsAndColumnsFromLabels
import New.OneLift.FalseLifts.BottomOfTower

namespace New.Selmer

open Patching Subgroup Representation MonoidAlgebra Gf stdLevel Set Matrix Polynomial Space

variable {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {P : Parameters} {D : Data P}
  {r n : Type} [Fintype r] [DecidableEq r] [Fintype n]

section

variable {O : DescentPair D.E r n} [DecidableEq n]

open scoped Classical in
set_option backward.isDefEq.respectTransparency false in

theorem hasParahoricType_chosenGLRep {S : Submodule ℂ (Gf D.E n → WeylIndex n O.columnCount → ℂ)}
    {π : Representation ℂ (Gf D.E n) S}
    {u : levelSpace π (levelOf O.placeAt (descentResidueLevel O.toLevelPlaces O.incl)) O.levelChar}
    {i : O.ChosenIndex} {hw : (O.chosenPlace i).IsSplit}
      {f : Gf D.E n → WeylIndex n O.columnCount → ℂ}
    (h_loc : ∀ k : GL n (LocField (O.chosenPlace i)),
      (π (ofSplitPlace hw k) u.val).val = fun x : Gf D.E n ↦ f (x * ofSplitPlace hw k)) :
    HasParahoricType f hw O.incl (fun a : n ↦ if a ∈ Set.range O.incl then 0 else 1)
      (O.tamePart (O.chosenPlace i))⁻¹ (s := 1) 1 fun g : GL r (ResField (O.chosenPlace i)) ↦
        (O.chosenGLRep π (Pi.mulSingle i g) u).val.val := by sorry

lemma coe_asAlgebraHom_chosenGLRep_apply {W : Type*} [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ (Gf D.E n) W) (a : MonoidAlgebra ℂ (O.ChosenGL r))
    (v : levelSpace π (levelOf O.placeAt (descentResidueLevel O.toLevelPlaces O.incl))
      O.levelChar) :
    ((O.chosenGLRep π).asAlgebraHom a v).val = ∑ g ∈ a.coeff.support, a.coeff g •
        (∏ i : O.ChosenIndex, O.tamePart (O.chosenPlace i) (g i).val.det) •
          π (liftResidue (firstBlockHom O.toLevelPlaces O.incl g)) v := by sorry

open scoped Classical in

lemma componentOn_places_eq_self {k : Gf D.E n} (hk : k ∈ supportedOn n O.places) :
    componentOn n O.places.toFinset k = k := by sorry

open scoped Classical in

lemma toSmoothForm_mem_levelSpace_componentOn (y : O.FormV) :
    y.toSmoothForm ∈ levelSpace (((stdSpace D.E n).formTranslation (O.columnCount, O.detExp)).comp
        (componentOn n O.places.toFinset))
      (levelOf O.placeAt (descentResidueLevel O.toLevelPlaces O.incl)) O.levelChar := by sorry

open scoped Classical in

lemma toSmoothForm_typeProjection (c : (i : O.ChosenIndex) → (ResField (O.chosenPlace i))[X])
    (y : O.FormV) : (typeProjection O c y).toSmoothForm =
      ∑ g ∈ (tupleIdem r c).coeff.support, (tupleIdem r c).coeff g •
        (∏ i : O.ChosenIndex, O.tamePart (O.chosenPlace i) (g i).val.det) •
          (stdSpace D.E n).formTranslation (O.columnCount, O.detExp)
            (componentOn n O.places.toFinset
            (liftResidue (firstBlockHom O.toLevelPlaces O.incl g))) y.toSmoothForm := by sorry

lemma chosenGroupOrder_nsmul_typeProjection_mem_ellIntegralForms {ϑ : D.Twist}
    {c : (i : O.ChosenIndex) → (ResField (O.chosenPlace i))[X]} (h_lift : IsLiftSetting O c ϑ)
    (y : O.FormV) (hy : y.toSmoothForm ∈ BaseLevel.ellIntegralForms) :
    D.chosenGroupOrder • (typeProjection O c y).toSmoothForm ∈ BaseLevel.ellIntegralForms := by sorry

omit [DecidableEq n] [PadicIso ℓ] in

lemma notMem_and_star_notMem_range_union_places {ϑ : D.Twist}
    {c : (i : O.ChosenIndex) → (ResField (O.chosenPlace i))[X]} (h_lift : IsLiftSetting O c ϑ)
    (hQ : IsAuxiliary (badPlaces D ℓ) ϑ.Q) {K : Type} {U : K → FinPlace D.E}
    (hU : ∀ k : K, U k ∉ badPlaces D ℓ) {v : FinPlace D.E}
    (h_exc : v ∉ ((ϑ.Q : Set (FinPlace D.E)).conjClosure ∪ (range U).conjClosure) \
      (placesDividing D.E ℓ ∪ placesAboveM D))
    (h_chosen : v ∉ (range O.chosenPlace).conjClosure) :
    v ∉ range U ∪ O.places ∧ star v ∉ range U ∪ O.places := by sorry

noncomputable def normalisedJumps (O : DescentPair D.E r n) (σ : D.E →+* ℂ) : Multiset ℤ :=
  (jumps (O.columnCount, O.detExp) (Fintype.card n) σ).map fun u : ℤ ↦
    u + -((AutChar.HasWeight.inv (μ := O.charW)).toAlgebraic (-Fintype.card r) 0).val.2.toAdd σ

lemma isRepOfType_normalisedRep [Nonempty n] {ϑ : D.Twist}
    {c : (i : O.ChosenIndex) → (ResField (O.chosenPlace i))[X]} (h_lift : IsLiftSetting O c ϑ)
    {f : (stdSpace D.E n).forms (O.columnCount, O.detExp)} {H : FinPlace D.E → ℂ[X]}
      {R : GalRep ℓ D.E n}
    (h_eig : IsEigenform f.val H) (h_att : GaloisRep.Attached H R) {S : Set (FinPlace D.E)}
    (h_sph : ∀ v ∉ S \ (placesDividing D.E ℓ ∪ placesAboveM D),
      v ∉ (range O.chosenPlace).conjClosure →
        f.val ∈ sphericalAt (rightRegular ℂ (Gf D.E n) (WeylIndex n O.columnCount → ℂ)) v)
    {s : ℕ} {t : Fin s → ℕ} (h_lab : ∀ i : O.ChosenIndex,
      HasProductLabel f.val (O.isConjApart_chosenPlace.star_ne i i)
        (faithfulChar (ResField (O.chosenPlace i))) (Fintype.card r) (scaledTypePoly O c i) 1 t) :
    IsRepOfType O O.rankDiff (normalisedJumps O)
      (fun i : O.ChosenIndex ↦ scaledTypePoly O c i * (X - 1) ^ O.rankDiff) S
      (normalisedRep O R) := by sorry

end

lemma normalisedJumps_eq_map_hcParameter (O : DescentPair D.E r n) (σ : D.E →+* ℂ) :
    normalisedJumps O σ = (Multiset.range (Fintype.card n)).map fun p : ℕ ↦
        ((O.rankDiff : ℤ) - 1 - cmSign σ *
          (hcParameter O.columnCount O.detExp (Fintype.card n) (NumberField.InfinitePlace.mk σ) p -
            2 * Exchange.negCount O.signs + Fintype.card r)) / 2 := by sorry

theorem normalisedJumps_eq_range_add_map (O : DescentPair D.E r n) (h_even : Even (Fintype.card n))
    {l : NumberField.InfinitePlace D.E → r → ℤ} (h_fits : O.FitsParams l) (σ : D.E →+* ℂ) :
    normalisedJumps O σ = (Multiset.range O.rankDiff).map (fun b : ℕ ↦ (b : ℤ)) +
        Finset.univ.val.map fun c : r ↦
          ((O.rankDiff : ℤ) - 1 - cmSign σ * (l (NumberField.InfinitePlace.mk σ) c -
            2 * O.weight (NumberField.InfinitePlace.mk σ))) / 2 := by sorry

variable {O : DescentPair D.E r n} [DecidableEq n]

lemma apply_ofSplitPlace_eq_formTranslation
    {π : Representation ℂ (Gf D.E n) ((stdSpace D.E n).forms (O.columnCount, O.detExp))}
    (hπ : ∀ k ∈ supportedOn n O.places, π k = (stdSpace D.E n).formTranslation
      (O.columnCount, O.detExp) k)
    (j : O.ChosenIndex ⊕ O.TwistIndex) (k : GL n (LocField (O.placeAt j))) :
    π (ofSplitPlace (O.apart.star_ne j j) k) =
      (stdSpace D.E n).formTranslation (O.columnCount, O.detExp)
        (ofSplitPlace (O.apart.star_ne j j) k) := by sorry

open scoped Classical in

lemma hasProductLabel_of_tupleIdem_apply_ne_zero
    {π : Representation ℂ (Gf D.E n) ((stdSpace D.E n).forms (O.columnCount, O.detExp))}
      {ϑ : D.Twist}
    {c : (i : O.ChosenIndex) → (ResField (O.chosenPlace i))[X]} (h_lift : IsLiftSetting O c ϑ)
    (hπ : ∀ k ∈ supportedOn n O.places, π k = (stdSpace D.E n).formTranslation
      (O.columnCount, O.detExp) k)
    {u : levelSpace π (levelOf O.placeAt (descentResidueLevel O.toLevelPlaces O.incl)) O.levelChar}
    (hu : (O.chosenGLRep π).asAlgebraHom (tupleIdem r c) u ≠ 0) (i : O.ChosenIndex) :
    HasProductLabel u.val.val (O.isConjApart_chosenPlace.star_ne i i)
      (faithfulChar (ResField (O.chosenPlace i))) (Fintype.card r) (scaledTypePoly O c i) 1
      fun l : Fin 1 ↦
        Fintype.card {a : n // (if a ∈ range O.incl then 0 else 1 : Fin 2) = l.succ} := by sorry

lemma hasTwistParahoricType_levelSpace
    {π : Representation ℂ (Gf D.E n) ((stdSpace D.E n).forms (O.columnCount, O.detExp))}
    (hπ : ∀ k ∈ supportedOn n O.places, π k = (stdSpace D.E n).formTranslation
      (O.columnCount, O.detExp) k)
    (u : levelSpace π (levelOf O.placeAt (descentResidueLevel O.toLevelPlaces O.incl)) O.levelChar)
    (i : O.TwistIndex) : HasTwistParahoricType O u.val.val i := by sorry

open scoped Classical in

lemma toSmoothForm_mem_levelSpace_repOff {m : ℕ}
    (B : BaseLevel (stdSpace D.E n) (O.columnCount, O.detExp) m)
    (hB : B.places = O.places.toFinset) (y : O.FormV) :
    y.toSmoothForm ∈ levelSpace B.repOff (levelOf (![] : Fin 0 → FinPlace D.E) ⊥) 1 := by sorry

lemma exists_mem_levelSpace_chosenGLRep_map_eq {W : Type*} [AddCommGroup W] [Module ℂ W]
    {π : Representation ℂ (Gf D.E n) W} {T : Module.End ℂ W}
    (hT : ∀ k : stdLevel D.E n, Commute (π k) T) (a : MonoidAlgebra ℂ (O.ChosenGL r))
    (v : levelSpace π (levelOf O.placeAt (descentResidueLevel O.toLevelPlaces O.incl))
      O.levelChar) :
    ∃ hTv : T v ∈ levelSpace π (levelOf O.placeAt (descentResidueLevel O.toLevelPlaces O.incl))
      O.levelChar,
      ((O.chosenGLRep π).asAlgebraHom a ⟨T v, hTv⟩).val =
        T ((O.chosenGLRep π).asAlgebraHom a v) := by sorry

open scoped Classical in
variable (O) in

noncomputable abbrev translationAtPlaces :
    Representation ℂ (Gf D.E n) ((stdSpace D.E n).forms (O.columnCount, O.detExp)) :=
  ((stdSpace D.E n).formTranslation (O.columnCount, O.detExp)).comp
    (componentOn n O.places.toFinset)

open scoped Classical in
variable (O) in

structure IsFormOfType (c : (i : O.ChosenIndex) → (ResField (O.chosenPlace i))[X])
    (S : Set (FinPlace D.E)) (f : (stdSpace D.E n).forms (O.columnCount, O.detExp))
    (H : FinPlace D.E → ℂ[X]) : Prop where

  isEigenform : IsEigenform f.val H

  mem_levelSpace : f ∈ levelSpace (translationAtPlaces O)
    (levelOf O.placeAt (descentResidueLevel O.toLevelPlaces O.incl)) O.levelChar

  tupleIdem_apply :
    (O.chosenGLRep (translationAtPlaces O)).asAlgebraHom (tupleIdem r c) ⟨f, mem_levelSpace⟩ =
      ⟨f, mem_levelSpace⟩

  mem_sphericalAt (v : FinPlace D.E) (hv : v ∉ S ∪ O.places) (hv_star : star v ∉ S ∪ O.places) :
    f.val ∈ sphericalAt (rightRegular ℂ (Gf D.E n) (WeylIndex n O.columnCount → ℂ)) v

theorem IsFormOfType.isRepOfType_normalisedRep [Nonempty n] {ϑ : D.Twist}
    {c : (i : O.ChosenIndex) → (ResField (O.chosenPlace i))[X]} {S : Set (FinPlace D.E)}
    {f : (stdSpace D.E n).forms (O.columnCount, O.detExp)} {H : FinPlace D.E → ℂ[X]}
    (hf : IsFormOfType O c S f H) (h_lift : IsLiftSetting O c ϑ)
    (hQ : IsAuxiliary (badPlaces D ℓ) ϑ.Q) (hS : ∀ v ∈ S, v ∉ badPlaces D ℓ)
    {R : GalRep ℓ D.E n} (h_att : GaloisRep.Attached H R) :
    IsRepOfType O O.rankDiff (normalisedJumps O)
      (fun i : O.ChosenIndex ↦ scaledTypePoly O c i * (X - 1) ^ O.rankDiff)
      (Set.conjClosure ϑ.Q ∪ S.conjClosure) (normalisedRep O R) := by sorry

lemma exists_baseLevel [Nonempty n] {ϑ : D.Twist}
    {c : (i : O.ChosenIndex) → (ResField (O.chosenPlace i))[X]} (h_lift : IsLiftSetting O c ϑ)
    (hQ : IsAuxiliary (badPlaces D ℓ) ϑ.Q) :
    ∃ J : (D.E →+* ℂ) → Multiset ℤ,
      ∃ B : BaseLevel (stdSpace D.E n) (O.columnCount, O.detExp) D.chosenGroupOrder,

      (∀ y ∈ (typeProjection O c).range,
        y.toSmoothForm ∈ B.formsOfLevel (![] : Fin 0 → FinPlace D.E)) ∧

      (∀ y : O.FormV, y.toSmoothForm ∈ BaseLevel.ellIntegralForms →
        D.chosenGroupOrder • (typeProjection O c y).toSmoothForm ∈ BaseLevel.ellIntegralForms) ∧

      ∀ (K : Type) [Finite K] (u : K → FinPlace D.E), (∀ k : K, u k ∉ badPlaces D ℓ) →
        ∀ x ∈ B.Eigensystem u,
        let R : GalRep ℓ D.E n := normalisedRep O x.galRep

        IsRepOfType O O.rankDiff J
          (fun i : O.ChosenIndex ↦ scaledTypePoly O c i * (X - 1) ^ O.rankDiff)
          (Set.conjClosure ϑ.Q ∪ (range u).conjClosure) R ∧

        ∀ g ∈ inertiaAbove (Set.conjClosure ϑ.Q),
          ((R g).val - ϑ.invAvatar g • 1) * ((R g).val - 1) = 0 := by sorry

end New.Selmer
