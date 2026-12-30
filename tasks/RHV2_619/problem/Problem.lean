import Lib.LocalGL.Green.LabelCharacters
import New.UpperBound.Objects.AuxiliaryPair

namespace New.Rows

open Matrix NumberField ComplexConjugate

variable {E r n : Type} [Field E] [CMType E] [Fintype r] [DecidableEq r]
  [Fintype n] [DecidableEq n] {O : DescentPair E r n}

structure IsPointLift (Y : ∀ i : O.ChosenIndex, Matrix n r (ResField (O.placeAt (Sum.inl i))))
    (e : r ↪ n) (k : stdLevel E n) : Prop where

  mem_supportedOn : (k : Gf E n) ∈ Gf.supportedOn n O.places

  columns_eq (i : O.ChosenIndex) :
    (stdLevel.reduceAt (O.placeAt (Sum.inl i)) k).val *
      inclMatrix (ResField (O.placeAt (Sum.inl i))) O.incl = Y i

  rows_eq (i : O.TwistIndex) :
    (stdLevel.reduceAt (O.placeAt (Sum.inr i)) k).valᵀ * inclMatrix
      (ResField (O.placeAt (Sum.inr i))) e =
      inclMatrix (ResField (O.placeAt (Sum.inr i))) O.incl

lemma exists_isPointLift {Y : ∀ i : O.ChosenIndex, Matrix n r (ResField (O.placeAt (Sum.inl i)))}
    (hY : ∀ i : O.ChosenIndex, (Y i).mulVec.Injective) (e : r ↪ n) :
    ∃ k : stdLevel E n, IsPointLift Y e k := by sorry

variable (O) in

noncomputable def classForm (h : Gf E n) : (WeylIndex n O.columnCount → ℂ) →ₗ[ℂ] O.FormV :=
  deltaForm (stdSpace E n).embFin ((stdSpace E n).weightRep O.columnCount O.detExp) O.levelChar h

lemma inner_eq_stdClassSum_gramForm (φ φ' : O.FormV) :
    inner ℂ φ φ' = stdClassSum O.levelGroup fun g : Gf E n ↦ gramForm (φ g) (φ' g) := by sorry

lemma inner_classForm (h : Gf E n) (φ : O.FormV) (v : WeylIndex n O.columnCount → ℂ) :
    inner ℂ (classForm O h v) φ = gramForm v (φ h) := by sorry

lemma normalizedDescent_classForm [WeilData E] (h : Gf E n) (v : WeylIndex n O.columnCount → ℂ)
    (g : G E O.signs) :
    O.normalizedDescent (classForm O h v) g = conj
      (modKernel O.W (stdSpace E n) O.charW O.charV (O.levelModulus 2)
      (fun T : Matrix n r (O.levelModulus 2).ResidueRing ↦
        O.residueBlockDatum fun i : O.ChosenIndex ⊕ O.TwistIndex ↦ T.map (levelResidueAt i))
      (O.fockPoly (star v)) g h) := by sorry

noncomputable def pointLift
    {Y : ∀ i : O.ChosenIndex, Matrix n r (ResField (O.placeAt (Sum.inl i)))}
    (hY : ∀ i : O.ChosenIndex, (Y i).mulVec.Injective) (e : r ↪ n) : stdLevel E n :=
  (exists_isPointLift hY e).choose

lemma isPointLift_pointLift
    {Y : ∀ i : O.ChosenIndex, Matrix n r (ResField (O.placeAt (Sum.inl i)))}
    (hY : ∀ i : O.ChosenIndex, (Y i).mulVec.Injective) (e : r ↪ n) :
    IsPointLift Y e (pointLift hY e) := by sorry

noncomputable def pointForm (h : Gf E n)
    {Y : ∀ i : O.ChosenIndex, Matrix n r (ResField (O.placeAt (Sum.inl i)))}
    (hY : ∀ i : O.ChosenIndex, (Y i).mulVec.Injective) (e : r ↪ n) :
    (WeylIndex n O.columnCount → ℂ) →ₗ[ℂ] O.FormV :=
  classForm O (h * pointLift hY e)

lemma inner_pointForm (h : Gf E n)
    {Y : ∀ i : O.ChosenIndex, Matrix n r (ResField (O.placeAt (Sum.inl i)))}
    (hY : ∀ i : O.ChosenIndex, (Y i).mulVec.Injective) (e : r ↪ n)
    (φ : O.FormV) (v : WeylIndex n O.columnCount → ℂ) :
    inner ℂ (pointForm h hY e v) φ = gramForm v (φ (h * pointLift hY e)) := by sorry

open scoped Classical in

noncomputable def pointFormDatum
    (Y : ∀ i : O.ChosenIndex, Matrix n r (ResField (O.placeAt (Sum.inl i)))) (e : r ↪ n)
    (X : ∀ i : O.ChosenIndex ⊕ O.TwistIndex, Matrix n r (ResField (O.placeAt i))) : ℂ :=
  if ∀ i : O.ChosenIndex, X (Sum.inl i) = Y i then
    ∏ i : O.TwistIndex, O.tamePart (O.placeAt (Sum.inr i)) ((X (Sum.inr i)).submatrix e id).det
  else
    0

lemma residueBlockDatum_inv_pointLift_mul
    {Y : ∀ i : O.ChosenIndex, Matrix n r (ResField (O.placeAt (Sum.inl i)))}
    (hY : ∀ i : O.ChosenIndex, (Y i).mulVec.Injective) (e : r ↪ n)
    (X : ∀ i : O.ChosenIndex ⊕ O.TwistIndex, Matrix n r (ResField (O.placeAt i))) :
    O.residueBlockDatum (fun i : O.ChosenIndex ⊕ O.TwistIndex ↦
        (stdLevel.reduceAt (O.placeAt i) (pointLift hY e)⁻¹).val * X i) =
      pointFormDatum Y e X := by sorry

lemma normalizedDescent_pointForm [WeilData E] (h : Gf E n)
    {Y : ∀ i : O.ChosenIndex, Matrix n r (ResField (O.placeAt (Sum.inl i)))}
    (hY : ∀ i : O.ChosenIndex, (Y i).mulVec.Injective) (e : r ↪ n)
    (v : WeylIndex n O.columnCount → ℂ) (g : G E O.signs) :
    O.normalizedDescent (pointForm h hY e v) g = conj
      (modKernel O.W (stdSpace E n) O.charW O.charV (O.levelModulus 2)
      (fun T : Matrix n r (O.levelModulus 2).ResidueRing ↦
        pointFormDatum Y e fun i : O.ChosenIndex ⊕ O.TwistIndex ↦ T.map (levelResidueAt i))
      (O.fockPoly (star v)) g h) := by sorry

end New.Rows

namespace New

lemma DescentPair.exists_invariant_pairing_eq_innerAt {E r n : Type} [Field E] [CMType E]
    [WeilData E] [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] (O : DescentPair E r n)
    (σ : ℂ ≃+* ℂ) :
    ∃ B : (stdSpace E n).forms (O.columnCount, O.detExp)
        →ₛₗ[(↑σ⁻¹ : ℂ →+* ℂ).comp ((starRingEnd ℂ).comp (σ : ℂ →+* ℂ))]
        (stdSpace E n).forms (O.columnCount, O.detExp) →ₗ[ℂ] ℂ,
      (∀ φ φ' : O.FormV, φ.innerAt σ φ' = B φ.toSmoothForm φ'.toSmoothForm) ∧
      ∀ (g : Gf E n) (x y : (stdSpace E n).forms (O.columnCount, O.detExp)),
        B ((stdSpace E n).formTranslation (O.columnCount, O.detExp) g x)
          ((stdSpace E n).formTranslation (O.columnCount, O.detExp) g y) = B x y := by sorry

lemma LevelPlaces.LevelForm.innerAt_heckePolyOnForms {E r n : Type} [Field E] [CMType E]
    [WeilData E] [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] {O : DescentPair E r n}
    (σ : ℂ ≃+* ℂ) (φ φ' : O.FormV) {w : FinPlace E} (hw : star w ≠ w)
    (hw_off : w ∉ O.places.conjClosure) (hw_star_off : star w ∉ O.places.conjClosure) (X : ℂ) :
    innerAt σ (O.heckePolyOnForms hw hw_off X φ) φ' =
      innerAt σ φ
        (O.heckePolyOnForms (star_injective.ne hw) hw_star_off (σ.symm (star (σ X))) φ') := by sorry

namespace DescentPair

open LinearMap Complex LevelPlaces.LevelForm Submodule IsSymmetric MonoidHom Module Matrix

variable {E r n : Type} [Field E] [CMType E] [WeilData E] [Fintype r] [DecidableEq r] [Fintype n]
  [DecidableEq n] (O : DescentPair E r n)

noncomputable abbrev groupAlgAction (e₀ : MonoidAlgebra ℂ (O.ChosenGL r)) : End ℂ O.FormV :=
  O.formAction.asAlgebraHom e₀

noncomputable abbrev falseLiftsAt {w : FinPlace E} (hw : star w ≠ w)
    (hS : w ∉ O.places.conjClosure) (e₀ : MonoidAlgebra ℂ (O.ChosenGL r))
    (Z : Submodule ℂ O.FormV) : Submodule ℂ O.FormV :=
  (O.groupAlgAction e₀).range ⊓ (O.heckePolyOnForms hw hS (O.liftHeckeRoot w)).ker ⊓ Z

def IsOrthogonalToFalseLifts (e₀ : MonoidAlgebra ℂ (O.ChosenGL r)) (Z : Submodule ℂ O.FormV)
    (y : O.FormV) : Prop :=
  ∀ (w : FinPlace E) (hw : star w ≠ w) (hS : w ∉ O.places.conjClosure),
    y ∈ (O.falseLiftsAt hw hS e₀ Z)ᗮ

open scoped Classical in

def IsTestForm (l : ℕ) [Fact l.Prime] (Ξ : O.FormV) : Prop :=
  (∀ j : PadicPlace l, Ξ ∈ integralForms j) ∧
  O.IsOrthogonalToFalseLifts (tupleIdem r fun _ : O.ChosenIndex ↦ Polynomial.X - 1)
    O.normalizedDescent.ker Ξ

noncomputable abbrev _root_.New.PadicPlace.ofIso {ℓ : ℕ} [Fact ℓ.Prime] (ι : ℂ ≃+* PadicAlgCl ℓ) :
    PadicPlace ℓ :=
  ⟨(algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]).comp ι.toRingHom⟩

lemma _root_.New.PadicPlace.ιₚ_ofIso {ℓ : ℕ} [Fact ℓ.Prime] (ι : ℂ ≃+* PadicAlgCl ℓ) (z : ℂ) :
    (PadicPlace.ofIso ι).ιₚ z = algebraMap (PadicAlgCl ℓ) ℂ_[ℓ] (ι z) := by sorry

def _root_.New.Selmer.DenominatorLe {ℓ : ℕ} [Fact ℓ.Prime] (ι : ℂ ≃+* PadicAlgCl ℓ)
    (O : DescentPair E r n) (e₀ : MonoidAlgebra ℂ (O.ChosenGL r)) (Z : Submodule ℂ O.FormV)
    (β : ℝ) : Prop :=
  ∃ Λ : Module.End ℂ Z, Real.exp (-(finrank ℂ Z * (Fintype.card r * β))) ≤ ‖ι Λ.det‖ ∧
    ∀ y ∈ integralForms (PadicPlace.ofIso ι),
      O.IsOrthogonalToFalseLifts e₀ Zᗮ y →
        (Λ (Z.orthogonalProjectionOnto y) : O.FormV) ∈ integralForms (PadicPlace.ofIso ι) ∧
        ∀ y' : O.FormV, (∀ j : PadicPlace ℓ, y' ∈ integralForms j) →
          ‖ι (inner ℂ y' (Λ (Z.orthogonalProjectionOnto y) : O.FormV))‖ ≤ 1

omit [WeilData E] [DecidableEq n] in

lemma isOfFinOrder_prod_tamePart_det (g : O.ChosenGL r) :
    IsOfFinOrder (∏ i : O.ChosenIndex, O.tamePart (O.chosenPlace i) (g i).val.det) := by sorry

lemma innerAt_formAction (σ : ℂ ≃+* ℂ) (g : O.ChosenGL r) (x y : O.FormV) :
    innerAt σ (O.formAction g x) (O.formAction g y) = innerAt σ x y := by sorry

omit [WeilData E] in

lemma range_groupAlgAction_mem_invtSubmodule {e₀ : MonoidAlgebra ℂ (O.ChosenGL r)}
    {f : End ℂ O.FormV} (h_comm : ∀ g : O.ChosenGL r, Commute f (O.formAction g)) :
    (O.groupAlgAction e₀).range ∈ End.invtSubmodule f := by sorry

omit [WeilData E] in

lemma heckePolyOnForms_comm {w : FinPlace E} (hw : star w ≠ w) (hw_off : w ∉ O.places.conjClosure)
    {u : FinPlace E} (hu : star u ≠ u) (hu_off : u ∉ O.places.conjClosure) (X Y : ℂ) (y : O.FormV) :
    O.heckePolyOnForms hw hw_off X (O.heckePolyOnForms hu hu_off Y y) =
      O.heckePolyOnForms hu hu_off Y (O.heckePolyOnForms hw hw_off X y) := by sorry

lemma innerAt_groupAlgAction {e₀ : MonoidAlgebra ℂ (O.ChosenGL r)} (he : IsCentralProj e₀)
    (σ : ℂ ≃+* ℂ) (x y : O.FormV) :
    innerAt σ (O.groupAlgAction e₀ x) y = innerAt σ x (O.groupAlgAction e₀ y) := by sorry

lemma exists_adjoint_heckePolyOnForms_comm {w : FinPlace E} (hw : star w ≠ w)
    (hw_off : w ∉ O.places.conjClosure) (X : ℂ) (σ : ℂ ≃+* ℂ) :
    ∃ A' : End ℂ O.FormV,
      (∀ x y : O.FormV, innerAt σ (O.heckePolyOnForms hw hw_off X x) y = innerAt σ x (A' y)) ∧
      ∀ x : O.FormV,
        O.heckePolyOnForms hw hw_off X (A' x) = A' (O.heckePolyOnForms hw hw_off X x) := by sorry

lemma innerAt_heckePolyOnForms_eq_zero {w : FinPlace E} (hw : star w ≠ w)
    (hw_off : w ∉ O.places.conjClosure) (X : ℂ) (σ : ℂ ≃+* ℂ) {z : O.FormV}
    (hz : O.heckePolyOnForms hw hw_off X z = 0) (v : O.FormV) :
    innerAt σ (O.heckePolyOnForms hw hw_off X v) z = 0 := by sorry

lemma orthogonal_range_heckePolyOnForms_le_ker {w : FinPlace E} (hw : star w ≠ w)
    (hw_off : w ∉ O.places.conjClosure) (X : ℂ) :
    (O.heckePolyOnForms hw hw_off X).rangeᗮ ≤ (O.heckePolyOnForms hw hw_off X).ker := by sorry

omit [WeilData E] in

lemma normSqAt_eq_re_innerAt (v : O.FormV) (σ : ℂ ≃+* ℂ) :
    normSqAt v σ = re (σ (innerAt σ v v)) := by sorry

omit [WeilData E] in

lemma normSqAt_le_add_of_innerAt_eq_zero {σ : ℂ ≃+* ℂ} {x z : O.FormV}
    (h_orth : innerAt σ x z = 0) : normSqAt z σ ≤ normSqAt (z + x) σ := by sorry

lemma mem_sup_ker_sup_range_of_isOrthogonalToFalseLifts {w : FinPlace E} (hw : star w ≠ w)
    (hw_off : w ∉ O.places.conjClosure) {e₀ : MonoidAlgebra ℂ (O.ChosenGL r)}
    {Z : Submodule ℂ O.FormV} (he : IsCentralProj e₀) {y : O.FormV}
      (hy : O.IsOrthogonalToFalseLifts e₀ Zᗮ y) :
    y ∈ Z ⊔
      ((O.groupAlgAction e₀).ker ⊔ (O.heckePolyOnForms hw hw_off (O.liftHeckeRoot w)).range) := by sorry

lemma normSqAt_starProjection_le {w : FinPlace E} (hw : star w ≠ w)
    (hw_off : w ∉ O.places.conjClosure) {e₀ : MonoidAlgebra ℂ (O.ChosenGL r)}
    {Z : Submodule ℂ O.FormV} (he : IsCentralProj e₀)
    (hZ : Z ≤ (O.groupAlgAction e₀).range ⊓
      (O.heckePolyOnForms hw hw_off (O.liftHeckeRoot w)).ker)
    {y : O.FormV} (hy : O.IsOrthogonalToFalseLifts e₀ Zᗮ y) (σ : ℂ ≃+* ℂ) :
    normSqAt (Z.starProjection y) σ ≤ normSqAt y σ := by sorry

end DescentPair

end New
