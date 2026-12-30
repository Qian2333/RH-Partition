import New.Spanning.Bessel.LargeFunction
import New.Spanning.Unfolding.AmplitudeSums
import New.UpperBound.Objects.Rows

noncomputable section

section PoincareSeries

open MeasureTheory Matrix Complex Subgroup Finset PiLp

namespace New.Filling

variable {E : Type} {𝔰 : Shape} {ε : 𝔰.BesselIndex → ℤˣ}
  [Field E] [CMType E] [HasPrimitiveRoot5040 E] [p : DiscreteSeries.UnitarySignFrame 𝔰 ε]

structure Fits (S : Filling E 𝔰) (V : Space E 𝔰.BesselIndex ε)
    (l : NumberField.InfinitePlace E → HCParam ε)
    (kw : NumberField.InfinitePlace E → ℕ → ℕ) (Y : Grading V S.N 𝔰.κ (2 * 𝔰.ϱ + 1))
    (η : Gf E 𝔰.κ) : Prop where

  isDiscreteSeriesBessel (v : NumberField.InfinitePlace E) :
    IsDiscreteSeriesBessel (S.besselSystem v) (l v) (kw v)

  index_eq : Y.indexEquiv = 𝔰.besselIndexEquiv

  isIdempotentKernel : IsIdempotentKernel (typeKernel l ε)

  exists_point_eq : ∃ k : intGL 𝔰.BesselIndex (Ô E),
    (∀ (i : Fin 2) (w : S.chosenPlaces i), intGL.map (reduceAt w) k = 1) ∧
    ∃ u : (𝔸f E)ˣ, V.xFin = u • (toBesselH 𝔰 ↑S.N η).1 * S.latticeBasis * k.1

  central (a : Gf E 𝔰.κ) : Commute η a

def stdPrincipalLevel (S : Filling E 𝔰) : OpenSubgroup (Gf E 𝔰.BesselIndex) :=
  ⟨levelOf (fun w : Σ i : Fin 2, S.chosenPlaces i ↦ (w.2 : FinPlace E)) ⊥, isOpen_levelOf⟩

namespace Fits

section Series

variable {S : Filling E 𝔰} {V : Space E 𝔰.BesselIndex ε}
  {l : NumberField.InfinitePlace E → HCParam ε} {kw : NumberField.InfinitePlace E → ℕ → ℕ}
  {Y : Grading V S.N 𝔰.κ (2 * 𝔰.ϱ + 1)} {η : Gf E 𝔰.κ}

variable (X : S.Fits V l kw Y η) (a : S.Classes × S.BesselCoord)
  (φ : EuclideanSpace ℂ (S.Classes × S.BesselCoord)) (g : New.G E ε)

section

omit [HasPrimitiveRoot5040 E]

theorem J_eq_ratGram (X : S.Fits V l kw Y η) : V.J = S.ratGram := by sorry

def ratEquiv : S.G E ≃* V.Γ :=
  MulEquiv.trans (MulEquiv.subgroupCongr (congrArg U X.J_eq_ratGram.symm))
    (V.ratEmbed.ofInjective V.ratEmbed_injective)

def adelicEquiv : New.G E ε ≃* S.G (𝔸 E) :=
  V.toRatCoords.trans (MulEquiv.subgroupCongr (by simp [X.J_eq_ratGram, map_splitGram_ratMiddle]))

seal Finset.sum in

theorem adelicEquiv_ratEquiv (γ : S.G E) : X.adelicEquiv (X.ratEquiv γ) = S.ratToAdelic γ := by sorry

theorem gram_map_evalInf_point (X : S.Fits V l kw Y η) (v : NumberField.InfinitePlace E) :
    (GeneralLinearGroup.map (evalInf v) V.x).valᴴ * (S.ratMiddle ℂ).splitGram *
      (GeneralLinearGroup.map (evalInf v) V.x).val = signMatrix ε := by sorry

def realHomeomorph : (NumberField.InfinitePlace E → USign ε) ≃ₜ
    (NumberField.InfinitePlace E → U (𝔰.middleGram (1 : ℂ)).splitGram) :=

  Homeomorph.piCongrRight fun v ↦ DiscreteSeries.frameEquiv.symm.toHomeomorph.trans <|
    Homeomorph.mulLeft ⟨(S.basisScaleGL v)⁻¹ * GeneralLinearGroup.map (evalInf v) V.x * p.matrix⁻¹,
      gram_mul_of_gram_eq
        (gram_mul_of_gram_eq (gram_inv_of_gram_eq
          (S.conjTranspose_basisScaleGL_mul_splitGram_mul v))
          (X.gram_map_evalInf_point v))
        (gram_inv_of_gram_eq p.gram_eq)⟩

theorem realHomeomorph_mul (g' : New.G E ε) :
    X.realHomeomorph (g * g').1 = S.adelicToInf (X.adelicEquiv g) * X.realHomeomorph g'.1 := by sorry

def finiteEquiv : Gf E 𝔰.BesselIndex ≃* S.GFin :=
  (U.conj V.xFin (by simpa [X.J_eq_ratGram, mul_assoc, map_splitGram_ratMiddle] using
    V.gram_xFin)).trans (S.toLatticeBasis.trans (MulAut.conj (S.inclHFin η)⁻¹))

theorem finiteEquiv_eq_conj_adelicToFin :
    X.finiteEquiv g.2 = (S.inclHFin η)⁻¹ * S.adelicToFin (X.adelicEquiv g) * S.inclHFin η := by sorry

theorem exists_coe_finiteEquiv_eq_conj :
    ∃ x : intGL 𝔰.BesselIndex (Ô E),
      (∀ (i : Fin 2) (w : S.chosenPlaces i), intGL.map (reduceAt w) x = 1) ∧
      ∀ k : Gf E 𝔰.BesselIndex, (X.finiteEquiv k).val = x * k * x⁻¹ := by sorry

theorem finiteEquiv_mem_latticeStabilizer_iff {k : Gf E 𝔰.BesselIndex} :
    X.finiteEquiv k ∈ S.latticeStabilizer ↔ k ∈ stdLevel E 𝔰.BesselIndex := by sorry

theorem reduction_finiteEquiv_iff (k : Gf E 𝔰.BesselIndex) (s : S.ResidueGL) :
    (∃ h : X.finiteEquiv k ∈ S.latticeStabilizer, S.reduction ⟨X.finiteEquiv k, h⟩ = s) ↔
      ∃ h : k ∈ stdLevel E 𝔰.BesselIndex,
        stdLevel.reduceFamily (fun w : Σ i : Fin 2, S.chosenPlaces i ↦ (w.2 : FinPlace E)) ⟨k, h⟩ =
          Sigma.uncurry s := by sorry

theorem mem_stdPrincipalLevel_iff {k : Gf E 𝔰.BesselIndex} :
    k ∈ S.stdPrincipalLevel ↔ X.finiteEquiv k ∈ S.principalLevel := by sorry

open scoped Classical in

def cutBessel (a : S.Classes × S.BesselCoord) (g : New.G E ε) : ℂ :=
  if X.finiteEquiv.symm ((S.classRep a.1)⁻¹ * S.inclHFin η) * g.2 ∈ S.stdPrincipalLevel then
    (S.classCutoff a.1 (X.realHomeomorph g.1)).toReal • S.besselFn .full (X.realHomeomorph g.1) a.2
  else 0

open scoped Classical in

theorem cutBessel_ratEquiv_mul (γ : S.G E) :
    X.cutBessel a (X.ratEquiv γ * g) =
      let y : NumberField.InfinitePlace E → 𝔰.G₁ := S.ratToInf γ * X.realHomeomorph g.1
      if (S.classRep a.1)⁻¹ * (S.ratToFin γ * (S.inclHFin η * X.finiteEquiv g.2)) ∈
          S.principalLevel then
        (S.classCutoff a.1 y).toReal • S.besselFn .full y a.2
      else 0 := by sorry

theorem enorm_cutBessel_ratEquiv_mul_le (γ : S.G E) :
    ‖X.cutBessel a (X.ratEquiv γ * g)‖ₑ ≤
      S.classCutoff a.1 (S.ratToInf γ * X.realHomeomorph g.1) *
        ∏ v : NumberField.InfinitePlace E,
          ‖(S.besselSystem v).besselFn .full ((S.ratToInf γ * X.realHomeomorph g.1) v)‖ₑ := by sorry

end

@[local simp]
def poincareSeries (φ : EuclideanSpace ℂ (S.Classes × S.BesselCoord)) (g : New.G E ε) : ℂ :=
  ∑ a : S.Classes × S.BesselCoord, φ a * ∑' γ : V.Γ, X.cutBessel a (γ * g)

variable {X} [S.IsAdmissible]

@[fun_prop]
theorem measurable_cutBessel : Measurable (X.cutBessel a) := by sorry

open scoped Classical in

theorem tsum_cutBessel_classUnipotent :
    ∑' u : S.classUnipotent a.1, X.cutBessel a (X.ratEquiv u * g) =
      if (S.classRep a.1)⁻¹ * (S.inclHFin η * X.finiteEquiv g.2) ∈ S.principalLevel then
        S.besselFn .full (X.realHomeomorph g.1) a.2
      else 0 := by sorry

theorem exists_tsum_enorm_cutBessel_le :
    ∃ M : NNReal, ∀ g : New.G E ε, ∑' γ : V.Γ, ‖X.cutBessel a (γ * g)‖ₑ ≤ M := by sorry

theorem integrable_cutBessel : Integrable (X.cutBessel a) := by sorry

omit [S.IsAdmissible] [HasPrimitiveRoot5040 E] in

private theorem mul_tsum_cutBessel {y : New.G E ε → ℂ}
    (hy_inv : ∀ (γ : V.Γ) (g : New.G E ε), y (γ * g) = y g) :
    y g * ∑' γ : V.Γ, X.cutBessel a (γ * g) = ∑' γ : V.Γ, y (γ * g) * X.cutBessel a (γ * g) := by sorry

theorem integrable_mul_cutBessel {e : GInf E ε → ℂ} {y : New.G E ε → ℂ} (hy : V.IsForm e y) :
    Integrable fun g : New.G E ε ↦ y g * X.cutBessel a g := by sorry

theorem integrable_mul_tsum_cutBessel {e : GInf E ε → ℂ} {y : New.G E ε → ℂ} (hy : V.IsForm e y) :
    Integrable (fun g : New.G E ε ↦ y g * ∑' γ : V.Γ, X.cutBessel a (γ * g)) V.Γ.quotMeasure := by sorry

theorem integral_mul_tsum_cutBessel {e : GInf E ε → ℂ} {y : New.G E ε → ℂ} (hy : V.IsForm e y) :
    ∫ g : New.G E ε, y g * ∑' γ : V.Γ, X.cutBessel a (γ * g) ∂V.Γ.quotMeasure =
      ∫ g : New.G E ε, y g * X.cutBessel a g := by sorry

omit [S.IsAdmissible] [HasPrimitiveRoot5040 E] in

private theorem mul_poincareSeries_eq_sum (y : New.G E ε → ℂ) :
    y g * X.poincareSeries φ g =
      ∑ a : S.Classes × S.BesselCoord, φ a * (y g * ∑' γ : V.Γ, X.cutBessel a (γ * g)) := by sorry

theorem integrable_mul_poincareSeries {e : GInf E ε → ℂ} {y : New.G E ε → ℂ} (hy : V.IsForm e y) :
    Integrable (fun g : New.G E ε ↦ y g * X.poincareSeries φ g) V.Γ.quotMeasure := by sorry

theorem integral_mul_poincareSeries {e : GInf E ε → ℂ} {y : New.G E ε → ℂ} (hy : V.IsForm e y) :
    ∫ g : New.G E ε, y g * X.poincareSeries φ g ∂V.Γ.quotMeasure =
      ∑ a : S.Classes × S.BesselCoord, φ a * ∫ g : New.G E ε, y g * X.cutBessel a g := by sorry

theorem integrable_and_integral_mul_poincareSeries {e : GInf E ε → ℂ} {y : New.G E ε → ℂ}
    (hy : V.IsForm e y) :
    Integrable (fun g : New.G E ε ↦ y g * X.poincareSeries φ g) V.Γ.quotMeasure ∧
    ∫ g : New.G E ε, y g * X.poincareSeries φ g ∂V.Γ.quotMeasure =
      ∑ a : S.Classes × S.BesselCoord, φ a * ∫ g : New.G E ε, y g * X.cutBessel a g := by sorry

omit [S.IsAdmissible] [HasPrimitiveRoot5040 E] in

theorem integral_typeKernel_mul_besselFn (x : GInf E ε) (i : S.BesselCoord) :
    ∫ z : GInf E ε, typeKernel l ε z * S.besselFn .full (X.realHomeomorph (x * z)) i =
      S.besselFn .full (X.realHomeomorph x) i := by sorry

theorem realConv_tsum_cutBessel_classUnipotent (δ : New.G E ε) :
    realConv (typeKernel l ε)
        (fun x : New.G E ε ↦ ∑' u : S.classUnipotent a.1, X.cutBessel a (X.ratEquiv u * (δ * x))) g
          =
      ∑' u : S.classUnipotent a.1, X.cutBessel a (X.ratEquiv u * (δ * g)) := by sorry

theorem exists_levelSpace_tsum_cutBessel_eq :
    ∃ y : levelSpace (V.formRep (typeKernel l ε)) S.stdPrincipalLevel, ∀ g : New.G E ε,
      ∑' γ : V.Γ, X.cutBessel a (γ * g) = (y : V.Form (typeKernel l ε)) g := by sorry

variable (X) in
open scoped Classical in

def poincareMap :
    EuclideanSpace ℂ (S.Classes × S.BesselCoord) →ₗ[ℂ]
      levelSpace (V.formRep (typeKernel l ε)) S.stdPrincipalLevel :=
  (basisFun 2 ℂ (S.Classes × S.BesselCoord)).constr ℂ fun a : S.Classes × S.BesselCoord ↦
    (X.exists_levelSpace_tsum_cutBessel_eq a).choose

omit [S.IsAdmissible] in

theorem coe_poincareMap (X : S.Fits V l kw Y η) [S.IsAdmissible]
    (φ : EuclideanSpace ℂ (S.Classes × S.BesselCoord)) :
    ⇑(X.poincareMap φ : V.Form (typeKernel l ε)) = X.poincareSeries φ := by sorry

omit [S.IsAdmissible] [HasPrimitiveRoot5040 E] in

theorem measurePreserving_realHomeomorph : MeasurePreserving X.realHomeomorph.toMeasurableEquiv := by sorry

variable (X) in

def classPoint (c : S.Classes) : Gf E 𝔰.BesselIndex :=
  X.finiteEquiv.symm ((S.inclHFin η)⁻¹ * S.classRep c)

open scoped Classical in
omit [S.IsAdmissible] [HasPrimitiveRoot5040 E] in

theorem cutBessel_eq_mul_indicator (g : New.G E ε) :
    X.cutBessel a g =
      ((S.classCutoff a.1 (X.realHomeomorph g.1)).toReal • S.besselFn .full (X.realHomeomorph g.1)
        a.2) *
        S.stdPrincipalLevel.carrier.indicator 1 ((X.classPoint a.1)⁻¹ * g.2) := by sorry

theorem integral_mul_poincareSeries_eq_sum_classes {e : GInf E ε → ℂ} {z : New.G E ε → ℂ}
    (hz : V.IsForm e z) (hz_level : HasLevel z S.stdPrincipalLevel.toSubgroup) :
    ∫ g : New.G E ε, z g * X.poincareSeries φ g ∂V.Γ.quotMeasure =
      volume.real S.stdPrincipalLevel.carrier * ∑ c : S.Classes, ∫ x : GInf E ε,
        (S.classCutoff c (X.realHomeomorph x)).toReal •
          (∑ i : S.BesselCoord, φ (c, i) * S.besselFn .full (X.realHomeomorph x) i) *
            z (x, X.classPoint c) := by sorry

end Series

omit [HasPrimitiveRoot5040 E] p in

theorem hasLevel_mul_right {S : Filling E 𝔰} {z : New.G E ε → ℂ}
    (hz : HasLevel z S.stdPrincipalLevel.toSubgroup) (k : stdLevel E 𝔰.BesselIndex) :
    HasLevel (fun g : New.G E ε ↦ z (g * (1, k.1))) S.stdPrincipalLevel.toSubgroup := by sorry

omit [HasPrimitiveRoot5040 E] in

theorem mem_principalLevel_iff_mem_termsOver {S : Filling E 𝔰} {c : S.Classes} (c' : S.Classes)
    {s : S.ResidueGL} {x : S.GFin} (hx : (S.classRep c)⁻¹ * x ∈ S.principalLevel)
    {k : S.latticeStabilizer} (hk : S.reduction k = s) (γ : S.G E) :
    (S.classRep c')⁻¹ * ((S.ratToFin γ)⁻¹ * (x * (k : S.GFin))) ∈ S.principalLevel ↔
      γ ∈ S.termsOver c s c' := by sorry

theorem amplitudeSum_apply_eq_integral_tsum {S : Filling E 𝔰} [S.IsAdmissible] (T : Set (S.G E))
    (c : S.Classes) (s : S.ResidueGL) (c' : S.Classes) (i : S.BesselCoord × S.BesselCoord) :
    S.amplitudeSum .full T c s c' i =
      ∫ y : NumberField.InfinitePlace E → 𝔰.G₁, ∑' γ : ↥(T ∩ S.termsOver c s c'),
        (S.classCutoff c y * S.classCutoff c' ((S.ratToInf γ)⁻¹ * y)).toReal •
          S.besselKernel .full γ y i := by sorry

open scoped Classical in

theorem petersson_poincare {S : Filling E 𝔰} {V : Space E 𝔰.BesselIndex ε}
    {l : NumberField.InfinitePlace E → HCParam ε} {kw : NumberField.InfinitePlace E → ℕ → ℕ}
    {Y : Grading V S.N 𝔰.κ (2 * 𝔰.ϱ + 1)} {η : Gf E 𝔰.κ} {X : S.Fits V l kw Y η} [S.IsAdmissible]
    (c c' : S.Classes) (i i' : S.BesselCoord) {k : stdLevel E 𝔰.BesselIndex} {s : S.ResidueGL}
    (hs : stdLevel.reduceFamily (fun w : Σ j : Fin 2, S.chosenPlaces j ↦ (w.snd : FinPlace E)) k =
      Sigma.uncurry s) :
    inner ℂ
        (V.formRep (typeKernel l ε) (k : Gf E 𝔰.BesselIndex)
          (X.poincareMap (EuclideanSpace.single (c', i') 1) : V.Form (typeKernel l ε)))
        (X.poincareMap (EuclideanSpace.single (c, i) 1)) =
      volume.real S.stdPrincipalLevel.carrier *
        S.amplitudeSum .full Set.univ c s c' (i, i') := by sorry

end Fits

end New.Filling

end PoincareSeries

open Matrix in

lemma New.Shape.submatrix_fromBlocks_besselIndexEquiv (𝔰 : Shape) {R : Type*} [Zero R] [One R]
    (m : Matrix 𝔰.κ 𝔰.κ R) :
    (fromBlocks m 0 0 1).submatrix 𝔰.besselIndexEquiv.symm 𝔰.besselIndexEquiv.symm =
      fromBlocks 1 0 0 (fromBlocks (fromBlocks m 0 0 1) 0 0 1) := by sorry

open Matrix in

lemma New.kroneckerPi_mulVec_prod {T : Type} [Fintype T] [DecidableEq T] {I : T → Type}
    [∀ v : T, Fintype (I v)] (M : ∀ v : T, Matrix (I v) (I v) ℂ) (z : ∀ v : T, I v → ℂ)
    (i : ∀ v : T, I v) :
    (kroneckerPi M *ᵥ fun j : ∀ v : T, I v ↦ ∏ v : T, z v (j v)) i =
      ∏ v : T, (M v *ᵥ z v) (i v) := by sorry

namespace New.Filling.Fits

open Matrix Equiv Grading

variable {E : Type} {𝔰 : Shape} [Field E] [CMType E] {S : Filling E 𝔰}
variable {ε : 𝔰.BesselIndex → ℤˣ} {l : NumberField.InfinitePlace E → HCParam ε}
  {kw : NumberField.InfinitePlace E → ℕ → ℕ}
variable {V : Space E 𝔰.BesselIndex ε} {Y : Grading V S.N 𝔰.κ (2 * 𝔰.ϱ + 1)} {η : Gf E 𝔰.κ}
  [DiscreteSeries.UnitarySignFrame 𝔰 ε]

lemma gradeOf_eq_two_mul_sub_level (X : S.Fits V l kw Y η) (i : 𝔰.BesselIndex) :
    Y.gradeOf i = 2 * (𝔰.ϱ - BesselIndex.level i) := by sorry

lemma mem_unipotent_iff_mem_besselU (X : S.Fits V l kw Y η) {g : New.G E ε} :
    g ∈ Y.unipotent ↔ X.adelicEquiv g ∈ besselU := by sorry

lemma mem_besselGroup_iff_mem_besselS (X : S.Fits V l kw Y η) {g : New.G E ε} :
    g ∈ Y.besselGroup ↔ X.adelicEquiv g ∈ besselS := by sorry

lemma coe_adelicEquiv_inclX (X : S.Fits V l kw Y η) (a : New.G E (1 : 𝔰.κ → ℤˣ)) :
    ((X.adelicEquiv (Y.inclX a)).val : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (𝔸 E)) =
      fromBlocks 1 0 0 (fromBlocks (fromBlocks (G.toUnitary a).val 0 0 1) 0 0 1) := by sorry

lemma adelicToFin_adelicEquiv_inclX (X : S.Fits V l kw Y η) (a : New.G E (1 : 𝔰.κ → ℤˣ)) :
    S.adelicToFin (X.adelicEquiv (Y.inclX a)) = S.inclHFin a.2 := by sorry

lemma finiteEquiv_inclX (X : S.Fits V l kw Y η) (a : New.G E (1 : 𝔰.κ → ℤˣ)) :
    X.finiteEquiv (Y.inclX a).2 = S.inclHFin a.2 := by sorry

lemma finiteEquiv_inclXFin (X : S.Fits V l kw Y η) (a : Gf E 𝔰.κ) :
    X.finiteEquiv (Y.inclXFin a) = S.inclHFin a := by sorry

lemma inclXFin_mem_stdLevel_iff (X : S.Fits V l kw Y η) (a : Gf E 𝔰.κ) :
    Y.inclXFin a ∈ stdLevel E 𝔰.BesselIndex ↔ S.inclHFin a ∈ S.latticeStabilizer := by sorry

lemma inclXFin_mem_stdPrincipalLevel_iff (X : S.Fits V l kw Y η) (a : Gf E 𝔰.κ) :
    Y.inclXFin a ∈ S.stdPrincipalLevel ↔ S.inclHFin a ∈ S.principalLevel := by sorry

lemma adelicToInf_inclX (X : S.Fits V l kw Y η) (a : New.G E (1 : 𝔰.κ → ℤˣ)) :
    S.adelicToInf (X.adelicEquiv (Y.inclX a)) =
      fun v : NumberField.InfinitePlace E ↦ toBesselH 𝔰 1
        ⟨a.1 v, signMatrix_one (n := 𝔰.κ) ▸ (a.1 v).property⟩ := by sorry

lemma exists_weylBesselEquiv (X : S.Fits V l kw Y η) :
    ∃ A : (WeylIndex 𝔰.κ kw → ℂ) ≃ₗ[ℂ] (S.BesselCoord → ℂ),
      ∀ (g : NumberField.InfinitePlace E → U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) (x : WeylIndex 𝔰.κ kw → ℂ),
        A x ᵥ* kroneckerPi (fun v : NumberField.InfinitePlace E ↦
            ((S.besselSystem v).rep (g v) :
              Matrix (S.besselSystem v).Index (S.besselSystem v).Index ℂ)) =
          A (schur kw (fun v : NumberField.InfinitePlace E ↦ (g v : Matrix 𝔰.κ 𝔰.κ ℂ)ᵀ) *ᵥ x) := by sorry

def weylBesselEquiv (h : S.Fits V l kw Y η) : (WeylIndex 𝔰.κ kw → ℂ) ≃ₗ[ℂ] (S.BesselCoord → ℂ) :=
  h.exists_weylBesselEquiv.choose

lemma weylBesselEquiv_vecMul (X : S.Fits V l kw Y η)
    (g : NumberField.InfinitePlace E → U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) (x : WeylIndex 𝔰.κ kw → ℂ) :
    X.weylBesselEquiv x ᵥ* kroneckerPi (fun v : NumberField.InfinitePlace E ↦
        ((S.besselSystem v).rep (g v) : Matrix (S.besselSystem v).Index (S.besselSystem v).Index ℂ))
          =
      X.weylBesselEquiv
        (schur kw (fun v : NumberField.InfinitePlace E ↦ (g v : Matrix 𝔰.κ 𝔰.κ ℂ)ᵀ) *ᵥ x) := by sorry

def sourceFormCoords (h : S.Fits V l kw Y η) :
    levelSpace (algFormRep kw 0) S.sourceLevel ≃ₗ[ℂ] EuclideanSpace ℂ (S.Classes × S.BesselCoord) :=

  freeLevelEquiv (stdSpace E 𝔰.κ).embFin (Space.weightRep kw 0 (stdSpace E 𝔰.κ)) 1
    S.classAut_eq_bot Quot.out_eq ≪≫ₗ LinearEquiv.piCongrRight
    (fun _ ↦ h.weylBesselEquiv) ≪≫ₗ LinearEquiv.symm
      (WithLp.linearEquiv .. ≪≫ₗ LinearEquiv.curry ..)

lemma sourceDim_eq_card_mul_finrank (X : S.Fits V l kw Y η) :
    S.sourceDim = Fintype.card S.Classes * Module.finrank ℂ (WeylIndex 𝔰.κ kw → ℂ) := by sorry

theorem finrank_levelSpace_eq_sourceDim {ε : 𝔰.BesselIndex → ℤˣ}
    {l : NumberField.InfinitePlace E → HCParam ε} {kw : NumberField.InfinitePlace E → ℕ → ℕ}
    {V : Space E 𝔰.BesselIndex ε} {Y : Grading V S.N 𝔰.κ (2 * 𝔰.ϱ + 1)} {η : Gf E 𝔰.κ}
    [DiscreteSeries.UnitarySignFrame 𝔰 ε] (X : S.Fits V l kw Y η) :
    Module.finrank ℂ (levelSpace (algFormRep kw 0) S.sourceLevel) = S.sourceDim ∧
    S.sourceDim = Fintype.card S.Classes * Module.finrank ℂ (WeylIndex 𝔰.κ kw → ℂ) ∧
    0 < S.sourceDim := by sorry

end New.Filling.Fits

end
