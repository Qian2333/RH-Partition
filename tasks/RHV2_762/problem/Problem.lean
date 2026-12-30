import New.Determinant.AuxiliaryForms.PathData
import New.Determinant.Exchange.RemovingPlanes

noncomputable section

section TriangleArrows

open MeasureTheory Matrix Complex ComplexConjugate Fintype LinearMap

namespace New

open Rows Exchange WeilData Space Modulus SiegelWeil ComplexInnerProductSpace

variable {E N N' : Type} [Field E] [CMType E] [WeilData E] [Fintype N] [DecidableEq N] [Fintype N']
  [DecidableEq N'] {s : N → ℤˣ} {s' : N' → ℤˣ} (S : Space E N s) (T : Space E N' s') {I : Type*}

lemma integral_neg_quotMeasure (F : G E (-s) → ℂ) :
    ∫ g : G E (-s), F g ∂S.neg.quotMeasure = ∫ g : G E s, F (G.neg g) ∂S.quotMeasure := by sorry

def formNegEquiv (l : NumberField.InfinitePlace E → N → ℤ) :
    S.Form (typeKernel l s) ≃ₗᵢ[ℂ] S.neg.Form (typeKernel l (-s)) :=

  LinearIsometryEquiv.symm <| LinearEquiv.isometryOfInner

    (LinearEquiv.ofEq _ _ (Submodule.ext fun F ↦ by
        exact ((isForm_neg_iff_and_integral_neg S S.neg (neg_mem_neg_Gamma_iff S)).left l F).symm)
          ≪≫ₗ
      LinearEquiv.ofSubmodule' (LinearEquiv.funCongrLeft ℂ ℂ G.neg.toEquiv) _)

    fun F F' : S.neg.Form (typeKernel l (-s)) ↦
      (integral_neg_quotMeasure S fun g : G E (-s) ↦ conj (F.val g) * F'.val g).symm

lemma formNegEquiv_apply_neg (l : NumberField.InfinitePlace E → N → ℤ)
    (y : S.Form (typeKernel l s)) (g : G E s) :
    (formNegEquiv S l y).val (G.neg g) = y.val g := by sorry

lemma formNegEquiv_formRep (l : NumberField.InfinitePlace E → N → ℤ) (k : Gf E N)
    (y : S.Form (typeKernel l s)) :
    formNegEquiv S l (S.formRep (typeKernel l s) k y) =
      S.neg.formRep (typeKernel l (-s)) k (formNegEquiv S l y) := by sorry

lemma Exchange.modTransposedLift_eq_sum (α : ∀ (M : Type) [Fintype M], AutChar E) {𝔪 : Modulus E}
    (Φ : MvPolynomial (NumberField.InfinitePlace E × N' × N) ℂ) (Ψ : Matrix N' N 𝔪.ResidueRing → ℂ)
    (e' : GInf E s' → ℂ) (e : GInf E s → ℂ) (y : T.Form e') :
    modTransposedLift S T α Φ Ψ e' e y =
      ∑ x : Matrix N' N 𝔪.ResidueRing, Ψ x • modTransposedLift S T α Φ (Pi.single x 1) e' e y := by sorry

lemma Exchange.lift_modDatum_apply (α β : AutChar E) {𝔪 : Modulus E}
    (Φ : MvPolynomial (NumberField.InfinitePlace E × N' × N) ℂ) (Ψ : Matrix N' N 𝔪.ResidueRing → ℂ)
    (y : G E s → ℂ) (h : G E s') :
    Space.lift (pairThetaKer S T α β)
        (modDatum S T 𝔪 Ψ (Fock.polyVector (realSigns E (homSigns s s')) Φ)) y h =
      ∫ g : G E s, modKernel S T α β 𝔪 Ψ Φ g h * y g ∂S.quotMeasure := by sorry

lemma Exchange.IsEdgeFamily.modTransposedLift_apply {α : I → ∀ (M : Type) [Fintype M], AutChar E}
    {k : Bool → GInf E s → ℂ} {k' : Bool → GInf E s' → ℂ} {d : Bool}
    {Φ : MvPolynomial (NumberField.InfinitePlace E × N' × N) ℂ} (h_edge : IsEdgeFamily α k k' d Φ)
    (j : I) {𝔪 : Modulus E} (Ψ : Matrix N' N 𝔪.ResidueRing → ℂ) (x : T.Form (k' !d)) (g : G E s) :
    (modTransposedLift S T (α j) Φ Ψ (k' !d) (k !d) x).val g =
      ∫ h : G E s', modKernel S T (α j N) (α j N') 𝔪 Ψ Φ g h * x.val h ∂T.quotMeasure := by sorry

lemma Exchange.IsEdgeFamily.modTransposedLift_formRep_inv_apply
    {α : I → ∀ (M : Type) [Fintype M], AutChar E}
    {k : Bool → GInf E s → ℂ} {k' : Bool → GInf E s' → ℂ} {d : Bool}
    {Φ : MvPolynomial (NumberField.InfinitePlace E × N' × N) ℂ} (h_edge : IsEdgeFamily α k k' d Φ)
    (j : I) {𝔪 : Modulus E} (Ψ : Matrix N' N 𝔪.ResidueRing → ℂ) (u : Gf E N') (x : T.Form (k' !d))
    (g : G E s) :
    (modTransposedLift S T (α j) Φ Ψ (k' !d) (k !d) (T.formRep (k' !d) u⁻¹ x)).val g =
      ∫ h : G E s', modKernel S T (α j N) (α j N') 𝔪 Ψ Φ g (h * (1, u)) * x.val h
        ∂T.quotMeasure := by sorry

lemma pairWeil_flipScalar (α β : AutChar E) (𝔪 : Modulus E) (φ : 𝒮 (S.hom T)) :
    pairWeil S T α β ((1, 𝔪.flipScalar N), 1, 𝔪.flipScalar N') φ =
      pairChar (s := s) (s' := s') α β ((1, 𝔪.flipScalar N), 1, 𝔪.flipScalar N') • φ := by sorry

abbrev oppositeChar (α : ∀ (M : Type) [Fintype M], AutChar E) (M : Type) [Fintype M] : AutChar E :=
  (α M)⁻¹ * upsilonU1 ^ card M

theorem Exchange.IsEdgeFamily.exists_inner_modLift_eq_inner_modTransposedLift
    {l : NumberField.InfinitePlace E → N → ℤ} {a : I → ∀ (M : Type) [Fintype M], AutChar E}
    {k' : Bool → GInf E s' → ℂ} {Φ Φ' : MvPolynomial (NumberField.InfinitePlace E × N' × N) ℂ}
    (h_edge : IsEdgeFamily a (kernelPair l s) k' false Φ)
    (h_neg_edge : IsEdgeFamily (fun j : I ↦ oppositeChar (a j)) (kernelPair l (-s)) k' true Φ')
    (j : I) {𝔪 : Modulus E} (Ψ : Matrix N' N 𝔪.ResidueRing → ℂ) :
    ∃ Ψ' : Matrix N' N 𝔪.ResidueRing → ℂ, ∀ (y : S.Form (typeKernel l s)) (x : T.Form (k' false)),
      ⟪x, modLift S T (a j) Φ Ψ (typeKernel l s) (k' false) y⟫ =
        ⟪modTransposedLift S.neg T (oppositeChar (a j)) Φ' Ψ' (k' false) (typeKernel l (-s)) x,
          formNegEquiv S l y⟫ := by sorry

namespace Data

section Nodes

variable {P : Parameters} (D : Data P) (z : Bool) (ϑ : D.MFoldTwist) (i n : ℕ)

abbrev TriangleForm : Type :=
  (D.gridSpace i z 0 n).Form (typeKernel (D.gridParam z i 0 n) (D.gridSigns z i 0 n))

abbrev triangleRep : Representation ℂ (Gf D.E (D.GridIndex z 0 n)) (D.TriangleForm z i n) :=
  formRep (D.gridSpace i z 0 n) (typeKernel (D.gridParam z i 0 n) (D.gridSigns z i 0 n))

def triangleLift : D.TriangleForm z i n →ₗ[ℂ] D.TriangleForm z i (n + 1) :=
  modLift (D.gridSpace i z 0 n) (D.gridSpace i z 0 (n + 1)) (D.gridChar ϑ (!z) (n + i))
    (D.gridHarmonic i false (!z) (n + i) z 0 n 0 (n + 1))
    (pointDatum (triangleModulus z ϑ).ResidueRing)
    (typeKernel (D.gridParam z i 0 n) (D.gridSigns z i 0 n))
    (typeKernel (D.gridParam z i 0 (n + 1)) (D.gridSigns z i 0 (n + 1)))

def triangleNegEquiv : ∀ i : ℕ, D.TriangleForm z 0 0 ≃ₗᵢ[ℂ] D.TriangleForm z i 0
  | 0 => LinearIsometryEquiv.refl ℂ (D.TriangleForm z 0 0)

  | i + 1 => (triangleNegEquiv i).trans (formNegEquiv (D.gridSpace i z 0 0) (D.gridParam z i 0 0))

lemma triangleNegEquiv_succ_apply (y : D.TriangleForm z 0 0) :
    D.triangleNegEquiv z (i + 1) y =
      formNegEquiv (D.gridSpace i z 0 0) (D.gridParam z i 0 0) (D.triangleNegEquiv z i y) := by sorry

abbrev triangleBaseLevel : ∀ z : Bool, Subgroup (Gf D.E (D.GridIndex z 0 0))
  | false => D.chosenLevel
  | true => principalLevel (D.GridIndex true 0 0) D.gridLevelGen

def triangleBase : Submodule ℂ (D.TriangleForm z 0 0) :=
  levelSpace (D.triangleRep z 0 0) (D.triangleBaseLevel z)

lemma mem_triangleBase_iff (v : D.TriangleForm z 0 0) :
    v ∈ D.triangleBase z ↔ ∀ u ∈ D.triangleBaseLevel z, D.triangleRep z 0 0 u v = v := by sorry

abbrev triangleEmbedding : D.triangleBase z →ₗᵢ[ℂ] D.TriangleForm z i 0 :=
  (D.triangleNegEquiv z i).toLinearIsometry.comp (D.triangleBase z).subtypeₗᵢ

theorem triangleNegEquiv_triangleRep (k : Gf D.E (D.GridIndex z 0 0)) (y : D.TriangleForm z 0 0)
    (i : ℕ) :
    D.triangleNegEquiv z i (D.triangleRep z 0 0 k y) = D.triangleRep z i 0 k
      (D.triangleNegEquiv z i y) := by sorry

lemma triangleBaseLevel_le_stdLevel : D.triangleBaseLevel z ≤ stdLevel D.E (D.GridIndex z 0 0) := by sorry

lemma triangleRep_triangleNegEquiv_of_mem_triangleBaseLevel (y : D.triangleBase z)
    {u : Gf D.E (D.GridIndex z 0 0)} (hu : u ∈ D.triangleBaseLevel z) :
    D.triangleRep z i 0 u (D.triangleNegEquiv z i y) = D.triangleNegEquiv z i y := by sorry

lemma levelOfSubgroup_bot_le_triangleBaseLevel :
    (triangleModulus z ϑ).levelOfSubgroup ⊥ ≤ D.triangleBaseLevel z := by sorry

lemma hasLevel_triangleNegEquiv (y : D.triangleBase z) :
    HasLevel (D.triangleNegEquiv z i y).val ((triangleModulus z ϑ).levelOfSubgroup ⊥) := by sorry

end Nodes

lemma exists_triangleRep_triangleLift_eq_smul {P : Parameters} (D : Data P) (z : Bool)
    (ϑ : D.MFoldTwist) (i : ℕ) (hi : i < D.m) (u : stdLevel D.E (D.GridIndex z 0 0)) :
    ∃ (g : Gf D.E (D.GridIndex z 0 (0 + 1))) (c : ℂ), ‖c‖ = 1 ∧ ∀ f : D.TriangleForm z i 0,
      D.triangleRep z i (0 + 1) g (D.triangleLift z ϑ i 0 f) =
        c • D.triangleLift z ϑ i 0 (D.triangleRep z i 0 u.val f) := by sorry

lemma isSharp_pointDatum {P : Parameters} (D : Data P) (z : Bool) (ϑ : D.MFoldTwist) (i : ℕ) :
    IsSharp (D.gridChar ϑ (!z) (0 + i) (D.GridIndex z 0 (0 + 1)))
      (triangleModulus z ϑ).places.conjClosure
      (vacuumDatum (D.gridSpace i z 0 0) (D.gridSpace i z 0 (0 + 1)) (triangleModulus z ϑ)
        (pointDatum (triangleModulus z ϑ).ResidueRing)).val
      ((triangleModulus z ϑ).levelOfSubgroup ⊥)
      (1 / card (D.GridIndex z 0 (0 + 1) × D.GridIndex z 0 0 → (triangleModulus z ϑ).ResidueRing) /
        triangleGLCard z ϑ 0) := by sorry

abbrev triangleFirstLift {P : Parameters} (D : Data P) (z : Bool) (ϑ : D.MFoldTwist) (i : ℕ)
    (y : D.TriangleForm z 0 0) : D.TriangleForm z i (0 + 1) :=
  D.triangleLift z ϑ i 0 (D.triangleNegEquiv z i y)

abbrev TriangleCoset {P : Parameters} (D : Data P) (z : Bool) (ϑ : D.MFoldTwist) : Type :=
  Gf D.E (D.GridIndex z 0 0) ⧸
    localLevel (D.GridIndex z 0 0) (triangleModulus z ϑ).places.conjClosureᶜ

abbrev triangleRallisTerm {P : Parameters} (D : Data P) (z : Bool) (ϑ : D.MFoldTwist) (i : ℕ)
    (x y : D.TriangleForm z 0 0) (γ : D.TriangleCoset z ϑ) : ℂ :=
  cosetTerm (card (D.GridIndex z 0 1)) (D.gridChar ϑ (!z) i (D.GridIndex z 0 1))
      (triangleModulus z ϑ).places.conjClosureᶜ x y γ /
    card (D.GridIndex z 0 1 × D.GridIndex z 0 0 → (triangleModulus z ϑ).ResidueRing)

lemma two_mul_card_gridIndex_zero_lt {P : Parameters} (D : Data P) (z : Bool) :
    2 * card (D.GridIndex z 0 0) < card (D.GridIndex z 0 1) := by sorry

lemma mem_triangleBase_of_inner_eq_inner_triangleFirstLift {P : Parameters} (D : Data P) (z : Bool)
    (ϑ : D.MFoldTwist) (i : ℕ) (hi : i < D.m) (y : D.triangleBase z) {v : D.TriangleForm z 0 0}
    (hv : ∀ x : D.TriangleForm z 0 0, ⟪v, x⟫ = ⟪D.triangleFirstLift z ϑ i y,
      D.triangleFirstLift z ϑ i x⟫) :
    v ∈ D.triangleBase z := by sorry

lemma eq_zero_of_triangleFirstLift_eq_zero {P : Parameters} (D : Data P) (z : Bool)
    (ϑ : D.MFoldTwist) (i : ℕ) (hi : i < D.m) (y : D.triangleBase z)
    (hy : D.triangleFirstLift z ϑ i y = 0) : y = 0 := by sorry

lemma exists_hasSum_triangleRallisTerm {P : Parameters} (D : Data P) (z : Bool) (i : ℕ)
    (hi : i < D.m) :
    ∃ C : ℂ, ∀ (ϑ : D.MFoldTwist) (y : D.triangleBase z) (x : D.TriangleForm z 0 0),
      HasSum (fun γ : D.TriangleCoset z ϑ ↦ C * D.triangleRallisTerm z ϑ i x y γ)
        (triangleGLCard z ϑ 0 * ⟪D.triangleFirstLift z ϑ i x, D.triangleFirstLift z ϑ i y⟫) := by sorry

theorem exists_hasSum_inner_triangleFirstLift {P : Parameters} (D : Data P) (z : Bool) (i : ℕ)
    (hi : i < D.m) :
    ∃ C : ℂ, ∀ (ϑ : D.MFoldTwist) (y : D.triangleBase z),
      (∀ v : D.TriangleForm z 0 0,
        (∀ x : D.TriangleForm z 0 0, ⟪v, x⟫ = ⟪D.triangleFirstLift z ϑ i y,
          D.triangleFirstLift z ϑ i x⟫) →
          v ∈ D.triangleBase z ∧ (v = 0 → y = 0)) ∧
      ∀ x : D.TriangleForm z 0 0,
        HasSum (fun γ : D.TriangleCoset z ϑ ↦ C * D.triangleRallisTerm z ϑ i x y γ)
          (triangleGLCard z ϑ 0 * ⟪D.triangleFirstLift z ϑ i x, D.triangleFirstLift z ϑ i y⟫) := by sorry

attribute [local implicit_reducible] Data.GridIndex BlockIndex kernelPair

omit [CMType E] [WeilData E] [Fintype N] [DecidableEq N] [Fintype N'] [DecidableEq N'] in

lemma exists_flipPoly_map_conj_eq (s : N → ℤˣ) (t : N' → ℤˣ)
    (P : MvPolynomial (NumberField.InfinitePlace E × N × N') ℂ) :
    ∃ Q : MvPolynomial (NumberField.InfinitePlace E × N' × N) ℂ,
      flipPoly s t (MvPolynomial.map conj Q) = P := by sorry

variable {P : Parameters} (D : Data P) (z : Bool) (ϑ : D.MFoldTwist) (i n : ℕ)

abbrev triangleKernel (b : Bool) : GInf D.E (D.gridSigns z i 0 n) → ℂ :=
  kernelPair (D.gridParam z i 0 n) (D.gridSigns z i 0 n) b

abbrev leftPairChar (M : Type) [Fintype M] : AutChar D.E :=
  (D.gridChar ϑ (!z) (0 + i) M)⁻¹ * upsilonU1 ^ card M

abbrev EdgePoly (n' : ℕ) : Type :=
  MvPolynomial (NumberField.InfinitePlace D.E × D.GridIndex z 0 n' × D.GridIndex z 0 n) ℂ

abbrev EdgeDatum (n' : ℕ) : Type :=
  Matrix (D.GridIndex z 0 n') (D.GridIndex z 0 n) (triangleModulus z ϑ).ResidueRing → ℂ

abbrev IsLeftPair (Φ : D.EdgePoly z n (n + 1)) : Prop :=
  IsEdgeFamily (fun ϑ : D.MFoldTwist ↦ D.leftPairChar z ϑ i) (D.triangleKernel z (i + 1) n)
    (D.triangleKernel z i (n + 1)) true Φ

abbrev IsReversedPair (Φ : D.EdgePoly z (n + 1) n) : Prop :=
  IsEdgeFamily (fun ϑ : D.MFoldTwist ↦ D.leftPairChar z ϑ i) (D.triangleKernel z i (n + 1))
    (D.triangleKernel z (i + 1) n) true Φ

abbrev triangleTransposedLift (Φ : D.EdgePoly z n (n + 1)) (Ψ : D.EdgeDatum z ϑ n (n + 1)) :
    D.TriangleForm z i (n + 1) →ₗ[ℂ] D.TriangleForm z (i + 1) n :=
  modTransposedLift (D.gridSpace (i + 1) z 0 n) (D.gridSpace i z 0 (n + 1)) (D.leftPairChar z ϑ i) Φ
    Ψ
    (typeKernel (D.gridParam z i 0 (n + 1)) (D.gridSigns z i 0 (n + 1)))
    (typeKernel (D.gridParam z (i + 1) 0 n) (D.gridSigns z (i + 1) 0 n))

abbrev triangleReversedLift (Φ : D.EdgePoly z (n + 1) n) (Ψ : D.EdgeDatum z ϑ (n + 1) n) :
    D.TriangleForm z (i + 1) n →ₗ[ℂ] D.TriangleForm z i (n + 1) :=
  modTransposedLift (D.gridSpace i z 0 (n + 1)) (D.gridSpace (i + 1) z 0 n) (D.leftPairChar z ϑ i) Φ
    Ψ
    (typeKernel (D.gridParam z (i + 1) 0 n) (D.gridSigns z (i + 1) 0 n))
    (typeKernel (D.gridParam z i 0 (n + 1)) (D.gridSigns z i 0 (n + 1)))

abbrev triangleDatumLift (Ψ : D.EdgeDatum z ϑ n (n + 1)) :
    D.TriangleForm z i n →ₗ[ℂ] D.TriangleForm z i (n + 1) :=
  modLift (D.gridSpace i z 0 n) (D.gridSpace i z 0 (n + 1)) (gridChar ϑ (!z) (n + i))
    (D.gridHarmonic i false (!z) (n + i) z 0 n 0 (n + 1)) Ψ
    (typeKernel (D.gridParam z i 0 n) (D.gridSigns z i 0 n))
    (typeKernel (D.gridParam z i 0 (n + 1)) (D.gridSigns z i 0 (n + 1)))

lemma triangleLift_eq_triangleDatumLift :
    D.triangleLift z ϑ i n = D.triangleDatumLift z ϑ i n
      (pointDatum (triangleModulus z ϑ).ResidueRing) := by sorry

variable {i n}

lemma triangleTransposedLift_eq_sum (Φ : D.EdgePoly z n (n + 1)) (Ψ : D.EdgeDatum z ϑ n (n + 1))
    (y : D.TriangleForm z i (n + 1)) :
    D.triangleTransposedLift z ϑ i n Φ Ψ y =
      ∑ η : Matrix (D.GridIndex z 0 (n + 1)) (D.GridIndex z 0 n) (triangleModulus z ϑ).ResidueRing,
        Ψ η • D.triangleTransposedLift z ϑ i n Φ (Pi.single η 1) y := by sorry

lemma triangleReversedLift_eq_sum (Φ : D.EdgePoly z (n + 1) n) (Ψ : D.EdgeDatum z ϑ (n + 1) n)
    (y : D.TriangleForm z (i + 1) n) :
    D.triangleReversedLift z ϑ i n Φ Ψ y =
      ∑ η : Matrix (D.GridIndex z 0 n) (D.GridIndex z 0 (n + 1)) (triangleModulus z ϑ).ResidueRing,
        Ψ η • D.triangleReversedLift z ϑ i n Φ (Pi.single η 1) y := by sorry

abbrev fourierDatum {n' : ℕ} (Ψ : D.EdgeDatum z ϑ n n') : D.EdgeDatum z ϑ n' n :=
  matrixFourier (triangleModulus z ϑ).primAddChar (star Ψ)

lemma isEdgeFamily_triangleKernel (h_lt : i + n < D.m) :
    IsEdgeFamily (fun ϑ : D.MFoldTwist ↦ D.gridChar ϑ (!z) (n + i)) (D.triangleKernel z i n)
      (D.triangleKernel z i (n + 1)) false (D.gridHarmonic i false (!z) (n + i) z 0 n 0 (n + 1)) := by sorry

lemma exists_isLeftPair (h_lt : i + n < D.m) :
    ∃ Φ : D.EdgePoly z n (n + 1), D.IsLeftPair z i n Φ := by sorry

lemma exists_isReversedPair (h_lt : i + n < D.m) :
    ∃ Φ : D.EdgePoly z (n + 1) n, D.IsReversedPair z i n Φ := by sorry

end Data

end New

end TriangleArrows

end
