import Lib.ClassField.Avatar.HeckeBaseChange
import Lib.General.Combinatorics
import Lib.General.LinearAlgebra.BlockEmbeddings
import Lib.Weil.DualPair.FiniteAction
import Lib.Weil.Lift

noncomputable def New.AutChar.frobValue {E : Type} [Field E] [CMType E] [WeilData E] (a : AutChar E)
    (n : Type*) [Fintype n] (w : FinPlace E) : ℂ :=
  (a.spaceChar (Fintype.card n)).atUniformizer w * √w.q ^ Fintype.card n

namespace New

open Matrix Fintype WeilData AutChar HeckeChar Valued Space G CharUnramifiedAt
open Finset hiding card

section Transfer

variable {E n m W Z : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Fintype m]
  [DecidableEq m] {w : FinPlace E} [AddCommGroup W] [Module ℂ W] [AddCommGroup Z] [Module ℂ Z]
  {π : Representation ℂ (Gf E n) W} {a b : AutChar E} {k : ℕ}

lemma FinPlace.coe_q_eq_sq_sqrt : (w.q : ℂ) = √w.q ^ 2 := by sorry

lemma CharUnramifiedAt.apply_locFullIdele {χ : HeckeChar E} (h : CharUnramifiedAt (finPart χ) w)
    (x : (LocField w)ˣ) :
    χ.val (locFullIdele w x) = χ.atUniformizer w ^ (-(v x.val).log) := by sorry

omit [DecidableEq n] in

lemma heckePolyEval_sum_finrank_eq (y : Submodule (ResField w) (n → ResField w) → W) (X : ℂ) :
    heckePolyEval n w (fun i : ℕ ↦ ∑ U ∈ {U : Submodule (ResField w) (n → ResField w) |
        Module.finrank (ResField w) U = i}, y U) X =
      ∑ U : Submodule (ResField w) (n → ResField w), heckePolyCoeff X U • y U := by sorry

lemma heckePolyOp_eq_sum (hw : w.IsSplit) {v : W} (hv : v ∈ sphericalAt π w) (X : ℂ) :
    heckePolyOp π hw X v =
      ∑ U : Submodule (ResField w) (n → ResField w),
        heckePolyCoeff X U • π (ofSplitPlace hw (transposeGL (basicCosetRep U))) v ∧
    heckePolyOp π hw.star X v =
      ∑ U : Submodule (ResField w) (n → ResField w),
        heckePolyCoeff X U • π (ofSplitPlace hw (basicCosetRep U)⁻¹) v := by sorry

@[simp]
lemma HeckeChar.norm_atUniformizer (χ : HeckeChar E) (w : FinPlace E) : ‖χ.atUniformizer w‖ = 1 := by sorry

lemma CharUnramifiedAt.det_maxCompactAt_eq_one (ha : CharUnramifiedAt a.baseChange.finPart w)
    (hw : w.IsSplit) {g : Gf E n} {s : n → ℤˣ} (hg : g ∈ maxCompactAt n w) :
    a.val (detFin s g) = 1 := by sorry

namespace SiegelWeil

lemma qPochhammer_add (q k l : ℕ) (X : ℂ) :
    qPochhammer q (k + l) X = qPochhammer q k X * qPochhammer q l ((q : ℂ) ^ k * X) := by sorry

open Classical in

private lemma sum_heckePolyCoeff_mul_ite_integral_eq {ι₁ ι₂ : Type} [Fintype ι₂] [DecidableEq ι₂]
    (X c : ℂ) (y : Matrix ι₁ ι₂ (LocField w)) :
    ∑ U : Submodule (ResField w) (ι₂ → ResField w),
        heckePolyCoeff X U * (c ^ Module.finrank (ResField w) U *
          if ∀ (i : ι₁) (j : ι₂), v ((y * (basicCosetRep U)⁻¹.val) i j) ≤ 1 then 1 else 0) =
      qPochhammer w.q (card ι₂ - (y.map residueOrZero).rank) (X * c) *
        if ∀ (i : ι₁) (j : ι₂), v (y i j) ≤ 1 then 1 else 0 := by sorry

omit [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] in

lemma matrixToVec_mem_integralBox_singleton (y : Matrix m n (𝔸f E)) :
    matrixToVec y ∈ integralBox (m × n) {w} ↔ ∀ (i : m) (j : n), v (y.map (evalAt w) i j) ≤ 1 := by sorry

variable [WeilData E]
  {s : n → ℤˣ} {t : m → ℤˣ} {S : Space E n s} {T : Space E m t} {f : 𝒮 (S.hom T)} {p : ℂ → ℂ}

omit [DecidableEq n] in

lemma spaceChar_div_sqrt_ideleAbs_pow (ha : CharUnramifiedAt a.baseChange.finPart w)
    {x : (LocField w)ˣ} {i : ℕ} (hx : v x.val = WithZero.exp (-(i : ℤ))) :
    (a.spaceChar (card n)).val (locFullIdele w x) / (√(ideleAbs (locFullIdele w x)) : ℂ) ^ card n =
      a.frobValue n w ^ i := by sorry

lemma pairWeil_transposeGL_basicCosetRep (ha : CharUnramifiedAt a.baseChange.finPart w)
    (hw : w.IsSplit) (hf : (S.hom T).projOn {w} f = f)
    (U : Submodule (ResField w) (m → ResField w)) :
    pairWeil S T a b ((1, 1), 1, ofSplitPlace hw (transposeGL (basicCosetRep U))) f =
      (S.hom T).schrodingerOp {w}
        (fun x : m × n → 𝔸f E ↦ a.frobValue n w ^ Module.finrank (ResField w) U *
          if ∀ (i : n) (j : m),
            v ((((vecToMatrix x).map (evalAt w))ᵀ * (basicCosetRep U)⁻¹.val) i j) ≤ 1
          then 1 else 0) f := by sorry

lemma pairWeil_basicCosetRep_inv (hb : CharUnramifiedAt b.baseChange.finPart w)
    (hw : w.IsSplit) (hf : (S.hom T).projOn {w} f = f)
    (U : Submodule (ResField w) (n → ResField w)) :
    pairWeil S T a b ((1, ofSplitPlace hw (basicCosetRep U)⁻¹), 1, 1) f =
      (S.hom T).schrodingerOp {w}
        (fun x : m × n → 𝔸f E ↦ b.frobValue m w ^ Module.finrank (ResField w) U *
          if ∀ (i : m) (j : n),
            v (((vecToMatrix x).map (evalAt w) * (basicCosetRep U)⁻¹.val) i j) ≤ 1
          then 1 else 0) f := by sorry

lemma sum_heckePolyCoeff_smul_pairWeil
    (ha : CharUnramifiedAt a.baseChange.finPart w) (hb : CharUnramifiedAt b.baseChange.finPart w)
    (hw : w.IsSplit) (hf : (S.hom T).projOn {w} f = f) (X : ℂ) :
    let segmentDatum (d : ℕ) (c : ℂ) : 𝒮 (S.hom T) :=
      schrodingerOp (S.hom T) {w}
        (residueDatum (fun () ↦ w) fun x : Unit → Matrix m n (ResField w) ↦
          qPochhammer w.q (d - (x ()).rank) (X * c)) f
    ∑ U : Submodule (ResField w) (m → ResField w),
        heckePolyCoeff X U •
          pairWeil S T a b ((1, 1), 1, ofSplitPlace hw (transposeGL (basicCosetRep U))) f =
      segmentDatum (card m) (a.frobValue n w) ∧
    ∑ U : Submodule (ResField w) (n → ResField w),
        heckePolyCoeff X U • pairWeil S T a b ((1, ofSplitPlace hw (basicCosetRep U)⁻¹), 1, 1) f =
      segmentDatum (card n) (b.frobValue m w) := by sorry

lemma sum_heckePolyCoeff_smul_pairWeil_transposeGL
    (ha : CharUnramifiedAt a.baseChange.finPart w) (hb : CharUnramifiedAt b.baseChange.finPart w)
    (hw : w.IsSplit) (hf : (S.hom T).projOn {w} f = f) (X : ℂ) :
    ∑ U : Submodule (ResField w) (m → ResField w),
        heckePolyCoeff X U •
          pairWeil S T a b ((1, 1), 1, ofSplitPlace hw (transposeGL (basicCosetRep U))) f =
      schrodingerOp (S.hom T) {w}
        (residueDatum (fun () ↦ w) fun x : Unit → Matrix m n (ResField w) ↦
          qPochhammer w.q (card m - (x ()).rank) (X * a.frobValue n w))
        f := by sorry

lemma sum_heckePolyCoeff_smul_pairWeil_inv
    (ha : CharUnramifiedAt a.baseChange.finPart w) (hb : CharUnramifiedAt b.baseChange.finPart w)
    (hw : w.IsSplit) (hf : (S.hom T).projOn {w} f = f) (X : ℂ) :
    ∑ U : Submodule (ResField w) (n → ResField w),
        heckePolyCoeff X U • pairWeil S T a b ((1, ofSplitPlace hw (basicCosetRep U)⁻¹), 1, 1) f =
      schrodingerOp (S.hom T) {w}
        (residueDatum (fun () ↦ w) fun x : Unit → Matrix m n (ResField w) ↦
          qPochhammer w.q (card n - (x ()).rank) (X * b.frobValue m w))
        f := by sorry

noncomputable def pairWeilSource (S : Space E n s) (T : Space E m t) (a b : AutChar E) :
    Representation ℂ (Gf E n) (𝒮 (S.hom T)) :=
  ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp <| (pairWeil S T a b).comp <|
    (MonoidHom.inl (G E s) (G E t)).comp (MonoidHom.inr (GInf E s) (Gf E n))

noncomputable def pairWeilTarget (S : Space E n s) (T : Space E m t) (a b : AutChar E) :
    Representation ℂ (Gf E m) (𝒮 (S.hom T)) :=
  ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp <| (pairWeil S T a b).comp <|
    (MonoidHom.inr (G E s) (G E t)).comp (MonoidHom.inr (GInf E t) (Gf E m))

lemma pairWeilSource_apply (g : Gf E n) :
    pairWeilSource S T a b g f = pairWeil S T a b ((1, g), 1, 1) f := by sorry

lemma pairWeilTarget_apply (h : Gf E m) :
    pairWeilTarget S T a b h f = pairWeil S T a b ((1, 1), 1, h) f := by sorry

lemma heckePolyOp_pairWeilTarget (hk : card m = card n + k)
    (ha : CharUnramifiedAt a.baseChange.finPart w) (hb : CharUnramifiedAt b.baseChange.finPart w)
    (hw : w.IsSplit) (hf : (S.hom T).projOn {w} f = f) :
    f ∈ sphericalAt (pairWeilSource S T a b) w ∧
    f ∈ sphericalAt (pairWeilTarget S T a b) w ∧
    ∀ X : ℂ,
      heckePolyOp (pairWeilTarget S T a b) hw (X / a.frobValue n w) f =
        qPochhammer w.q k X •
          heckePolyOp (pairWeilSource S T a b) hw.star (w.q ^ k * X / b.frobValue m w) f := by sorry

lemma hecke_transfer_of_equivariant (hk : card m = card n + k)
    (ha : CharUnramifiedAt a.baseChange.finPart w) (hb : CharUnramifiedAt b.baseChange.finPart w)
    (hw : w.IsSplit) (hf : (S.hom T).projOn {w} f = f) (Λ : 𝒮 (S.hom T) →ₗ[ℂ] W)
    (π : Representation ℂ (Gf E n) W) (ρ : Representation ℂ (Gf E m) W)
    (hΛ : ∀ (g : Gf E n) (h : Gf E m), Λ (pairWeil S T a b ((1, g), 1, h) f) = π g (ρ h (Λ f))) :
    Λ f ∈ sphericalAt π w ∧
    Λ f ∈ sphericalAt ρ w ∧
    ∀ X : ℂ,
      heckePolyOp ρ hw X (Λ f) =
        qPochhammer w.q k (a.frobValue n w * X) •
          heckePolyOp π hw.star (w.q ^ k * a.frobValue n w / b.frobValue m w * X) (Λ f) := by sorry

lemma hecke_transfer_of_pairing (hk : card m = card n + k)
    (ha : CharUnramifiedAt a.baseChange.finPart w) (hb : CharUnramifiedAt b.baseChange.finPart w)
    (hw : w.IsSplit) (hf : (S.hom T).projOn {w} f = f)
    {ρ : Representation ℂ (Gf E m) Z} {M : Submodule ℂ (𝒮 (S.hom T))} (B : M →ₗ[ℂ] W →ₗ[ℂ] Z)
    (hfM : f ∈ M)
    (hB : ∀ (g : Gf E n) (h : Gf E m) (v : W), ∃ Ψ : M,
      Ψ.val = pairWeil S T a b ((1, g), 1, h) f ∧ ρ h (B ⟨f, hfM⟩ v) = B Ψ (π g v))
    {v : W} (hv : v ∈ sphericalAt π w) :
    B ⟨f, hfM⟩ v ∈ sphericalAt ρ w ∧
    ∀ X : ℂ,
      heckePolyOp ρ hw X (B ⟨f, hfM⟩ v) =
        qPochhammer w.q k (a.frobValue n w * X) •
          B ⟨f, hfM⟩ (heckePolyOp π hw (w.q ^ k * a.frobValue n w / b.frobValue m w * X) v) := by sorry

seal Finset.sum in

lemma lift_swap_heckePolyOp (hk : card m = card n + k) (hw : w.IsSplit)
    (ha : CharUnramifiedAt a.baseChange.finPart (star w))
    (hb : CharUnramifiedAt b.baseChange.finPart (star w))
    (hf : (S.hom T).projOn {star w} f = f) {y : G E t → ℂ} (hy_rapid : y ∈ T.rapidFunctions)
    (hy_sph : y ∈ sphericalAt (finRightRep E t) w) :
    lift (pairThetaKer S T a b).swap f y ∈ sphericalAt (finRightRep E s) w ∧
    ∀ X : ℂ,
      lift (pairThetaKer S T a b).swap f (heckePolyOp (finRightRep E t) hw X y) =
        qPochhammer w.q k (a.frobValue n (star w) * X) •
          heckePolyOp (finRightRep E s) hw
            (w.q ^ k * a.frobValue n (star w) / b.frobValue m (star w) * X)
            (lift (pairThetaKer S T a b).swap f y) := by sorry

lemma hasHeckePolynomial_of_pairing (hk : card m = card n + k)
    (ha : CharUnramifiedAt a.baseChange.finPart w) (hb : CharUnramifiedAt b.baseChange.finPart w)
    (hw : w.IsSplit) (hf : (S.hom T).projOn {w} f = f)
    {ρ : Representation ℂ (Gf E m) Z} {M : Submodule ℂ (𝒮 (S.hom T))} (B : M →ₗ[ℂ] W →ₗ[ℂ] Z)
    (hfM : f ∈ M)
    (hB : ∀ (g : Gf E n) (h : Gf E m) (v : W), ∃ Ψ : M,
      Ψ.val = pairWeil S T a b ((1, g), 1, h) f ∧ ρ h (B ⟨f, hfM⟩ v) = B Ψ (π g v))
    {v : W} (hv : HasHeckePolynomial π hw p v) :
    HasHeckePolynomial ρ hw
      (fun X : ℂ ↦
        qPochhammer w.q k (a.frobValue n w * X) *
          p (w.q ^ k * a.frobValue n w / b.frobValue m w * X))
      (B ⟨f, hfM⟩ v) := by sorry

lemma hasHeckePolynomial_formLift (hk : card m = card n + k)
    (ha : CharUnramifiedAt a.baseChange.finPart w) (hb : CharUnramifiedAt b.baseChange.finPart w)
    (hw : w.IsSplit) (hf : (S.hom T).projOn {w} f = f)
    {e : GInf E s → ℂ} {e' : GInf E t → ℂ} {y : S.Form e}
    (hA : IsArrow (pairThetaKer S T a b) e e' f) (hy : HasHeckePolynomial (S.formRep e) hw p y) :
    HasHeckePolynomial (T.formRep e') hw
      (fun X : ℂ ↦
        qPochhammer w.q k (a.frobValue n w * X) *
          p (w.q ^ k * a.frobValue n w / b.frobValue m w * X))
      (formLift (pairThetaKer S T a b) e e' f y) := by sorry

end SiegelWeil

lemma SiegelWeil.hasHeckePolynomial_of_apply_eq_smul_det (hw : w.IsSplit) {s : n → ℤˣ}
    {ρ : AutChar E} (hρ : CharUnramifiedAt ρ.baseChange.finPart w) {v : W}
    (hv : ∀ g : Gf E n, π g v = (ρ.val (detFin s g) : ℂ) • v) :
    HasHeckePolynomial π hw
      (fun X : ℂ ↦ qPochhammer w.q (card n) (ρ.baseChange.atUniformizer w * X)) v := by sorry

lemma SiegelWeil.hasHeckePolynomial_qPochhammer (hw : w.IsSplit) {v : W}
    (hv : ∀ g : Gf E n, π g v = v) :
    HasHeckePolynomial π hw (qPochhammer w.q (card n)) v := by sorry

end Transfer

lemma SiegelWeil.maximum_principle {G ι : Type*} [Fintype ι] {v : G → ℝ}
    (hv_bdd : BddAbove (Set.range v)) {l : ℝ} (a : ι → ℂ) (r : G → ι → G)
    (h_sum_lt : ∑ i : ι, ‖a i‖ < l) (h_le : ∀ g : G, l * v g ≤ ∑ i : ι, ‖a i‖ * v (r g i))
    (g : G) : v g ≤ 0 := by sorry

end New
