import Lib.Adelic.AutomorphicForms.RealConvolution
import Lib.GLn.SchurModule.SchurNorm

noncomputable section

namespace New

open NumberField MeasureTheory Fintype Subgroup DiscreteSeries

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ} {l : InfinitePlace E → n → ℤ} {s : n → ℤˣ}
  {V : Space E n s} {φ : AlgForm n κ e}

lemma isStd_signedSpace [HasPrimitiveRoot5040 E] (hs : s = 1) : (signedSpace E s).IsStd := by sorry

lemma continuous_conjWeylMatrix (κ : InfinitePlace E → ℕ → ℕ) (e : InfinitePlace E → ℤ)
    (s : n → ℤˣ) : Continuous fun x : GInf E s ↦ conjWeylMatrix κ e x := by sorry

namespace Space

lemma algFormCoeff_algFormRep (L : (WeylIndex n κ → ℂ) →ₗ[ℂ] ℂ) (a : Gf E n) (g : G E s) :
    algFormCoeff s L (algFormRep κ e a φ) g = algFormCoeff s L φ (g * (1, a)) := by sorry

variable (φ) in

lemma isAutomorphic_algFormCoeff [hV : V.IsStd] {L : (WeylIndex n κ → ℂ) →ₗ[ℂ] ℂ} :
    V.IsAutomorphic (algFormCoeff s L φ) := by sorry

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {κ : InfinitePlace E → ℕ → ℕ}
  {e : InfinitePlace E → ℤ} {l : InfinitePlace E → n → ℤ} in
variable (κ e l) in

def toAlgFormFun (y : G E (1 : n → ℤˣ) → ℂ) (g : Gf E n) : WeylIndex n κ → ℂ :=
  ∫ x : GInf E (1 : n → ℤˣ),
    (card (WeylIndex n κ) * y (x, g)) • conjWeylRep κ e (s := 1) x (highestVector κ l)

lemma toAlgFormFun_mem_algForm {y : G E (1 : n → ℤˣ) → ℂ}
    (hy : (stdSpace E n).IsAutomorphic y) : toAlgFormFun κ e l y ∈ AlgForm n κ e := by sorry

lemma realConv_typeKernel (h : IsHCParam (n := n) κ e l) {y : G E (1 : n → ℤˣ) → ℂ}
    (hy : Continuous y) (g : G E (1 : n → ℤˣ)) :
    realConv (typeKernel l 1) y g =
      gramForm (highestVector κ l) (conjWeylRep κ e g.1⁻¹ (toAlgFormFun κ e l y g.2)) := by sorry

lemma toAlgFormFun_ofAlgForm (h : IsHCParam (n := n) κ e l) (ψ : AlgForm n κ e) :
    toAlgFormFun κ e l (ofAlgForm l 1 ψ) = ψ.val := by sorry

lemma isForm_ofAlgForm [hV : V.IsStd] (h : IsHCParam (n := n) κ e l) (ψ : AlgForm n κ e) :
    V.IsForm (typeKernel l s) (ofAlgForm l s ψ) := by sorry

variable (V) in

def toAlgForm [hV : V.IsStd] (h : IsHCParam (n := n) κ e l) :
    V.Form (typeKernel l s) ≃ₗ[ℂ] AlgForm n κ e :=
  .symm <| .ofBijective ((ofAlgForm l s).codRestrict _ (isForm_ofAlgForm h)) <| by
    induction hV
    refine ⟨fun φ ψ h_eq ↦ Subtype.ext ?_, ?_⟩
    · rw [← toAlgFormFun_ofAlgForm h φ, ← toAlgFormFun_ofAlgForm h ψ]
      exact congrArg (toAlgFormFun κ e l) (congrArg Subtype.val h_eq)
    rintro ⟨y, hy⟩
    let φ : AlgForm n κ e := ⟨toAlgFormFun κ e l y, toAlgFormFun_mem_algForm hy.toIsAutomorphic⟩
    refine ⟨φ, Subtype.ext ?_⟩
    calc ofAlgForm l 1 φ = realConv (typeKernel l 1) y :=
          funext fun g ↦ (realConv_typeKernel h hy.continuous g).symm
      _ = y := hy.realConv_eq integrable_of_compactSpace

lemma ofAlgForm_toAlgForm [V.IsStd] (h : IsHCParam (n := n) κ e l)
    (y : V.Form (typeKernel l s)) :
    ofAlgForm l s (V.toAlgForm h y) = y := by sorry

theorem toAlgForm_eq_toAlgFormFun (h : IsHCParam (n := n) κ e l)
    (y : (stdSpace E n).Form (typeKernel l 1)) :
    ((stdSpace E n).toAlgForm h y).val = toAlgFormFun κ e l y.val := by sorry

@[local simp]
lemma toAlgForm_formRep [V.IsStd] (h : IsHCParam (n := n) κ e l) (a : Gf E n)
    (y : V.Form (typeKernel l s)) :
    V.toAlgForm h (V.formRep (typeKernel l s) a y) = algFormRep κ e a (V.toAlgForm h y) := by sorry

variable (V) in

def algFormEquiv [V.IsStd] (h : IsHCParam (n := n) κ e l) (K : Subgroup (Gf E n)) :
    levelSpace (algFormRep κ e) K ≃ₗ[ℂ] levelSpace (V.formRep (typeKernel l s)) K :=

  (V.toAlgForm h).symm.ofSubmodules (levelSpace (algFormRep κ e) K)
    (levelSpace (V.formRep (typeKernel l s)) K) <| by
    ext
    simp [-toAlgForm_formRep, ← toAlgForm_formRep]

variable (V) in

lemma _root_.New.hasHeckePolynomial_toAlgForm_iff [V.IsStd] (h : IsHCParam (n := n) κ e l)
    [WeilData E] {y : V.Form (typeKernel l s)} {w : FinPlace E} {p : ℂ → ℂ} {hw : star w ≠ w} :
    HasHeckePolynomial (rightRegular ℂ (Gf E n) (WeylIndex n κ → ℂ)) hw p (V.toAlgForm h y).val ↔
      HasHeckePolynomial (V.formRep (typeKernel l s)) hw p y := by sorry

lemma integral_eq_classIntegral_of_isLevel [hV : V.IsStd] {F : G E s → ℂ}
    (hF : V.IsAutomorphic F) {K : Subgroup (Gf E n)} (hK : IsLevel K) :
    ∫ g : G E s, F g ∂V.quotMeasure =
      (stdLevelIndex K : ℂ)⁻¹ *
        classIntegral stdRatPoints K fun g : Gf E n ↦ ∫ x : GInf E s, F (x, g) := by sorry

theorem integral_mul_eq_classIntegral_toAlgFormFun (K : Subgroup (Gf E n)) [hK : IsLevel K]
    {y y' : G E (1 : n → ℤˣ) → ℂ} (hy : (stdSpace E n).IsAutomorphic y)
    (hy' : (stdSpace E n).IsAutomorphic y')
    (L : Gf E n → (WeylIndex n κ → ℂ) →ₗ[ℂ] ℂ)
    (hy'_eq : ∀ (x : GInf E (1 : n → ℤˣ)) (g : Gf E n),
      y' (x, g) = L g (conjWeylRep κ e x (highestVector κ l))) :
    (card (WeylIndex n κ) : ℂ) * ∫ g : G E (1 : n → ℤˣ), y' g * y g ∂(stdSpace E n).quotMeasure =
      (stdLevelIndex K : ℂ)⁻¹ *
        classIntegral stdRatPoints K fun g : Gf E n ↦ L g (toAlgFormFun κ e l y g) := by sorry

lemma integral_mul_eq_classIntegral [hV : V.IsStd] (h_param : IsHCParam (n := n) κ e l)
    (K : Subgroup (Gf E n)) [IsLevel K] {Φ : G E s → ℂ} (hΦ : V.IsAutomorphic Φ)
    (L : Gf E n → (WeylIndex n κ → ℂ) →ₗ[ℂ] ℂ)
    (hΦ_eq : ∀ (x : GInf E s) (g : Gf E n),
      Φ (x, g) = L g (conjWeylRep κ e x (highestVector κ l))) :
    ∫ g : G E s, Φ g * ofAlgForm l s φ g ∂V.quotMeasure =
      (card (WeylIndex n κ) * stdLevelIndex K : ℂ)⁻¹ *
        classIntegral stdRatPoints K fun g : Gf E n ↦ L g (φ.val g) := by sorry

lemma star_ofAlgForm (h : s = 1) (x : GInf E s) (g : Gf E n) :
    star (ofAlgForm l s φ (x, g)) = gramForm (φ.val g) (conjWeylRep κ e x (highestVector κ l)) := by sorry

variable (V) in

theorem classSum_gramForm_eq_mul_petersson [hV : V.IsStd] (h : IsHCParam (n := n) κ e l)
    (K : Subgroup (Gf E n)) [IsLevel K] (χ : K →* ℂ) (hχ : ∀ k : K, IsOfFinOrder (χ k))
    {φ φ' : AlgForm n κ e}
    (hφ : φ ∈ levelSpace (algFormRep κ e) K χ) (hφ' : φ' ∈ levelSpace (algFormRep κ e) K χ) :
    classSum stdRatPoints K (fun g : Gf E n ↦ gramForm (φ.val g) (φ'.val g)) =
      (stdLevelIndex K : ℂ) * (card (WeylIndex n κ) : ℂ) *
        V.petersson (ofAlgForm l s φ) (ofAlgForm l s φ') := by sorry

end Space

end New

end
