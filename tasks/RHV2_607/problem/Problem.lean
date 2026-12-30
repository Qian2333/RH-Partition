import Lib.ClassField.HeckeCharacter.TameModulus
import Lib.SiegelWeil.SingularForms.UnimodularCoefficients
import Lib.Weil.MixedModel.Slices

noncomputable section

namespace New

open Matrix SemilocalField schwartzBruhat

variable {F : Type _} [SemilocalField F] {a b n : Type} [Fintype b] [DecidableEq b]
  [Fintype n] [DecidableEq n] (e : b ⊕ a ≃ n) (χ : MulChar F ℂ) (s : Matrix b n F)

open scoped Classical in

def stdColDatum (y : Matrix n b F) : ℂ := if IsIntMatrix O y then invOnUnits χ (s * y).det else 0

def stdRowDatum (x : Matrix a n F) : ℂ := stdColDatum χ 1 ((s.fromRows x).submatrix e.symm id)

lemma isPrimitiveMatrix_iff_int_and_unit_det {A : Matrix n n F} :
    IsPrimitiveMatrix O A ↔ IsIntMatrix O A ∧ IsIntegralUnit A.det := by sorry

variable {χ : MulChar F ℂ} {s : Matrix b n F} {Ψ : Matrix n b F → ℂ}

omit [Fintype b] [DecidableEq n] in

lemma _root_.Membership.mem.transpose_mem_schwartzBruhat (h : Ψ ∈ schwartzBruhat HasLeftInv) :
    (fun y : Matrix b n F ↦ Ψ yᵀ) ∈ schwartzBruhat fun x : Matrix b n F ↦ HasLeftInv xᵀ := by sorry

omit [DecidableEq n] in

lemma schwartzBruhat.mem_of_support_isPrimitiveMatrix (h : IsLocallyConstant Ψ)
    (hs : ∀ y : Matrix n b F, Ψ y ≠ 0 → IsPrimitiveMatrix O y) :
    Ψ ∈ schwartzBruhat HasLeftInv := by sorry

lemma invOnUnits_eq_mul_of_unit {t x : F} (h : IsIntegralUnit t) :
    invOnUnits χ x = χ t * invOnUnits χ (x * t) := by sorry

omit [DecidableEq n] in

lemma isIntMatrix_of_stdColDatum_ne_zero (hs : IsIntMatrix O s) {y : Matrix n b F}
    (hy : stdColDatum χ s y ≠ 0) :
    IsIntMatrix O y ∧ IsPrimitiveMatrix O (s * y) := by sorry

omit [DecidableEq n] in

lemma isPrimitiveMatrix_of_stdColDatum_ne_zero (hs : IsIntMatrix O s) (y : Matrix n b F)
    (hy : stdColDatum χ s y ≠ 0) :
    IsPrimitiveMatrix O y := by sorry

lemma areMatched_stdRowDatum_stdColDatum [Fintype a] (hs : IsIntMatrix O s) :
    AreMatched O e χ (stdRowDatum e χ s) (stdColDatum χ s) := by sorry

variable (χ) [hχ : TameLocalChar χ]

omit [DecidableEq n] in

lemma stdColDatum_mem_schwartzBruhat (hs : IsIntMatrix O s) :
    stdColDatum χ s ∈ schwartzBruhat HasLeftInv := by sorry

omit [Fintype b] [DecidableEq b] in

lemma stdRowDatum_mem [DecidableEq a] :
    stdRowDatum e χ s ∈ schwartzBruhat fun x : Matrix a n F ↦ HasLeftInv xᵀ := by sorry

end New

section ShearInvariance

open MeasureTheory New SemilocalField

lemma New.Exchange.map_shear_stdColDatum_eq {F b n : Type} [V : SemilocalField F] [Fintype b]
    [DecidableEq b]
    [Fintype n] {χ : MulChar F ℂ} {M : Submodule ℂ (Matrix n b F → ℂ)} {U : Set (Matrix n b F)}
    {s : Matrix b n F} (hs : IsIntMatrix O s) {u : Matrix n Unit F} {r : Matrix Unit n F}
    (hsu : s * u = 0) (hru : r * u = 0) {Λ : (Matrix n b F → ℂ) →ₗ[ℂ] ℂ} (hM : M ≤ schwartzBruhat U)
    (hΛ : ∀ Ψ ∈ M, ∀ z : Matrix Unit b F,
      Λ (fun y : Matrix n b F ↦ Ψ (y + u * (z * (s * y)))) = Λ Ψ)
    (h_std : stdColDatum χ s ∈ M)
    (h_shear : (fun y : Matrix n b F ↦ stdColDatum χ s (y + u * (r * y))) ∈ M) :
    Λ (fun y : Matrix n b F ↦ stdColDatum χ s (y + u * (r * y))) = Λ (stdColDatum χ s) := by sorry

end ShearInvariance

namespace New.Exchange

open Matrix WeilData MeasureTheory SemilocalField Space Splitting Fintype

variable {E n n' r r' b : Type} {s : n → ℤˣ} {s' : n' → ℤˣ} {t : r → ℤˣ} {t' : r' → ℤˣ} [Field E]
  [CMType E] [WeilData E] [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype r]
  [DecidableEq r] [Fintype r'] [DecidableEq r'] {W : Space E n s} {W' : Space E n' s'}
  {V : Space E r t} {V' : Space E r' t'} [Fintype b] [DecidableEq b] (A : W'.Splitting W Unit)
  (σ' : b ⊕ r' ≃ n') (σ : b ⊕ r ≃ n)

section Local

variable {F : Type} [SemilocalField F] {χ : MulChar F ℂ}

noncomputable def frameMatrix (K L : Matrix r' Unit F) (I : Matrix r' r F) :
    Matrix n' (Unit ⊕ n ⊕ Unit) F :=
  ((fromRows 0 K).fromCols
    (((fromBlocks 1 0 0 I).submatrix id σ.symm).fromCols (fromRows 0 L))).submatrix σ'.symm id

omit [Fintype n] [DecidableEq n'] in

lemma isPrimitiveMatrix_frameMatrix (Q : IntegralFrame F r' r Unit) :
    IsPrimitiveMatrix O (frameMatrix σ' σ Q.K Q.L Q.I) := by sorry

lemma stdColDatum_one_mul_mul {m : Type} [Fintype m] [DecidableEq m] {G P : Matrix n' m F}
    {R : Matrix m n' F}
    (hG : IsPrimitiveMatrix O G) (hP : IsIntMatrix O P) (hR : IsIntMatrix O R) (hPR : P * R = 1)
    (hRP : R * P = 1) (T : Matrix m m F) :
    stdColDatum χ 1 (G * T * R) = invOnUnits χ (R * G).det * stdColDatum χ 1 T := by sorry

noncomputable def triangularForm (β : Bool) (c : F) (p : Matrix b n F) (y : Matrix r n F)
    (z : LineIndex n r → F) : Matrix (Unit ⊕ n ⊕ Unit) (Unit ⊕ n ⊕ Unit) F :=
  fromBlocks (cond β c (z (.inr 0)) • 1) (vecToMatrix (z ∘ .inl ∘ .inl)) 0
    (((p.fromRows y).submatrix σ.symm id).fromBlocks
      ((fromRows 0 (vecToMatrix (z ∘ .inl ∘ .inr))).submatrix σ.symm id) 0
      (cond β (z (.inr 0)) c • 1))

open scoped Classical in
omit [DecidableEq r] [Fintype b] [DecidableEq b] in

lemma mul_stdColDatum_triangularForm (ε : ℂ) (β : Bool) (c : F) (p : Matrix b n F)
    (y : Matrix r n F) (z : LineIndex n r → F) :
    let f : LineIndex n r → F → ℂ :=
      1 ⊕ᵥ fun (_ : Unit × Unit) (x : F) ↦ ε * invOnUnits χ c * invOnUnits χ x
    ε * stdColDatum χ 1 (triangularForm σ β c p y z) =
      (∏ i : LineIndex n r, if z i ∈ O then f i (z i) else 0) * stdRowDatum σ χ p y := by sorry

lemma ite_isIntegralUnit_eq_ite_invOnUnits_div (q : Prop) (x y : F) [Decidable q]
    [Decidable (q ∧ IsIntegralUnit x ∧ IsIntegralUnit y)] :
    (if q ∧ IsIntegralUnit x ∧ IsIntegralUnit y then (χ x)⁻¹ * χ y else 0) =
      if q then invOnUnits χ x / invOnUnits χ y else 0 := by sorry

end Local

lemma stdRowDatum_frameAt_lineTermSplitting (X : V'.Splitting V Unit) [IsBaseAdapted A]
    [IsBaseAdapted X] {F : Type} [SemilocalField F] {S : Set (FinPlace E)} {π : 𝔸f E →+* F}
    {χ : MulChar F ℂ} (rd : ReadsAt S π) (a : 𝔸 E) (p : Matrix b n F) (β : Bool)
    (y : Matrix r n F) (z : LineIndex n r → F) :
    let w (i : LineIndex n r) : 𝔸 E := a * i.isRight.toNat
    let R : Matrix (Unit ⊕ n ⊕ Unit) n' F :=
      fromRows (adaptedFrame rd A).dualK (fromRows (adaptedFrame rd A).dualI
        (adaptedFrame rd A).dualL)
    let G : Matrix n' (Unit ⊕ n ⊕ Unit) F :=
      frameMatrix σ' σ (adaptedFrame rd X).K (adaptedFrame rd X).L (adaptedFrame rd X).I
    let πf (c : 𝔸 E) : F := π c.2
    stdRowDatum σ' χ (p * (adaptedFrame rd A).dualI)
        (vecToMatrix (((lineTermSplitting A X β).frameAt 1 (lineTermBasis W V)).map πf *ᵥ
          (πf ∘ w ⊕ᵥ z ⊕ᵥ matrixToVec y))) =
      stdColDatum χ 1 (G * triangularForm σ β (π a.2) p y z * R) := by sorry

open scoped Classical in

lemma exists_lineTerm_localDatum (X : V'.Splitting V Unit) [IsBaseAdapted A] [IsBaseAdapted X] :
    ∃ l : Bool → ℂˣ, ∀ {F : Type} [SemilocalField F] {S : Set (FinPlace E)} {π : 𝔸f E →+* F}
      {χ : MulChar F ℂ} (rd : ReadsAt S π) (hχ : TameLocalChar χ), ∃ γ : ℂ,

      ‖γ‖ ^ 2 = (Nat.card hχ.ResidueRing : ℝ)⁻¹ ∧

      ∀ (p : Matrix b n F) (β : Bool) (v : PairFock E s' t') (x : 𝔸 E),
        let a : 𝔸 E := x * (scaleIdele E)⁻¹.val
        lineTerm A X β x (localDatum W' V' v (stdRowDatum σ' χ (p * (adaptedFrame rd A).dualI)) rd)
          =
          (l β * γ * if idem S.conjClosureᶜ * a.2 ∈ Ô E ∧ IsIntegralUnit (π a.2) ∧
              IsIntegralUnit (π (star a.2) * ϖ.val) then
            (χ (π a.2))⁻¹ * χ (π (star a.2) * ϖ.val) else 0) •
            localDatum W V (lineTermReal A X β a.1 v) (stdRowDatum σ χ p) rd := by sorry

end New.Exchange

namespace New.Exchange.IsEquivariantLift

open Matrix G Space.Splitting

variable {E n₀ a b m p : Type} [Field E] [CMType E] [WeilData E] [Fintype a] [Fintype b]
  [DecidableEq b] [Fintype m] [DecidableEq m] {μ : NumberField.InfinitePlace E → ℤ}
  {𝔠 : SplitTameChar E μ} {r : m → ℤˣ} {X : Space E m r}
  {M : Submodule ℂ (Matrix m b (LocProd 𝔠.ramifiedPlaces) → ℂ)}
  {𝒟 : (Matrix m b (LocProd 𝔠.ramifiedPlaces) → ℂ) →ₗ[ℂ] G E r → ℂ}

omit [WeilData E] in

lemma components_of_mat_eq_one_add (g : G E r) (C C' : Matrix m m (𝔸 E))
    (hg : g.adeleMatrix = 1 + ((idemAdele 𝔠.ramifiedPlaces : 𝔸 E) • C - star
      (idemAdele 𝔠.ramifiedPlaces : 𝔸 E) • C')) :
    ((1, g.2) : G E r) = g ∧ g.2 ∈ New.Gf.supportedOn m 𝔠.ramifiedPlaces ∧
      (atPlaces 𝔠.ramifiedPlaces g.2).1 = (1 + C).map (componentsAt 𝔠) := by sorry

lemma apply_shear (h𝒟 : IsEquivariantLift 𝔠 X M 𝒟) {Ψ : Matrix m b (LocProd 𝔠.ramifiedPlaces) → ℂ}
    (hΨ : Ψ ∈ M) {ν : G E r} {c : Matrix m a (𝔸 E)} {k : Matrix a m (𝔸 E)} {B : Matrix m m (𝔸 E)}
    (hν : adeleMatrix ν = 1 + ((idemAdele 𝔠.ramifiedPlaces : 𝔸 E) • (c * k) - star
      (idemAdele 𝔠.ramifiedPlaces : 𝔸 E) • B))
    (hkc : k * c = 0) (x : G E r) :
    let Ψ' (y : Matrix m b (LocProd 𝔠.ramifiedPlaces)) : ℂ := Ψ (y +
      (adeleMatrix x⁻¹ * c).map (componentsAt 𝔠) * ((k * adeleMatrix x).map (componentsAt 𝔠) * y))
    Ψ' ∈ M ∧ ∀ y : G E r, 𝒟 Ψ' (y * x) = 𝒟 Ψ (y * (ν⁻¹ * x)) := by sorry

lemma centreCoeff_shear (h𝒟 : IsEquivariantLift 𝔠 X M 𝒟) [Fintype p] [DecidableEq p] [Fintype n₀]
    [DecidableEq n₀] {s₀ : n₀ → ℤˣ} {X₀ : Space E n₀ s₀} (H : X.Splitting X₀ p) (T : Matrix p p E)
    {Ψ : Matrix m b (LocProd 𝔠.ramifiedPlaces) → ℂ} (hΨ : Ψ ∈ M) {ν : G E r} {c : Matrix m a (𝔸 E)}
    {k : Matrix a m (𝔸 E)} {B : Matrix m m (𝔸 E)}
    (hν : adeleMatrix ν = 1 + ((idemAdele 𝔠.ramifiedPlaces : 𝔸 E) • (c * k) - star
      (idemAdele 𝔠.ramifiedPlaces : 𝔸 E) • B))
    (hkc : k * c = 0) (x : G E r) :
    let Ψ' (y : Matrix m b (LocProd 𝔠.ramifiedPlaces)) : ℂ := Ψ (y +
      (adeleMatrix x⁻¹ * c).map (componentsAt 𝔠) * ((k * adeleMatrix x).map (componentsAt 𝔠) * y))
    Ψ' ∈ M ∧ H.centreCoeff T (𝒟 Ψ') x = H.centreCoeff T (𝒟 Ψ) (ν⁻¹ * x) := by sorry

lemma exists_linear_centreCoeff (h𝒟 : IsEquivariantLift 𝔠 X M 𝒟) [Fintype p] [DecidableEq p]
    [Fintype n₀] [DecidableEq n₀] {s₀ : n₀ → ℤˣ} {X₀ : Space E n₀ s₀} (H : X.Splitting X₀ p)
    (T : Matrix p p E) (x : G E r) :
    ∃ L : (Matrix m b (LocProd 𝔠.ramifiedPlaces) → ℂ) →ₗ[ℂ] ℂ, ∀ Ψ ∈ M,

      L Ψ = H.centreCoeff T (𝒟 Ψ) x ∧

      ∀ z : Matrix p p (LocProd 𝔠.ramifiedPlaces),
        let Ψ' (y : Matrix m b (LocProd 𝔠.ramifiedPlaces)) : ℂ :=
          Ψ (y + (x⁻¹.adeleMatrix * H.kAdelic).map (componentsAt 𝔠) * z *
            ((H.lCoord * x.adeleMatrix).map (componentsAt 𝔠) * y))
        Ψ' ∈ M ∧ L Ψ' = 𝔠.readsAt.ψ
          (((invDifferentIdele E)⁻¹.val • T.map toAdele).map (componentsAt 𝔠) * z).trace • L Ψ := by sorry

lemma comp_mul_mem_ker (h𝒟 : IsEquivariantLift 𝔠 X M 𝒟) (g : GL m (LocProd 𝔠.ramifiedPlaces))
    (Ψ : Matrix m b (LocProd 𝔠.ramifiedPlaces) → ℂ) (hΨ : Ψ ∈ M ⊓ 𝒟.ker) :
    (fun y : Matrix m b (LocProd 𝔠.ramifiedPlaces) ↦ Ψ (g.val * y)) ∈ M ⊓ 𝒟.ker := by sorry

end New.Exchange.IsEquivariantLift

end
