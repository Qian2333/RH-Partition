import Lib.DiscreteSeries.Bruhat.ComplexPlace
import Lib.SiegelWeil.Formula.LagrangianZeroTerms
import New.OneLift.ComparisonOperator.GluedLattices
import New.OneLift.FalseLifts.BottomOfTower

namespace New.SiegelWeil

open Matrix MeasureTheory WeilData Exchange Space Splitting Finset Fintype Real G Fock

variable {E r n m p : Type} [Field E] [CMType E] [WeilData E] [Fintype r] [DecidableEq r]
  [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p] {s : r → ℤˣ}
  {t : m → ℤˣ} {W : Space E r s} {W' : Space E m t} {V : Space E n 1} {a : AutChar E}
  {Y : G E (1 : n → ℤˣ) → ℂ}

omit [WeilData E] in

lemma eq_zero_of_heckePolyOp_eq_zero {F : G E t → ℂ} {w : FinPlace E} {X : ℂ} (hw : w.IsSplit)
    (hF_sph : F ∈ sphericalAt (finRightRep E t) w) (hF : heckePolyOp (finRightRep E t) hw X F = 0)
    (hX : w.q ^ (card m + 1) * ‖X‖ ≤ 1) (hF_bdd : BddAbove (.range fun g : G E t ↦ ‖F g‖)) :
    F = 0 := by sorry

lemma lift_pairThetaKer_swap_apply {s' : n → ℤˣ} (S : Space E r s) (T : Space E n s')
    (a b : AutChar E) (φ : 𝒮 (S.hom T)) (Y : G E s' → ℂ) (g : G E s) :
    lift (pairThetaKer S T a b).swap φ Y g =
      ∫ h : G E s', θ (S.hom T) (pairWeil S T a b (g, h) φ) * Y h ∂T.quotMeasure := by sorry

lemma projOn_homSlice_zero (D : W'.Splitting W p) [IsBaseAdapted D] {S : Set (FinPlace E)}
    {φ : 𝒮 (W'.hom V)} (hφ : ((W'.hom V).projOn S) φ = φ) :
    projOn (W.hom V) S (D.homSlice V 0 φ) = D.homSlice V 0 φ := by sorry

lemma DescentsVanish.integral_homSlice_eq_zero {S : Set (FinPlace E)}
    (h_vanish : DescentsVanish W V a S Y) (D : W'.Splitting W p) [IsBaseAdapted D]
    {φ : 𝒮 (W'.hom V)} (hφ : ((W'.hom V).projOn S) φ = φ) (g : G E t) :
    ∫ h : G E (1 : n → ℤˣ), θ (W.hom V)
      (D.homSlice V 0 (pairWeil W' V (a * upsilonU1 ^ card p) 1 (g, h) φ)) * Y h
      ∂V.quotMeasure = 0 := by sorry

lemma norm_theta_sub_zeroTerm_le (D : W'.Splitting W Unit) {φ : 𝒮 (W'.hom V)} {B : ℝ}
    (h_diff : ∀ b : n × Unit → 𝔸 E, ‖θ (W'.hom V) φ -
      θ (W'.hom V) (ϱ (W'.hom V) ((D.homSource V).kAdelic *ᵥ b) φ)‖ ≤ B) :
    ‖(θ (W'.hom V) - θ (W.hom V) ∘L (D.homSource V).zeroTerm) φ‖ ≤ B := by sorry

lemma theta_sub_zeroTerm_rho_ratMap (D : W'.Splitting W Unit) (z : Matrix n Unit E)
    (φ : 𝒮 (W'.hom V)) :
    (θ (W'.hom V) - θ (W.hom V) ∘L (D.homSource V).zeroTerm)
        (ϱ (W'.hom V) (matrixToVec (V.ratMap W' (z * D.kᴴ * W'.J))) φ) =
      (θ (W'.hom V) - θ (W.hom V) ∘L (D.homSource V).zeroTerm) φ := by sorry

omit [WeilData E] in

lemma exists_col_k_mem_latticeBall (D : W'.Splitting W Unit) (g : G E t) :
    ∃ γ : U W'.J, 2 < W'.height g → ∀ j : Unit,
      D.k.col j ∈ (W'.move (W'.ratEmbed γ * g)).latticeBall (2 / W'.height g) := by sorry

open IsDualFamily in

lemma subspaceMean_theta_sub_zeroTerm_eq_zero (D : W'.Splitting W Unit) {d : Matrix n n E}
    (hd : IsUnit d) (φ : 𝒮 (W'.hom V)) :
    (W'.hom V).subspaceMean (Submodule.span E (Set.range (W'.rankOneMaps d D.k).col))
      (fun u : n × m → 𝔸 E ↦
        (θ (W'.hom V) - θ (W.hom V) ∘L (D.homSource V).zeroTerm) (ϱ (W'.hom V) u φ)) = 0 := by sorry

lemma exists_norm_theta_sub_zeroTerm_le (D : W'.Splitting W Unit) (χ : AutChar E)
    {A : Set (FinPlace E)} (hA : A.IsConjDisjoint)
    (P : MvPolynomial (NumberField.InfinitePlace E × n × m) ℂ) (Ψ : (n × m → 𝔸f E) → ℂ)
    [IsSchwartzBruhat A Ψ] :
    ∃ K : ℝ, ∀ g : G E t, ∃ γ ∈ W'.Γ, ∀ h : G E (1 : n → ℤˣ),
      ‖(θ (W'.hom V) - θ (W.hom V) ∘L (D.homSource V).zeroTerm) (pairWeil W' V χ 1 (γ * g, h)
        (integrated (W'.hom V) (polyVector (realSigns E (homSigns t 1)) P)
          (schrodingerOp (W'.hom V) A Ψ (vacElem (W'.hom V)))))‖ ≤ K := by sorry

lemma DescentsVanish.bddAbove_lift {A : Set (FinPlace E)} (hA : A.IsConjDisjoint)
    (h_vanish : DescentsVanish W V a A.conjClosureᶜ Y) (hY : V.IsAutomorphic Y)
    (D : W'.Splitting W Unit) [IsBaseAdapted D]
    (P : MvPolynomial (NumberField.InfinitePlace E × n × m) ℂ) (Ψ : (n × m → 𝔸f E) → ℂ)
    [IsSchwartzBruhat A Ψ] :
    BddAbove (.range fun g : G E t ↦ ‖lift (pairThetaKer W' V (a * upsilonU1) 1).swap
      (integrated (W'.hom V) (polyVector (realSigns E (homSigns t 1)) P)
        (schrodingerOp (W'.hom V) A Ψ (vacElem (W'.hom V)))) Y g‖) := by sorry

lemma norm_frobValue (χ : AutChar E) (m : Type) [Fintype m] (w : FinPlace E) :
    ‖χ.frobValue m w‖ = √w.q ^ card m := by sorry

lemma qPochhammer_ne_zero {q k : ℕ} {X : ℂ} (hq : 1 < q) (hX : q ^ k * ‖X‖ ≤ 1) :
    qPochhammer q k X ≠ 0 := by sorry

lemma lift_eq_zero_of_heckePolyOp_eq_zero (hY : V.IsAutomorphic Y) {w : FinPlace E}
    (hw : w.IsSplit) {χ : AutChar E} (hχ : CharUnramifiedAt χ.baseChange.finPart (star w))
    (hY_sph : Y ∈ sphericalAt (finRightRep E 1) w) {X : ℂ}
    (hY_hecke : heckePolyOp (finRightRep E 1) hw X Y = 0) {φ : 𝒮 (W'.hom V)}
    (hφ : projOn (W'.hom V) {star w} φ = φ) {k : ℕ} (hk : card n = card m + k)
    (hX_factor : √w.q ^ (card m + 2 * k) * ‖X‖ ≤ 1)
    (hX_root : √w.q ^ (2 * (card m + 1) + k) * ‖X‖ ≤ 1)
    (h_bdd : BddAbove (.range fun g : G E t ↦ ‖lift (pairThetaKer W' V χ 1).swap φ Y g‖)) :
    lift (pairThetaKer W' V χ 1).swap φ Y = 0 := by sorry

lemma DescentsVanish.of_isEmpty {S : Set (FinPlace E)} (h_vanish : DescentsVanish W V a S Y)
    (D : W'.Splitting W p) [IsBaseAdapted D] [IsEmpty p] : DescentsVanish W' V a S Y := by sorry

lemma descentsVanish_add_planes {A : Set (FinPlace E)} (hA : A.IsConjDisjoint)
    (h_vanish : DescentsVanish W V a A.conjClosureᶜ Y) (D : W'.Splitting W p) [IsBaseAdapted D]
    (hY : V.IsAutomorphic Y) {w : FinPlace E} (hw : w.IsSplit) (hw_off : w ∉ A.conjClosure)
    (ha : CharUnramifiedAt a.baseChange.finPart (star w))
    (hY_sph : Y ∈ sphericalAt (finRightRep E 1) w) {X : ℂ}
    (hX : ‖X‖ = (√w.q ^ card r * w.q ^ (card n - card r - 1))⁻¹)
    (hY_hecke : heckePolyOp (finRightRep E 1) hw X Y = 0)
    (h_rank : 2 * card r + 2 * card p + 3 < card n) :
    DescentsVanish W' V (a * upsilonU1 ^ card p) A.conjClosureᶜ Y := by sorry

end New.SiegelWeil
