import Lib.SiegelWeil.Formula.WeilRange
import Lib.SiegelWeil.UnramifiedSeries.VacuumCoefficients

noncomputable section

section InnerProductFormula

open Matrix MeasureTheory Filter ComplexConjugate Kronecker

namespace New.SiegelWeil

open WeilData Fintype Space Prod Lagrangian G Splitting Gf stdLattice Valued

variable {E n m : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n] [Fintype m]
  [DecidableEq m] {s : n → ℤˣ} {t : m → ℤˣ} {S : Space E n s} {T : Space E m t}

def negSourceFactor (S : Space E n s) (T : Space E m t) : ℂ := (exists_theta_negSource S T).choose

lemma norm_negSourceFactor (S : Space E n s) (T : Space E m t) : ‖negSourceFactor S T‖ = 1 := by sorry

lemma theta_negSourceFactor_smul (f : 𝒮 (S.hom T)) :
    θ (S.neg.hom T) (negSourceFactor S T • negSource.map (V := S.neg.hom T) f) =
      conj (θ (S.hom T) f) := by sorry

def doubleDatum : 𝒮 (S.hom T) →L⋆[ℂ] 𝒮 (S.hom T) →L[ℂ] 𝒮 ((S.sum S.neg).hom T) :=
  (Space.boxProd homSigns_sum_source).flip.comp
    (negSourceFactor S T • negSource.map (V := S.neg.hom T))

@[simp]
def graphSplitting (S : Space E n s) (δ : U S.J) : CompleteSplitting (S.sum S.neg) n where
  k := fromRows δ (-1)
  l := fromRows (δ : Matrix n n E) 1 * (2⁻¹ : E) • S.J⁻¹
  i := 0
  gram_kk := by
    simp [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromBlocks,
      fromCols_mul_fromRows, ← U.form_mul_inv_eq, mul_assoc]
  gram_ll := by
    simp [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromBlocks,
      fromCols_mul_fromRows, ← U.form_mul_inv_eq, S.isHermitian_J.inv.eq, mul_assoc]
  gram_lk := by
    simp [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromBlocks,
      fromCols_mul_fromRows, ← U.form_mul_inv_eq, S.isHermitian_J.inv.eq, ← two_smul E, mul_assoc]
  gram_ii := by ext ⟨⟩
  gram_ik := by simp
  gram_il := by simp
  card_eq := by simp [two_mul]

def cosetTerm (M : ℕ) (b : AutChar E) (A : Set (FinPlace E)) {e : GInf E s → ℂ} (y' y : S.Form e)
    (γ : Gf E n ⧸ localLevel n A) : ℂ :=
  vacuumCoeff M b (cosetRep γ : Gf E n) * inner ℂ y' (S.formRep e (cosetRep γ) y)

abbrev weilMatrixCoeff (b : AutChar E) (f : 𝒮 (S.hom T)) (f' : 𝒮 (S.hom T) := f) (g : G E s) : ℂ :=
  dataInner (S.hom T) f' (pairWeil S T 1 b (g, 1) f)

def IsClean (F : 𝒮 (S.hom T)) : Prop :=
  (∀ i j : n, s i = s j) ∨
  ∃ (A : Set (FinPlace E)) (Ψ : (m × n → 𝔸f E) → ℂ) (w : FinPlace E) (f : 𝒮 (S.hom T)),
    A.IsConjDisjoint ∧ IsSchwartzBruhat A Ψ ∧
    (∀ y : m × n → 𝔸f E, Ψ y ≠ 0 → HasLeftInv ((vecToMatrix y).map (evalAt w))) ∧
    F = (S.hom T).schrodingerOp A Ψ f

open scoped Classical in

structure IsSharp (b : AutChar E) (S₀ : Set (FinPlace E)) (F : 𝒮 (S.hom T)) (J : Subgroup (Gf E n))
    (c : ℂ) : Prop where

  self_ne_zero : dataInner (S.hom T) F F ≠ 0

  mem_finitePart : F ∈ finitePart (S.hom T)

  vacuum_off (A : Set (FinPlace E))
    (v : Heisenberg.IsVacuum.Model (Fock.realHeisenberg (realSigns E (homSigns s t)))) :
    Disjoint S₀ A → projOn (S.hom T) A (integrated (S.hom T) v F) = integrated (S.hom T) v F

  weilMatrixCoeff_eq : ∀ g ∈ localLevel n S₀ᶜ,
    weilMatrixCoeff b F F g = if g ∈ J ⊓ stdLevel E n then dataInner (S.hom T) F F else 0

  mass_eq : dataInner (S.hom T) F F / stdLevelIndex J = c

  clean (v : Heisenberg.IsVacuum.Model (Fock.realHeisenberg (realSigns E (homSigns s t)))) :
    IsClean (integrated (S.hom T) v F)

lemma doubleDatum_apply (f f' : 𝒮 (S.hom T)) :
    doubleDatum f' f = boxProd homSigns_sum_source f
      (negSourceFactor S T • negSource.map (V := S.neg.hom T) f') := by sorry

lemma theta_doubleDatum (f f' : 𝒮 (S.hom T)) :
    θ ((S.sum S.neg).hom T) (doubleDatum f' f) = conj (θ (S.hom T) f') * θ (S.hom T) f := by sorry

lemma rho_fromCols_boxProd (f : 𝒮 (S.hom T)) (f' : 𝒮 (S.neg.hom T)) (X Y : Matrix m n (𝔸 E)) :
    ((S.sum S.neg).hom T).ϱ (matrixToVec (fromCols X Y)) (boxProd homSigns_sum_source f f') =
      boxProd homSigns_sum_source ((S.hom T).ϱ (matrixToVec X) f)
        ((S.neg.hom T).ϱ (matrixToVec Y) f') := by sorry

lemma doubleDatum_apply_fromCols (f f' : 𝒮 (S.hom T)) (X Y : Matrix m n (𝔸 E)) :
    doubleDatum f' f (matrixToVec (fromCols X Y)) =
      f (matrixToVec X) * conj (f' ((normNegOneIdele E)⁻¹ • matrixToVec Y)) := by sorry

lemma rho_fromCols_zero_doubleDatum (f f' : 𝒮 (S.hom T)) (X : Matrix m n (𝔸 E)) :
    ((S.sum S.neg).hom T).ϱ (matrixToVec (fromCols X 0)) (doubleDatum f' f) =
      doubleDatum f' ((S.hom T).ϱ (matrixToVec X) f) := by sorry

lemma zeroTerm_graphSplitting (b : AutChar E) (δ : U S.J) (f f' : 𝒮 (S.hom T)) :
    (graphSplitting S δ).lagrangian.zeroTerm T (doubleDatum f' f) =
      weilMatrixCoeff b f f' (S.ratEmbed δ⁻¹) := by sorry

lemma zeroTerm_doubleDatum_rho {p : Type} [Fintype p] [DecidableEq p]
    (D : CompleteSplitting (S.sum S.neg) p) {K K' : Matrix n p E} (hk : D.k = fromRows K K')
    {c : Matrix p n E} (hc : K' * c = 0) (Z : Matrix m n (𝔸 E)) (f f' : 𝒮 (S.hom T)) :
    D.lagrangian.zeroTerm T (doubleDatum f' ((S.hom T).ϱ
        (matrixToVec (T.dualFrame⁻¹.val * Z * ((S.coordMatrix 1 (K * c))ᴴ * stdForm E s))) f)) =
      D.lagrangian.zeroTerm T (doubleDatum f' f) := by sorry

lemma pairWeil_rho_shiftMatrix (a b : AutChar E) (g : G E s) (X : Matrix m m (𝔸 E))
    (c : Matrix n n E) (z : m × n → 𝔸 E) (f : 𝒮 (S.hom T)) :
    pairWeil S T a b (g, 1) ((S.hom T).ϱ (shiftMatrix s X (S.coordMatrix g c) *ᵥ z) f) =
      (S.hom T).ϱ (matrixToVec (X * vecToMatrix z * ((S.coordMatrix 1 c)ᴴ * stdForm E s)))
        (pairWeil S T a b (g, 1) f) := by sorry

lemma mul_eq_zero_of_zeroTerm_ne_zero {p : Type} [Fintype p] [DecidableEq p] {a b : AutChar E}
    {f f' : 𝒮 (S.hom T)} {g : G E s} (hf : IsClean f) (D : CompleteSplitting (S.sum S.neg) p)
    (h_ne : D.lagrangian.zeroTerm T (doubleDatum f' (pairWeil S T a b (g, 1) f)) ≠ 0)
    {K K' : Matrix n p E} (hk : D.k = fromRows K K') {c : Matrix p n E} (hc : K' * c = 0) :
    K * c = 0 := by sorry

lemma exists_graph_eq_of_zeroTerm_ne_zero {a b : AutChar E} {f : 𝒮 (S.hom T)} {g : G E s}
    {f' : 𝒮 (S.hom T)} (hf : IsClean f) (L : Lagrangian (S.sum S.neg))
    (h_ne : L.zeroTerm T (doubleDatum f' (pairWeil S T a b (g, 1) f)) ≠ 0) :
    ∃ δ : U S.J, (graphSplitting S δ⁻¹).lagrangian = L := by sorry

lemma graphSplitting_lagrangian_injective :
    Function.Injective fun δ : U S.J ↦ (graphSplitting S δ⁻¹).lagrangian := by sorry

lemma theta_splitWeil_doubleDatum (a b : AutChar E) (f f' : 𝒮 (S.hom T)) (g g' : G E s)
    (x : G E t) :
    θ ((S.sum S.neg).hom T) (splitWeil (S.sum S.neg) T (1, x)
        (doubleDatum (pairWeil S T 1 b (g', 1) f') (pairWeil S T 1 b (g, 1) f))) =
      conj (θ (S.hom T) (pairWeil S T a b (g', x) f')) *
        θ (S.hom T) (pairWeil S T a b (g, x) f) := by sorry

lemma zeroTerm_graphSplitting_doubleDatum (b : AutChar E) (f f' : 𝒮 (S.hom T)) (g g' : G E s)
    (δ : U S.J) :
    (graphSplitting S δ⁻¹).lagrangian.zeroTerm T
        (doubleDatum (pairWeil S T 1 b (g', 1) f') (pairWeil S T 1 b (g, 1) f)) =
      weilMatrixCoeff b f f' (g'⁻¹ * (S.ratEmbed δ * g)) := by sorry

theorem integral_conj_theta_mul_theta (h_rank : 2 * card n < card m) (a b : AutChar E)
    {f : 𝒮 (S.hom T)} (hf : IsClean f) (f' : 𝒮 (S.hom T)) (g g' : G E s) :
    ∫ x : G E t, conj (θ (S.hom T) (pairWeil S T a b (g', x) f')) *
        θ (S.hom T) (pairWeil S T a b (g, x) f) ∂T.quotMeasure =
      T.quotMeasure.real Set.univ * ∑' γ : S.Γ, weilMatrixCoeff b f f' (g'⁻¹ * (γ * g)) := by sorry

open ContinuousLinearMap in

lemma exists_doubling_bound (h_rank : 2 * card n < card m) : ∃ C : ENNReal, C ≠ ⊤ ∧
    ∀ (a b : AutChar E) (f f' : 𝒮 (S.hom T)) (g g' : G E s),
      ∫⁻ x : G E t, ‖conj (θ (S.hom T) (pairWeil S T a b (g', x) f')) *
          θ (S.hom T) (pairWeil S T a b (g, x) f)‖ₑ ∂T.quotMeasure ≤
        C * (‖pairWeil S T 1 b (g', 1) f'‖ₑ * ‖pairWeil S T 1 b (g, 1) f‖ₑ) ∧
      ∑' γ : S.Γ, ‖weilMatrixCoeff b f f' (g'⁻¹ * (γ * g))‖ₑ ≤
        C * (‖pairWeil S T 1 b (g', 1) f'‖ₑ * ‖pairWeil S T 1 b (g, 1) f‖ₑ) := by sorry

open ContinuousLinearMap in

lemma exists_doubling_le_height (h_rank : 2 * card n < card m) (a b : AutChar E)
    (f f' : 𝒮 (S.hom T)) : ∃ (l : ℕ) (C : ENNReal), C ≠ ⊤ ∧ ∀ g g' : G E s,
      ∫⁻ x : G E t, ‖conj (θ (S.hom T) (pairWeil S T a b (g', x) f')) *
          θ (S.hom T) (pairWeil S T a b (g, x) f)‖ₑ ∂T.quotMeasure ≤
        C * (.ofReal (S.height g' ^ l) * .ofReal (S.height g ^ l)) ∧
      ∑' γ : S.Γ, ‖weilMatrixCoeff b f f' (g'⁻¹ * (γ * g))‖ₑ ≤
        C * (.ofReal (S.height g' ^ l) * .ofReal (S.height g ^ l)) := by sorry

omit [WeilData E] in

lemma measurePreserving_quotMeasure_unfold (S : Space E n s) :
    MeasurePreserving (fun p : (G E s × G E s) × S.Γ ↦ (p.1.1, p.1.1⁻¹ * (p.2 * p.1.2)))
      ((S.quotMeasure.prod S.quotMeasure).prod .count) (S.quotMeasure.prod volume) := by sorry

omit [WeilData E] in

lemma enorm_mul_height_pow_le {y y' : G E s → ℂ} {l : ℕ} {B B' : ℝ}
    (hB : ∀ g : G E s, ‖y g‖ * S.height g ^ l ≤ B)
    (hB' : ∀ g : G E s, ‖y' g‖ * S.height g ^ l ≤ B') (C : ENNReal) (g g' : G E s) :
    ‖y' g'‖ₑ * ‖y g‖ₑ * (C * (.ofReal (S.height g' ^ l) * .ofReal (S.height g ^ l))) ≤
      C * (.ofReal B' * .ofReal B) := by sorry

open ContinuousLinearMap Continuous in

theorem inner_product_formula (h_rank : 2 * card n < card m) (a b : AutChar E)
    {f : 𝒮 (S.hom T)} (hf : IsClean f) {y y' : G E s → ℂ} (hy : y ∈ S.rapidFunctions)
    (hy' : y' ∈ S.rapidFunctions) (f' : 𝒮 (S.hom T) := f) :
    let k (g : G E s) : ℂ :=
      weilMatrixCoeff b f f' g * S.petersson y' (rightRegular ℂ (G E s) ℂ g y)
    Integrable k ∧
    T.petersson (lift (pairThetaKer S T a b) f' y') (lift (pairThetaKer S T a b) f y) =
      T.quotMeasure.real Set.univ * ∫ g : G E s, k g := by sorry

lemma weilMatrixCoeff_mul {A : Set (FinPlace E)} (b : AutChar E) {f : 𝒮 (S.hom T)}
    (hf : projOn (S.hom T) A f = f) {γ : Gf E n} (hγ : γ ∈ supportedOn n A) {g : G E s}
    (hg : g.2 ∈ localLevel n A) :
    weilMatrixCoeff b f f (γ * g) = vacuumCoeff (card m) b γ * weilMatrixCoeff b f f g := by sorry

lemma exists_integral_isotropic_frame (h_rank : 2 * card n ≤ card m) :
    ∃ x : Matrix m n (𝔸f E), (∀ (i : m) (j : n), x i j ∈ Ô E) ∧ xᴴ * x = 0 ∧
      ∃ u : n ↪ m, ∀ i : n, x (u i) = Pi.single i 1 := by sorry

end New.SiegelWeil

end InnerProductFormula

end
