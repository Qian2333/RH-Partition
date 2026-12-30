import New.Spanning.Frames.Densities
import New.Spanning.Frames.StandardLevel

noncomputable section

namespace New.Floors

open Matrix MeasureTheory Measure ENNReal Fintype FloorGroups InnerProductSpace Subgroup
  IntegralPlace Place Set PlaceData Size SemilocalField QuotientGroup Finset

variable {A ι : Type} {𝔰 : Shape} [SemilocalField A] [StarRing A] [P : IntegralPlace A]
  [Fintype ι] [DecidableEq ι] {m : ℕ} {T : 𝔰.Form A}

section Phase

open scoped Classical in

def IntegralPlace.extendedBesselChar (g : Aˣ) (z : T.G) : ℂ :=
  if h : ∃ u ∈ T.besselU, u⁻¹ * z ∈ unitaryLevel integers g T.splitGram then
    P.ψ (g⁻¹.val * simpleRootSum h.choose)
  else
    0

theorem IntegralPlace.extendedBesselChar_eq_zero {y : T.G} {g : Aˣ}
    (hy : ¬∃ u ∈ T.besselU, u⁻¹ * y ∈ unitaryLevel integers g T.splitGram) :
      extendedBesselChar g y = 0 := by sorry

theorem IntegralPlace.exists_besselU_of_extendedBesselChar_ne_zero {y : T.G} {g : Aˣ}
    (hy : extendedBesselChar g y ≠ 0) :
    ∃ u ∈ T.besselU, u⁻¹ * y ∈ unitaryLevel integers g T.splitGram := by sorry

theorem IntegralPlace.norm_extendedBesselChar_le_one {y : T.G} {g : Aˣ} :
    ‖extendedBesselChar g y‖ ≤ 1 := by sorry

lemma IntegralPlace.extendedBesselChar_eq {y u : T.G} {g : Aˣ} (hu : u ∈ T.besselU)
    (huy : u⁻¹ * y ∈ unitaryLevel integers g T.splitGram) :
    extendedBesselChar g y = P.ψ (g⁻¹.val * simpleRootSum u) := by sorry

theorem IntegralPlace.extendedBesselChar_besselS_mul {x y u : T.G} {g : Aˣ} (hx : x ∈ T.besselS)
    (hu : u ∈ T.besselU) (hux : u⁻¹ * x ∈ unitaryLevel integers g T.splitGram) :
    extendedBesselChar g (x * y) = P.ψ (g⁻¹.val * simpleRootSum u) * extendedBesselChar g y := by sorry

theorem IntegralPlace.extendedBesselChar_mul_of_mem_unitaryLevel {y k : T.G} {g : Aˣ}
    (hk : k ∈ unitaryLevel integers g T.splitGram) :
      extendedBesselChar g (y * k) = extendedBesselChar g y := by sorry

theorem IntegralPlace.extendedBesselChar_besselU_mul {y u : T.G} {g : Aˣ} (hu : u ∈ T.besselU) :
    extendedBesselChar g (u * y) = P.ψ (g⁻¹.val * simpleRootSum u) * extendedBesselChar g y := by sorry

@[fun_prop]
theorem IntegralPlace.continuous_extendedBesselChar {g : Aˣ} :
    Continuous (extendedBesselChar (T := T) g) := by sorry

theorem IntegralPlace.unitaryLevel_le_unitaryLevel_one {g : Aˣ} :
    unitaryLevel integers g T.splitGram ≤ unitaryLevel integers 1 T.splitGram := by sorry

end Phase

variable [IsHermitianUnit T.splitGram]

abbrev PlaceData.IntermediateGroup (F : PlaceData ι T (m + 1)) : Type :=
  ↥(Set.Icc F.congruenceSubgroup (unitaryLevel integers 1 T.splitGram))

abbrev PlaceData.unipotentMass (F : PlaceData ι T (m + 1)) : ℝ≥0∞ :=
  ∏ l ∈ Finset.range 𝔰.ϱ, F.floorModulus l

def PlaceData.massIntegral (F : PlaceData ι T (m + 1)) (Z : Subgroup T.G) : ℝ≥0∞ :=
  ∫⁻ x : T.G, ‖∫ y : T.G in Z, extendedBesselChar F.levelUnit (y * x * y⁻¹) ∂F.groupMeasure‖ₑ ^ 2
    ∂F.groupMeasure

variable {F : PlaceData ι T (m + 1)} {x y : T.G} (Z : F.IntermediateGroup)

theorem PlaceData.IntermediateGroup.le_unitaryLevel_one (Z : F.IntermediateGroup) :
    Z.val ≤ unitaryLevel integers 1 T.splitGram := by sorry

def PlaceData.IntermediateGroup.Cosets (Z : F.IntermediateGroup) : Type :=
  Quotient (rightRel (F.congruenceSubgroup.subgroupOf Z))

instance : Fintype Z.Cosets :=

  letI : Fintype (Z ⧸ F.congruenceSubgroup.subgroupOf Z) :=
    fintypeOfIndexNeZero fun h_zero ↦
      unitaryLevel_open_compact.2.relIndex_ne_zero unitaryLevel_open_compact.1
        (relIndex_eq_zero_of_le_right Z.le_unitaryLevel_one h_zero)
  fintypeQuotientRightRel

def PlaceData.IntermediateGroup.massRatio (Z : F.IntermediateGroup) : ℝ≥0∞ :=
  F.groupMeasure Z * F.groupMeasure F.congruenceSubgroup / F.unipotentMass ^ 2

def PlaceData.IntermediateGroup.besselVector (y : T.G) : EuclideanSpace ℂ Z.Cosets :=
  WithLp.toLp 2 fun c ↦ extendedBesselChar F.levelUnit (y * c.out.val⁻¹)

@[simp]
lemma PlaceData.unipotentMass_ne_zero_and_ne_top : F.unipotentMass ≠ 0 ∧ F.unipotentMass ≠ ∞ := by sorry

theorem PlaceData.exists_mem_congruenceSubgroup_of_inner_ne_zero (Z : F.IntermediateGroup)
    (h_inner : ⟪Z.besselVector x, Z.besselVector y⟫_ℂ ≠ 0) :
    ∃ u ∈ T.besselU, ∃ v ∈ T.besselU,
      u * x ∈ unitaryLevel integers 1 T.splitGram ∧ (u * x)⁻¹ * (v * y) ∈ F.congruenceSubgroup := by sorry

theorem PlaceData.IntermediateGroup.isOpen : Z.val.IsOpen := by sorry

seal Finset.sum in

theorem PlaceData.IntermediateGroup.exists_forall_mul_inv_mem_congruenceSubgroup_iff_eq
    (Z : F.IntermediateGroup) (hy : y ∈ Z.val) :
    ∃ d : Z.Cosets, ∀ c : Z.Cosets, y * c.out.val⁻¹ ∈ F.congruenceSubgroup ↔ c = d := by sorry

theorem IntegralPlace.inv_modulus_eq_sqrt_genIndex_sq (u : Aˣ) :
    (P.modulus u)⁻¹ = (ENNReal.ofReal √(genIndex u.val)) ^ 2 := by sorry

theorem IntegralPlace.exists_unit_leadingCoord_iff_mem_integers {n κ : Type} [Fintype n] [Fintype κ]
    [DecidableEq n] [DecidableEq κ] {X : Matrix n κ A} (hX : HasLeftInv X) (wt : κ → ℕ) (i : κ)
    (hi : ∀ l : κ, wt l = wt i → l = i) :
    ∃ c : Aˣ, ∀ t : A,
      (∃ v : κ → A, X *ᵥ v ∈ intVectors P.integers n ∧ (∀ l : κ, wt i < wt l → v l = 0) ∧ v i = t) ↔
        c⁻¹.val * t ∈ P.integers := by sorry

namespace IntegralPlace.IsLargeLatticeData

variable [h : IsLargeLatticeData F]

theorem box_eq : F.boxSet = unitaryLevel integers 1 T.splitGram := by sorry

theorem groupMeasure_ne_top {S : Subgroup (U T.splitGram)}
    (hS : S ≤ unitaryLevel integers 1 T.splitGram) :
    F.groupMeasure S ≠ ∞ := by sorry

theorem massRatio_ne_zero_and_ne_top : Z.massRatio ≠ 0 ∧ Z.massRatio ≠ ∞ := by sorry

theorem setLIntegral_congruenceSubgroup_integral_sq :
    ∫⁻ x : T.G in F.congruenceSubgroup,
        ‖∫ y : T.G in Z, extendedBesselChar F.levelUnit (y * x * y⁻¹) ∂F.groupMeasure‖ₑ ^ 2
          ∂F.groupMeasure =
      F.groupMeasure Z ^ 2 * F.groupMeasure F.congruenceSubgroup := by sorry

theorem isCut_besselVector : F.IsCut Z.besselVector := by sorry

theorem leadingMinor_mem_of_besselOrbitalIntegral_ne_zero (Z : F.IntermediateGroup) {γ : T.G}
    (hγ : besselOrbitalIntegral F.groupMeasure Z.besselVector γ ≠ 0) (j : Fin (𝔰.n + 1)) :
    leadingMinor (T.frameGram γ.val.val) j ∈ P.integers := by sorry

theorem unipotentMass_mul_inner_besselVector (y x : T.G) :
    F.unipotentMass.toReal * ⟪Z.besselVector y, Z.besselVector (y * x)⟫_ℂ =
      ∫ u : T.G, Set.indicator Z (fun z : T.G ↦ extendedBesselChar F.levelUnit (z * x * z⁻¹))
        (u * y)
        ∂ascConv heisenbergMeasure (𝔰.ϱ + 2) := by sorry

theorem card_cosets_mul_groupMeasure :
    card Z.Cosets * F.groupMeasure F.congruenceSubgroup = F.groupMeasure Z := by sorry

theorem ascConv_setOf_mul_mem_le_one (y : T.G) :
    ascConv heisenbergMeasure (𝔰.ϱ + 2) {u : T.G | u * y ∈ Z.val} ≤ 1 := by sorry

theorem enorm_sq_besselVector_mul_unipotentMass (y : T.G) :
    ‖Z.besselVector y‖ₑ ^ 2 * F.unipotentMass =
      ascConv heisenbergMeasure (𝔰.ϱ + 2) {u : T.G | u * y ∈ Z.val} := by sorry

theorem enorm_sq_besselVector_mul_le_one (y : T.G) :
    ‖Z.besselVector y‖ₑ ^ 2 * F.unipotentMass ≤ 1 := by sorry

theorem lintegral_enorm_sq_besselVector :
    F.unipotentMass * ∫⁻ y : T.G, ‖Z.besselVector y‖ₑ ^ 2 ∂F.quotientMeasureFrom 0 =
      F.groupMeasure Z := by sorry

theorem lintegral_inner_besselVector_sq_mul_le (x : T.G) :
    (∫⁻ y : T.G, ‖⟪Z.besselVector x, Z.besselVector y⟫_ℂ‖ₑ ^ 2 ∂F.quotientMeasureFrom 0) *
        F.unipotentMass * F.unipotentMass ≤
      ‖Z.besselVector x‖ₑ ^ 2 * F.groupMeasure F.congruenceSubgroup := by sorry

theorem pairingNormSq_mul_le_massRatio :
    F.pairingNormSq Z.besselVector * F.unipotentMass ≤ Z.massRatio := by sorry

theorem enorm_integral_extendedBesselChar_eq_enorm_mul :
    ‖∫ y : T.G in Z, extendedBesselChar F.levelUnit (y * x * y⁻¹) ∂F.groupMeasure‖ₑ =
      ‖F.partialCorrelation 0 (frameCorrelation Z.besselVector 1) 1 x‖ₑ * F.unipotentMass := by sorry

end IntegralPlace.IsLargeLatticeData

end New.Floors

end
