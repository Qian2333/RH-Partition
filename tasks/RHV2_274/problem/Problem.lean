import New.Reduction.Lattices.Colength
import New.UpperBound.ElementaryDivisors.AveragingMap
import New.UpperBound.ElementaryDivisors.DefectCount
import New.UpperBound.ElementaryDivisors.Depth

noncomputable section

namespace New

open Matrix IsLocalRing Function Module Finset Kronecker Pointwise Submodule

lemma exists_elementary_divisors_mod_summand {O E : Type*} [CommRing O] [IsDomain O]
    [ValuationRing O] [Fintype E] [DecidableEq E] {K : Type*} [Fintype K] [DecidableEq K]
    {Q : Matrix K E O} {R : Matrix E K O} (hR : R * Q = 1) (A : Matrix K E O) :
    ∃ (U : GL K O) (t : K → O),
      (∀ j : K, t j ≠ 0 → R *ᵥ U.val.col j = 0) ∧
      Q.mulVecLin.range ⊔ A.mulVecLin.range =
        Q.mulVecLin.range ⊔ span O (Set.range fun j : K ↦ t j • U.val.col j) := by sorry

section LinearAlgebra

variable {O X I E : Type*} [CommRing O]

variable (X) in

def valuedIn (C : Submodule O (I → O)) : Submodule O (X × I → O) :=
  ⨅ x : X, C.comap (LinearMap.funLeft O O (Prod.mk x))

lemma mem_valuedIn {C : Submodule O (I → O)} {φ : X × I → O} :
    φ ∈ valuedIn X C ↔ ∀ x : X, (fun i : I ↦ φ (x, i)) ∈ C := by sorry

variable [IsDomain O] [ValuationRing O] [Fintype E] [DecidableEq E]

lemma card_add_card_le_mul_finrank [Fintype X] [Fintype I] [DecidableEq X] [DecidableEq I]
    {Q : Matrix (X × I) E O} {R : Matrix E (X × I) O} {U : GL (X × I) O} {J : Finset (X × I)}
    {S : Submodule (ResidueField O) (I → ResidueField O)} (hR : R * Q = 1)
    (h_ker : ∀ j ∈ J, R *ᵥ U.val.col j = 0)
    (hQ : ∀ (j : E) (x : X), (fun i : I ↦ residue O (Q (x, i) j)) ∈ S)
    (hU : ∀ j ∈ J, ∀ x : X, (fun i : I ↦ residue O (U.val (x, i) j)) ∈ S) :
    Fintype.card E + #J ≤ Fintype.card X * finrank (ResidueField O) S := by sorry

omit [DecidableEq E] in

lemma smul_top_le_of_le_sup_smul_top {a u w : O} {G : Submodule O (E → O)}
    (hw : w ∈ maximalIdeal O) (hu : a * w ∣ u)
    (h_le : a • (⊤ : Submodule O (E → O)) ≤ G ⊔ u • ⊤) :
    a • (⊤ : Submodule O (E → O)) ≤ G := by sorry

lemma exists_finset_card_le_smul_top_le_sup_span [Fintype X] [Fintype I] [DecidableEq X]
    [DecidableEq I] {Q B : Matrix (X × I) E O} {R A : Matrix E (X × I) O}
    {a u w : O} {C : Submodule O (I → O)} {S : Submodule (ResidueField O) (I → ResidueField O)}
    (hR : R * Q = 1) (hw : w ∈ maximalIdeal O) (hu : a * w ∣ u)
    (h_near : ∀ i j : E, u ∣ (A * B - a • (1 : Matrix E E O)) i j)
    (hQ : Q.mulVecLin.range ≤ valuedIn X C) (hB : B.mulVecLin.range ≤ valuedIn X C)
    (hS : ∀ h : I → O, u • h ∈ C → (fun i : I ↦ residue O (h i)) ∈ S) :
    ∃ s : Finset (E → O),
      Fintype.card E + #s ≤ Fintype.card X * finrank (ResidueField O) S ∧
      a • (⊤ : Submodule O (E → O)) ≤ (A * Q).mulVecLin.range ⊔ span O (s : Set (E → O)) := by sorry

lemma colengthDvd_mul_mul_of_smul_top_le (d' A d : Matrix E E O) {a : O} {s : Finset (E → O)}
    (h_le : a • (⊤ : Submodule O (E → O)) ≤ A.mulVecLin.range ⊔ span O (s : Set (E → O))) (z : O) :
    ColengthDvd ⊤ ((d' * A * d).mulVecLin.range ⊔ z • ⊤)
      (d'.det * (a ^ Fintype.card E * (d.det * z ^ #s))) := by sorry

end LinearAlgebra

section Edgewise

variable {O X H Ed I L : Type*} [CommRing O] [DecidableEq Ed]

def regroup (J : I ≃ L × H) : ((H × X) × L → O) →ₗ[O] X → I → O :=
  LinearMap.pi fun x : X ↦ LinearMap.funLeft O O fun i : I ↦ (((J i).2, x), (J i).1)

lemma regroup_apply (J : I ≃ L × H) (F : (H × X) × L → O) (x : X) (i : I) :
    regroup J F x i = F (((J i).2, x), (J i).1) := by sorry

lemma regroup_surjective (J : I ≃ L × H) :
    Surjective (regroup J : ((H × X) × L → O) → X → I → O) := by sorry

def edgewise (u : Ed → Matrix H H O) (A : Matrix L L O) :
    Matrix ((H × Ed) × L) ((H × Ed) × L) O := blockDiagonal u ⊗ₖ A

variable [Fintype H] [Fintype Ed] [Fintype L]

lemma edgewise_mul (u u' : Ed → Matrix H H O) (A A' : Matrix L L O) :
    edgewise u A * edgewise u' A' = edgewise (fun e : Ed ↦ u e * u' e) (A * A') := by sorry

lemma edgewise_mulVec (u : Ed → Matrix H H O) (A : Matrix L L O) (ψ : (H × Ed) × L → O)
    (x : H × Ed) :
    (fun l : L ↦ (edgewise u A *ᵥ ψ) (x, l)) =
      A *ᵥ ∑ h : H, u x.2 x.1 h • fun l : L ↦ ψ ((h, x.2), l) := by sorry

variable {E : Type*} [DecidableEq H] [DecidableEq L]

def pairingMap (u : Ed → GL H O) (b : L → O) (Q' : Matrix ((H × Ed) × L) E O) :
    Matrix E ((H × Ed) × L) O :=
  Q'ᵀ * edgewise (fun e : Ed ↦ (u e).val) (diagonal b)

def nearInverse (u : Ed → GL H O) (Av : Matrix L L O) (b' : L → O)
    (R' : Matrix E ((H × Ed) × L) O) : Matrix ((H × Ed) × L) E O :=
  edgewise (fun e : Ed ↦ (u e)⁻¹.val) (Av * diagonal b') * R'ᵀ

lemma pairingMap_mul_nearInverse_apply (u : Ed → GL H O) (Av : Matrix L L O) (b b' : L → O)
    (Q' : Matrix ((H × Ed) × L) E O) (R' : Matrix E ((H × Ed) × L) O) (i j : E) :
    (pairingMap u b Q' * nearInverse u Av b' R') i j =
      ∑ x : H × Ed, (fun l : L ↦ Q' (x, l) i) ⬝ᵥ (b * Av *ᵥ (b' * fun l : L ↦ R' j (x, l))) := by sorry

end Edgewise

structure EdgeCoordinates (W O : Type) [CommRing W] [IsLocalRing W] [CommRing O] (k r : ℕ)
    (X H : Type*) [Fintype H] [DecidableEq H] where

  origin : X × ParahoricCosets W k r → X

  originBasisChange : X × ParahoricCosets W k r → GL (Fin k) W

  terminusBasisChange : ParahoricCosets W k r → GL (Fin k) W

  transition : X × ParahoricCosets W k r → GL H O

  mk_terminusBasisChange_inv : ∀ b : ParahoricCosets W k r,
    QuotientGroup.mk (terminusBasisChange b)⁻¹ = b

  eq_of_origin_eq : ∀ e e' : X × ParahoricCosets W k r, origin e = origin e' →
    transposeGL (originBasisChange e) * (transposeGL (originBasisChange e'))⁻¹ ∈ parahoric W
      (twoBlock k r) →
      e = e'

namespace FrobeniusCycle

open MvPolynomial Ideal

section ValuationRing

variable {N k n : ℕ} {W O : Type} [NeZero N] [CommRing W] [IsLocalRing W] [CommRing O]
  [IsDomain O] [ValuationRing O] [CharZero O] (T : FrobeniusCycle N W O)

section Sizes

omit [IsDomain O] [ValuationRing O] [CharZero O]

structure IsLargeDegree (k n r : ℕ) (θ : ℝ) : Prop where

  block_pos : 0 < r

  two_mul_block_le : 2 * r ≤ k

  proportion_pos : 0 < θ

  proportion_le_one : θ ≤ 1

  degree_pow_le : n ^ 4 ≤ T.q

  le_degree : (N * k * Real.log T.q / θ) ^ 5 * T.P ^ (3 * r) ≤ n

lemma card_isEven_add_self : #{s : ZMod N | T.isEven s} + #{s : ZMod N | T.isEven s} = N := by sorry

include T in

lemma two_le_card_letters : 2 ≤ N := by sorry

def congruencePrecision (k : ℕ) : ℕ := 5 * (N * T.multinomialExponent k)

lemma two_le_mul_multinomialExponent (hk : 2 ≤ k) : 2 ≤ N * T.multinomialExponent k := by sorry

omit [NeZero N] in

lemma multinomialExponent_le_mul_log (k : ℕ) :
    (T.multinomialExponent k : ℝ) ≤ 3 / 2 * k ^ 2 * Real.log T.q := by sorry

omit [NeZero N] in
lemma congruencePrecision_le_mul_log (k : ℕ) :
    (T.congruencePrecision k : ℝ) ≤ 15 / 2 * k ^ 2 * N * Real.log T.q := by sorry

namespace IsLargeDegree

variable {T : FrobeniusCycle N W O} {r : ℕ} {θ : ℝ}

omit [NeZero N] in

lemma two_le_rank (h_large : T.IsLargeDegree k n r θ) : 2 ≤ k := by sorry

lemma four_le_mul (h_large : T.IsLargeDegree k n r θ) : 4 ≤ N * k := by sorry

omit [NeZero N] in

lemma mul_log_le_div (h_large : T.IsLargeDegree k n r θ) :
    N * k * Real.log T.q ≤ N * k * Real.log T.q / θ := by sorry

lemma mul_pow_le_degree (h_large : T.IsLargeDegree k n r θ) : (N * k) ^ 5 ≤ n := by sorry

lemma twenty_seven_le_log_q (h_large : T.IsLargeDegree k n r θ) : 27 ≤ Real.log T.q := by sorry

lemma mul_degree_add_lt_P_pow (h_large : T.IsLargeDegree k n r θ) {ℓ : ℕ} (hℓ : ℓ + ℓ = N) :
    N * k * (ℓ + 2) * n + n + k < T.P ^ ℓ := by sorry

lemma one_lt_degree (h_large : T.IsLargeDegree k n r θ) : 1 < n := by sorry

lemma degree_lt_q (h_large : T.IsLargeDegree k n r θ) : n < T.q := by sorry

omit [NeZero N] in

lemma mul_log_pow_mul_le (h_large : T.IsLargeDegree k n r θ) :
    (N * k * Real.log T.q) ^ 5 * T.P ^ (3 * r) ≤ θ * n := by sorry

lemma multinomialExponent_mul_le_degree (h_large : T.IsLargeDegree k n r θ) :
    (T.multinomialExponent k : ℝ) * T.P ^ (2 * r) ≤ n := by sorry

lemma mul_multinomialExponent_le_divisorConstant (h_large : T.IsLargeDegree k n r θ) :
    (N * T.multinomialExponent k : ℝ) ≤ T.divisorConstant k n r := by sorry

lemma mul_defectThreshold_le_mul_degree (h_large : T.IsLargeDegree k n r θ) :
    8 * N * k * defectThreshold k (T.congruencePrecision k) * T.P ^ (2 * r) ≤ θ * n := by sorry

end IsLargeDegree

end Sizes

structure IsEdgeCondition {N k n : ℕ} {W O : Type} [NeZero N] [CommRing W] [IsLocalRing W]
    [CommRing O] [IsDomain O] [ValuationRing O] (T : FrobeniusCycle N W O) (r c : ℕ) (θ : ℝ)
    (b : Exponents N k n → O)
    (C : Submodule O (Exponents N k n → O))
    (S : Submodule (ResidueField O) (Exponents N k n → ResidueField O))
    (Av : Matrix (Exponents N k n) (Exponents N k n) O) : Prop where

  allEdgesForms_le : T.allEdgesForms k n r ≤ C

  pow_smul_mem : ∀ h : Exponents N k n → O, T.sqrtPrime ^ c • h ∈ C

  average_mem : ∀ h : Exponents N k n → O, Av *ᵥ h ∈ C

  pow_dvd_pairing_average : ∀ h : Exponents N k n → O, ∀ h' ∈ T.allEdgesForms k n r,
    T.sqrtPrime ^ c ∣ h' ⬝ᵥ (b * Av *ᵥ h) - (T.p : O) ^ (N * T.multinomialExponent k) * h' ⬝ᵥ
      (b * h)

  residue_mem : ∀ h : Exponents N k n → O,
    T.sqrtPrime ^ (c - 1) • h ∈ C → (fun β : Exponents N k n ↦ residue O (h β)) ∈ S

  index_mul_finrank_le : ((parahoric W (twoBlock k r)).index * finrank (ResidueField O) S : ℝ) ≤
    (1 + θ) * Fintype.card (Exponents N k n)

omit [ValuationRing O] in

lemma mem_translatesIn_of_pow_smul_mem {τ : Fin k → ℕ} {B : Set (Exponents N k n)} {c : ℕ}
    (hc : 0 < c) {J : Ideal O} (hw : T.sqrtPrime ∈ J) {h : Exponents N k n → O}
    (h_mem : T.sqrtPrime ^ (c - 1) • h ∈ T.translatesIn n τ (span {T.sqrtPrime ^ c}) B) :
    h ∈ T.translatesIn n τ J B := by sorry

omit [IsDomain O] [ValuationRing O] [CharZero O] [NeZero N] in

lemma sqrtPrime_mem_maximalIdeal [IsLocalRing O] (hp : ¬IsUnit (T.p : O)) :
    T.sqrtPrime ∈ maximalIdeal O := by sorry

omit [IsDomain O] [ValuationRing O] [CharZero O] [NeZero N] in

lemma charP_residueField [IsLocalRing O] (hp : ¬IsUnit (T.p : O)) :
    CharP (ResidueField O) (T.map (residue O)).p := by sorry

theorem exists_isEdgeCondition (hp : ¬IsUnit (T.p : O)) {r : ℕ} {θ : ℝ}
    (h_large : T.IsLargeDegree k n r θ) {b b' : Exponents N k n → O} (hb : T.IsEdgePairing b b') :
    ∃ (C : Submodule O (Exponents N k n → O))
      (S : Submodule (ResidueField O) (Exponents N k n → ResidueField O))
      (Av : Matrix (Exponents N k n) (Exponents N k n) O),
      T.IsEdgeCondition r (T.congruencePrecision k) θ b C S Av := by sorry

section Operator

variable {r : ℕ} {X H I : Type*} [Fintype (ParahoricCosets W k r)] [Fintype H] [DecidableEq H]
  [Fintype I]

omit [IsDomain O] [ValuationRing O] [CharZero O]

abbrev depthPower (k n r : ℕ) : Matrix (Exponents N k n) (Exponents N k n) O :=
  diagonal fun β : Exponents N k n ↦ (T.p : O) ^ T.depth k n r β

def edgeHeckeOperator (n : ℕ) (J : I ≃ Exponents N k n × H) (𝓔 : EdgeCoordinates W O k r X H) :
    End O (X → I → O) :=
  LinearMap.pi fun x : X ↦ ∑ b : ParahoricCosets W k r,
    (((T.letterRep n (𝓔.originBasisChange (x, b)) * T.depthPower k n r *
        T.letterRep n (𝓔.terminusBasisChange b))ᵀ ⊗ₖ
      (𝓔.transition (x, b)).val).submatrix J J).mulVecLin ∘ₗ LinearMap.proj (𝓔.origin (x, b))

lemma edgeHeckeOperator_apply (n : ℕ) (J : I ≃ Exponents N k n × H)
    (𝓔 : EdgeCoordinates W O k r X H) (F : X → I → O) :
    T.edgeHeckeOperator n J 𝓔 F = fun (x : X) (i : I) ↦ ∑ b : ParahoricCosets W k r, ∑ j : I,
      𝓔.transition (x, b) (J i).2 (J j).2 *
        (T.letterRep n (𝓔.originBasisChange (x, b)) * T.depthPower k n r *
          T.letterRep n (𝓔.terminusBasisChange b)) (J j).1 (J i).1 * F (𝓔.origin (x, b)) j := by sorry

variable {T} in
omit [Fintype (ParahoricCosets W k r)] in

lemma IsEdgePairing.transpose_mul_diagonal_mul {b b' : Exponents N k n → O}
    (hb : T.IsEdgePairing b b') (g γ : GL (Fin k) W) :
    (T.depthScaling k n r * T.letterRep n γ)ᵀ * diagonal b *
        (T.depthScaling k n r * T.letterRep n (transposeGL g)) =
      (T.letterRep n g * T.depthPower k n r * T.letterRep n γ)ᵀ * diagonal b := by sorry

variable {T} in

lemma IsEdgePairing.edgeHeckeOperator_regroup [Fintype X] [DecidableEq X]
    [DecidableEq (ParahoricCosets W k r)] {b b' : Exponents N k n → O} (hb : T.IsEdgePairing b b')
    (J : I ≃ Exponents N k n × H) (𝓔 : EdgeCoordinates W O k r X H)
    (F : (H × X) × Exponents N k n → O) :
    T.edgeHeckeOperator n J 𝓔 (regroup J fun y : (H × X) × Exponents N k n ↦ b y.2 * F y) =
      regroup J
        ((pairingMap 𝓔.transition b (T.edgeRestriction n r (Prod.map id Prod.fst)
            (𝓔.terminusBasisChange ∘ Prod.snd ∘ Prod.snd)) *
          T.edgeRestriction n r (Prod.map id 𝓔.origin)
            fun e : H × X × ParahoricCosets W k r ↦
              transposeGL (𝓔.originBasisChange e.2)) *ᵥ F) := by sorry

end Operator

omit [IsDomain O] [ValuationRing O] [CharZero O] [NeZero N] in

lemma divisorConstant_nonneg (k n r : ℕ) : 0 ≤ T.divisorConstant k n r := by sorry

variable {T} in

lemma IsLargeDegree.exists_basis_det_dvd {r : ℕ} {θ : ℝ} (h_large : T.IsLargeDegree k n r θ)
    (hp : ¬IsUnit (T.p : O)) {X E : Type*} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
    {src : E → X} {g : E → GL (Fin k) W}
    (h_surj : Surjective fun e : E ↦ ((src e, ↑(g e)⁻¹) : X × ParahoricCosets W k r)) :
    ∃ (Q : Matrix (E × Exponents N k n) (X × Exponents N k n) O)
      (R : Matrix (X × Exponents N k n) (E × Exponents N k n) O)
      (d : Matrix (X × Exponents N k n) (X × Exponents N k n) O),
      Q.mulVecLin.range = T.originFunctions n r src g ∧
      R * Q = 1 ∧
      Q * d = T.edgeRestriction n r src g ∧
      d.det ∣ T.sqrtPrime ^ (Fintype.card X * ⌊T.divisorConstant k n r * Fintype.card
        (Exponents N k n)⌋₊) := by sorry

omit [IsDomain O] [ValuationRing O] [CharZero O] in
variable {T} in

lemma IsEdgePairing.pairingMap_mul_nearInverse_one {H Ed ι : Type*} [Fintype H] [DecidableEq H]
    [Fintype Ed] [DecidableEq Ed] [DecidableEq ι] {b b' : Exponents N k n → O}
    (hb : T.IsEdgePairing b b') (u : Ed → GL H O) {Q' : Matrix ((H × Ed) × Exponents N k n) ι O}
    {R' : Matrix ι ((H × Ed) × Exponents N k n) O} (hR' : R' * Q' = 1) :
    pairingMap u b Q' * nearInverse u 1 b' R' =
      (T.p : O) ^ (N * T.multinomialExponent k) • (1 : Matrix ι ι O) := by sorry

lemma IsEdgeCondition.pow_dvd_mul_sub_smul_one {N k n : ℕ} {W O : Type} [NeZero N] [CommRing W]
    [IsLocalRing W] [CommRing O] [IsDomain O] [ValuationRing O] {T : FrobeniusCycle N W O}
    {H Ed ι : Type*} [Fintype H] [DecidableEq H]
    [Fintype Ed] [DecidableEq Ed] [Fintype ι] [DecidableEq ι] {r c : ℕ} {θ : ℝ}
    {b b' : Exponents N k n → O} {C : Submodule O (Exponents N k n → O)}
    {S : Submodule (ResidueField O) (Exponents N k n → ResidueField O)}
    {Av : Matrix (Exponents N k n) (Exponents N k n) O} (hC : T.IsEdgeCondition r c θ b C S Av)
    (hb : T.IsEdgePairing b b') (u : Ed → GL H O) {Q' : Matrix ((H × Ed) × Exponents N k n) ι O}
    {R' : Matrix ι ((H × Ed) × Exponents N k n) O} (hR' : R' * Q' = 1)
    (hQ' : Q'.mulVecLin.range ≤ valuedIn (H × Ed) (T.allEdgesForms k n r)) (i j : ι) :
    T.sqrtPrime ^ c ∣ (pairingMap u b Q' * nearInverse u Av b' R' -
      (T.p : O) ^ (2 * (N * T.multinomialExponent k)) • (1 : Matrix ι ι O)) i j := by sorry

end ValuationRing

lemma IsEdgeCondition.exists_finset_smul_top_le_range_sup_span {N k n : ℕ} {W O : Type} [NeZero N]
    [CommRing W] [IsLocalRing W] [CommRing O] [IsDomain O] [ValuationRing O] [CharZero O]
    {T : FrobeniusCycle N W O} (hp : ¬IsUnit (T.p : O)) {r : ℕ} {θ : ℝ}
    (hk : 2 ≤ k) {b b' : Exponents N k n → O} {C : Submodule O (Exponents N k n → O)}
    {S : Submodule (ResidueField O) (Exponents N k n → ResidueField O)}
    {Av : Matrix (Exponents N k n) (Exponents N k n) O}
    (hC : T.IsEdgeCondition r (T.congruencePrecision k) θ b C S Av) (hb : T.IsEdgePairing b b')
    {V H Ed : Type*} [Fintype V] [DecidableEq V] [Fintype H] [DecidableEq H] [Fintype Ed]
    [DecidableEq Ed] (u : Ed → GL H O)
    {Q Q' : Matrix ((H × Ed) × Exponents N k n) (V × Exponents N k n) O}
    {R R' : Matrix (V × Exponents N k n) ((H × Ed) × Exponents N k n) O}
    (hR : R * Q = 1) (hR' : R' * Q' = 1)
    (hQ : Q.mulVecLin.range ≤ valuedIn (H × Ed) (T.allEdgesForms k n r))
    (hQ' : Q'.mulVecLin.range ≤ valuedIn (H × Ed) (T.allEdgesForms k n r))
    (h_card : Fintype.card (H × Ed) = Fintype.card V * (parahoric W (twoBlock k r)).index) :
    ∃ s : Finset (V × Exponents N k n → O),
      (#s : ℝ) ≤ θ * (Fintype.card V * Fintype.card (Exponents N k n)) ∧
      (T.p : O) ^ (2 * (N * T.multinomialExponent k)) •
          (⊤ : Submodule O (V × Exponents N k n → O)) ≤
        (pairingMap u b Q' * Q).mulVecLin.range ⊔ span O (s : Set (V × Exponents N k n → O)) := by sorry

lemma exists_colengthDvd_range_pairingMap_mul_edgeRestriction {N k n : ℕ} {W O : Type} [NeZero N]
    [CommRing W] [IsLocalRing W] [CommRing O] [IsDomain O] [ValuationRing O] [CharZero O]
    (T : FrobeniusCycle N W O) (hp : ¬IsUnit (T.p : O)) {r : ℕ} {θ : ℝ}
    (h_large : T.IsLargeDegree k n r θ) {b b' : Exponents N k n → O} (hb : T.IsEdgePairing b b')
    {V H Ed : Type*} [Fintype V] [DecidableEq V] [Fintype H] [DecidableEq H] [Fintype Ed]
    [DecidableEq Ed] {src src' : H × Ed → V} {g g' : H × Ed → GL (Fin k) W} (u : Ed → GL H O)
    (h_origin : Surjective fun e : H × Ed ↦ ((src e, ↑(g e)⁻¹) : V × ParahoricCosets W k r))
    (h_dual : Surjective fun e : H × Ed ↦ ((src' e, ↑(g' e)⁻¹) : V × ParahoricCosets W k r))
    (h_card : Fintype.card (H × Ed) = Fintype.card V * (parahoric W (twoBlock k r)).index) (m : ℕ) :
    ∃ l : ℕ,
      l ≤ (3 * T.divisorConstant k n r + θ * m) *
        (Fintype.card V * Fintype.card (Exponents N k n)) ∧
      ColengthDvd ⊤
        ((pairingMap u b (T.edgeRestriction n r src' g') *
          T.edgeRestriction n r src g).mulVecLin.range ⊔ (T.p : O) ^ m • ⊤) ((T.p : O) ^ l) := by sorry

lemma _root_.New.EdgeCoordinates.surjective_origin_originBasisChange {k : ℕ} {W O : Type}
    [CommRing W]
    [IsLocalRing W] [CommRing O] {r : ℕ} {X H : Type*} [Finite X] [Fintype H] [DecidableEq H]
    [Finite (ParahoricCosets W k r)] (𝓔 : EdgeCoordinates W O k r X H) :
    Surjective fun e : X × ParahoricCosets W k r ↦
      ((𝓔.origin e, ↑(transposeGL (𝓔.originBasisChange e))⁻¹) : X × ParahoricCosets W k r) := by sorry

theorem elementary_divisors {N k n : ℕ} {W O : Type} [NeZero N] [CommRing W] [IsLocalRing W]
    [CommRing O] [IsDomain O] [ValuationRing O] [CharZero O] (T : FrobeniusCycle N W O)
    {X : Type*} [Fintype X] (hp : ¬IsUnit (T.p : O)) {r : ℕ} {θ : ℝ}
    (h_large : T.IsLargeDegree k n r θ) {H : Type*} {I M : Type} [Fintype H] [DecidableEq H]
    [Fintype (ParahoricCosets W k r)] [Fintype I] [AddCommGroup M] [Module O M]
    (J : I ≃ Exponents N k n × H) (𝓔 : EdgeCoordinates W O k r X H) (f : (X → I → O) →ₗ[O] M)
    {Y : End O M} (hY : Y ∘ₗ f = f ∘ₗ T.edgeHeckeOperator n J 𝓔) (m : ℕ) :
    IsOntoUpToColength (T.p : O) f.range m Y
      ((3 * T.divisorConstant k n r + θ * m) * (Nat.card X * Nat.card I)) := by sorry

theorem elementary_divisors_length {N k n : ℕ} {W : Type} [NeZero N] [CommRing W] [IsLocalRing W]
    {X : Type*} [Fintype X] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [CharZero O] (T : FrobeniusCycle N W O) (hp : ¬IsUnit (T.p : O)) {r : ℕ} {θ : ℝ}
    (h_large : T.IsLargeDegree k n r θ) {H : Type*} {I M : Type} [Fintype H] [DecidableEq H]
    [Fintype (ParahoricCosets W k r)] [Fintype I] [AddCommGroup M] [Module O M]
    (J : I ≃ Exponents N k n × H) (𝓔 : EdgeCoordinates W O k r X H) (f : (X → I → O) →ₗ[O] M)
    {Y : End O M} (hY : Y ∘ₗ f = f ∘ₗ T.edgeHeckeOperator n J 𝓔) (m : ℕ) :
    f.range.map Y ≤ f.range ∧
    ∃ l : ℕ, l ≤ (3 * T.divisorConstant k n r + θ * m) * (Nat.card X * Nat.card I) ∧
      relLength f.range (f.range.map Y ⊔ (T.p : O) ^ m • f.range) ≤
        l * length O (O ⧸ span {(T.p : O)}) := by sorry

end FrobeniusCycle

end New

end
