import New.Spanning.Frames.BesselVector

noncomputable section

open MeasureTheory Measure Function

lemma New.integral_comp_quotientMk {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.IsMulLeftInvariant] {J : Subgroup G} (hJ : IsOpen (J : Set G)) (_h_fin : μ J ≠ ⊤)
    (f : G ⧸ J → ℂ) : ∫ y : G, f y ∂μ = μ.real J • ∑' q : G ⧸ J, f q := by sorry

lemma New.inv_mul_out_coe_mem {G : Type*} [Group G] (J : Subgroup G) (y : G) :
    y⁻¹ * (y : G ⧸ J).out ∈ J := by sorry

namespace New.Floors

open IntegralPlace PlaceData

variable {A ι : Type} {𝔰 : Shape} [SemilocalField A] [StarRing A] [P : IntegralPlace A] [Fintype ι]
  [DecidableEq ι] {m : ℕ} {T : 𝔰.Form A} [IsHermitianUnit T.splitGram] (F : PlaceData ι T (m + 1))

abbrev PlaceData.UnipotentCosets : Type := T.besselU ⧸ F.congruenceSubgroup.subgroupOf T.besselU

open scoped Classical in

def PlaceData.kloostermanSum (x s : T.G) : ℂ :=
  ∑' w : F.UnipotentCosets × F.UnipotentCosets,
    if s⁻¹ * ((w.1.out : T.G)⁻¹ * x * (w.2.out : T.G)) ∈ F.congruenceSubgroup then
      extendedBesselChar F.levelUnit (w.1.out : T.G) * star
        (extendedBesselChar F.levelUnit (w.2.out : T.G))
    else 0

variable {F}

lemma PlaceData.inv_mul_out_mem (u : T.besselU) :
    (u : T.G)⁻¹ * ((u : F.UnipotentCosets).out : T.G) ∈ F.congruenceSubgroup := by sorry

lemma PlaceData.unipotentCosets_eq_of_inv_mul_mem {w w' : F.UnipotentCosets}
    (h_mem : (w.out : T.G)⁻¹ * (w'.out : T.G) ∈ F.congruenceSubgroup) : w = w' := by sorry

lemma PlaceData.exists_out_inv_mul_mem {y : T.G}
    (hy : ∃ u ∈ T.besselU, u⁻¹ * y ∈ F.congruenceSubgroup) :
    ∃ w : F.UnipotentCosets, (w.out : T.G)⁻¹ * y ∈ F.congruenceSubgroup := by sorry

lemma PlaceData.inv_mul_mem_congruenceSubgroup_iff {s z : T.G}
    (hs : s ∈ unitaryLevel P.integers 1 T.splitGram) :
    s⁻¹ * z ∈ F.congruenceSubgroup ↔ z * s⁻¹ ∈ F.congruenceSubgroup := by sorry

lemma PlaceData.mem_unitaryLevel_one_of_inv_mul_mul_inv_mem {s a b : T.G}
    (ha : a ∈ unitaryLevel P.integers 1 T.splitGram)
    (hb : b ∈ unitaryLevel P.integers 1 T.splitGram)
    (hab : s⁻¹ * a * b⁻¹ ∈ F.congruenceSubgroup) : s ∈ unitaryLevel P.integers 1 T.splitGram := by sorry

omit [IsHermitianUnit T.splitGram] in

lemma IntegralPlace.extendedBesselChar_eq_of_inv_mul_mem {g : Aˣ} {y z : T.G}
    (hyz : y⁻¹ * z ∈ unitaryLevel P.integers g T.splitGram) :
      extendedBesselChar g z = extendedBesselChar g y := by sorry

lemma PlaceData.tsum_extendedBesselChar_mul_star_extendedBesselChar {F : PlaceData ι T (m + 1)}
    (x : T.G) {s : T.G} (hs : s ∈ unitaryLevel P.integers 1 T.splitGram) :
    ∑' q : T.G ⧸ F.congruenceSubgroup, extendedBesselChar F.levelUnit (q.out * s⁻¹) * star
      (extendedBesselChar F.levelUnit (x⁻¹ * q.out)) =
      F.kloostermanSum x s := by sorry

theorem IntegralPlace.IsLargeLatticeData.besselOrbitalIntegral_besselVector_apply
    [hF : P.IsLargeLatticeData F] (Z : F.IntermediateGroup) (x : T.G) {s : T.G} {a b : Z.Cosets}
    (hab : s⁻¹ * (a.out : T.G) * (b.out : T.G)⁻¹ ∈ F.congruenceSubgroup) :
    besselOrbitalIntegral F.groupMeasure Z.besselVector x (a, b) =
      F.groupMeasure.real F.congruenceSubgroup • F.kloostermanSum x s := by sorry

end New.Floors

end
