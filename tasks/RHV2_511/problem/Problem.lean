import New.Spanning.RemainingTerms.BorderedDeterminant
import New.Spanning.RemainingTerms.Discriminants
import New.Spanning.RemainingTerms.OrbitSize

noncomputable section

namespace New.Filling

open NumberField Matrix Module Pointwise

variable {E : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E] {𝔰 : Shape} (S : Filling E 𝔰)
  (j : Fin (𝔰.ϱ + 2)) (c c' : S.Classes) (γ γ' : S.G E)

def classLatticeX₀ : Submodule (Ô E) (𝔰.κ → 𝔸f E) := preimageLattice (Ô E) (S.classCoordX₀ c)

def termLattice : Submodule (Ô E) (𝔰.κ → 𝔸f E) :=
  S.classLatticeX₀ c ⊓
    (S.ideleM • colLattice (Ô E)
        (isotropicRows ((S.latticeMiddle (𝔸f E)).frameGram (S.translateByClassReps c c' γ)))ᴴ).comap
      (((frameMiddle (S.translateByClassReps c c' γ).1.1)ᴴ * S.latticeMiddle (𝔸f E) *
        S.classCoordX₀ c).mulVecLin.restrictScalars (Ô E))

def commonPart : Submodule (Ô E) (𝔰.κ → 𝔸f E) :=
  saturatedLattice (S.gram_classCoordX₀ c) (commonLink γ γ') ⊓ S.termLattice c c' γ

def pairLattice : Submodule (Ô E) (𝔰.κ → 𝔸f E) :=
  saturatedLattice (S.gram_classCoordX₀ c) (commonLink γ γ') ⊓
    (S.termLattice c c' γ ⊓ S.termLattice c c' γ')

def pairDiscriminant : ℝ := discriminant (finrank E (commonLink γ γ')) (S.pairLattice c c' γ γ')

def linkCorank : ℕ := 𝔰.k + 1 - finrank E ↥(link γ ⊓ link γ')

def levelGauge : ℝ := S.M ^ (2 * min 𝔰.ϱ j * numInfPlaces E) * S.maxGauge j c c' γ

def discriminantBound : ℝ := S.b ^ (𝔰.n ^ 3 * numInfPlaces E)

def cellRank : Fin (𝔰.ϱ + 2) := Classical.epsilon fun j ↦ S.HasCellRank j γ

def IsNearRepresentativeAtCellRank : Prop :=
  S.IsNearRepresentative c c' γ ∧ S.HasCellRank (S.cellRank γ) γ

def IsNearPairOverAgreeingBlock (q : S.G E × S.G E) : Prop :=
  S.IsNearRepresentativeAtCellRank c c' q.1 ∧ S.IsNearRepresentativeAtCellRank c c' q.2 ∧
    ∃ s : S.ResidueGL, S.Agrees s ∧ q.1 ∈ S.termsOver c s c' ∧ q.2 ∈ S.termsOver c s c'

def termSize : ℝ :=
  S.orbitBound (S.cellRank γ) (S.maxGauge (S.cellRank γ) c c' γ)

def nearRepresentativesOver (T : Set (S.G E)) (c : S.Classes) (s : S.ResidueGL) (c' : S.Classes) :
    Set (S.G E) :=
  {γ : S.G E | γ ∈ T ∩ S.termsOver c s c' ∧ S.Agrees s ∧ S.IsNearRepresentativeAtCellRank c c' γ}

variable {S c}

omit [HasPrimitiveRoot5040 E] in

lemma HasCellRank.hasCellRank_cellRank {j : Fin (𝔰.ϱ + 2)} {γ : S.G E}
    (h : S.HasCellRank j γ) : S.HasCellRank (S.cellRank γ) γ := by sorry

omit [HasPrimitiveRoot5040 E] in

lemma HasCellRank.cellRank_eq {j : Fin (𝔰.ϱ + 2)} {γ : S.G E} (h : S.HasCellRank j γ) :
    S.cellRank γ = j := by sorry

omit [HasPrimitiveRoot5040 E] in

lemma isIntMatrix_conjTranspose_mul_of_classCoordX₀ {σ τ : Type} {m : Matrix 𝔰.κ σ (𝔸f E)}
    {m' : Matrix 𝔰.κ τ (𝔸f E)} (hm : IsIntMatrix (Ô E) (S.classCoordX₀ c * m))
    (hm' : IsIntMatrix (Ô E) (S.classCoordX₀ c * m')) : IsIntMatrix (Ô E) (mᴴ * m') := by sorry

lemma one_le_latticeDisc (V : Submodule E (𝔰.κ → E)) : 1 ≤ S.latticeDisc c V := by sorry

end New.Filling

end
