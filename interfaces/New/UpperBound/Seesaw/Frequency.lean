import Lib.Weil.Periods.PointLattice
import New.UpperBound.Seesaw.EdgePairEvaluation

open Matrix Pointwise Kronecker

noncomputable section

namespace New

open Seesaw Space WeilData

variable {E X X' ι ι' : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι] [Fintype ι']
  [DecidableEq ι'] [Fintype X] [DecidableEq X] [DecidableEq X']
  {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {s : ℕ} {N : E} {V : Space E ι ε} {V' : Space E ι' ε'}
  {Y : Grading V N X s} {Y' : Grading V' N X' (s - 1)}

lemma Space.Splitting.conjTranspose_isotropicBasisFin {p : Type} [Fintype p] [DecidableEq p]
    (D : V.Splitting V' p) : D.isotropicBasisFinᴴ = (D.kᴴ * V.J).map (algebraMap E (𝔸f E)) *
      V.xFin.val := by sorry

namespace Grading

omit [Fintype X] in

lemma IsGraded.mulVec_mem_of_homogeneous {L : Submodule (Ô E) (ι → 𝔸f E)}
    {L' : Submodule (Ô E) (ι' → 𝔸f E)} (hL : Y.IsGraded L) (hL' : Y'.IsGraded L')
    {W T : Matrix ι' ι (𝔸f E)} {e : ℤ} (hW : ∀ y ∈ L, W *ᵥ y ∈ L')
    (hT : ∀ (p : ι') (q : ι), T p q = if Y'.gradeOf p = Y.gradeOf q + e then W p q else 0)
    {y : ι → 𝔸f E} (hy : y ∈ L) : T *ᵥ y ∈ L' := by sorry

omit [Fintype X] in

lemma stringMap_eq_zero_of_gradeOf_ne {p : ι'} {q : ι} (h_grade : Y'.gradeOf p ≠ Y.gradeOf q + -1) :
    Y.stringMap Y' p q = 0 := by sorry

lemma stringMapFin_stringProj (y : ι → 𝔸f E) :
    Y.stringMapFin Y' (Y.stringProj y) = Y.stringMapFin Y' y := by sorry

lemma stringProj_stringMapFin (y : ι → 𝔸f E) :
    Y'.stringProj (Y.stringMapFin Y' y) = Y.stringMapFin Y' y := by sorry

lemma hasDegreeGe_zero_ratCoordMatrixFin {r : Gf E ι} (hr : r ∈ Y.besselFin) :
    HasDegreeGe Y.gradeOf Y.gradeOf 0 (V.ratCoordMatrixFin r) := by sorry

lemma hasDegreeGe_zero_mul_mul_sub [Fintype X'] {W : Matrix ι' ι (𝔸f E)} {c : 𝔸f E}
    (hW : HasDegreeGe Y'.gradeOf Y.gradeOf 0 (W - c • (Y.stringMap Y').map Prod.snd))
    {r : Gf E ι} (hr : r ∈ Y.besselFin) {r' : Gf E ι'} (hr' : r' ∈ Y'.besselFin) :
    HasDegreeGe Y'.gradeOf Y.gradeOf 0
      (V'.ratCoordMatrixFin r' * (W * V.ratCoordMatrixFin r) -
        c • (Y.stringMap Y').map Prod.snd) := by sorry

variable [WeilData E]

omit [Fintype X] in

lemma zeroTermFin_finHeisenbergOp_stringMap_ne_zero {μ : (n : Type) → [Fintype n] → AutChar E}
    {t : Heisenberg.IsVacuum.Model (Fock.realHeisenberg (realSigns E (homSigns ε ε')))}
    {f : 𝒮 (V.hom V')} {x : G E ε} {x' : G E ε'}
    {m : ℕ} {s₀ : Fin m → ℤˣ} {V₀ : Space E (Fin m) s₀}
    {D : (V.hom V').Splitting V₀ {r : ι' × ι // 0 < Y.mapDegree Y'.gradeOf r}}
    (h_theta : ∀ (F : 𝒮 (V.hom V')) (w : Matrix ι' ι (𝔸 E)),
      Y.constTerm Y'.gradeOf F w = V₀.θ (D.zeroTerm (homHeisenbergOp w F)))
    (h_ne : Y.constTermAtStringMap Y' μ ((V.hom V').integrated t f) x x' ≠ 0) :
    zeroTermFin D ((V.hom V').finHeisenbergOp (finCoord (V.homAtPoint V' (Y.stringMap Y')))
      ((V.hom V').ω (1, (G.onHom (x, x')).2) f)) ≠ 0 := by sorry

lemma xFin_mulVec_finCoord_homAtPoint_sub {x : G E ε} {x' : G E ε'} (M : Matrix ι' ι (𝔸 E))
    (l : ι' × ι → 𝔸f E) (c : 𝔸f E) :
    (V.hom V').xFin.val *ᵥ (finCoord (V.homAtPoint V' M) -
        (c • ((G.onHom (x, x')).2 : Matrix (ι' × ι) (ι' × ι) (𝔸f E))) *ᵥ l) =
      matrixToVec ((α : (𝔸f E)ˣ)⁻¹.val • M.map Prod.snd -
        c • ((V'.xFin * x'.2.val).val * vecToMatrix l * (V.xFin * x.2.val)⁻¹.val)) := by sorry

lemma exists_mapsTo_lattice_hasDegreeGe_sub_smul_stringMap [Fintype X']
    {μ : (n : Type) → [Fintype n] → AutChar E}
    {t : Heisenberg.IsVacuum.Model (Fock.realHeisenberg (realSigns E (homSigns ε ε')))}
    {f : 𝒮 (V.hom V')} {x : G E ε} {x' : G E ε'}
    (h_ne : Y.constTermAtStringMap Y' μ ((V.hom V').integrated t f) x x' ≠ 0) (b : (𝔸f E)ˣ)
    (hf : ∀ y ∈ stdLattice E (ι' × ι), finHeisenbergOp (V.hom V') (b.val • y) f = f) :
    ∃ W : Matrix ι' ι (𝔸f E), (∀ y ∈ V.lattice x.2, W *ᵥ y ∈ V'.lattice x'.2) ∧
      HasDegreeGe Y'.gradeOf Y.gradeOf 0
        (W - (star b / α).val • (Y.stringMap Y').map Prod.snd) := by sorry

lemma smul_map_stringMapFin_latticePlus_le [Fintype X'] {μ : (n : Type) → [Fintype n] → AutChar E}
    {t : Heisenberg.IsVacuum.Model (Fock.realHeisenberg (realSigns E (homSigns ε ε')))}
    {f : 𝒮 (V.hom V')} {x : G E ε} {x' : G E ε'}
    (h_ne : Y.constTermAtStringMap Y' μ ((V.hom V').integrated t f) x x' ≠ 0) (b : (𝔸f E)ˣ)
    (hf : ∀ y ∈ stdLattice E (ι' × ι), finHeisenbergOp (V.hom V') (b.val • y) f = f)
    {r : Gf E ι} (hr : r ∈ Y.besselFin) (h_graded : Y.IsGraded (V.lattice (r * x.2)))
    {r' : Gf E ι'} (hr' : r' ∈ Y'.besselFin) (h_graded' : Y'.IsGraded (V'.lattice (r' * x'.2))) :
    (star b / α).val • (Y.latticePlus (r * x.2)).map ((Y.stringMapFin Y').restrictScalars (Ô E)) ≤
      Y'.latticeMinus (r' * x'.2) := by sorry

end Grading

end New

end
