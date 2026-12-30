import Lib.Weil.Periods.Grading

open Matrix Pointwise

noncomputable section

namespace New

section

variable {E ι : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in

lemma smul_le_iff_forall {c : 𝔸f E} {A B : Submodule (Ô E) (ι → 𝔸f E)} :
    c • A ≤ B ↔ ∀ y ∈ A, c • y ∈ B := by sorry

lemma isPrimitiveMatrix_of_mulVec_mem_iff {κ : Type} [Fintype κ] [DecidableEq κ]
    {P : Matrix ι κ (𝔸f E)} (h_inv : HasLeftInv P)
    (h_int : ∀ c : κ → 𝔸f E, (∀ i : ι, (P *ᵥ c) i ∈ Ô E) ↔ ∀ j : κ, c j ∈ Ô E) :
    IsPrimitiveMatrix (Ô E) P := by sorry

namespace Space

variable {ε : ι → ℤˣ} (V : Space E ι ε)

def lattice (x : Gf E ι) : Submodule (Ô E) (ι → 𝔸f E) :=
  preimageLattice (Ô E) (V.xFin * x.val)⁻¹.val

def formFin (y z : ι → 𝔸f E) : 𝔸f E := star y ⬝ᵥ V.J.map (algebraMap E (𝔸f E)) *ᵥ z

variable {V} {x x' g : Gf E ι} {y z : ι → 𝔸f E}

lemma mem_lattice : y ∈ V.lattice x ↔ ∀ i : ι, ((V.xFin * x.val)⁻¹.val *ᵥ y) i ∈ Ô E := by sorry

lemma mulVec_mem_lattice : (V.xFin * x.val).val *ᵥ y ∈ V.lattice x ↔ ∀ i : ι, y i ∈ Ô E := by sorry

lemma gram_xFin_mul_eq_one (x : Gf E ι) :
    (V.xFin * x.val).valᴴ * V.J.map (algebraMap E (𝔸f E)) * (V.xFin * x.val).val = 1 := by sorry

lemma gram_frame_inv (x : Gf E ι) :
    (V.xFin * x.val)⁻¹.valᴴ * (V.xFin * x.val)⁻¹.val = V.J.map (algebraMap E (𝔸f E)) := by sorry

lemma formFin_eq_dotProduct (x : Gf E ι) (y z : ι → 𝔸f E) :
    V.formFin y z = star ((V.xFin * x.val)⁻¹.val *ᵥ y) ⬝ᵥ (V.xFin * x.val)⁻¹.val *ᵥ z := by sorry

lemma star_formFin (y z : ι → 𝔸f E) : star (V.formFin y z) = V.formFin z y := by sorry

lemma formFin_star_smul (c : 𝔸f E) (y z : ι → 𝔸f E) :
    V.formFin y (star c • z) = V.formFin (c • y) z := by sorry

lemma mem_lattice_iff_formFin : z ∈ V.lattice x ↔ ∀ y ∈ V.lattice x, V.formFin y z ∈ Ô E := by sorry

lemma mulVec_mem_lattice_mul :
    V.ratCoordMatrixFin g *ᵥ y ∈ V.lattice (g * x) ↔ y ∈ V.lattice x := by sorry

lemma lattice_le_iff : V.lattice x' ≤ V.lattice x ↔ x⁻¹ * x' ∈ stdLevel E ι := by sorry

lemma lattice_eq_iff : V.lattice x = V.lattice x' ↔ x⁻¹ * x' ∈ stdLevel E ι := by sorry

lemma conj_mem_stdLevel_iff :
    x⁻¹ * (g * x) ∈ stdLevel E ι ↔ ∀ y ∈ V.lattice x, V.ratCoordMatrixFin g *ᵥ y ∈ V.lattice x := by sorry

lemma ratCoordMatrixFin_isometry (g : Gf E ι) :
    (V.ratCoordMatrixFin g)ᴴ * V.J.map (algebraMap E (𝔸f E)) * V.ratCoordMatrixFin g =
      V.J.map (algebraMap E (𝔸f E)) := by sorry

end Space

end

namespace Grading

variable {E X ι : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι]
  [DecidableEq X] {ε : ι → ℤˣ} {s : ℕ} {N : E} {V : Space E ι ε} (Y : Grading V N X s)

def gradeProj (d : ℤ) : (ι → 𝔸f E) →ₗ[𝔸f E] ι → 𝔸f E :=
  (diagonal fun i : ι ↦ if Y.gradeOf i = d then 1 else 0).mulVecLin

def stringProj : (ι → 𝔸f E) →ₗ[𝔸f E] ι → 𝔸f E :=
  (diagonal fun i : ι ↦ if (Y.indexEquiv.symm i).isRight then 1 else 0).mulVecLin

def IsGraded (L : Submodule (Ô E) (ι → 𝔸f E)) : Prop := ∀ d : ℤ, ∀ y ∈ L, Y.gradeProj d y ∈ L

def latticeMinus (x : Gf E ι) : Submodule (Ô E) (ι → 𝔸f E) :=
  V.lattice x ⊓ Y.stringProj.range.restrictScalars (Ô E)

def latticePlus (x : Gf E ι) : Submodule (Ô E) (ι → 𝔸f E) :=
  (V.lattice x).map (Y.stringProj.restrictScalars (Ô E))

structure HasLatticeBounds (q : 𝔸f E) (k : ℕ) (x : Gf E ι) : Prop where

  lower : star q ^ k • Y.latticeMinus 1 ≤ Y.latticeMinus x

  upper : q ^ k • Y.latticeMinus x ≤ Y.latticeMinus 1

def HasBoundedOrbit (q : 𝔸f E) (k : ℕ) (x : Gf E ι) : Prop :=
  ∃ r ∈ Y.besselFin, Y.IsGraded (V.lattice (r * x)) ∧ Y.HasLatticeBounds q k (r * x)

def stringMapFin {X' ι' : Type} [Fintype ι'] [DecidableEq ι'] [DecidableEq X'] {ε' : ι' → ℤˣ}
    {s' : ℕ} {V' : Space E ι' ε'} (Y' : Grading V' N X' s') : (ι → 𝔸f E) →ₗ[𝔸f E] ι' → 𝔸f E :=
  ((Y.stringMap Y').map Prod.snd).mulVecLin

variable {Y} {x x' : Gf E ι} {y z : ι → 𝔸f E} {c : 𝔸f E}

lemma stringProj_apply_inl (y : ι → 𝔸f E) (a : X) :
    Y.stringProj y (Y.indexEquiv (.inl a)) = 0 := by sorry

lemma stringProj_apply_inr (y : ι → 𝔸f E) (b : Fin s) :
    Y.stringProj y (Y.indexEquiv (.inr b)) = y (Y.indexEquiv (.inr b)) := by sorry

lemma stringProj_eq_self_iff : Y.stringProj y = y ↔ ∀ a : X, y (Y.indexEquiv (.inl a)) = 0 := by sorry

lemma stringProj_stringProj (y : ι → 𝔸f E) : Y.stringProj (Y.stringProj y) = Y.stringProj y := by sorry

lemma mem_latticeMinus : y ∈ Y.latticeMinus x ↔ y ∈ V.lattice x ∧ Y.stringProj y = y := by sorry

lemma mem_latticePlus : y ∈ Y.latticePlus x ↔ ∃ z ∈ V.lattice x, Y.stringProj z = y := by sorry

lemma stringProj_eq_of_mem_latticePlus (hy : y ∈ Y.latticePlus x) : Y.stringProj y = y := by sorry

lemma stringProj_smul_of_mem_latticePlus (hy : y ∈ Y.latticePlus x) :
    Y.stringProj (c • y) = c • y := by sorry

lemma latticeMinus_le_lattice : Y.latticeMinus x ≤ V.lattice x := by sorry

lemma latticeMinus_le_latticePlus : Y.latticeMinus x ≤ Y.latticePlus x := by sorry

variable [Fintype X]

lemma formFin_stringProj (y z : ι → 𝔸f E) :
    V.formFin (Y.stringProj y) z = V.formFin y (Y.stringProj z) := by sorry

lemma mem_latticeMinus_iff_formFin (hz : Y.stringProj z = z) :
    z ∈ Y.latticeMinus x ↔ ∀ y ∈ Y.latticePlus x, V.formFin y z ∈ Ô E := by sorry

lemma stringProj_eq_of_formFin_eq {z' : ι → 𝔸f E}
    (h_eq : ∀ y : ι → 𝔸f E, Y.stringProj y = y → V.formFin y z = V.formFin y z') :
    Y.stringProj z = Y.stringProj z' := by sorry

variable (Y x) in
omit [Fintype X] in

lemma exists_isPrimitiveMatrix_basis :
    ∃ B : Matrix ι (Fin s) (𝔸f E), IsPrimitiveMatrix (Ô E) ((V.xFin * x.val)⁻¹.val * B) ∧
      ∀ y : ι → 𝔸f E, Y.stringProj y = y ↔ ∃ c : Fin s → 𝔸f E, B *ᵥ c = y := by sorry

lemma mem_latticePlus_iff_formFin (hz : Y.stringProj z = z) :
    z ∈ Y.latticePlus x ↔ ∀ y ∈ Y.latticeMinus x, V.formFin y z ∈ Ô E := by sorry

lemma formFin_star_smul_mem {A : Submodule (Ô E) (ι → 𝔸f E)} (h_le : c • A ≤ Y.latticeMinus x)
    (hz : z ∈ Y.latticePlus x) : ∀ y ∈ A, V.formFin y (star c • z) ∈ Ô E := by sorry

lemma star_smul_latticePlus_le (h_le : c • Y.latticeMinus x ≤ Y.latticeMinus x') :
    star c • Y.latticePlus x' ≤ Y.latticePlus x := by sorry

lemma star_smul_latticePlus_le_latticeMinus (h_le : c • Y.latticePlus x ≤ Y.latticeMinus x) :
    star c • Y.latticePlus x ≤ Y.latticeMinus x := by sorry

lemma exists_inclXFin_eq_of_mulVec_eq {g : Gf E ι}
    (hg : ∀ y : ι → 𝔸f E, Y.stringProj y = y → V.ratCoordMatrixFin g *ᵥ y = y) :
    ∃ a : Gf E X, Y.inclXFin a = g := by sorry

lemma exists_lattice_inclXFin_mul_eq [HasPrimitiveRoot5040 E]
    (h_minus : Y.latticeMinus x = Y.latticeMinus x') :
    ∃ a : Gf E X, V.lattice (Y.inclXFin a * x) = V.lattice x' := by sorry

end Grading

end New

end
