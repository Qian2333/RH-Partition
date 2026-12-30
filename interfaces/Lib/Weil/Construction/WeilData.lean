import Lib.Adelic.Unitary.GramMatrix
import Lib.ClassField.HeckeCharacter.Basic
import Lib.Weil.Construction.HeisenbergModel

noncomputable section

namespace New

section WeilData

open MulEquiv NumberField Valued

variable (E : Type*) [Field E] [CMType E]

class SplittingChar where

  υ : HeckeChar E

  υ_unit (x : (𝔸 E)ˣ) :
      x.map (MonoidHom.snd (InfinitePlace E → ℂ) (𝔸f E)) ∈ (Ô E).units →
        υ.1 x = ∏ w : InfinitePlace E, (x : 𝔸 E).fst w / ‖(x : 𝔸 E).fst w‖

  υ_star (x : (𝔸 E)ˣ) : υ.1 (star x) = (υ.1 x)⁻¹

class WeilData extends HasPrimitiveRoot5040 E, SplittingChar E where

  j : E

  star_j : star j = -j

  im_pos (w : InfinitePlace E) : 0 < (Φ w j).im

  α : (𝔸f E)ˣ

  self_dual (w : IsDedekindDomain.HeightOneSpectrum (𝓞 E)) :
      v ((algebraMap E (𝔸f E) j * α.1 * star α.1) w) =
        .exp (multiplicity w.asIdeal (differentIdeal ℤ (𝓞 E)))

  isIntegral_traceOne : IsIntegral ℤ ((1 - j⁻¹) / 2)

  υ_inert (w : FinPlace E) : star w = w → υ.atUniformizer w = -1

namespace WeilData

attribute [simp] star_j

export SplittingChar (υ υ_unit υ_star)

@[simps! -isSimp val_fst val_snd]
noncomputable def scaleIdele [WeilData E] : (𝔸 E)ˣ :=
  prodUnits.symm
    (piUnits.symm fun w ↦
        Units.mk0 ↑(√(2 * Real.pi * (Φ w j).im))⁻¹ (mod_cast by positivity [im_pos w]),
      α)

variable {E} [WeilData E]

def traceOne : E := (1 - j⁻¹) / 2

@[grind .]
lemma j_ne_zero : (j : E) ≠ 0 := by sorry

end WeilData

end WeilData

section AdelicHeisenberg

open Matrix NumberField Real WeilData

variable {E : Type*} [Field E] [CMType E] [WeilData E]
  {n : Type*} [Fintype n] [DecidableEq n] (s : n → ℤˣ)

open scoped Classical in

def vacuumFn (x : n → 𝔸 E) : ℂ :=
  Real.exp (-∑ i : n, ∑ w : InfinitePlace E, π * (Φ w j).im * ‖(x i).1 w‖ ^ 2) *
    if ∀ i : n, α⁻¹.1 * (x i).2 ∈ Ô E then
      (ψf E ((traceOne * j / 2 : E) * ∑ i : n, star (x i).2 * (x i).2)).1
    else
      0

omit [DecidableEq n] in
open scoped Classical in

lemma vacuumFn_eq_exp_mul_ite (x : n → 𝔸 E) :
    vacuumFn x =
      Real.exp (-∑ i : n, ∑ w : InfinitePlace E, π * (Φ w j).im * ‖(x i).1 w‖ ^ 2) *
        if ∀ i : n, α⁻¹.1 * (x i).2 ∈ Ô E then
          (ψf E ((-4⁻¹ : E) * ∑ i : n, star (x i).2 * (x i).2) : ℂ)
        else
          0 := by sorry

variable (E)

def adelicHeisenberg : Heisenberg (n → 𝔸 E) where
  β x y := stdAddChar E (toAdele (j / 2) * star y ⬝ᵥ stdForm E s *ᵥ x)
  add_left := by simp [mul_add, AddChar.map_add_eq_mul, mulVec_add]
  add_right := by simp [mul_add, AddChar.map_add_eq_mul]
  self_eq_one x := by

    rw [← stdAddChar_inv_two_mul_add_star]
    simp [neg_div, ← star_dotProduct, star_mulVec_dotProduct]
  norm_eq_one := by simp [Circle.norm_coe]
  cont := Continuous.subtype_val (by fun_prop)

end AdelicHeisenberg

end New

end
