import Lib.ClassField.HeckeCharacter.SplitTameCharacters

noncomputable section

namespace New

open WeilData Fintype

variable {E : Type} [Field E] [CMType E]

lemma divStar_eq_iff {y : (𝔸 E)ˣ} {u : unitary (𝔸 E)} :
    divStar y = u ↔ (y : 𝔸 E) = u * star (y : 𝔸 E) := by sorry

lemma divStar_eq_one_iff {x : (𝔸 E)ˣ} : divStar x = 1 ↔ star x = x := by sorry

variable [WeilData E]

theorem HeckeChar.exists_baseChange_eq {ξ : HeckeChar E}
    (h_fixed : ∀ x : (𝔸 E)ˣ, star x = x → ξ.val x = 1) : ∃ ν : AutChar E, ν.baseChange = ξ := by sorry

theorem HeckeChar.exists_baseChange_iff {ξ : HeckeChar E} :
    (∃ ν : AutChar E, ν.baseChange = ξ) ↔ ∀ x : (𝔸 E)ˣ, star x = x → ξ.val x = 1 := by sorry

def HeckeChar.IsSplitting (χ : HeckeChar E) (k : ℕ) : Prop :=
  ∀ x : (𝔸 E)ˣ, star x = x → χ.val x = υ.val x ^ k

namespace AutChar

variable {ν ν' : AutChar E} {χ : HeckeChar E} {k l : ℕ}

lemma spaceChar_eq_iff : ν.spaceChar k = χ ↔ ν.baseChange = χ * υ ^ k := by sorry

theorem _root_.New.HeckeChar.isSplitting_iff :
    χ.IsSplitting k ↔ ∃! ν : AutChar E, ν.spaceChar k = χ := by sorry

def _root_.New.HeckeChar.IsSplitting.autChar (h : χ.IsSplitting k) : AutChar E :=
  (HeckeChar.isSplitting_iff.mp h).choose

lemma spaceChar_autChar (h_split : χ.IsSplitting k) : h_split.autChar.spaceChar k = χ := by sorry

lemma spaceChar_mul : (ν * ν').spaceChar (k + l) = ν.spaceChar k * ν'.spaceChar l := by sorry

lemma spaceChar_inv_mul_upsilonU1_pow : (ν⁻¹ * upsilonU1 ^ k).spaceChar k = (ν.spaceChar k)⁻¹ := by sorry

lemma spaceChar_add_two_mul : (ν * upsilonU1 ^ l).spaceChar (k + 2 * l) = ν.spaceChar k := by sorry

theorem spaceChar_stdChar {n : Type*} [Fintype n] (s : n → ℤˣ) :
    (stdChar s : AutChar E).spaceChar (card n) =
      υ ^ (-((Exchange.negCount (-s) : ℤ) - Exchange.negCount s)) := by sorry

theorem spaceChar_rankTwist_eq_ite (ν : AutChar E) (n : Type*) [Fintype n] :
    (rankTwist ν n).spaceChar (card n) =
      if Even (card n) then ν.baseChange else ν.baseChange * υ⁻¹ := by sorry

theorem inv_spaceChar_rankTwist_inv (ν : AutChar E) (n : Type*) [Fintype n] :
    ((rankTwist ν⁻¹ n).spaceChar (card n))⁻¹ =
      if Even (card n) then ν.baseChange else ν.baseChange * υ := by sorry

end AutChar

end New

end
