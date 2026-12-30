import Lib.GaloisRep.Main.SelmerModules
import Lib.General.Algebra.BlockFittingBound

noncomputable section

namespace New.Selmer

section SelmerLevels

open Module Submodule Ideal IsDiscreteValuationRing LinearMap

variable {O : Type} [CommRing O]
  {E n : Type} [Field E] [EmbeddedNumberField E] [Fintype n] [DecidableEq n]
  (ρ : Gal(Ω/E) → Matrix n n O) (S : Set (FinPlace E)) (L : Set (Gal(Ω/E) →₀ Matrix n n O))
  {B B' : Type} [AddCommGroup B] [Module O B] [AddCommGroup B'] [Module O B']

lemma comp_mem_selmerModule_iff {f : B →ₗ[O] B'} (hf : Function.Injective f)
    {z : Gal(Ω/E) → n → B} :
    (fun (g : Gal(Ω/E)) (i : n) ↦ f (z g i)) ∈ selmerModule ρ S L B' ↔
      z ∈ selmerModule ρ S L B := by sorry

def selmerModuleMapOfInjective {f : B →ₗ[O] B'} (hf : Function.Injective f) :
    selmerModule ρ S L B →ₗ[O] selmerModule ρ S L B' :=
  ((f.compLeft n).compLeft Gal(Ω/E)).restrict fun (_ : Gal(Ω/E) → n → B) hz ↦
    (comp_mem_selmerModule_iff ρ S L hf).2 hz

lemma selmerModuleMapOfInjective_apply {f : B →ₗ[O] B'} (hf : Function.Injective f)
    (z : selmerModule ρ S L B) (g : Gal(Ω/E)) (i : n) :
    (selmerModuleMapOfInjective ρ S L hf z : Gal(Ω/E) → n → B') g i =
      f ((z : Gal(Ω/E) → n → B) g i) := by sorry

lemma selmerModuleMapOfInjective_injective {f : B →ₗ[O] B'} (hf : Function.Injective f) :
    Function.Injective (selmerModuleMapOfInjective ρ S L hf) := by sorry

lemma range_selmerModuleMapOfInjective {a : O} {f : QuotSpan a →ₗ[O] B}
    (hf : Function.Injective f) (h_onto : ∀ y : B, a • y = 0 → ∃ x : QuotSpan a, f x = y) :
    (selmerModuleMapOfInjective ρ S L hf).range = torsionBy O (selmerModule ρ S L B) a := by sorry

lemma length_torsionBy_selmerModule {a : O} {f : QuotSpan a →ₗ[O] B}
    (hf : Function.Injective f) (h_onto : ∀ y : B, a • y = 0 → ∃ x : QuotSpan a, f x = y) :
    length O (torsionBy O (selmerModule ρ S L B) a) =
      length O (selmerModule ρ S L (QuotSpan a)) := by sorry

variable [DVR O]

lemma length_torsionBy_selmerModule_divisibleQuot {a : O} (ha : a ≠ 0) :
    length O (torsionBy O (selmerModule ρ S L (DivisibleQuot O)) a) =
      length O (selmerModule ρ S L (QuotSpan a)) := by sorry

lemma length_selmerModule_le_divisibleQuot {a : O} (ha : a ≠ 0) :
    length O (selmerModule ρ S L (QuotSpan a)) ≤
      length O (selmerModule ρ S L (DivisibleQuot O)) := by sorry

end SelmerLevels

section DivisibleLength

variable {E O n : Type} [Field E] [CMFieldWithRoot5040 E] [CommRing O] [DVR O] [Fintype n]
  [DecidableEq n]
  {ρ : Gal(Ω/E) → Matrix n n O} {S : Set (FinPlace E)} {L : Set (Gal(Ω/E) →₀ Matrix n n O)}

variable (ρ S L) in

noncomputable def divisibleSelmerLength : ℕ∞ :=
  Module.length O (selmerModule ρ S L (DivisibleQuot O))

lemma length_le_divisibleSelmerLength {a : O} (ha : a ≠ 0) :
    Module.length O (selmerModule ρ S L (QuotSpan a)) ≤ divisibleSelmerLength ρ S L := by sorry

end DivisibleLength

end New.Selmer

end
