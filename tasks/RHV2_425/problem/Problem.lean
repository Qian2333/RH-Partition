import Lib.SiegelWeil.OneVector.FinitePlaceDensity

namespace New.Floors.IntegralPlace

open MeasureTheory ENNReal Fintype Place Set Function SemilocalField

variable {A κ : Type} [SemilocalField A] [StarRing A] [P : IntegralPlace A]

variable (κ) in

def latticeMultiple (g : Aˣ) : AddSubgroup (κ → A) :=
  .pi univ fun _ : κ ↦ P.integers.toAddSubgroup.comap (AddMonoidHom.mulLeft g⁻¹.val)

lemma mem_latticeMultiple {g : Aˣ} {y : κ → A} :
    y ∈ latticeMultiple κ g ↔ ∀ i : κ, g⁻¹.val * y i ∈ P.integers := by sorry

lemma coe_latticeMultiple (g : Aˣ) :
    (latticeMultiple κ g : Set (κ → A)) = univ.pi fun _ : κ ↦ {x : A | g⁻¹.val * x ∈ P.integers} := by sorry

lemma isCompact_latticeMultiple (g : Aˣ) : IsCompact (latticeMultiple κ g : Set (κ → A)) := by sorry

def residueClass (g : Aˣ) (x₀ : κ → A) : Set (κ → A) :=
  {x : κ → A | x - x₀ ∈ latticeMultiple κ g}

lemma isCompact_residueClass (g : Aˣ) (x₀ : κ → A) : IsCompact (residueClass g x₀) := by sorry

variable [Fintype κ]

lemma isOpen_latticeMultiple (g : Aˣ) : IsOpen (latticeMultiple κ g : Set (κ → A)) := by sorry

lemma volume_latticeMultiple (g : Aˣ) :
    volume (latticeMultiple κ g : Set (κ → A)) = P.modulus g ^ card κ := by sorry

lemma isOpen_residueClass (g : Aˣ) (x₀ : κ → A) : IsOpen (residueClass g x₀) := by sorry

lemma volume_residueClass (g : Aˣ) (x₀ : κ → A) :
    volume (residueClass g x₀) = P.modulus g ^ card κ := by sorry

end New.Floors.IntegralPlace
