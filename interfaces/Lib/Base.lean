import Lib.Speed

variable {A : Type*} [Semiring A]

open Matrix in

lemma star_mulVec_dotProduct {m n : Type*} [Fintype m] [Fintype n] [StarRing A] (B : Matrix m n A)
    (x : n → A) (y : m → A) :
    star (B *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ Bᴴ *ᵥ y := by sorry

