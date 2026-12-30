import Lib.Adelic.Reduction.FirstMinimumShortBases

open Matrix Polynomial

namespace New

variable {E n : Type} [Field E] [Fintype n] [DecidableEq n]

lemma charpoly_add_mul_of_mul_eq_zero {γ A r s : Matrix n n E} (h_keeps : γ * A = A * r)
    (h_zero : s * A = 0) : (γ + A * s).charpoly = γ.charpoly := by sorry

lemma not_irreducible_charpoly_of_mul_eq_mul {γ X r : Matrix n n E} (hγ : γ.det ≠ 0) (hX : X ≠ 0)
    (h_keeps : γ * X = X * r) (hr : r.det = 0) : ¬Irreducible γ.charpoly := by sorry

variable [StarRing E]

def spanStabilizer (J X : Matrix n n E) : Subgroup (U J) where
  carrier := {γ : U J | ∃ r : Matrix n n E, γ * X = X * r}
  one_mem' := ⟨1, by simp⟩
  mul_mem' := by
    rintro γ δ ⟨r, hr⟩ ⟨t, ht⟩
    exact ⟨r * t, by
      rw [Subgroup.coe_mul, Units.val_mul, mul_assoc, ht, ← mul_assoc, hr, mul_assoc]⟩
  inv_mem' := by
    rintro γ ⟨r, hr⟩

    obtain ⟨p, q, hpq⟩ : IsCoprime (γ : Matrix n n E).charpoly Polynomial.X :=
      isUnit_aeval_iff_isCoprime.1 (by simpa only [aeval_X] using γ.1.isUnit)
    have h_inv : aeval (γ : Matrix n n E) q * (γ : Matrix n n E) = 1 := by
      simpa [aeval_self_charpoly] using congrArg (aeval (γ : Matrix n n E)) hpq
    exact ⟨aeval r q,
      by rw [aeval_semiconj hr.symm, Subgroup.coe_inv, Units.inv_eq_of_mul_eq_one_left h_inv]⟩

variable {J X Y : Matrix n n E}

omit [DecidableEq n] in

lemma gram_eq_zero_symm (hJ : J.IsHermitian) {v w : Matrix n n E}
    (hvw : vᴴ * (J * w) = 0) : wᴴ * (J * v) = 0 := by sorry

lemma mem_spanStabilizer {γ : U J} :
    γ ∈ spanStabilizer J X ↔ ∃ r : Matrix n n E, γ * X = X * r := by sorry

lemma mul_eq_self_of_mem_dilationGroup {ν : U J} (hν : (ν, 1) ∈ dilationGroup X) :
    ν * X = X := by sorry

lemma gram_mul_eq_of_mem_dilationGroup {ν : U J} (hν : (ν, 1) ∈ dilationGroup X)
    {v w : Matrix n n E} (hv : Xᴴ * (J * v) = 0) (hw : Xᴴ * (J * w) = 0) :
    wᴴ * (J * (ν * v)) = wᴴ * (J * v) := by sorry

lemma mem_spanStabilizer_of_mem_dilationGroup {ν : U J} (hν : (ν, 1) ∈ dilationGroup X) :
    ν ∈ spanStabilizer J X := by sorry

structure IsIsotropicFrame (J X Y : Matrix n n E) : Prop where

  isHermitian : J.IsHermitian

  isUnit : IsUnit J

  isotropic : Xᴴ * (J * X) = 0

  orthogonal : Xᴴ * (J * Y) = 0

  spans : ∃ e b : Matrix n n E, Y * e + b * (Xᴴ * J) = 1

namespace IsIsotropicFrame

lemma exists_mul_mul_eq_of_orthogonal_left (h : IsIsotropicFrame J X Y) :
    ∃ e : Matrix n n E, ∀ v : Matrix n n E, Xᴴ * (J * v) = 0 → Y * (e * v) = v := by sorry

lemma exists_mul_mul_eq_of_orthogonal_right (h : IsIsotropicFrame J X Y) :
    ∃ c : Matrix n n E, ∀ v : Matrix n n E, Yᴴ * (J * v) = 0 → X * (c * v) = v := by sorry

lemma mem_spanStabilizer_iff (h : IsIsotropicFrame J X Y) {γ : U J} :
    γ ∈ spanStabilizer J X ↔ Yᴴ * (J * (γ * X)) = 0 := by sorry

lemma orthogonal_mul (h : IsIsotropicFrame J X Y) {γ : U J} (hγ : γ ∈ spanStabilizer J X) :
    Xᴴ * (J * (γ * Y)) = 0 := by sorry

lemma det_eq_zero (h : IsIsotropicFrame J X Y) (hX : X ≠ 0) : X.det = 0 := by sorry

lemma not_irreducible_charpoly (h : IsIsotropicFrame J X Y) (hX : X ≠ 0) {γ : U J}
    (hγ : γ ∈ spanStabilizer J X) : ¬Irreducible (γ : Matrix n n E).charpoly := by sorry

lemma charpoly_radical_mul (h : IsIsotropicFrame J X Y) {ν γ : U J}
    (hν : (ν, 1) ∈ dilationGroup X) (hγ : γ ∈ spanStabilizer J X) :
    ((ν * γ : U J) : Matrix n n E).charpoly = (γ : Matrix n n E).charpoly := by sorry

end IsIsotropicFrame

end New
