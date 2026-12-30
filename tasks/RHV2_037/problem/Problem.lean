import Lib.General.Groups.CongruenceSubgroups

open Matrix Kronecker

variable {m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

@[local simp]
noncomputable def New.kroneckerGL [CommSemiring R] (x : GL m R) (y : GL n R) : GL (m × n) R where
  val := x ⊗ₖ y
  inv := x⁻¹.val ⊗ₖ y⁻¹.val
  val_inv := by simp [← mul_kronecker_mul]
  inv_val := by simp [← mul_kronecker_mul]

@[simps! apply_coe_val]
noncomputable def New.U.kroneckerHom [CommRing R] [StarRing R] {S K : Matrix n n R}
    {T : Matrix m m R} {J : Matrix (m × n) (m × n) R} (hS : S * K = 1) (h : J = T ⊗ₖ Kᵀ) :
    U S × U T →* U J :=
  MonoidHom.mk'
    (fun p ↦
      ⟨kroneckerGL p.2 (transposeGL p.1⁻¹), by

        simpa [U, inv_eq_right_inv hS, h, conjTranspose_nonsing_inv, conjTranspose_kronecker,
          conjTranspose_transpose_eq_transpose_conjTranspose, ← mul_kronecker_mul,
          Matrix.mul_inv_rev] using!
          congr($(p.2.2) ⊗ₖ $(p.1.2)⁻¹ᵀ)⟩)
    (fun _ _ ↦ Subtype.ext <| Units.ext <| by simp [← mul_kronecker_mul])

lemma New.map_kronecker {a b c d R S : Type*} [Ring R] [Ring S] (f : R →+* S) (A : Matrix a b R)
    (B : Matrix c d R) :
    (A ⊗ₖ B).map f = A.map f ⊗ₖ B.map f := by sorry

