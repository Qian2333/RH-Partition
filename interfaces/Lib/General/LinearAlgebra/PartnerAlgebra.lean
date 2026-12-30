import Lib.Adelic.Unitary.ComponentsAndBlockSums
import Lib.General.LinearAlgebra.HermiteForm

noncomputable section

lemma New.isUnit_of_mapMatrix {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n] {S : Type*}
    [CommRing S] (f : R →+* S) [IsLocalHom f] {M : Matrix n n R}
    (h_map : IsUnit (f.mapMatrix M)) : IsUnit M := by sorry

namespace New

open Matrix Function

section Blocks

variable {R a b n : Type} [CommRing R]
  [Fintype n] [DecidableEq n] (O : Subring R) {y : Matrix n b R} (e : b ⊕ a ≃ n) (k : GL n R)

abbrev invLastRows : Matrix a n R := k⁻¹.val.submatrix (e ∘ Sum.inr) id

abbrev firstCols : Matrix n b R := k.val.submatrix id (e ∘ Sum.inl)

structure AreMatched (χ : MulChar R ℂ) (Φ : Matrix a n R → ℂ) (Ψ : Matrix n b R → ℂ) where

  supp_left (x : Matrix a n R) : Φ x ≠ 0 → ∃ k ∈ intGL n O, x = invLastRows e k

  supp_right (y : Matrix n b R) : Ψ y ≠ 0 → ∃ k ∈ intGL n O, y = firstCols e k

  apply_eq : ∀ k ∈ intGL n O, Φ (invLastRows e k) = χ k.val.det * Ψ (firstCols e k)

variable {O}

abbrev invFirstRows : Matrix b n R := k⁻¹.val.submatrix (e ∘ Sum.inl) id

lemma invFirstRows_mul_firstCols [DecidableEq b] : invFirstRows e k * firstCols e k = 1 := by sorry

lemma invLastRows_invTransposeGL :
    invLastRows e (invTransposeGL k) = (firstCols ((Equiv.sumComm a b).trans e) k)ᵀ := by sorry

lemma transpose_invLastRows :
    (invLastRows e k)ᵀ = firstCols ((Equiv.sumComm a b).trans e) (invTransposeGL k) := by sorry

lemma hasLeftInv_invLastRows_transpose [DecidableEq a] : HasLeftInv (invLastRows e k)ᵀ := by sorry

omit [DecidableEq n] in

lemma IsPrimitiveMatrix.mul_iff [DecidableEq a] [Fintype b] [DecidableEq b]
    {x : Matrix b a R} (hy_prim : IsPrimitiveMatrix O y) :
    IsPrimitiveMatrix O (y * x) ↔ IsPrimitiveMatrix O x := by sorry

lemma isPrimitiveMatrix_iff_mem_intGL : IsPrimitiveMatrix O k.val ↔ k ∈ intGL n O := by sorry

lemma isPrimitiveMatrix_firstCols [DecidableEq b] {k : GL n R} (hk : k ∈ intGL n O) :
    IsPrimitiveMatrix O (firstCols e k) := by sorry

lemma exists_invLastRows_iff_transpose {x : Matrix a n R} :
    (∃ k ∈ intGL n O, x = invLastRows e k) ↔
      ∃ k ∈ intGL n O, xᵀ = firstCols (Equiv.trans (Equiv.sumComm a b) e) k := by sorry

lemma invLastRows_mul_firstCols : invLastRows e k * firstCols e k = 0 := by sorry

variable [Fintype a] [Fintype b]

lemma det_fromRows_invLastRows [DecidableEq a] [DecidableEq b] (s : Matrix b n R) :
    ((fromRows s (invLastRows e k)).submatrix e.symm id).det * k.val.det =
      (s * firstCols e k).det := by sorry

lemma firstCols_mul_invFirstRows_mul (h_kill : invLastRows e k * y = 0) :
    firstCols e k * (invFirstRows e k * y) = y := by sorry

variable [DecidableEq a] [DecidableEq b]

lemma exists_firstCols_eq_mul (O : Subring R) (g : GL b R) (hg : g ∈ intGL b O) (f : GL a R)
    (hf : f ∈ intGL a O) (hk : k ∈ intGL n O) :
    ∃ j ∈ intGL n O,
      firstCols e j = firstCols e k * g.val ∧
      invLastRows e j = f.val * invLastRows e k ∧
      j.val.det * f.val.det = k.val.det * g.val.det := by sorry

lemma exists_mul_eq_invLastRows_iff {f : GL a R} (hf : f ∈ intGL a O) {x : Matrix a n R} :
    (∃ k ∈ intGL n O, f.val * x = invLastRows e k) ↔ ∃ k ∈ intGL n O, x = invLastRows e k := by sorry

lemma exists_mul_eq_firstCols_iff {g : GL b R} (hg : g ∈ intGL b O) :
    (∃ k ∈ intGL n O, y * g.val = firstCols e k) ↔ ∃ k ∈ intGL n O, y = firstCols e k := by sorry

lemma _root_.New.IsValuationPair.exists_firstCols_iff (hO : IsValuationPair O) :
    (∃ k ∈ intGL n O, y = firstCols e k) ↔ IsPrimitiveMatrix O y := by sorry

end Blocks

section Lift

variable {R a b n : Type} [CommRing R] [Fintype n] [DecidableEq n] {F : Type} [CommRing F]
  {O : Subring F} {l m : Type} [Fintype l] [Fintype m]

lemma liftIntegralFn_map_coe (π : O →+* R) (f : Matrix l m R → ℂ) (M : Matrix l m O) :
    liftIntegralFn π f (M.map (↑)) = f (M.map π) := by sorry

lemma exists_map_coe_eq_of_liftIntegralFn_ne_zero {π : O →+* R} {f : Matrix l m R → ℂ}
    {S : Matrix l m F} (hS : liftIntegralFn π f S ≠ 0) :
    ∃ M : Matrix l m O, M.map (↑) = S ∧ f (M.map π) ≠ 0 := by sorry

lemma exists_map_coe_eq_firstCols {π : O →+* R} [IsLocalHom π] (hπ : Surjective π)
    {e : b ⊕ a ≃ n} {y : Matrix n b O} {k : GL n R} (hy_map : y.map π = firstCols e k) :
    ∃ j ∈ intGL n O, y.map (↑) = firstCols e j := by sorry

end Lift

namespace AreMatched

variable {R a b n : Type} [CommRing R] [Fintype a] [Fintype b] [Fintype n] [DecidableEq n]

lemma lift_of_reduction {e : b ⊕ a ≃ n} {χ : MulChar R ℂ} {Φ : Matrix a n R → ℂ}
    {Ψ : Matrix n b R → ℂ} {F : Type} [CommRing F] {O : Subring F} (π : O →+* R)
    (hπ_local : IsLocalHom π) (hπ : Surjective π) {χ' : MulChar F ℂ}
    (hχ : ∀ u : O, IsUnit u → χ' u = χ (π u)) (h : AreMatched ⊤ e χ Φ Ψ) :
    AreMatched O e χ' (liftIntegralFn π Φ) (liftIntegralFn π Ψ) := by sorry

variable [DecidableEq a] [DecidableEq b]

variable {O : Subring R} {e : b ⊕ a ≃ n} {χ : MulChar R ℂ} {Φ : Matrix a n R → ℂ}
  {Ψ : Matrix n b R → ℂ}

lemma left_mul (h : AreMatched O e χ Φ Ψ) {g : GL a R} {x : Matrix a n R} (hg : g ∈ intGL a O) :
    χ g.val.det * Φ (g.val * x) = Φ x := by sorry

lemma right_mul (h : AreMatched O e χ Φ Ψ) (g : GL b R) (hg : g ∈ intGL b O) (y : Matrix n b R) :
    Ψ (y * g.val) * χ g.val.det = Ψ y := by sorry

end AreMatched

end New

end
