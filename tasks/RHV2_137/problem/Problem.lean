import Lib.General.LinearAlgebra.MatrixPolynomials

open Matrix Polynomial Multiplicative

namespace New

variable {n k : Type*} [Fintype n] [DecidableEq n] [CommRing k] {ε : Matrix n n k}

variable (ε) in

def upperBlocks : Submodule k (Matrix n n k) where
  carrier := {Z : Matrix n n k | ε * Z = Z ∧ Z * ε = 0}
  add_mem' := by
    rintro Y Z ⟨hεY, hYε⟩ ⟨hεZ, hZε⟩
    exact ⟨by rw [mul_add, hεY, hεZ], by rw [add_mul, hYε, hZε, add_zero]⟩
  zero_mem' := ⟨mul_zero ε, zero_mul ε⟩
  smul_mem' := by
    rintro c Z ⟨hεZ, hZε⟩
    exact ⟨by rw [mul_smul_comm, hεZ], by rw [smul_mul_assoc, hZε, smul_zero]⟩

lemma mem_upperBlocks_iff {Z : Matrix n n k} :
    Z ∈ upperBlocks ε ↔ ε * Z = Z ∧ Z * ε = 0 := by sorry

lemma mul_mul_one_sub_mem_upperBlocks (hε : IsIdempotentElem ε) (Y : Matrix n n k) :
    ε * Y * (1 - ε) ∈ upperBlocks ε := by sorry

lemma mul_eq_zero_of_mem_upperBlocks {Y Z : Matrix n n k} (hY : Y ∈ upperBlocks ε)
    (hZ : ε * Z = Z) : Y * Z = 0 := by sorry

lemma mul_mem_upperBlocks_left {g Z : Matrix n n k} (hg : ε * (g * ε) = g * ε)
    (hZ : Z ∈ upperBlocks ε) : g * Z ∈ upperBlocks ε := by sorry

lemma mul_mem_upperBlocks_right {g Z : Matrix n n k} (hg : ε * (g * ε) = g * ε)
    (hZ : Z ∈ upperBlocks ε) : Z * g ∈ upperBlocks ε := by sorry

noncomputable def radicalHom (hε : IsIdempotentElem ε) :
    Multiplicative (Matrix n n k) →* GL n k :=
  MonoidHom.toHomUnits
    { toFun Y := 1 + ε * Y.toAdd * (1 - ε)
      map_one' := by rw [toAdd_one, mul_zero, zero_mul, add_zero]
      map_mul' Y Z := by
        have h_zero : ε * Y.toAdd * (1 - ε) * (ε * Z.toAdd * (1 - ε)) = 0 :=
          mul_eq_zero_of_mem_upperBlocks (mul_mul_one_sub_mem_upperBlocks hε Y.toAdd)
            (mem_upperBlocks_iff.mp (mul_mul_one_sub_mem_upperBlocks hε Z.toAdd)).1
        rw [toAdd_mul]
        linear_combination (norm := noncomm_ring) -h_zero }

lemma coe_radicalHom (hε : IsIdempotentElem ε) (Y : Multiplicative (Matrix n n k)) :
    (radicalHom hε Y : Matrix n n k) = 1 + ε * Y.toAdd * (1 - ε) := by sorry

lemma coe_radicalHom_of_mem (hε : IsIdempotentElem ε) {Z : Matrix n n k}
    (hZ : Z ∈ upperBlocks ε) : (radicalHom hε (ofAdd Z) : Matrix n n k) = 1 + Z := by sorry

lemma coe_radicalHom_mul_idempotent (hε : IsIdempotentElem ε) (Y : Multiplicative (Matrix n n k)) :
    (radicalHom hε Y : Matrix n n k) * ε = ε := by sorry

lemma continuous_radicalHom [TopologicalSpace k] [IsTopologicalRing k] (hε : IsIdempotentElem ε) :
    Continuous (radicalHom hε) := by sorry

lemma aeval_sub_aeval_mem_upperBlocks {g x : Matrix n n k} (hg : ε * (g * ε) = g * ε)
    (hx : x - g ∈ upperBlocks ε) (p : k[X]) : aeval x p - aeval g p ∈ upperBlocks ε := by sorry

lemma mul_mul_eq_mul_of_aeval {g : Matrix n n k} {p : k[X]} (h_range : ε * aeval g p = aeval g p)
    (h_fix : aeval g p * ε = ε) : ε * (g * ε) = g * ε := by sorry

lemma semiconjBy_one_add_aeval_sub {g x : Matrix n n k} {p : k[X]}
    (h_range : ε * aeval g p = aeval g p) (h_fix : aeval g p * ε = ε)
    (hx : x - g ∈ upperBlocks ε) : SemiconjBy (1 + (aeval x p - aeval g p)) x g := by sorry

lemma radicalHom_mul_mul_sub_mem_upperBlocks (hε : IsIdempotentElem ε) {g : Matrix n n k}
    (hg : ε * (g * ε) = g * ε) (Y Z : Multiplicative (Matrix n n k)) :
    (radicalHom hε Y : Matrix n n k) * g * radicalHom hε Z - g ∈ upperBlocks ε := by sorry

lemma semiconjBy_radicalHom_aeval_sub (hε : IsIdempotentElem ε) {g x : GL n k} {p : k[X]}
    (h_range : ε * aeval (g : Matrix n n k) p = aeval (g : Matrix n n k) p)
    (h_fix : aeval (g : Matrix n n k) p * ε = ε)
    (Y Z : Multiplicative (Matrix n n k)) (hx : x = radicalHom hε Y * g * radicalHom hε Z) :
    SemiconjBy (radicalHom hε (ofAdd (aeval (x : Matrix n n k) p - aeval (g : Matrix n n k) p)))
      x g := by sorry

end New
