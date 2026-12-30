import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Lib.Weil.DualPair.Defs
import Lib.Weil.Unramified.HeckeGL

noncomputable section

section ExtendColumns

open Matrix LinearEquiv Submodule

namespace New

variable {r n : Type*} [Fintype r] [Fintype n] [DecidableEq n] (ι : r ↪ n)

lemma inclMatrix_mulVecLin_injective (k : Type*) [Field k] :
    Function.Injective (inclMatrix k ι).mulVecLin := by sorry

lemma exists_GL_mul_inclMatrix {k : Type*} [Field k] {b : Matrix n r k}
    (h : Function.Injective b.mulVecLin) :
    ∃ u : GL n k, u.val * inclMatrix k ι = b := by sorry

end New

end ExtendColumns

namespace New

open Matrix Set

variable {r n n' R S ι : Type*} [CommRing R] [CommRing S]

lemma map_inclMatrix (f : R →+* S) (u : r → n) [DecidableEq n] :
    (inclMatrix R u).map f = inclMatrix S u := by sorry

variable {E : Type*} [Field E] [NumberField E]
  {T : Matrix n n' R} [Fintype n] [DecidableEq n]

lemma inclMatrix_transpose_mul (u : r ↪ n) :
    (inclMatrix R u)ᵀ * T = T.submatrix u id := by sorry

@[simp]
lemma inclMatrix_transpose_mul_self [DecidableEq r] (u : r ↪ n) :
    (inclMatrix R u)ᵀ * inclMatrix R u = 1 := by sorry

variable [Fintype r]

lemma inclMatrix_transpose_mul_cancel_left [DecidableEq r] (u : r ↪ n) (A : Matrix r n' R) :
    (inclMatrix R u)ᵀ * (inclMatrix R u * A) = A := by sorry

open scoped Classical in

def residueDatum (w : ι → FinPlace E) (f : ((i : ι) → Matrix n' n (ResField (w i))) → ℂ)
    (x : n' × n → 𝔸f E) : ℂ :=
  if ∀ (i : ι) (p : n' × n), x p (w i) ∈ LocInt (w i) then
    f fun i ↦ (vecToMatrix x : Matrix n' n (𝔸f E)).map (residueOrZero ∘ evalAt (w i))
  else 0

@[local simp]
def extendGL [DecidableEq r] (u : r ↪ n) : GL r R →* GL n R :=
  Units.map
    { toFun g := 1 + inclMatrix R u * (g - 1) * (inclMatrix R u)ᵀ
      map_one' := by simp
      map_mul' g h := by

        have h_sum : g * h - 1 = (g - 1) + (h - 1) + (g - 1) * (h - 1) := by noncomm_ring
        rw [h_sum]
        simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, add_assoc,
          inclMatrix_transpose_mul_cancel_left] }

@[simp]
lemma extendGL_mul_inclMatrix [DecidableEq r] (u : r ↪ n) (g : GL r R) :
    (extendGL u g).val * inclMatrix R u = inclMatrix R u * g.val := by sorry

lemma submatrix_extendGL [DecidableEq r] (u : r ↪ n) (g : GL r R) :
    (extendGL u g).val.submatrix u u = g.val := by sorry

lemma extendGL_apply_of_notMem_range [DecidableEq r]
    (u : r ↪ n) (g : GL r R) {i : n} (hi : i ∉ range u) (j : n) :
    extendGL u g i j = (1 : Matrix n n R) i j := by sorry

lemma submatrix_extendGL_and_apply_of_notMem_range [DecidableEq r] (u : r ↪ n) (g : GL r R) :
    (extendGL u g).val.submatrix u u = g.val ∧
    ∀ i ∉ range u, ∀ j : n, extendGL u g i j = (1 : Matrix n n R) i j := by sorry

lemma extendGL_injective [DecidableEq r]
    (u : r ↪ n) : Function.Injective (extendGL (R := R) u) := by sorry

lemma mem_stabilizer_col_iff {x : GL n R} :
    x ∈ MulAction.stabilizer (GL n R) T.col ↔ x.val * T = T := by sorry

omit [Fintype n] in

lemma eq_inclMatrix_mul_iff [DecidableEq r] (u : r ↪ n) :
    T = inclMatrix R u * T.submatrix u id ↔ ∀ i ∉ range u, ∀ j : n', T i j = 0 := by sorry

lemma notMem_lt_notMem_iff {α : Type*} {s : Set α} {i j : α} :
    (j ∉ s) < (i ∉ s) ↔ j ∈ s ∧ i ∉ s := by sorry

attribute [local instance] Prop.linearOrder

lemma mem_parabolic_iff_mul_inclMatrix [DecidableEq r] (u : r ↪ n) {x : GL n R} :
    x ∈ parabolic (· ∉ range u) ↔
      x.val * inclMatrix R u = inclMatrix R u * ((inclMatrix R u)ᵀ * (x.val * inclMatrix R u)) := by sorry

def rangeParabolic (u : r ↪ n) : Subgroup (GL n R) :=
  (parabolic (· ∉ range u)).map invTransposeGL.toMonoidHom

omit [Fintype r] in

lemma mem_rangeParabolic_iff (u : r ↪ n) {x : GL n R} :
    x ∈ rangeParabolic u ↔ ∀ i : r, ∀ j ∉ range u, x (u i) j = 0 := by sorry

lemma submatrix_mul_of_mem_rangeParabolic (u : r ↪ n) {x : GL n R} {f : ι → n'}
    (hx : x ∈ rangeParabolic u) :
    (x.val * T).submatrix u f = x.val.submatrix u u * T.submatrix u f := by sorry

omit [Fintype r] in

lemma index_rangeParabolic (u : r ↪ n) :
    (rangeParabolic (R := R) u).index = (parabolic (R := R) (· ∉ range u)).index := by sorry

lemma index_rangeParabolic_mul_card_GL [DecidableEq r] (u : r ↪ n) :
    (rangeParabolic (R := R) u).index * Nat.card (GL r R) =
      (MulAction.stabilizer (GL n R) (inclMatrix R u).col).index := by sorry

lemma orbit_col_inclMatrix (k : Type*) [Field k] (u : r ↪ n) :
    MulAction.orbit (GL n k) (inclMatrix k u).col = {s : r → n → k | LinearIndependent k s} := by sorry

variable {k : Type*} [Field k] [Finite k]

lemma index_stabilizer_inclMatrix (u : r ↪ n) :
    (MulAction.stabilizer (GL n k) (inclMatrix k u).col).index =
      ∏ i ∈ Finset.range (Fintype.card r), (Nat.card k ^ Fintype.card n - Nat.card k ^ i) := by sorry

lemma cast_index_stabilizer_inclMatrix (u : r ↪ n) :
    ((MulAction.stabilizer (GL n k) (inclMatrix k u).col).index : ℂ) =
      Nat.card k ^ (Fintype.card n * Fintype.card r) *
        ∏ i ∈ Finset.Icc (Fintype.card n - Fintype.card r + 1) (Fintype.card n),
          (1 - (Nat.card k : ℂ)⁻¹ ^ i) := by sorry

end New

@[simps! apply_coe_val]
noncomputable def New.U.inl {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (ε : n → ℤˣ) (η : m → ℤˣ) :
    U (signMatrix ε) →* U (signMatrix (Sum.elim ε η)) :=
  (sum (signMatrix_sum ε η)).comp (MonoidHom.inl (U (signMatrix ε)) (U (signMatrix η)))

section BlockEmbeddingNorm

open Matrix Norms.L2Operator

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] {ε : n → ℤˣ}
  {ε' : m → ℤˣ}

@[simp]
theorem New.norm_fromBlocks_zero_zero (x : Matrix n n ℂ) (b : Matrix m m ℂ) :
    ‖fromBlocks x 0 0 b‖ = ‖x‖ ⊔ ‖b‖ := by sorry

@[fun_prop]
theorem New.DiscreteSeries.isProperMap_inl : IsProperMap (U.inl ε ε') := by sorry

end BlockEmbeddingNorm

end
