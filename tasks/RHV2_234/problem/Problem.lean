import Lib.General.LinearAlgebra.PartnerAlgebra

section SpaceGram

open NumberField Matrix

namespace New
section

variable {E : Type*} [Field E] [NumberField E] {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ}

@[simp]
lemma stdForm_mul_self : stdForm E s * stdForm E s = 1 := by sorry

omit [Fintype n] in
@[simp]
lemma stdForm_one : stdForm E (1 : n → ℤˣ) = 1 := by sorry

@[simp]
lemma isUnit_stdForm : IsUnit (stdForm E s) := by sorry

end

variable {E : Type*} [Field E] [CMType E] {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ}

omit [Fintype n] in

@[simp]
lemma conjTranspose_stdForm : (stdForm E s)ᴴ = stdForm E s := by sorry

@[simp]
lemma conjTranspose_map_toAdele {m k : Type*} (a : Matrix m k E) :
    (a.map toAdele)ᴴ = aᴴ.map toAdele := by sorry

namespace Space

lemma map_J (V : Space E n s) : V.J.map toAdele = V.x⁻¹.valᴴ * stdForm E s * V.x⁻¹.val := by sorry

@[simp]
lemma isUnit_J (V : Space E n s) : IsUnit V.J := by sorry

lemma map_J_inv_mul_map_J (V : Space E n s) : V.J⁻¹.map toAdele * V.J.map toAdele = 1 := by sorry

lemma map_J_inv (V : Space E n s) :
    V.J⁻¹.map toAdele = V.x.val * stdForm E s * V.x.valᴴ := by sorry

lemma isHermitian_J (V : Space E n s) : V.J.IsHermitian := by sorry

lemma conjTranspose_J (V : Space E n s) : V.Jᴴ = V.J := by sorry

lemma conjTranspose_mul_J_mul_swap (V : Space E n s) {a b : Type*} (X : Matrix n a E)
    (Y : Matrix n b E) :
    Yᴴ * V.J * X = (Xᴴ * V.J * Y)ᴴ := by sorry

end Space

end New

end SpaceGram

namespace New

open scoped Matrix

variable {E : Type*} [Field E] [NumberField E] [NumberField.IsCMField E]
  {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ}

noncomputable def G.ofMatrix (m : Matrix n n (𝔸 E)) (h : mᴴ * stdForm E s * m = stdForm E s) :
    G E s :=
  toUnitary.symm (U.of isUnit_stdForm m h)

@[simp]
lemma G.adeleMatrix_ofMatrix (m : Matrix n n (𝔸 E)) (h : mᴴ * stdForm E s * m = stdForm E s) :
    (ofMatrix m h).adeleMatrix = m := by sorry

end New
