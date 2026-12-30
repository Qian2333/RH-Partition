import Lib.Weil.DualPair.WeilAction

noncomputable section

namespace New.Space

open Matrix Kronecker WeilData G Fintype AutChar

variable {E : Type*} [Field E] [CMType E] [WeilData E]
  {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ}
  {n₀ p : Type} [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s₀ : n₀ → ℤˣ} {V : Space E n s} {V₀ : Space E n₀ s₀} (D : V.Splitting V₀ p) (T : Space E n' s')
  (a b : AutChar E) {n₁ q : Type} [Fintype n₁] [DecidableEq n₁] [Fintype q] [DecidableEq q]
  {s₁ : n₁ → ℤˣ} {V₁ : Space E n₁ s₁}

def dualFrame : GL n' (𝔸 E) where
  val := T.x⁻¹.1ᴴ * stdForm E s'
  inv := stdForm E s' * T.xᴴ
  val_inv := by simp [conjTranspose_nonsing_inv, Matrix.mul_assoc]
  inv_val := by simp [conjTranspose_nonsing_inv, Matrix.mul_assoc]

lemma rho_pairWeil (q : G E s × G E s') (x : n' × n → 𝔸 E) (f : 𝒮 (V.hom T)) :
    ϱ (V.hom T) x (pairWeil V T a b q f) =
      pairWeil V T a b q (ϱ (V.hom T) (matrixToVec
        (q.snd⁻¹.adeleMatrix * vecToMatrix x * q.fst.adeleMatrix)) f) := by sorry

namespace Splitting

def homSource : (V.hom T).Splitting (V₀.hom T) (n' × p) where
  k := T.J⁻¹ ⊗ₖ (D.kᴴ * V.J)ᵀ
  l := 1 ⊗ₖ (D.lᴴ * V.J)ᵀ
  i := 1 ⊗ₖ (V₀.J⁻¹ * D.iᴴ * V.J)ᵀ
  gram_kk := by simp [conjTranspose_kronecker, conjTranspose_J, hom_J,
    conjTranspose_transpose_eq_transpose_conjTranspose, ← mul_kronecker_mul, ← transpose_mul]
  gram_ll := by simp [conjTranspose_kronecker, conjTranspose_J, hom_J,
    conjTranspose_transpose_eq_transpose_conjTranspose, ← mul_kronecker_mul, ← transpose_mul]
  gram_lk := by
    rw [← conjTranspose_inj]
    simp [-gram_kl, conjTranspose_kronecker, hom_J, Matrix.mul_assoc,
      conjTranspose_transpose_eq_transpose_conjTranspose, ← mul_kronecker_mul, ← transpose_mul]
  gram_ii := by
    rw [← conjTranspose_inj]
    simp [conjTranspose_kronecker, hom_J, Matrix.mul_assoc,
      conjTranspose_transpose_eq_transpose_conjTranspose, ← mul_kronecker_mul, ← transpose_mul]
  gram_ik := by
    rw [← conjTranspose_inj]
    simp [conjTranspose_kronecker, hom_J, Matrix.mul_assoc,
      conjTranspose_transpose_eq_transpose_conjTranspose, ← mul_kronecker_mul, ← transpose_mul]
  gram_il := by
    rw [← conjTranspose_inj]
    simp [conjTranspose_kronecker, hom_J, Matrix.mul_assoc,
      conjTranspose_transpose_eq_transpose_conjTranspose, ← mul_kronecker_mul, ← transpose_mul]
  card_eq := by
    simp [D.card_eq]
    ring

def homTarget : (T.hom V).Splitting (T.hom V₀) (p × n') where
  k := D.k ⊗ₖ T.Jᵀ
  l := D.l ⊗ₖ 1
  i := D.i ⊗ₖ 1
  gram_kk := by simp [conjTranspose_kronecker, hom_J, ← mul_kronecker_mul]
  gram_ll := by simp [conjTranspose_kronecker, hom_J, ← mul_kronecker_mul]
  gram_lk := by simp [conjTranspose_kronecker, hom_J, ← mul_kronecker_mul, ← transpose_mul]
  gram_ii := by simp [conjTranspose_kronecker, hom_J, ← mul_kronecker_mul]
  gram_ik := by simp [conjTranspose_kronecker, hom_J, ← mul_kronecker_mul]
  gram_il := by simp [conjTranspose_kronecker, hom_J, ← mul_kronecker_mul]
  card_eq := by
    simp [D.card_eq]
    ring

lemma zeroTerm_homSource_congr {D' : V.Splitting V₀ q} (hk : D'.kᴴ * V.J * D.k = 0)
    (hi : D'.i = D.i) :
    (D'.homSource T).zeroTerm = (D.homSource T).zeroTerm := by sorry

lemma zeroTerm_homSource_comp (D' : V₀.Splitting V₁ q) (f : 𝒮 (V.hom T)) :
    ((D.comp D').homSource T).zeroTerm f =
      (D'.homSource T).zeroTerm ((D.homSource T).zeroTerm f) := by sorry

section

omit [WeilData E]

lemma homSource_kAdelic : (D.homSource T).kAdelic = ↑T.dualFrame⁻¹ ⊗ₖ D.lCoordᵀ := by sorry

lemma homSource_lAdelic : (D.homSource T).lAdelic = ↑T.x⁻¹ ⊗ₖ D.kCoordᵀ := by sorry

lemma homSource_iAdelic : (D.homSource T).iAdelic = 1 ⊗ₖ D.iCoordᵀ := by sorry

lemma homTarget_kAdelic : (D.homTarget T).kAdelic = D.kAdelic ⊗ₖ T.dualFrameᵀ := by sorry

lemma homTarget_iAdelic : (D.homTarget T).iAdelic = D.iAdelic ⊗ₖ 1 := by sorry

end

def homSlice (x : Matrix n' p (𝔸 E)) : 𝒮 (V.hom T) →L[ℂ] 𝒮 (V₀.hom T) :=
  (D.homSource T).zeroTerm ∘L ϱ (V.hom T) (matrixToVec (x * D.kCoord))

lemma homSlice_eq_slice (x : Matrix n' p (𝔸 E)) :
    D.homSlice T (T.x⁻¹.val * x) = (D.homSource T).slice (matrixToVec x) := by sorry

lemma hasSum_theta_homSlice (f : 𝒮 (V.hom T)) :
    HasSum (fun x : Matrix n' p E ↦
      θ (V₀.hom T) (D.homSlice T (T.x⁻¹.val * Matrix.map x toAdele) f))
      (θ (V.hom T) f) := by sorry

lemma symm_homSource_zeroTerm_eq_integral (f : 𝒮 (V.hom T)) :
    (D.symm.homSource T).zeroTerm f = ∫ x : n' × p → 𝔸 E, (D.homSource T).slice x f := by sorry

lemma homSlice_rho (x : Matrix n' p (𝔸 E)) (y : Matrix n' n (𝔸 E)) (f : 𝒮 (V.hom T)) :
    D.homSlice T x (ϱ (V.hom T) (matrixToVec y) f) =
      (stdAddChar E
          (toAdele (j / 2) *
            ((y * D.lAdelic)ᴴ * stdForm E s' * (x + x + y * D.kAdelic)).trace)).val •
        ϱ (V₀.hom T) (matrixToVec (y * D.iAdelic)) (D.homSlice T (x + y * D.kAdelic) f) := by sorry

private lemma upsilonU1_apply (u : unitary (𝔸 E)) : upsilonU1.val u = υ.1 (Unitary.toUnits u) := by sorry

@[simp↓]
lemma chiAdelic_toUnits (u : unitary (𝔸 E)) : chiAdelic (Unitary.toUnits u) = upsilonU1.val u := by sorry

omit [WeilData E] in

lemma det_eq_divStar_mul (g : G E s) (g₀ : G E s₀) (m : GL p (𝔸 E)) (hk : D.ActsOnFrame g m.val)
    (hi : D.iCoord * (g.adeleMatrix * D.iAdelic) = adeleMatrix (s := s₀) g₀) :
    g.det = divStar m.det * g₀.det := by sorry

lemma homSource_zeroTerm_pairWeil (g : G E s) (g₀ : G E s₀) (m : GL p (𝔸 E))
    (hk : D.ActsOnFrame g m.val)
    (hi : D.iCoord * (g.adeleMatrix * D.iAdelic) = adeleMatrix (s := s₀) g₀) (h : G E s')
    (f : 𝒮 (V.hom T)) :
    (D.homSource T).zeroTerm (pairWeil V T (a * upsilonU1 ^ card p) b (g, h) f) =
      (((b.spaceChar (card n')).val m.det).val⁻¹ * √(ideleAbs m.det) ^ card n') •
        pairWeil V₀ T a b (g₀, h) ((D.homSource T).zeroTerm f) := by sorry

lemma homTarget_zeroTerm_pairWeil (g : G E s) (g₀ : G E s₀) (m : GL p (𝔸 E))
    (hk : D.ActsOnFrame g m.val)
    (hi : D.iCoord * (g.adeleMatrix * D.iAdelic) = adeleMatrix (s := s₀) g₀) (h : G E s')
    (f : 𝒮 (T.hom V)) :
    (D.homTarget T).zeroTerm (pairWeil T V a (b * upsilonU1 ^ card p) (h, g) f) =
      (((a.spaceChar (card n')).val m.det).val * √(ideleAbs m.det) ^ card n') •
        pairWeil T V₀ a b (h, g₀) ((D.homTarget T).zeroTerm f) := by sorry

seal Finset.sum in

lemma homSlice_levi (m : GL p (𝔸 E)) (g₀ : G E s₀) (h : G E s') (x : Matrix n' p (𝔸 E))
    (f : 𝒮 (V.hom T)) :
    D.homSlice T x (pairWeil V T (a * upsilonU1 ^ card p) b (D.levi (m, g₀), h) f) =
      (((b.spaceChar (card n')).val m.det).val⁻¹ * √(ideleAbs m.det) ^ card n') •
        pairWeil V₀ T a b (g₀, h) (D.homSlice T (h⁻¹.adeleMatrix * x * m.val) f) := by sorry

lemma homSlice_radicalElement (c : Matrix n₀ p (𝔸 E)) (z : Matrix p p (𝔸 E)) (x : Matrix n' p (𝔸 E))
    (f : 𝒮 (V.hom T)) :
    D.homSlice T x (pairWeil V T a b (D.radicalElement c z, 1) f) =
      (stdAddChar E (toAdele (2⁻¹ : E) * (z * (xᴴ * stdForm E s' * x)).trace)).val •
        ϱ (V₀.hom T) (matrixToVec (x * cᴴ * stdForm E s₀)) (D.homSlice T x f) := by sorry

end Splitting

end New.Space

end
