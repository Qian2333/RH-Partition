import Lib.SiegelWeil.Tower.LineGaussSums

noncomputable section

section BlockPartners

open Matrix MulChar Function

def New.Rows.blockRowDatum {n a b R : Type} [Fintype a] [DecidableEq a] [CommRing R]
    (e : b ⊕ a ≃ n) (χ : MulChar R ℂ) (f : Matrix a b R → ℂ) (x : Matrix a n R) : ℂ :=
  χ⁻¹ (x.submatrix id e).toCols₂.det *
    f ((x.submatrix id e).toCols₂⁻¹ * (x.submatrix id e).toCols₁)

def New.Rows.blockColDatum {n a b R : Type} [Fintype b] [DecidableEq b] [CommRing R]
    (e : b ⊕ a ≃ n) (χ : MulChar R ℂ) (f : Matrix a b R → ℂ) (y : Matrix n b R) : ℂ :=
  χ⁻¹ (y.submatrix e id).toRows₁.det *
    f (-((y.submatrix e id).toRows₂ * (y.submatrix e id).toRows₁⁻¹))

lemma New.Rows.areMatched_block {n a b R : Type} [Fintype n] [DecidableEq n] [Fintype a]
    [DecidableEq a] [Fintype b] [DecidableEq b] [CommRing R] (e : b ⊕ a ≃ n) (χ : MulChar R ℂ)
    (f : Matrix a b R → ℂ) :
    AreMatched ⊤ e χ (blockRowDatum e χ f) (blockColDatum e χ f) := by sorry

end BlockPartners

namespace New

open Matrix schwartzBruhat SemilocalField Finsupp

variable {F : Type} [SemilocalField F]
  {a b n : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype n] [DecidableEq n]

lemma exists_linearMap_eq_sum (ι : Type*) :
    ∃ ℓ : (ι → ℂ) →ₗ[ℂ] ℂ,
      ∀ (t : Finset ι) (f : ι → ℂ), (∀ i : ι, f i ≠ 0 → i ∈ t) → ℓ f = ∑ i ∈ t, f i := by sorry

variable (n) in

structure IsCommonCosetRep (r : GL b F ⧸ intGL b (O : Subring F) → GL b F) : Prop where

  coe_eq (q : GL b F ⧸ intGL b O) : (r q : GL b F ⧸ intGL b O) = q

  existsUnique_mul (y : Matrix n b F) (hy : HasLeftInv y) :
    ∃! q : GL b F ⧸ intGL b O, IsPrimitiveMatrix O (y * (r q).val)

  existsUnique_mul_inv (y : Matrix n b F) (hy : HasLeftInv y) :
    ∃! q : GL b F ⧸ intGL b O, IsPrimitiveMatrix O (y * (r q).val⁻¹)

variable (F b n) in

lemma exists_isCommonCosetRep : ∃ r : GL b F ⧸ intGL b O → GL b F, IsCommonCosetRep n r := by sorry

lemma exists_linearMap_eq_sum_and_isCommonCosetRep :
    ∃ (ℓ : (GL b F → ℂ) →ₗ[ℂ] ℂ) (r : GL b F ⧸ intGL b O → GL b F),
      (∀ (t : Finset (GL b F ⧸ intGL b O)) (f : GL b F → ℂ),
        (∀ q : GL b F ⧸ intGL b O, f (r q) ≠ 0 → q ∈ t) → ℓ f = ∑ q ∈ t, f (r q)) ∧
      IsCommonCosetRep n r := by sorry

variable (F b n) in

def commonCosetSum : (GL b F → ℂ) →ₗ[ℂ] ℂ :=
  (exists_linearMap_eq_sum_and_isCommonCosetRep (F := F) (b := b) (n := n)).choose

variable (F b n) in

def commonCosetRep : GL b F ⧸ intGL b O → GL b F :=
  (exists_linearMap_eq_sum_and_isCommonCosetRep (F := F) (b := b) (n := n)).choose_spec.choose

lemma commonCosetSum_eq_sum (f : GL b F → ℂ) (t : Finset (GL b F ⧸ intGL b O))
    (ht : ∀ q : GL b F ⧸ intGL b O, f (commonCosetRep F b n q) ≠ 0 → q ∈ t) :
    commonCosetSum F b n f = ∑ q ∈ t, f (commonCosetRep F b n q) := by sorry

lemma isCommonCosetRep_commonCosetRep : IsCommonCosetRep n (commonCosetRep F b n) := by sorry

lemma existsUnique_isPrimitiveMatrix_mul_commonCosetRep {y : Matrix n b F} (hy : HasLeftInv y) :
    ∃! q : GL b F ⧸ intGL b O, IsPrimitiveMatrix O (y * (commonCosetRep F b n q).val) := by sorry

lemma existsUnique_isPrimitiveMatrix_mul_inv_commonCosetRep {y : Matrix n b F} (hy : HasLeftInv y) :
    ∃! q : GL b F ⧸ intGL b O, IsPrimitiveMatrix O (y * (commonCosetRep F b n q).val⁻¹) := by sorry

def localSection (χ : MulChar F ℂ) (y : Matrix n b F) : (Matrix n b F → ℂ) →ₗ[ℂ] ℂ :=
  commonCosetSum F b n ∘ₗ LinearMap.mulLeft ℂ (fun g : GL b F ↦ χ g.val.det) ∘ₗ
    LinearMap.funLeft ℂ ℂ fun g : GL b F ↦ y * g.val

lemma localSection_eq_sum (χ : MulChar F ℂ) (y : Matrix n b F) (Ψ : Matrix n b F → ℂ)
    (t : Finset (GL b F ⧸ intGL b O))
    (ht : ∀ q : GL b F ⧸ intGL b O, Ψ (y * (commonCosetRep F b n q).val) ≠ 0 → q ∈ t) :
    localSection χ y Ψ =
      ∑ q ∈ t, χ (commonCosetRep F b n q).val.det * Ψ (y * (commonCosetRep F b n q).val) := by sorry

def sameSectionPairs (χ : MulChar F ℂ) (e : b ⊕ a ≃ n) :
    Submodule ℂ ((Matrix a n F → ℂ) × (Matrix n b F → ℂ)) :=
  Submodule.prod (schwartzBruhat fun x : Matrix a n F ↦ HasLeftInv xᵀ)
      (schwartzBruhat HasLeftInv) ⊓
    (LinearMap.pi fun k : GL n F ↦
      (localSection χ (invLastRows e k)ᵀ ∘ₗ LinearMap.funLeft ℂ ℂ transpose).coprod
        (-(χ k.val.det • localSection χ (firstCols e k)))).ker

lemma mem_sameSectionPairs_iff {χ : MulChar F ℂ} {e : b ⊕ a ≃ n} {Φ : Matrix a n F → ℂ}
    {Ψ : Matrix n b F → ℂ} :
    (Φ, Ψ) ∈ sameSectionPairs χ e ↔
      Φ ∈ schwartzBruhat (fun x : Matrix a n F ↦ HasLeftInv xᵀ) ∧
      Ψ ∈ schwartzBruhat HasLeftInv ∧
      ∀ k : GL n F, localSection χ (invLastRows e k)ᵀ (fun y : Matrix n a F ↦ Φ yᵀ) =
        χ k.val.det * localSection χ (firstCols e k) Ψ := by sorry

omit [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] in

lemma mul_firstCols (e : b ⊕ a ≃ n) (g k : GL n F) :
    g.val * firstCols e k = firstCols e (g * k) := by sorry

lemma sameSectionPairs.translate_mem (χ : MulChar F ℂ) (e : b ⊕ a ≃ n)
    {Φ : Matrix a n F → ℂ} {Ψ : Matrix n b F → ℂ}
    (h_pair : (Φ, Ψ) ∈ sameSectionPairs χ e) (g : GL n F) :
    (χ g.val.det • fun x : Matrix a n F ↦ Φ (x * g.val),
      fun y : Matrix n b F ↦ Ψ (g⁻¹.val * y)) ∈ sameSectionPairs χ e := by sorry

lemma exists_isPrimitiveMatrix_localSection_eq (χ : MulChar F ℂ) (y : Matrix n b F)
    (hy : HasLeftInv y) :
    ∃ g : GL b F, IsPrimitiveMatrix O (y * g.val) ∧
      ∀ Ψ : Matrix n b F → ℂ, (∀ x : Matrix n b F, Ψ x ≠ 0 → IsPrimitiveMatrix O x) →
        localSection χ y Ψ = χ g.val.det * Ψ (y * g.val) := by sorry

lemma isIntegralUnit_one_sub_uniformizer_mul {t : F} (ht : t ∈ O) :
    IsIntegralUnit (1 - (ϖ : Fˣ) * t) := by sorry

lemma isOpen_setOf_isIntegralUnit : IsOpen {x : F | IsIntegralUnit x} := by sorry

omit [DecidableEq n] in

lemma isClopen_setOf_isPrimitiveMatrix : IsClopen {y : Matrix n a F | IsPrimitiveMatrix O y} := by sorry

lemma exists_eq_invLastRows_iff_isPrimitiveMatrix (e : b ⊕ a ≃ n) (x : Matrix a n F) :
    (∃ k ∈ intGL n O, x = invLastRows e k) ↔ IsPrimitiveMatrix O xᵀ := by sorry

lemma exists_finset_isPrimitiveMatrix_mul_inv_commonCosetRep {Φ : Matrix a n F → ℂ}
    (hΦ : Φ ∈ schwartzBruhat fun x : Matrix a n F ↦ HasLeftInv xᵀ) :
    ∃ t : Finset (GL a F ⧸ intGL a O), ∀ x : Matrix a n F, Φ x ≠ 0 →
      ∃ q ∈ t, IsPrimitiveMatrix O (xᵀ * (commonCosetRep F a n q).val⁻¹) := by sorry

lemma sameSectionPairs.exists_linear_factor (χ : MulChar F ℂ) (e : b ⊕ a ≃ n) {X : Type*}
    (Λ : (Matrix a n F → ℂ) →ₗ[ℂ] X → ℂ)
    (hΛ : ∀ g : GL a F, ∀ Φ ∈ schwartzBruhat fun x : Matrix a n F ↦ HasLeftInv xᵀ,
      χ g.val.det • Λ (fun x : Matrix a n F ↦ Φ (g.val * x)) = Λ Φ) :
    ∃ T : (Matrix n b F → ℂ) →ₗ[ℂ] X → ℂ, ∀ (Φ : Matrix a n F → ℂ) (Ψ : Matrix n b F → ℂ),
      (Φ, Ψ) ∈ sameSectionPairs χ e → T Ψ = Λ Φ := by sorry

end New

namespace New.AreMatched

open Matrix SemilocalField schwartzBruhat

lemma apply_invLastRows_eq_of_isPrimitiveMatrix {R a b n : Type} [CommRing R] [Fintype a]
    [Fintype b] [DecidableEq b] [Fintype n] [DecidableEq n] {O : Subring R} {e : b ⊕ a ≃ n}
    {χ : MulChar R ℂ} {Φ : Matrix a n R → ℂ} {Ψ : Matrix n b R → ℂ} (hΦΨ : AreMatched O e χ Φ Ψ)
    {i j : GL n R} (hi : i ∈ intGL n O) (h_rows : invLastRows e j = invLastRows e i)
    (hj_prim : IsPrimitiveMatrix O (firstCols e j)) :
    Φ (invLastRows e j) = χ j.val.det * Ψ (firstCols e j) := by sorry

variable {a b n : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype n]
  [DecidableEq n] {F : Type} [SemilocalField F] {χ : MulChar F ℂ} {e : b ⊕ a ≃ n}
  {Φ : Matrix a n F → ℂ} {Ψ : Matrix n b F → ℂ}

lemma isPrimitiveMatrix_of_apply_transpose_ne_zero (hΦΨ : AreMatched O e χ Φ Ψ) (y : Matrix n a F)
    (hy : Φ yᵀ ≠ 0) : IsPrimitiveMatrix O y := by sorry

lemma isLocallyConstant_comp_transpose (hχ : TameLocalChar χ) (hΦΨ : AreMatched O e χ Φ Ψ)
    (hΨ : IsLocallyConstant Ψ) : IsLocallyConstant fun y : Matrix n a F ↦ Φ yᵀ := by sorry

lemma mem_sameSectionPairs (hχ : TameLocalChar χ) (hΦΨ : AreMatched (O : Subring F) e χ Φ Ψ)
    (hΨ : IsLocallyConstant Ψ) : (Φ, Ψ) ∈ sameSectionPairs χ e := by sorry

end New.AreMatched

end
