import Lib.DiscreteSeries.Bruhat.FloorGroups

noncomputable section

namespace New.Floors

section Size

open Matrix BesselIndex Sum Fintype FloorGroups Finset Fin

variable {A l n : Type} [CommRing A] [StarRing A] {𝔰 : Shape} (T : 𝔰.Form A) {α β : A}

structure Size where

  ofSize : ℕ → Set A

  mul_mem_ofSize {i j : ℕ} {x y : A} : x ∈ ofSize i → y ∈ ofSize j → x * y ∈ ofSize (i + j)

  sum_mem_ofSize {i : ℕ} {n : Type} [Fintype n] {f : n → A} :
      Fintype.card n ≤ 𝔰.r + 1 → (∀ a : n, f a ∈ ofSize i) → ∑ a : n, f a ∈ ofSize (i + 1)

  neg_mem_iff_and_star_mem_iff {i : ℕ} {x : A} :
      (-x ∈ ofSize i ↔ x ∈ ofSize i) ∧ (star x ∈ ofSize i ↔ x ∈ ofSize i)

  zero_one_mem_ofSize (i : ℕ) : 0 ∈ ofSize i ∧ 1 ∈ ofSize i

  splitGram_and_inv_mem :
      (∀ i j : 𝔰.BesselIndex, T.splitGram i j ∈ ofSize 1) ∧
      ∀ i j : 𝔰.BesselIndex, T.splitGram⁻¹ i j ∈ ofSize 1

variable {T} {i j : ℕ}
  {s g x u : T.G} {v w : 𝔰.BesselIndex → A} {a : Fin 𝔰.ϱ} {p q : ℕ → Aˣ} {r : Aˣ} {S : Size T}
  {X Z : Matrix l 𝔰.BesselIndex A}

noncomputable def weylRatio (j : ℕ) (p q : ℕ → Aˣ) : T.G := (weylElem j q)⁻¹ * (weylElem j p : T.G)

lemma coe_weylRatio :
    ((weylRatio j p q : T.G) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) =
      diagonal fun i : 𝔰.BesselIndex ↦
        if floorOf i < j ⊓ 𝔰.ϱ then
          if level i < 𝔰.ϱ then
            (p (floorOf i) / q (floorOf i)).val
          else
            star (q (floorOf i) / p (floorOf i)).val
        else
          1 := by sorry

lemma weylRatio_inv : (weylRatio j p q : T.G)⁻¹ = weylRatio j q p := by sorry

lemma card_subtype_succ_le_floorOf_eq :
    Fintype.card {i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} = 𝔰.k + 1 + 2 * (𝔰.ϱ - (a + 1)) := by sorry

section Lifts

variable {l : ℕ} {ω ω' o : 𝔰.BesselIndex → A}

def IsOrthogonalBelow (l : ℕ) (ω : 𝔰.BesselIndex → A) : Prop :=
  ∀ b : Fin 𝔰.ϱ, b.val < l → ω (eStar b) = 0

def CongrBelow (l : ℕ) (ω ω' : 𝔰.BesselIndex → A) : Prop :=
  ∀ k : 𝔰.BesselIndex, l ≤ level k → ω' k = ω k

lemma le_level_eStar (b : Fin 𝔰.ϱ) : 𝔰.ϱ ≤ level (eStar b : 𝔰.BesselIndex) := by sorry

lemma exists_eq_inl_of_level_lt {k : 𝔰.BesselIndex} (hk : level k < l) (hl : l ≤ 𝔰.ϱ) :
    ∃ b : Fin 𝔰.ϱ, b.val < l ∧ k = inl b := by sorry

lemma CongrBelow.refl {A : Type} {𝔰 : Shape} (l : ℕ) (ω : 𝔰.BesselIndex → A) :
    CongrBelow l ω ω := by sorry

lemma CongrBelow.symm {A : Type} {𝔰 : Shape} {l : ℕ} {ω ω' : 𝔰.BesselIndex → A}
    (h : CongrBelow l ω ω') : CongrBelow l ω' ω := by sorry

lemma CongrBelow.trans {A : Type} {𝔰 : Shape} {l : ℕ} {ω ω' ω'' : 𝔰.BesselIndex → A}
    (h : CongrBelow l ω ω') (h' : CongrBelow l ω' ω'') : CongrBelow l ω ω'' := by sorry

lemma CongrBelow.apply_eStar {A : Type} {𝔰 : Shape} {l : ℕ} {ω ω' : 𝔰.BesselIndex → A}
    (h : CongrBelow l ω ω') (hl : l ≤ 𝔰.ϱ) (b : Fin 𝔰.ϱ) :
    ω' (eStar b) = ω (eStar b) := by sorry

lemma IsOrthogonalBelow.of_congrBelow {A : Type} [CommRing A] {𝔰 : Shape} {l : ℕ}
    {ω ω' : 𝔰.BesselIndex → A} (hω : IsOrthogonalBelow l ω) (h : CongrBelow l ω ω') (hl : l ≤ 𝔰.ϱ) :
    IsOrthogonalBelow l ω' := by sorry

lemma IsOrthogonalBelow.smul {A : Type} [CommRing A] {𝔰 : Shape} {l : ℕ} {ω : 𝔰.BesselIndex → A}
    (hω : IsOrthogonalBelow l ω) (c : A) : IsOrthogonalBelow l (c • ω) := by sorry

lemma CongrBelow.smul {A : Type} [CommRing A] {𝔰 : Shape} {l : ℕ} {ω ω' : 𝔰.BesselIndex → A}
    (h : CongrBelow l ω ω') (c : A) : CongrBelow l (c • ω) (c • ω') := by sorry

lemma IsOrthogonalBelow.mulVec (hω : IsOrthogonalBelow l ω) (hs : s ∈ partialUnitriangularGroup j)
    (hl : l ≤ j) :
    IsOrthogonalBelow l ((s : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) *ᵥ ω) := by sorry

lemma CongrBelow.mulVec (h : CongrBelow l ω ω') (hs : s ∈ partialUnitriangularGroup j) (hl : l ≤ j)
    (hl_le : l ≤ 𝔰.ϱ) :
    CongrBelow l ((s : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) *ᵥ ω)
      ((s : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) *ᵥ ω') := by sorry

lemma IsOrthogonalBelow.congrBelow_mulVec (hω : IsOrthogonalBelow l ω) (hu : u ∈ unipotentBelow l) :
    CongrBelow l ω ((u : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) *ᵥ ω) := by sorry

lemma CongrBelow.form_eq_left (h : CongrBelow l ω ω') (ho : IsOrthogonalBelow l o) (hl : l ≤ 𝔰.ϱ) :
    star ω' ⬝ᵥ T.splitGram *ᵥ o = star ω ⬝ᵥ T.splitGram *ᵥ o := by sorry

lemma CongrBelow.form_eq_right (h : CongrBelow l ω ω') (ho : IsOrthogonalBelow l o) (hl : l ≤ 𝔰.ϱ) :
    star o ⬝ᵥ T.splitGram *ᵥ ω' = star o ⬝ᵥ T.splitGram *ᵥ ω := by sorry

omit [StarRing A] in

lemma CongrBelow.sub_smul {f : 𝔰.BesselIndex → A} (h : CongrBelow (a + 1) ω ω')
    (hf : CongrBelow a (Pi.single (inl a) 1) f) :
    CongrBelow a ω (ω' - (ω' (inl a) - ω (inl a)) • f) := by sorry

lemma CongrBelow.form_sub_form {ζ ζ' : 𝔰.BesselIndex → A} (h : CongrBelow (a + 1) ω ω')
    (hω : IsOrthogonalBelow (a + 1) ω) (hζ : IsOrthogonalBelow a ζ) (hζ_one : ζ (eStar a) = 1)
    (hζ' : CongrBelow a ζ ζ') :
    star ζ' ⬝ᵥ T.splitGram *ᵥ ω' - star ζ ⬝ᵥ T.splitGram *ᵥ ω = ω' (inl a) - ω (inl a) := by sorry

end Lifts

namespace Size

def vecsOfSize (i : ℕ) : Set (n → A) := {v : n → A | ∀ a : n, v a ∈ S.ofSize i}

def HasMatrixSize (i : ℕ) (X : Matrix l n A) : Prop := ∀ (a : l) (b : n), X a b ∈ S.ofSize i

def LengthLeAt (g : T.G) (i : ℕ) (y : 𝔰.BesselIndex → A) : Prop :=
  g⁻¹.val.val *ᵥ y ∈ S.vecsOfSize i

def InducedLengthLe (g : T.G) (l i : ℕ) (y : 𝔰.BesselIndex → A) : Prop :=
  ∃ y' : 𝔰.BesselIndex → A, CongrBelow l y y' ∧ S.LengthLeAt g i y'

structure IsBalanced (g : T.G) (a : Fin 𝔰.ϱ) (i : ℕ) : Prop where

  inducedLengthLe : S.InducedLengthLe g a i (Pi.single (inl a) 1)

  exists_dual : ∃ ζ : 𝔰.BesselIndex → A, IsOrthogonalBelow a ζ ∧ ζ (eStar a) = 1 ∧ S.LengthLeAt g i
    ζ

def AgreesModulo (r : Aˣ) (g g' : T.G) (l i : ℕ) (ω : 𝔰.BesselIndex → A) : Prop :=
  ∃ ω' : 𝔰.BesselIndex → A, CongrBelow l ω ω' ∧
    r⁻¹.val • (g⁻¹.val.val *ᵥ ω - g'⁻¹.val.val *ᵥ ω') ∈ S.vecsOfSize i

def GaugesDifferLe (r : Aˣ) (g g' : T.G) (l t : ℕ) : Prop :=
  ∀ (i : ℕ) (ω : 𝔰.BesselIndex → A),
    IsOrthogonalBelow l ω → S.LengthLeAt g i ω → S.AgreesModulo r g g' l (i + t) ω

def HasShortDual (r : Aˣ) (g g' : T.G) (a : Fin 𝔰.ϱ) (i : ℕ) : Prop :=
  ∃ ζ : 𝔰.BesselIndex → A,
    IsOrthogonalBelow a ζ ∧ ζ (eStar a) = 1 ∧ S.LengthLeAt g i ζ ∧ S.AgreesModulo r g g' a i ζ

def IsHead (j : ℕ) (p : ℕ → Aˣ) : Prop :=
  ∀ l : ℕ, l ≤ j → (∏ a ∈ Finset.range l, p a)⁻¹.val ∈ S.ofSize 1

lemma IsHead.star_head (hp : S.IsHead j p) : S.IsHead j (star p) := by sorry

lemma mem_ofSize_mono (h : α ∈ S.ofSize i) (hij : i ≤ j := by lia) : α ∈ S.ofSize j := by sorry

lemma neg_mem_ofSize (h : α ∈ S.ofSize i) : -α ∈ S.ofSize i := by sorry

lemma star_mem_ofSize (h : α ∈ S.ofSize i) : star α ∈ S.ofSize i := by sorry

lemma neg_one_pow_mul_mem_ofSize (h : α ∈ S.ofSize i) (k : ℕ) : (-1) ^ k * α ∈ S.ofSize i := by sorry

lemma sum_fin_mem_ofSize {f : Fin j → A} (hj : j ≤ 𝔰.ϱ + 1) (hf : ∀ a : Fin j, f a ∈ S.ofSize i) :
    ∑ a : Fin j, f a ∈ S.ofSize (i + 1) := by sorry

lemma sub_mem_ofSize (hα : α ∈ S.ofSize i) (hβ : β ∈ S.ofSize i) : α - β ∈ S.ofSize (i + 1) := by sorry

lemma HasMatrixSize.mono (h : S.HasMatrixSize i X) (hij : i ≤ j := by lia) : S.HasMatrixSize j X := by sorry

lemma HasMatrixSize.one : S.HasMatrixSize i (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) := by sorry

lemma HasMatrixSize.sub (hX : S.HasMatrixSize i X) (hZ : S.HasMatrixSize i Z) :
    S.HasMatrixSize (i + 1) (X - Z) := by sorry

lemma hasMatrixSize_splitGram : S.HasMatrixSize 1 T.splitGram := by sorry

lemma dotProduct_mem_ofSize (hw : ∀ a : 𝔰.BesselIndex, v a ≠ 0 → w a ∈ S.ofSize i)
    (hv : v ∈ S.vecsOfSize j) :
    w ⬝ᵥ v ∈ S.ofSize (i + j + 1) := by sorry

lemma HasMatrixSize.mulVec (hX : S.HasMatrixSize i X) (hv : v ∈ S.vecsOfSize j) :
    X *ᵥ v ∈ S.vecsOfSize (i + j + 1) := by sorry

lemma HasMatrixSize.mul {Y : Matrix 𝔰.BesselIndex n A} (hX : S.HasMatrixSize i X)
    (hY : S.HasMatrixSize j Y) : S.HasMatrixSize (i + j + 1) (X * Y) := by sorry

lemma mem_vecsOfSize_mono {v : n → A} (h : v ∈ S.vecsOfSize i) (hij : i ≤ j := by lia) :
    v ∈ S.vecsOfSize j := by sorry

lemma smul_mem_vecsOfSize {v : n → A} (hα : α ∈ S.ofSize i) (hv : v ∈ S.vecsOfSize j) :
    α • v ∈ S.vecsOfSize (i + j) := by sorry

lemma sub_mem_vecsOfSize {v w : n → A} (hv : v ∈ S.vecsOfSize i) (hw : w ∈ S.vecsOfSize i) :
    v - w ∈ S.vecsOfSize (i + 1) := by sorry

lemma single_mem_vecsOfSize (k : 𝔰.BesselIndex) :
    (Pi.single k 1 : 𝔰.BesselIndex → A) ∈ S.vecsOfSize i := by sorry

lemma lengthLeAt_one_iff : S.LengthLeAt 1 i v ↔ v ∈ S.vecsOfSize i := by sorry

lemma lengthLeAt_mulVec_iff : S.LengthLeAt g i (g.val.val *ᵥ v) ↔ v ∈ S.vecsOfSize i := by sorry

lemma form_mem_ofSize (hv : v ∈ S.vecsOfSize i) (hw : w ∈ S.vecsOfSize j) :
    star v ⬝ᵥ T.splitGram *ᵥ w ∈ S.ofSize (i + j + 3) := by sorry

lemma form_sub_form_mem_ofSize {v' w' : 𝔰.BesselIndex → A} (hr_star : star r.val = r)
    (hr_size : r.val ∈ S.ofSize 1) (hv : v ∈ S.vecsOfSize i)
    (hv' : r⁻¹.val • (v - v') ∈ S.vecsOfSize i) (hw : w ∈ S.vecsOfSize j)
    (hw' : r⁻¹.val • (w - w') ∈ S.vecsOfSize j) :
    r⁻¹.val * (star v' ⬝ᵥ T.splitGram *ᵥ w' - star v ⬝ᵥ T.splitGram *ᵥ w) ∈
      S.ofSize (i + j + 6) := by sorry

lemma det_mem_ofSize (Z : Matrix (Fin j) (Fin j) A) (hj : j ≤ 𝔰.ϱ) (hZ : S.HasMatrixSize 7 Z) :
    Z.det ∈ S.ofSize (8 * j) := by sorry

lemma det_mem_ofSize_of_last_row {j : ℕ} (Z : Matrix (Fin (j + 1)) (Fin (j + 1)) A) (hj : j ≤ 𝔰.ϱ)
    (h_rows : S.HasMatrixSize 7 (Z.submatrix castSucc id)) (h_last : Z (last j) ∈ S.vecsOfSize 9) :
    Z.det ∈ S.ofSize (9 * (j + 1)) := by sorry

lemma adjoint_apply_mem_ofSize {T : 𝔰.Form A} {i : ℕ} [IsHermitianUnit T.splitGram] {S : Size T}
    {X Y : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A}
    (hXY : T.splitGram * X = Yᴴ * T.splitGram) (a b : 𝔰.BesselIndex)
    (hY : ∀ n : 𝔰.BesselIndex, T.splitGram n b ≠ 0 → Y n ∈ S.vecsOfSize i) :
    X a b ∈ S.ofSize (i + 4) := by sorry

lemma HasMatrixSize.inv [IsHermitianUnit T.splitGram]
    {x : T.G} {S : Size T} (h : S.HasMatrixSize i x.val.val) :
    S.HasMatrixSize (i + 4) x⁻¹.val.val := by sorry

end Size

end Size

end New.Floors

end
