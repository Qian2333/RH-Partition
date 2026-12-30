import New.Spanning.Unfolding.Climbing

noncomputable section

open Matrix Finset

namespace New

lemma map_matrix_one_apply {n R R' : Type*} [DecidableEq n] [CommRing R] [CommRing R']
    (f : R →+* R') (i j : n) : f ((1 : Matrix n n R) i j) = (1 : Matrix n n R') i j := by sorry

section KerEq

variable {G H K : Type*} [Group G] [Group H] [Group K] {f : G →* H} {g : G →* K}

def mulEquivOfKerEq (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h_ker : f.ker = g.ker) : H ≃* K :=
  (QuotientGroup.quotientKerEquivOfSurjective f hf).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq h_ker).trans
      (QuotientGroup.quotientKerEquivOfSurjective g hg))

lemma mulEquivOfKerEq_apply (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h_ker : f.ker = g.ker) (a : G) : mulEquivOfKerEq hf hg h_ker (f a) = g a := by sorry

end KerEq

section Unitriangular

variable {n α R : Type*} [Fintype n] [DecidableEq n] [LinearOrder α] [CommRing R] (lev : n → α)

abbrev FreeEntry (lev : n → α) : Type _ := {p : n × n // lev p.1 < lev p.2}

def unitriangularEquiv (R : Type*) [CommRing R] : unitriangular lev R ≃ (FreeEntry lev → R) where
  toFun u p := (u : GL n R) p.val.1 p.val.2
  invFun a :=
    let Z : Matrix n n R :=
      of fun i j ↦ if h : lev i < lev j then a ⟨(i, j), h⟩ else (1 : Matrix n n R) i j
    have hZ : ∀ i j : n, lev j ≤ lev i → Z i j = (1 : Matrix n n R) i j :=
      fun _ _ hij ↦ dite_eq_right hij.not_gt
    have h_det : IsUnit Z.det := by simp [det_eq_one_of_unitriangular hZ]
    ⟨GeneralLinearGroup.mk'' Z h_det, hZ⟩
  left_inv u := by
    ext i j
    change (if lev i < lev j then (u : GL n R) i j else (1 : Matrix n n R) i j) = (u : GL n R) i j
    exact ite_eq_left_iff.2 fun hij ↦ (u.2 i j (not_lt.1 hij)).symm
  right_inv a := funext fun p ↦ dite_eq_left p.2

lemma unitriangularEquiv_symm_apply_of_lt (a : FreeEntry lev → R) {i j : n} (hij : lev i < lev j) :
    ((unitriangularEquiv lev R).symm a : GL n R) i j = a ⟨(i, j), hij⟩ := by sorry

lemma card_unitriangular (R : Type*) [CommRing R] :
    Nat.card (unitriangular lev R) = Nat.card R ^ Nat.card (FreeEntry lev) := by sorry

lemma exists_unitriangular_map_eq {ι : Type*} {F : ι → Type*} [∀ p : ι, CommRing (F p)]
    (f : ∀ p : ι, R →+* F p) (hf : ∀ t : ∀ p : ι, F p, ∃ y : R, ∀ p : ι, f p y = t p)
    (s : ∀ p : ι, GL n (F p)) (hs : ∀ p : ι, s p ∈ unitriangular lev (F p)) :
    ∃ u ∈ unitriangular lev R, ∀ p : ι, GeneralLinearGroup.map (f p) u = s p := by sorry

lemma card_freeEntry_level (ϱ : ℕ) (μ : Type) [Fintype μ] :
    Nat.card (FreeEntry (BesselIndex.level (ϱ := ϱ) (μ := μ))) =
      (2 * ϱ).choose 2 + 2 * ϱ * Fintype.card μ := by sorry

end Unitriangular

section Unitary

variable {n R : Type*} [Fintype n] [CommRing R] [StarRing R] [DecidableEq n]

lemma conjTranspose_one_add_smul_sub_one_mul_mul_eq {J u u' : Matrix n n R} {e : R} (hJ : Jᴴ = J)
    (he : e * e = e) (he_star : e * star e = 0) (h_adj : uᴴ * J * u' = J) :
    (1 + e • (u - 1) + star e • (u' - 1))ᴴ * J * (1 + e • (u - 1) + star e • (u' - 1)) = J := by sorry

lemma splitGram_apply_eq_zero {A : Type} [CommRing A] {𝔰 : Shape} (T : 𝔰.Form A)
    {i j : 𝔰.BesselIndex} (h_level : BesselIndex.level i + BesselIndex.level j ≠ 2 * 𝔰.ϱ) :
    T.splitGram i j = 0 := by sorry

lemma splitGram_mul_conjTranspose_mul_splitGram_apply_eq_zero {A : Type} [CommRing A] [StarRing A]
    {𝔰 : Shape} (T' T : 𝔰.Form A) {Z : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A}
    (hZ : ∀ d c : 𝔰.BesselIndex, BesselIndex.level c ≤ BesselIndex.level d → Z d c = 0)
    {i j : 𝔰.BesselIndex} (hij : BesselIndex.level j ≤ BesselIndex.level i) :
    (T'.splitGram * Zᴴ * T.splitGram) i j = 0 := by sorry

lemma exists_invAdjoint_unitriangular {A : Type} [CommRing A] [StarRing A] {𝔰 : Shape}
    {T : 𝔰.Form A} (hT : IsUnit T)
    {u : GL 𝔰.BesselIndex A} (hu : u ∈ unitriangular BesselIndex.level A) :
    ∃ u' : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A, u.valᴴ * T.splitGram * u' = T.splitGram ∧
      ∀ i j : 𝔰.BesselIndex, BesselIndex.level j ≤ BesselIndex.level i →
        u' i j = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) i j := by sorry

end Unitary

namespace Filling

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

open scoped Classical in

lemma exists_idempotent_reduceAt_eq_ite (P : Set (Σ i : Fin 2, S.chosenPlaces i)) :
    ∃ e : Ô E, e * e = e ∧ e * star e = 0 ∧
      ∀ p : Σ i : Fin 2, S.chosenPlaces i,
        reduceAt (p.2 : FinPlace E) e = (if p ∈ P then 1 else 0) ∧
        reduceAt (p.2 : FinPlace E) (star e) = 0 := by sorry

open scoped Classical in

lemma exists_reduction_eq_of_invAdjoint (P : Set (Σ i : Fin 2, S.chosenPlaces i))
    {u u' : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (Ô E)}
    (h_adj : uᴴ * (S.latticeMiddle (Ô E)).splitGram * u' = (S.latticeMiddle (Ô E)).splitGram) :
    ∃ k : S.latticeStabilizer,
      (∀ a b : 𝔰.BesselIndex, u a b = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (Ô E)) a b →
        u' a b = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (Ô E)) a b →
        (k : GL 𝔰.BesselIndex (𝔸f E)) a b = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (𝔸f E)) a b) ∧
      ∀ p : Σ i : Fin 2, S.chosenPlaces i,
        (S.reduction k p.1 p.2).val = if p ∈ P then u.map (reduceAt (p.2 : FinPlace E)) else 1 := by sorry

lemma reduction_apply_eq_one_apply {k : S.latticeStabilizer} {a b : 𝔰.BesselIndex}
    (hk : (k : GL 𝔰.BesselIndex (𝔸f E)) a b = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (𝔸f E)) a b)
    (i : Fin 2) (w : S.chosenPlaces i) :
    S.reduction k i w a b =
      (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (ResField (w : FinPlace E))) a b := by sorry

theorem mem_reducedImage_besselU {s : S.ResidueGL} :
    s ∈ S.reducedImage besselU ↔ ∀ (i : Fin 2) (w : S.chosenPlaces i),
      s i w ∈ unitriangular BesselIndex.level (ResField (w : FinPlace E)) := by sorry

lemma card_freeEntry_besselIndex (𝔰 : Shape) :
    Nat.card (FreeEntry (BesselIndex.level : 𝔰.BesselIndex → ℕ)) =
      𝔰.ϱ * (2 * 𝔰.k + 2 * 𝔰.ϱ + 1) := by sorry

theorem card_reducedImage_besselU : Nat.card (S.reducedImage besselU) = S.unipotentOrder := by sorry

theorem mem_reducedImage_iff_forall_place {r : 𝔰.BesselIndex → 𝔰.BesselIndex → Prop}
    {B : Subgroup S.GFin}
    (hB : ∀ k : S.GFin, k ∈ B ↔ ∀ a b : 𝔰.BesselIndex, r a b →
      (k : GL 𝔰.BesselIndex (𝔸f E)) a b = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (𝔸f E)) a b)
    {s : S.ResidueGL} :
    s ∈ S.reducedImage B ↔
      ∀ (i : Fin 2) (w : S.chosenPlaces i), ∃ t ∈ S.reducedImage B, t i w = s i w := by sorry

theorem mem_reducedImage_besselS_iff_forall_place {s : S.ResidueGL} :
    s ∈ S.reducedImage besselS ↔
      ∀ (i : Fin 2) (w : S.chosenPlaces i), ∃ t ∈ S.reducedImage besselS, t i w = s i w := by sorry

lemma inclHFin_mem_latticeStabilizer_of_supportedOn {k : Gf E 𝔰.κ} (hk : k ∈ stdLevel E 𝔰.κ)
    (hk_supp : k ∈ Gf.supportedOn 𝔰.κ
      (Set.range fun p : Σ i : Fin 2, S.chosenPlaces i ↦ (p.2 : FinPlace E))) :
    S.inclHFin k ∈ S.latticeStabilizer := by sorry

lemma isConjApart_chosenPlaces :
    IsConjApart fun p : Σ i : Fin 2, S.chosenPlaces i ↦ (p.2 : FinPlace E) := by sorry

abbrev latticeStabilizerH : Subgroup (stdLevel E 𝔰.κ) :=
  (S.latticeStabilizer.comap S.inclHFin).subgroupOf (stdLevel E 𝔰.κ)

lemma reduction_inclHFin_mem_reducedImage_besselH {k : Gf E 𝔰.κ}
    (hk : S.inclHFin k ∈ S.latticeStabilizer) :
    S.reduction ⟨S.inclHFin k, hk⟩ ∈ S.reducedImage besselH := by sorry

def toReducedImageBesselH : S.latticeStabilizerH →* S.reducedImage besselH :=
  let incl : S.latticeStabilizerH →* S.latticeStabilizer :=
    (S.inclHFin.comp ((stdLevel E 𝔰.κ).subtype.comp S.latticeStabilizerH.subtype)).codRestrict
      S.latticeStabilizer fun k ↦ k.2
  (S.reduction.comp incl).codRestrict (S.reducedImage besselH)
    fun k ↦ S.reduction_inclHFin_mem_reducedImage_besselH k.2

lemma toReducedImageBesselH_surjective : Function.Surjective S.toReducedImageBesselH := by sorry

def reduceLatticeStabilizerH : S.latticeStabilizerH →*
    ∀ p : Σ i : Fin 2, S.chosenPlaces i, GL 𝔰.κ (ResField (p.2 : FinPlace E)) :=
  (stdLevel.reduceFamily fun p : Σ i : Fin 2, S.chosenPlaces i ↦ (p.2 : FinPlace E)).comp
    S.latticeStabilizerH.subtype

lemma reduceLatticeStabilizerH_surjective : Function.Surjective S.reduceLatticeStabilizerH := by sorry

lemma ker_toReducedImageBesselH : S.toReducedImageBesselH.ker = S.reduceLatticeStabilizerH.ker := by sorry

def reducedImageBesselHEquiv : S.reducedImage besselH ≃*
    ∀ p : Σ i : Fin 2, S.chosenPlaces i, GL 𝔰.κ (ResField (p.2 : FinPlace E)) :=
  mulEquivOfKerEq S.toReducedImageBesselH_surjective S.reduceLatticeStabilizerH_surjective
    S.ker_toReducedImageBesselH

lemma reducedImageBesselHEquiv_reduction_inclHFin (k : stdLevel E 𝔰.κ)
    (hk : S.inclHFin k ∈ S.latticeStabilizer) (p : Σ i : Fin 2, S.chosenPlaces i) :
    S.reducedImageBesselHEquiv
        ⟨S.reduction ⟨S.inclHFin k, hk⟩, S.reduction_inclHFin_mem_reducedImage_besselH hk⟩ p =
      stdLevel.reduceAt (p.2 : FinPlace E) k := by sorry

theorem exists_mulEquiv_reducedImage_besselH :
    ∃ φ : S.reducedImage besselH ≃*
        ∀ p : Σ i : Fin 2, S.chosenPlaces i, GL 𝔰.κ (ResField (p.2 : FinPlace E)),
      ∀ (k : stdLevel E 𝔰.κ) (hk : S.inclHFin k ∈ S.latticeStabilizer)
        (p : Σ i : Fin 2, S.chosenPlaces i),
        φ ⟨S.reduction ⟨S.inclHFin k, hk⟩, S.reduction_inclHFin_mem_reducedImage_besselH hk⟩ p =
          stdLevel.reduceAt (p.2 : FinPlace E) k := by sorry

lemma coe_mem_principalLevel_iff_reduction_eq_one {k : S.latticeStabilizer} :
    (k : S.GFin) ∈ S.principalLevel ↔ S.reduction k = 1 := by sorry

theorem relIndex_comap_principalLevel :
    (S.principalLevel.comap S.inclHFin).relIndex (S.latticeStabilizer.comap S.inclHFin) =
      Nat.card (S.reducedImage besselH) := by sorry

theorem relIndex_sourceLevel [S.IsAdmissible] :
    S.sourceLevel.relIndex (S.latticeStabilizer.comap S.inclHFin) =
      Nat.card (S.reducedImage besselH) := by sorry

lemma disjoint_reducedImage_besselU_besselH :
    Disjoint (S.reducedImage besselU) (S.reducedImage besselH) := by sorry

lemma mem_reducedImage_besselS {s : S.ResidueGL} :
    s ∈ S.reducedImage besselS ↔
      ∃ u ∈ S.reducedImage besselU, ∃ h ∈ S.reducedImage besselH, s = u * h := by sorry

lemma reducedImage_besselS_le_normalizer :
    S.reducedImage besselS ≤ Subgroup.normalizer (S.reducedImage besselU) := by sorry

theorem card_reducedImage_besselS :
    Nat.card (S.reducedImage besselS) = Nat.card (S.reducedImage besselH) * S.unipotentOrder := by sorry

end Filling

end New

end
