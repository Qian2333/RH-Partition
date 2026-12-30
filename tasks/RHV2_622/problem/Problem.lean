import New.Spanning.RemainingTerms.FramesOverLattice
import New.Spanning.Unfolding.Climbing

noncomputable section

namespace New.Filling

section ClassesAndCosets

open Matrix ENNReal Finset Fintype DoubleCoset Subgroup

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}

lemma sum_classes_le_of_sum_translates_le {A : Type} [Fintype A] [Nonempty A] (a : A → Gf E 𝔰.κ)
    (f : S.Classes → ℝ≥0∞) {b : ℝ} (hb : 0 ≤ b)
    (h_translates : ∀ u : Gf E 𝔰.κ, ∑ φ : A, f ⟦u * a φ⟧ ≤ .ofReal (card A * b)) :
    ∑ c : S.Classes, f c ≤ .ofReal (card S.Classes * b) := by sorry

variable (S) in

abbrev InverseRowsCongruent (y y' : stdLevel E 𝔰.κ) : Prop :=
  let Y : Matrix 𝔰.κ 𝔰.κ (𝔸f E) := (y⁻¹ : Gf E 𝔰.κ)
  let Y' : Matrix 𝔰.κ 𝔰.κ (𝔸f E) := (y'⁻¹ : Gf E 𝔰.κ)
  colLattice (Ô E) (replicateRow Unit (Y 𝔰.k₀) - replicateRow Unit (Y' 𝔰.k₀)) ≤
    .comap (.proj ()) (Ô E ∙ S.piN.1)

lemma inv_mul_mem_of_inverseRowsCongruent {y y' : stdLevel E 𝔰.κ}
    (h_congr : S.InverseRowsCongruent y y') :
    y⁻¹ * y' ∈ (S.latticeStabilizer.comap S.inclHFin).subgroupOf (stdLevel E 𝔰.κ) := by sorry

end ClassesAndCosets

section CrudeLattices

open NumberField Matrix Module Fintype ENNReal Pointwise

variable {E : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E] {𝔰 : Shape}

section Forms

variable {S : Filling E 𝔰}

variable (S) in

abbrev BoundedDiscSublattice (r : ℕ) (L₀ : Submodule (Ô E) (𝔰.κ → 𝔸f E)) : Type :=
  {L : Submodule (Ô E) (𝔰.κ → 𝔸f E) //
    IsLatticeOfRank r L ∧ L ≤ L₀ ∧ discriminant r L ≤ S.discriminantBound}

abbrev unimodularLattice (u : Gf E 𝔰.κ) : Submodule (Ô E) (𝔰.κ → 𝔸f E) :=
  preimageLattice (Ô E) u.1.inv

variable (S) in

def RowVanishesModPiN (u : Gf E 𝔰.κ) (y : stdLevel E 𝔰.κ) (L : Submodule (Ô E) (𝔰.κ → 𝔸f E)) :
    Prop :=
  ∀ v ∈ L,
    (((y⁻¹ : Gf E 𝔰.κ) : Matrix 𝔰.κ 𝔰.κ (𝔸f E)) *ᵥ u.1.inv *ᵥ v) 𝔰.k₀ ∈ Ô E ∙ S.piN.1

variable (S) in

def discWeightIfRowVanishes (u : Gf E 𝔰.κ) (y : stdLevel E 𝔰.κ) (r : ℕ) :
    Submodule (Ô E) (𝔰.κ → 𝔸f E) → ℝ≥0∞ :=
  {L : Submodule (Ô E) (𝔰.κ → 𝔸f E) | S.RowVanishesModPiN u y L}.indicator
    fun L ↦ ENNReal.ofReal (discriminant r L ^ 𝔰.k)⁻¹

variable (S) in

abbrev LatticeStabilizerCoset : Type :=
  stdLevel E 𝔰.κ ⧸ (S.latticeStabilizer.comap S.inclHFin).subgroupOf (stdLevel E 𝔰.κ)

omit [HasPrimitiveRoot5040 E] in

lemma map_le_and_rowVanishesModPiN_of_out_eq {c : S.Classes} {η : U (stdSpace E 𝔰.κ).J}
    {u : Gf E 𝔰.κ} {y : stdLevel E 𝔰.κ} (hc : c.out = (stdSpace E 𝔰.κ).embFin η * u * y)
    {L : Submodule (Ô E) (𝔰.κ → 𝔸f E)} (h_le : L ≤ S.classLatticeX₀ c) :
    L.map ((finAdeleMatrix (η⁻¹ : GL 𝔰.κ E).val).mulVecLin.restrictScalars (Ô E)) ≤
      unimodularLattice u ∧
    S.RowVanishesModPiN u y
      (L.map ((finAdeleMatrix (η⁻¹ : GL 𝔰.κ E).val).mulVecLin.restrictScalars (Ô E))) := by sorry

lemma tsum_discriminant_inv_le_of_out_eq {c : S.Classes} {η : U (stdSpace E 𝔰.κ).J} {u : Gf E 𝔰.κ}
    {y : stdLevel E 𝔰.κ} (hc : c.out = (stdSpace E 𝔰.κ).embFin η * u * y) (r : ℕ) :
    ∑' L : S.BoundedDiscSublattice r (S.classLatticeX₀ c),
      ENNReal.ofReal (discriminant r L.val ^ 𝔰.k)⁻¹ ≤
      ∑' L : S.BoundedDiscSublattice r (unimodularLattice u),
        S.discWeightIfRowVanishes u y r L.val := by sorry

omit [HasPrimitiveRoot5040 E] in

lemma exists_mk_out_eq_embFin_mul [S.IsAdmissible] (u : Gf E 𝔰.κ) (φ : S.LatticeStabilizerCoset) :
    ∃ (η : U (stdSpace E 𝔰.κ).J) (y : stdLevel E 𝔰.κ),
      (y : S.LatticeStabilizerCoset) = φ ∧
      (⟦u * φ.out⟧ : S.Classes).out = (stdSpace E 𝔰.κ).embFin η * u * y := by sorry

variable (S) in

lemma genIndex_piN_eq_pow : genIndex S.piN.val = S.N ^ numInfPlaces E := by sorry

omit [HasPrimitiveRoot5040 E] in

lemma mem_smul_intVectors_iff {ι : Type} {d : (𝔸f E)ˣ} {v : ι → 𝔸f E} :
    v ∈ d • intVectors (Ô E) ι ↔ d⁻¹ • v ∈ intVectors (Ô E) ι := by sorry

omit [HasPrimitiveRoot5040 E] in

lemma sub_mem_smul_intVectors_of_values {π : Type} [Fintype π] [DecidableEq π] {r l : ℕ}
    {e : Fin r ⊕ Fin l ≃ π} {U : GL π (𝔸f E)} (hU : U ∈ intGL π (Ô E))
    {A : GL (Fin r) (𝔸f E)} {d : (𝔸f E)ˣ} {v w : π → 𝔸f E}
    (h_rows : d⁻¹ • v ᵥ* (firstCols e U * A.val) - d⁻¹ • w ᵥ* (firstCols e U * A.val) ∈
      colLattice (Ô E) A.valᵀ)
    (h_rest : (fun i : Fin l ↦ (v ᵥ* U.val) (e (.inr i)) - (w ᵥ* U.val) (e (.inr i))) ∈
      d • intVectors (Ô E) (Fin l)) :
    v - w ∈ d • intVectors (Ô E) π := by sorry

lemma encard_le_of_vecMul_mem_smul {α π : Type} [Fintype π] {r l : ℕ} {B : Set α}
    (Y : α → π → 𝔸f E) {m : Matrix π (Fin r) (𝔸f E)} {A : GL (Fin r) (𝔸f E)} {d : (𝔸f E)ˣ}
    (hY : ∀ a ∈ B, Y a ∈ intVectors (Ô E) π) (hm : IsPrimitiveMatrix (Ô E) m)
    (h_rank : r + l = card π) (hA : IsIntMatrix (Ô E) A.val) (hd : d.val ∈ Ô E)
    (h_kills : ∀ a ∈ B, Y a ᵥ* (m * A.val) ∈ d • intVectors (Ô E) (Fin r))
    (h_incongruent : ∀ a ∈ B, ∀ b ∈ B, Y a - Y b ∈ d • intVectors (Ô E) π → a = b) :
    B.encard ≤ ENNReal.ofReal (genIndex A.val.det * genIndex d.val ^ l) := by sorry

lemma encard_rowVanishesModPiN_le (u : Gf E 𝔰.κ) {y : S.LatticeStabilizerCoset → stdLevel E 𝔰.κ}
    (hy : ∀ φ : S.LatticeStabilizerCoset, (y φ : S.LatticeStabilizerCoset) = φ)
    {V : Submodule E (𝔰.κ → E)} {l : ℕ}
    (h_rank : finrank E V + l = 𝔰.k) {A : GL (Fin (finrank E V)) (𝔸f E)}
    (hA : IsIntMatrix (Ô E) A.val) :
    {φ : S.LatticeStabilizerCoset | S.RowVanishesModPiN u (y φ)
        (colLattice (Ô E) ((sublatticeBasis u.val.val_inv V).val * A.val))}.encard ≤
      ENNReal.ofReal (genIndex A.val.det * (S.N ^ numInfPlaces E) ^ l) := by sorry

lemma exists_saturatedLattice_encard_rowVanishesModPiN_le (u : Gf E 𝔰.κ)
    {y : S.LatticeStabilizerCoset → stdLevel E 𝔰.κ}
    (hy : ∀ φ : S.LatticeStabilizerCoset, (y φ : S.LatticeStabilizerCoset) = φ) {r l : ℕ}
    (h_rank : r + l = 𝔰.k)
    {L : Submodule (Ô E) (𝔰.κ → 𝔸f E)} (hL : IsLatticeOfRank r L) (h_le : L ≤ unimodularLattice u) :
    ∃ V : Submodule E (𝔰.κ → E),
      finrank E V = r ∧
      L ≤ saturatedLattice u.val.val_inv V ∧
      submoduleIndex L (saturatedLattice u.val.val_inv V) ≠ 0 ∧
      discriminant r L = sublatticeDiscriminant u.val.val_inv V *
        submoduleIndex L (saturatedLattice u.val.val_inv V) ∧
      {φ : S.LatticeStabilizerCoset | S.RowVanishesModPiN u (y φ) L}.encard ≤ ENNReal.ofReal
        (submoduleIndex L (saturatedLattice u.val.val_inv V) * (S.N ^ numInfPlaces E) ^ l) := by sorry

lemma mul_inv_pow_le_of_mul_le {d i H : ℝ} (hd : 1 ≤ d) (hi : 1 ≤ i) (hH : d * i ≤ H) {r k : ℕ}
    (hr : r ≤ k) (μ : ℕ) :
    i * ((d * i) ^ k)⁻¹ ≤ H ^ (μ + 2) * ((d ^ (k + 1))⁻¹ * i⁻¹ ^ (r + μ)) := by sorry

lemma one_le_sublatticeDiscriminant_unimodular (u : Gf E 𝔰.κ) (V : Submodule E (𝔰.κ → E)) :
    1 ≤ sublatticeDiscriminant u.val.val_inv V := by sorry

abbrev subspaceDiscWeight (u : Gf E 𝔰.κ) (l : ℕ) (V : Submodule E (𝔰.κ → E)) : ℝ≥0∞ :=
  if finrank E V + l = 𝔰.k then ENNReal.ofReal (sublatticeDiscriminant u.1.val_inv V ^ (𝔰.k + 1))⁻¹
    else 0

omit [HasPrimitiveRoot5040 E] in

lemma sum_discWeightIfRowVanishes_eq_encard_mul [Fintype S.LatticeStabilizerCoset] (u : Gf E 𝔰.κ)
    (y : S.LatticeStabilizerCoset → stdLevel E 𝔰.κ) (r : ℕ) (L : Submodule (Ô E) (𝔰.κ → 𝔸f E)) :
    ∑ φ : S.LatticeStabilizerCoset, S.discWeightIfRowVanishes u (y φ) r L =
      {φ : S.LatticeStabilizerCoset | S.RowVanishesModPiN u (y φ) L}.encard *
        ENNReal.ofReal (discriminant r L ^ 𝔰.k)⁻¹ := by sorry

seal Finset.univ in

lemma exists_sum_discWeightIfRowVanishes_le [Fintype S.LatticeStabilizerCoset] (u : Gf E 𝔰.κ)
    {y : S.LatticeStabilizerCoset → stdLevel E 𝔰.κ}
    (hy : ∀ φ : S.LatticeStabilizerCoset, (y φ : S.LatticeStabilizerCoset) = φ)
    {r l : ℕ} (h_rank : r + l = 𝔰.k) (μ : ℕ) (L : S.BoundedDiscSublattice r (unimodularLattice u)) :
    ∃ V : Submodule E (𝔰.κ → E),
      (L.val ≤ saturatedLattice u.val.val_inv V ∧
        submoduleIndex L.val (saturatedLattice u.val.val_inv V) ≠ 0) ∧
      ∑ φ : S.LatticeStabilizerCoset, S.discWeightIfRowVanishes u (y φ) r L.val ≤
        ENNReal.ofReal ((S.N ^ numInfPlaces E) ^ l * S.discriminantBound ^ (μ + 2)) *
          (subspaceDiscWeight u l V *
            (submoduleIndex L.val (saturatedLattice u.val.val_inv V) : ℝ≥0∞)⁻¹ ^
              (finrank E V + μ)) := by sorry

lemma tsum_index_saturatedLattice_le (S : Filling E 𝔰) (u : Gf E 𝔰.κ) (V : Submodule E (𝔰.κ → E)) :
    ∑' M : {M : Submodule (Ô E) (𝔰.κ → 𝔸f E) // M ≤ saturatedLattice u.val.val_inv V ∧
        submoduleIndex M (saturatedLattice u.val.val_inv V) ≠ 0},
      (submoduleIndex M.val (saturatedLattice u.val.val_inv V) : ℝ≥0∞)⁻¹ ^
        (finrank E V + (2 * 𝔰.ϱ + 4)) ≤ 2 ^ 𝔰.k := by sorry

lemma sum_tsum_discWeightIfRowVanishes_le [Fintype S.LatticeStabilizerCoset] (u : Gf E 𝔰.κ)
    {y : S.LatticeStabilizerCoset → stdLevel E 𝔰.κ}
    (hy : ∀ φ : S.LatticeStabilizerCoset, (y φ : S.LatticeStabilizerCoset) = φ)
    {r l : ℕ} (h_rank : r + l = 𝔰.k) :
    ∑ φ : S.LatticeStabilizerCoset, ∑' L : S.BoundedDiscSublattice r (unimodularLattice u),
        S.discWeightIfRowVanishes u (y φ) r L.val ≤
      ENNReal.ofReal ((S.N ^ numInfPlaces E) ^ l * S.discriminantBound ^ (2 * 𝔰.ϱ + 4 + 2)) *
        (ENNReal.ofReal ((200 * (numInfPlaces E * 𝔰.k) * rootDiscr E) ^
          (numInfPlaces E * (𝔰.k + 1) * l)) * 2 ^ 𝔰.k) := by sorry

end Forms

omit [HasPrimitiveRoot5040 E] in

lemma tailScale_nonneg (S : Filling E 𝔰) [S.IsAdmissible] : 0 ≤ S.tailScale := by sorry

lemma add_mul_succ_pow_three_le (ϱ : ℕ) :
    1 + (ϱ + 1) ^ 3 * (2 * ϱ + 4 + 2) + 1 ≤ 10 ^ 5 * (ϱ + 1) ^ 9 := by sorry

section

omit [HasPrimitiveRoot5040 E]

lemma pow_mul_discriminantBound_pow_le (S : Filling E 𝔰) [S.IsAdmissible] :
    S.b ^ numInfPlaces E * S.discriminantBound ^ (2 * 𝔰.ϱ + 4 + 2) * 2 ^ 𝔰.k ≤ S.tailScale := by sorry

lemma pow_mul_mul_rootDiscr_pow_le_tailScale (S : Filling E 𝔰) [S.IsAdmissible] :
    S.N ^ numInfPlaces E *
      (200 * (numInfPlaces E * 𝔰.k) * rootDiscr E) ^ (numInfPlaces E * (𝔰.k + 1)) ≤
      S.tailScale := by sorry

lemma mul_rootDiscr_pow_le_tailScale_pow_div (S : Filling E 𝔰) [S.IsAdmissible] (l : ℕ) :
    (S.N ^ numInfPlaces E) ^ l * S.discriminantBound ^ (2 * 𝔰.ϱ + 4 + 2) *
        ((200 * (numInfPlaces E * 𝔰.k) * rootDiscr E) ^ (numInfPlaces E * (𝔰.k + 1) * l) *
          2 ^ 𝔰.k) ≤
      S.tailScale ^ (l + 1) / S.b ^ numInfPlaces E := by sorry

end

theorem sum_discriminant_inv_le {S : Filling E 𝔰} [S.IsAdmissible] {r l : ℕ}
    (h_rank : r + l = 𝔰.k) :
    ∑ c : S.Classes, ∑' L : {L : Submodule (Ô E) (𝔰.κ → 𝔸f E) // IsLatticeOfRank r L ∧
        L ≤ S.classLatticeX₀ c ∧ discriminant r L ≤ S.discriminantBound},
      ENNReal.ofReal (discriminant r L.val ^ 𝔰.k)⁻¹ ≤
      .ofReal (card S.Classes / S.N ^ (𝔰.k * numInfPlaces E) * S.tailScale ^ (l + 1)) := by sorry

end CrudeLattices

end New.Filling

end
