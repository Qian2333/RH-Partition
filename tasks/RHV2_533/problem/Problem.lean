import New.Spanning.Unfolding.ReducedPoints

section BoxPartition

open ENNReal Fin Matrix Module Set Norms.L2Operator Subgroup

namespace New.Filling

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}

lemma frameVector_sub_eq_sum {γ γ' : S.G E}
    (h_rows : (frameImage (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E)).toRows₂ =
      (frameImage (γ' : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E)).toRows₂)
    (y : 𝔰.G₁) (v : NumberField.InfinitePlace E) (b : Fin (𝔰.ϱ + 1)) :
    frameVector ((S.ratToInf γ v)⁻¹ * y) b - frameVector ((S.ratToInf γ' v)⁻¹ * y) b =
      ∑ a : Fin 𝔰.ϱ,
        (Φ v ((γ - γ' : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) (Sum.inl a) (𝔰.besselFrame b)) *
            (S.basisScale v (𝔰.besselFrame b) / S.basisScale v (𝔰.besselFrame a.castSucc))) •
          frameVector y a.castSucc := by sorry

lemma exists_gramSchmidtMatrix_le [HasPrimitiveRoot5040 E] [S.IsAdmissible]
    (c : S.Classes) (y : NumberField.InfinitePlace E → 𝔰.G₁) :
    ∃ u : S.classUnipotent c, ∀ (v : NumberField.InfinitePlace E) (a b : Fin (𝔰.ϱ + 1)),
      ‖gramSchmidtMatrix (S.ratToInf u v * y v) a b‖ ≤ S.b ^ 26 := by sorry

lemma isBoxPartitionOfUnity_reducedIndicator [HasPrimitiveRoot5040 E] [S.IsAdmissible]
    (c : S.Classes) :
    S.IsBoxPartitionOfUnity c S.reducedIndicator := by sorry

lemma IsBoxPartitionOfUnity.mem_frameBox {c : S.Classes}
    {ω : (NumberField.InfinitePlace E → 𝔰.G₁) → ℝ≥0∞}
    (hω : S.IsBoxPartitionOfUnity c ω) {y : NumberField.InfinitePlace E → 𝔰.G₁} (hy : ω y ≠ 0)
    {v : NumberField.InfinitePlace E} {R : ℝ} (hR : 0 ≤ R)
    (h_size : besselLength (y v) ≤ S.b ^ (6 * 𝔰.n + 2) * R) :
      y v ∈ frameBox (S.frameBoxRadius * R) := by sorry

lemma mem_frameBox_of_classCutoff_ne_zero [HasPrimitiveRoot5040 E] [S.IsAdmissible] {c : S.Classes}
    {y : NumberField.InfinitePlace E → 𝔰.G₁} (hy : S.classCutoff c y ≠ 0)
    {v : NumberField.InfinitePlace E} {R : ℝ} (hR : 0 ≤ R)
    (h_size : besselLength (y v) ≤ S.b ^ (6 * 𝔰.n + 2) * R) :
      y v ∈ frameBox (S.frameBoxRadius * R) := by sorry

lemma mem_boxedPoints_of_classCutoff_ne_zero {c : S.Classes}
    {y : NumberField.InfinitePlace E → 𝔰.G₁} (hy : S.classCutoff c y ≠ 0)
    (h_cut : ∀ v : NumberField.InfinitePlace E, InCut (y v) S.b) : y ∈ S.boxedPoints := by sorry

lemma tsum_classCutoff_eq_one [HasPrimitiveRoot5040 E] [S.IsAdmissible]
    (c : S.Classes) (y : NumberField.InfinitePlace E → 𝔰.G₁) :
    ∑' u : S.classUnipotent c, S.classCutoff c (S.ratToInf u * y) = 1 := by sorry

lemma frameImage_inr_eq_of_frameProducts_eq {g : S.G E} {a : Fin (𝔰.ϱ + 1)}
    (h : ∀ b : Fin (𝔰.ϱ + 1), S.frameProducts g b a = S.frameProducts 1 b a) :
    ∀ i : 𝔰.MiddleIndex ⊕ Fin 𝔰.ϱ,
      frameImage (g : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) (Sum.inr i) a =
        frameImage 1 (Sum.inr i) a := by sorry

lemma norm_Φ_frameProducts_sub_le [S.IsAdmissible]
    (γ γ' : S.G E) (y : 𝔰.G₁) (v : NumberField.InfinitePlace E) (a b : Fin (𝔰.ϱ + 1)) :
    ‖Φ v (S.frameProducts γ b a - S.frameProducts γ' b a)‖ ≤
      S.N * (‖frameVector y b‖ *
        ‖frameVector ((S.ratToInf γ v)⁻¹ * y) a - frameVector ((S.ratToInf γ' v)⁻¹ * y) a‖) := by sorry

lemma termsOver.isIntegral_inl_besselFrame {c c' : S.Classes} {s : S.ResidueGL} {γ : S.G E}
    (hγ : γ ∈ S.termsOver c s c') (a : Fin 𝔰.ϱ) (b : Fin (𝔰.ϱ + 1)) :
    IsIntegral ℤ (γ.val (Sum.inl a) (𝔰.besselFrame b)) := by sorry

lemma one_le_pow_mul_norm_basisScale_div [S.IsAdmissible]
    (v : NumberField.InfinitePlace E) (a b : Fin (𝔰.ϱ + 1)) :
    1 ≤ S.b ^ (23 * 𝔰.ϱ) *
      ‖S.basisScale v (𝔰.besselFrame b) / S.basisScale v (𝔰.besselFrame a)‖ := by sorry

lemma norm_Φ_sub_mul_norm_basisScale_div_le {γ γ' : S.G E}
    (h_rows : (frameImage (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E)).toRows₂ =
      (frameImage (γ' : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E)).toRows₂)
    {a : Fin 𝔰.ϱ} {b : Fin (𝔰.ϱ + 1)}
    (h_later : ∀ x : Fin 𝔰.ϱ, a < x →
      γ.val (Sum.inl x) (𝔰.besselFrame b) = γ'.val (Sum.inl x) (𝔰.besselFrame b))
    {w : 𝔰.G₁} (hw : w ∈ besselU) (y : 𝔰.G₁) (v : NumberField.InfinitePlace E) :
    ‖Φ v (γ.val (Sum.inl a) (𝔰.besselFrame b) - γ'.val (Sum.inl a) (𝔰.besselFrame b))‖ *
        ‖S.basisScale v (𝔰.besselFrame b) / S.basisScale v (𝔰.besselFrame a.castSucc)‖ ≤
      ‖((w * y : 𝔰.G₁) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ *
        ‖frameVector ((S.ratToInf γ v)⁻¹ * y) b - frameVector ((S.ratToInf γ' v)⁻¹ * y) b‖ := by sorry

variable [S.IsAdmissible]

lemma frameImage_eq_frameImage_one_of_close {g : S.G E} {d : S.Classes} {r : S.ResidueGL}
    {d' : S.Classes}
    (hg : g ∈ S.termsOver d r d') {z : NumberField.InfinitePlace E → 𝔰.G₁} {R : ℝ} (hR : 1 ≤ R)
    (h_box : ∀ v : NumberField.InfinitePlace E, z v ∈ frameBox (S.frameBoxRadius * R))
    (h_size : ∀ v : NumberField.InfinitePlace E, besselLength (z v) ≤ S.b ^ (6 * 𝔰.n + 2) * R)
    (h_close : ∀ (v : NumberField.InfinitePlace E) (a : Fin (𝔰.ϱ + 1)),
      ‖frameVector ((S.ratToInf g v)⁻¹ * z v) a - frameVector (z v) a‖ <
        (S.N * (S.frameBoxRadius * R))⁻¹) :
    frameImage (g : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) = frameImage 1 := by sorry

variable [HasPrimitiveRoot5040 E]

omit [HasPrimitiveRoot5040 E] in

theorem encard_image_frameImage_le {c : S.Classes} {y : NumberField.InfinitePlace E → 𝔰.G₁}
    {R : ℝ} (hR : 1 ≤ R) {A : Set (S.G E)}
    (h_over : ∀ γ ∈ A, ∃ (s : S.ResidueGL) (c' : S.Classes), γ ∈ S.termsOver c s c')
    (h_size : ∀ γ ∈ A, ∀ v : NumberField.InfinitePlace E,
      besselLength (((S.ratToInf γ)⁻¹ * y) v) ≤ S.b ^ (6 * 𝔰.n + 2) * R)
    (h_box : ∀ γ ∈ A, ∀ v : NumberField.InfinitePlace E,
      ((S.ratToInf γ)⁻¹ * y) v ∈ frameBox (S.frameBoxRadius * R))
    {V : Submodule ℝ
      (NumberField.InfinitePlace E → Fin (𝔰.ϱ + 1) → EuclideanSpace ℂ 𝔰.BesselIndex)}
    (hV : ∀ γ ∈ A, ∀ γ' ∈ A,
      (fun v : NumberField.InfinitePlace E ↦ frameVector (((S.ratToInf γ)⁻¹ * y) v)) -
        (fun v : NumberField.InfinitePlace E ↦ frameVector (((S.ratToInf γ')⁻¹ * y) v)) ∈ V) :
    ((fun γ : S.G E ↦ frameImage (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E)) '' A).encard ≤
      ENNReal.ofReal ((S.b ^ (6 * 𝔰.n ^ 2) * R ^ 2) ^ finrank ℝ V) := by sorry

lemma tsum_le_of_le_classCutoff_mul {c : S.Classes} {s : S.ResidueGL} {α : Type*}
    {y : NumberField.InfinitePlace E → 𝔰.G₁} {x : ℝ≥0∞} {R : ℝ}
    {k : α → S.Classes} {γ : α → S.G E} {w : α → ℝ≥0∞} (hR : 1 ≤ R)
    (h_inj : ∀ {p q : α}, k p = k q → γ p = γ q → p = q)
    (h_over : ∀ p ∈ w.support, γ p ∈ S.termsOver c s (k p))
    (h_size : ∀ p ∈ w.support, ∀ v : NumberField.InfinitePlace E,
      besselLength (((S.ratToInf (γ p))⁻¹ * y) v) ≤ S.b ^ (6 * 𝔰.n + 2) * R)
    (h_le : ∀ p ∈ w.support, w p ≤ S.classCutoff (k p) ((S.ratToInf (γ p))⁻¹ * y) * x)
    {V : Submodule ℝ
      (NumberField.InfinitePlace E → Fin (𝔰.ϱ + 1) → EuclideanSpace ℂ 𝔰.BesselIndex)}
    (hV : ∀ p ∈ w.support, ∀ q ∈ w.support,
      (fun v : NumberField.InfinitePlace E ↦ frameVector (((S.ratToInf (γ p))⁻¹ * y) v)) -
        (fun v : NumberField.InfinitePlace E ↦ frameVector (((S.ratToInf (γ q))⁻¹ * y) v)) ∈ V) :
    ∑' p : α, w p ≤ ENNReal.ofReal ((S.b ^ (6 * 𝔰.n ^ 2) * R ^ 2) ^ finrank ℝ V) * x := by sorry

lemma exists_classUnipotent_mul_mem_boxedPoints (c : S.Classes)
    {y : NumberField.InfinitePlace E → 𝔰.G₁}
    (h_cut : ∀ v : NumberField.InfinitePlace E, InCut (y v) S.b) :
    ∃ u ∈ S.classUnipotent c, S.ratToInf u * y ∈ S.boxedPoints := by sorry

@[fun_prop]
lemma measurable_classCutoff (c : S.Classes) : Measurable (S.classCutoff c) := by sorry

end New.Filling

end BoxPartition
