import New.Spanning.RemainingTerms.BorderedDeterminant

namespace New.Filling

section UnipotentElements

open Matrix Floors NumberField Set

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}

lemma conjTranspose_eichler_mul_mul {n m : Type} [Fintype n] [DecidableEq n] [Fintype m]
    {J : Matrix n n E} (hJ : Jᴴ = J) {x u : Matrix n m E} {s : Matrix m m E} {g τ : E}
    (hxu : xᴴ * J * u = 0) (hxx : xᴴ * J * x = 0) (h_skew : sᴴ = -s) (hg : star g = g)
    (hτ : τ + star τ = g) :
    (1 + g • (x * (uᴴ * J) - (u + x * (τ • (uᴴ * J * u) - s)) * (xᴴ * J)))ᴴ * J *
      (1 + g • (x * (uᴴ * J) - (u + x * (τ • (uᴴ * J * u) - s)) * (xᴴ * J))) = J := by sorry

lemma eichler_apply_eq_zero_of_level_le {m : Type} [Fintype m] {p : m → Fin 𝔰.ϱ}
    {u : Matrix 𝔰.BesselIndex m E} {x : Matrix 𝔰.BesselIndex m E} (s : Matrix m m E) (τ : E)
    (hu_zero : ∀ (a : Fin 𝔰.ϱ) (b b' : m), a ≤ p b' → u (eStar a) b = 0)
    (hx : inclMatrix E (fun b : m ↦ (Sum.inl (p b) : 𝔰.BesselIndex)) = x) :
    ∀ i j : 𝔰.BesselIndex, BesselIndex.level j ≤ BesselIndex.level i →
      (x * (uᴴ * S.ratGram) - (u + x * (τ • (uᴴ * S.ratGram * u) - s)) * (xᴴ * S.ratGram)) i j =
        0 := by sorry

lemma isIntMatrix_ideleM_inv_smul_eichler (c : S.Classes) {m : Type} [Fintype m]
    {x u : Matrix 𝔰.BesselIndex m E} {s : Matrix m m E}
    (hx : IsIntMatrix (Ô E) (S.classCoord c * finAdeleMatrix x))
    (hu : IsIntMatrix (Ô E) (S.classCoord c * finAdeleMatrix u))
    (hs : IsIntMatrix (Ô E) (finAdeleMatrix s)) {τ : E} (hτ : algebraMap E (𝔸f E) τ ∈ Ô E)
    {γ : S.G E} (h_val : γ.val.val = 1 + (S.M : E) •
      (x * (uᴴ * S.ratGram) - (u + x * (τ • (uᴴ * S.ratGram * u) - s)) * (xᴴ * S.ratGram))) :
    IsIntMatrix (Ô E) (S.ideleM⁻¹ • ((S.translateByClassReps c c γ).val.val - 1)) := by sorry

lemma exists_mem_classUnipotent_eq_one_add_smul [HasPrimitiveRoot5040 E] (c : S.Classes) {m : Type}
    [Fintype m] (p : m → Fin 𝔰.ϱ) (u : Matrix 𝔰.BesselIndex m E) (s : Matrix m m E)
    {x : Matrix (Fin 𝔰.ϱ ⊕ 𝔰.MiddleIndex ⊕ Fin 𝔰.ϱ) m E}
    (hu_zero : ∀ (a : Fin 𝔰.ϱ) (b b' : m), a ≤ p b' → u (eStar a) b = 0) (h_skew : sᴴ = -s)
    (hu_int : IsIntMatrix (Ô E) (S.classCoord c * finAdeleMatrix u))
    (hs_int : IsIntMatrix (Ô E) (finAdeleMatrix s))
    (hx_eq : inclMatrix E (fun b : m ↦ (Sum.inl (p b) : 𝔰.BesselIndex)) = x) :
    ∃ γ ∈ S.classUnipotent c,

      ((∀ (b : m) (a : Fin (𝔰.ϱ + 1)), (uᴴ * S.ratGram) b (𝔰.besselFrame a) = 0) →
       γ ∈ S.classUnipotent₀ c) ∧

      ∃ τ : E,
        γ.val.val = 1 +
            (S.M : E) •
              (x * (uᴴ * S.ratGram) -
                (u + x * (τ • (uᴴ * S.ratGram * u) - s)) * (xᴴ * S.ratGram)) := by sorry

lemma exists_eichler_classUnipotent [HasPrimitiveRoot5040 E] (c : S.Classes) (a : Fin 𝔰.ϱ)
    {l : Fin 𝔰.ϱ ⊕ 𝔰.MiddleIndex ⊕ Fin 𝔰.ϱ → E}
    (hl_free : ∀ j : 𝔰.BesselIndex, ¬RealPlace.IsFreeEntry (a, j) → l j = 0)
    (hl_int :
      algebraMap E (𝔸f E) ∘ l ᵥ* (classBasis c).val ∈
        intVectors (Ô E) (Fin 𝔰.ϱ ⊕ 𝔰.MiddleIndex ⊕ Fin 𝔰.ϱ))
    (s : skewAdjoint (𝓞 E)) :
    ∃ γ : S.classUnipotent c, ∀ (b : Fin 𝔰.ϱ) (j : SplitIndex 𝔰.ϱ 𝔰.MiddleIndex),
      j ≠ eStar a ∨ l = 0 →
      γ.val.val (Sum.inl b) j =
        (if Sum.inl b = j then 1 else 0) +
          S.M * if b = a then l j + (if j = eStar a then (s.val : E) else 0) else 0 := by sorry

lemma exists_integral_form_besselFrame (c : S.Classes) (b : Fin (𝔰.ϱ + 1)) :
    ∃ l : 𝔰.BesselIndex → E,
      (∀ j : 𝔰.BesselIndex, j ∉ range 𝔰.indexX₀ → l j = if j = 𝔰.besselFrame b then 1 else 0) ∧
      algebraMap E (𝔸f E) ∘ l ᵥ* (classBasis c).val ∈ intVectors (Ô E) 𝔰.BesselIndex := by sorry

lemma exists_classUnipotent_frameMatrix_eq [HasPrimitiveRoot5040 E] (c : S.Classes)
    {a b : Fin (𝔰.ϱ + 1)} (hab : a < b) (x : 𝓞 E) :
    ∃ u : S.classUnipotent c, frameMatrix u.val = 1 + Matrix.single a b (S.M * (x : E)) := by sorry

lemma exists_frameMatrix_classUnipotent_eq_mul (c : S.Classes) (u : S.classUnipotent c)
    {a b : Fin (𝔰.ϱ + 1)} (hab : a < b) : ∃ x : 𝓞 E, frameMatrix u.val a b = S.M * (x : E) := by sorry

end UnipotentElements

section ColouringCounts

open Set Fintype AddSubgroup Pointwise ENNReal QuotientAddGroup NumberField

variable {α β ι E : Type*} [Fintype ι]

lemma tsum_le_of_encard_range_le {A : Set α} {R : α → α → Prop} {N x : ℝ≥0∞} {w : α → ℝ≥0∞}
    (φ : A → β) (h_colours : encard (range φ) ≤ N) (h_rel : ∀ a b : A, φ a = φ b → R a b)
    (h_class : ∀ B : Set α, B ⊆ A → ∀ b₀ : α, b₀ ∈ B → (∀ a ∈ B, ∀ b ∈ B, R a b) →
      ∑' a : B, w a ≤ x) :
    ∑' a : A, w a ≤ N * x := by sorry

lemma tsum_le_relIndex_pow_mul {A : Set α} [AddCommGroup β] (f : α → ι → β) {K K' : AddSubgroup β}
    (h_index : relIndex K K' ≠ 0) (hf : ∀ a ∈ A, ∀ i : ι, f a i ∈ K') (w : α → ℝ≥0∞) (x : ℝ≥0∞)
    (h_class : ∀ B : Set α, B ⊆ A → ∀ b₀ : α, b₀ ∈ B →
      (∀ a ∈ B, ∀ b ∈ B, ∀ i : ι, f a i - f b i ∈ K) → ∑' a : B, w a ≤ x) :
    ∑' a : A, w a ≤ ENNReal.ofReal (K.relIndex K' ^ card ι) * x := by sorry

variable [Field E] [NumberField E] [IsCMField E] [HasPrimitiveRoot5040 E] {c : (𝔸f E)ˣ}

lemma submoduleIndex_smul_intVectors (hc : ↑c ∈ Ô E) :
    submoduleIndex (c • intVectors (Ô E) ι) (intVectors (Ô E) ι) = genIndex c.val ^ card ι := by sorry

lemma submoduleIndex_smul_ne_zero (hc : (c : 𝔸f E) ∈ Ô E) :
    submoduleIndex (c • intVectors (Ô E) ι) (intVectors (Ô E) ι) ≠ 0 := by sorry

end ColouringCounts

end New.Filling

section ReducedPoints

open NumberField Matrix Set ENNReal

namespace New.Filling

lemma existsUnique_mul_unitriangular_mem {R : Type*} [CommRing R] {n : ℕ}
    (Γ : Subgroup (unitriangular (id : Fin n → Fin n) R)) (L : AddSubmonoid R) {D : Set R}
    (hD : ∀ w : R, ∃! l : L, (l : R) + w ∈ D)
    (h_onto : ∀ a b : Fin n, a < b → ∀ l ∈ L, ∃ γ : Γ,
      ((γ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) = 1 + single a b l)
    (h_mem : ∀ (γ : Γ) (a b : Fin n), a < b → (γ : GL (Fin n) R) a b ∈ L)
    (x : unitriangular (id : Fin n → Fin n) R) :
    ∃! γ : Γ, ∀ a b : Fin n, a < b → (x * γ : GL (Fin n) R) a b ∈ D := by sorry

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}
  {D : Set (InfinitePlace E → ℂ)}

lemma ratTriangle_eq_sum {u : S.G E} (hu : u ∈ besselU) (y : InfinitePlace E → 𝔰.G₁)
    (a b : Fin (𝔰.ϱ + 1)) (v : InfinitePlace E) :
    S.ratTriangle y a b v =
      ∑ l : Fin (𝔰.ϱ + 1), S.ratTriangle (S.ratToInf u * y) a l v * Φ v (frameMatrix u l b) := by sorry

theorem IsResidueDomain.exists_mul_mem_reducedPoints_iff_rightCoset [HasPrimitiveRoot5040 E]
    (hD : S.IsResidueDomain D) (c : S.Classes) (y : InfinitePlace E → 𝔰.G₁) :
    ∃ u₀ : S.classUnipotent c, ∀ u : S.classUnipotent c,
      S.ratToInf u * y ∈ S.reducedPoints D ↔ (u * u₀⁻¹).val ∈ S.classUnipotent₀ c := by sorry

theorem IsResidueDomain.isBoxPartitionOfUnity [S.IsAdmissible] [HasPrimitiveRoot5040 E]
    (hD : S.IsResidueDomain D) (c : S.Classes) :
    S.IsBoxPartitionOfUnity c ((S.reducedPoints D).indicator 1) := by sorry

end New.Filling

end ReducedPoints
