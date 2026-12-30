import Lib.GLn.SchurModule.SchurNorm
import Lib.General.LinearAlgebra.BlockEmbeddings
import Lib.General.LinearAlgebra.MatrixNormBounds

namespace New

section Duality

open ComplexOrder Finset Matrix MvPolynomial «GL» SetLike Equiv

variable {Φ : Type} {n : Φ → Type} [Fintype Φ] [∀ τ, Fintype (n τ)]
  [∀ τ, DecidableEq (n τ)] {κ κ' : Φ → ℕ → ℕ}

lemma GL.sign_mul_det_complementary_minor {R m a b : Type*} [CommRing R] [Fintype m] [DecidableEq m]
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] {A : Matrix m m R} (hA : IsUnit A.det)
    (ρ : a ⊕ b ≃ m) (π : Equiv.Perm m) :
    π.sign * (A.submatrix (π ∘ ρ ∘ Sum.inr) (ρ ∘ Sum.inr)).det =
      A.det * (A⁻¹ᵀ.submatrix (π ∘ ρ ∘ Sum.inl) (ρ ∘ Sum.inl)).det := by sorry

omit [Fintype Φ] in

lemma GL.exists_squarePart_eq {R : Type} [CommRing R] (e : ∀ τ : Φ, n τ ≃ Fin (rankAt n τ))
    (A : ∀ τ : Φ, Matrix (n τ) (n τ) R) :
    ∃ y : (Σ τ : Φ, n τ) × ℕ → R, squarePart e y = A := by sorry

lemma GL.diagramWeight_zero_eq_sum_min_mul (N : Φ → ℕ) (κ : Φ → ℕ → ℕ) (τ : Φ) :
    diagramWeight N κ (τ, 0) = ∑ h : Fin (N τ), min 1 (h : ℕ) * κ τ h := by sorry

variable [DecidableEq Φ]

lemma GL.map_intCast_mul {R a b c : Type*} [CommRing R] [Fintype b] (A : Matrix a b ℤ)
    (B : Matrix b c ℤ) :
    (A * B).map (Int.cast : ℤ → R) = A.map (Int.cast : ℤ → R) * B.map (Int.cast : ℤ → R) := by sorry

lemma GL.complementary_columns_symm {N : ℕ} {c c' : ℕ → ℕ}
    (hc : ∀ h ∈ Ico 1 N, c' h = c (N - h)) : ∀ h ∈ Ico 1 N, c h = c' (N - h) := by sorry

lemma GL.prod_columns_eq_prod_complementary {M : Type*} [CommMonoid M] {N : ℕ} {c c' : ℕ → ℕ}
    (hc : ∀ h ∈ Ico 1 N, c' h = c (N - h)) (f : ∀ h : Fin N, Fin (c h) → M)
    (f' : ∀ h : Fin N, Fin (c' h) → M)
    (h_match : ∀ (h h' : Fin N) (j : Fin (c h)) (j' : Fin (c' h')),
      (h : ℕ) + h' = N → (j : ℕ) = j' → f h j = f' h' j')
    (h_empty : ∀ (h : Fin N) (j : Fin (c h)), (h : ℕ) = 0 → f h j = 1)
    (h_empty' : ∀ (h : Fin N) (j : Fin (c' h)), (h : ℕ) = 0 → f' h j = 1) :
    ∏ h : Fin N, ∏ j : Fin (c h), f h j = ∏ h : Fin N, ∏ j : Fin (c' h), f' h j := by sorry

noncomputable def columnComplement {N a b : ℕ} (hab : a + b = N) (I : IncreasingMap N a) :
    IncreasingMap N b :=
  have h_card : #(univ.image I.val)ᶜ = b := by
    simp [card_compl, card_image_of_injective _ I.property.injective, ← hab]
  ⟨(univ.image I.val)ᶜ.orderEmbOfFin h_card, OrderEmbedding.strictMono _⟩

lemma range_columnComplement {N a b : ℕ} (hab : a + b = N) (I : IncreasingMap N a) :
    Set.range (columnComplement hab I).val = (Set.range I.val)ᶜ := by sorry

lemma columnComplement_injective {N a b : ℕ} (hab : a + b = N) :
    (columnComplement hab : IncreasingMap N a → IncreasingMap N b).Injective := by sorry

lemma GL.exists_sign_minor_columnComplement {m : Type*} [Fintype m] [DecidableEq m] {N a b : ℕ}
    (hab : a + b = N) (e pos : m ≃ Fin N) (I : IncreasingMap N a) :
    ∃ u : ℤˣ, ∀ {R : Type} [CommRing R] {A : Matrix m m R}, IsUnit A.det →
      (u : ℤ) * (A.submatrix (pos.symm ∘ (columnComplement hab I).val)
          (e.symm ∘ Fin.castLE (Nat.le_of_add_left_le hab.le))).det =
        A.det * (A⁻¹ᵀ.submatrix (pos.symm ∘ I.val)
          (e.symm ∘ Fin.rev ∘ Fin.castLE (Nat.le_of_add_right_le hab.le))).det := by sorry

noncomputable def fillingComplement
    (hκ : ∀ τ : Φ, ∀ h ∈ Ico 1 (rankAt n τ), κ' τ h = κ τ (rankAt n τ - h))
    (T : ColumnFilling n κ) : ColumnFilling n κ' :=
  fun (τ : Φ) (h' : Fin (rankAt n τ)) (j : Fin (κ' τ h')) ↦
  if h_zero : (h' : ℕ) = 0 then ⟨Fin.elim0 ∘ Fin.cast h_zero, fun s ↦ (Fin.cast h_zero s).elim0⟩
  else columnComplement (a := rankAt n τ - h') (Nat.sub_add_cancel h'.is_le')
    (T τ ⟨rankAt n τ - h', by omega⟩
      (Fin.cast (hκ τ h' (mem_Ico.2 ⟨Nat.pos_of_ne_zero h_zero, h'.isLt⟩)) j))

omit [Fintype Φ] [DecidableEq Φ] [∀ τ, DecidableEq (n τ)] in

lemma fillingComplement_apply
    (hκ : ∀ τ : Φ, ∀ h ∈ Ico 1 (rankAt n τ), κ' τ h = κ τ (rankAt n τ - h))
    (T : ColumnFilling n κ) {τ : Φ} {h h' : Fin (rankAt n τ)} {j : Fin (κ τ h)}
    {j' : Fin (κ' τ h')} (hh : (h : ℕ) + h' = rankAt n τ) (hj : (j : ℕ) = j') :
    fillingComplement hκ T τ h' j' = columnComplement hh (T τ h j) := by sorry

omit [∀ τ, DecidableEq (n τ)] in

lemma fillingComplement_bijective
    (hκ : ∀ τ : Φ, ∀ h ∈ Ico 1 (rankAt n τ), κ' τ h = κ τ (rankAt n τ - h)) :
    (fillingComplement hκ).Bijective := by sorry

lemma GL.exists_star_matrix (e e' : ∀ τ : Φ, n τ ≃ Fin (rankAt n τ))
    (h_rev : ∀ (τ : Φ) (a : n τ), e' τ a = (e τ a).rev)
    (hκ : ∀ τ : Φ, ∀ h ∈ Ico 1 (rankAt n τ), κ' τ h = κ τ (rankAt n τ - h)) :
    ∃ P : Matrix (ColumnFilling n κ) (ColumnFilling n κ') ℤ,
      Pᵀ * P = 1 ∧
      ∀ (R : Type) [CommRing R] (y z : (Σ τ : Φ, n τ) × ℕ → R),
        (∀ τ : Φ, IsUnit (squarePart e y τ).det) →
        (∀ τ : Φ, squarePart e' z τ = (squarePart e y τ)⁻¹ᵀ) →
        P.map (Int.cast : ℤ → R) *ᵥ fillingMatrixOver R n κ' *ᵥ weylEval n κ' y =
          (∏ τ : Φ, (squarePart e y τ).det ^ diagramWeight (rankAt n) κ (τ, 0)) •
            fillingMatrixOver R n κ *ᵥ weylEval n κ z := by sorry

lemma GL.exists_int_duality_matrix (e e' : ∀ τ : Φ, n τ ≃ Fin (rankAt n τ))
    (h_rev : ∀ (τ : Φ) (a : n τ), e' τ a = (e τ a).rev)
    (hκ : ∀ τ : Φ, ∀ h ∈ Ico 1 (rankAt n τ), κ' τ h = κ τ (rankAt n τ - h)) :
    ∃ (P : Matrix (ColumnFilling n κ) (ColumnFilling n κ') ℤ)
      (J : Matrix (WeylIndexFamily n κ) (WeylIndexFamily n κ') ℤ),
      Pᵀ * P = 1 ∧
      fillingMatrix n κ * J = P * fillingMatrix n κ' ∧
      ∀ (R : Type) [CommRing R] (g : ∀ τ : Φ, Matrix (n τ) (n τ) R), (∀ τ : Φ, IsUnit (g τ).det) →
        J.map (Int.cast : ℤ → R) *ᵥ schur κ' g *ᵥ weylEval n κ' (permArray e) =
          (∏ τ : Φ, (g τ).det ^ diagramWeight (rankAt n) κ (τ, 0)) •
            schur κ (fun τ : Φ ↦ (g τ)⁻¹ᵀ) *ᵥ weylEval n κ (permArray e') := by sorry

structure GL.IsDualIsometry (e : ∀ τ : Φ, n τ ≃ Fin (rankAt n τ))
    (J : Matrix (WeylIndexFamily n κ) (WeylIndexFamily n κ') ℤ) : Prop where

  exists_inv : ∃ K : Matrix (WeylIndexFamily n κ') (WeylIndexFamily n κ) ℤ, J * K = 1 ∧ K * J = 1

  gram_eq : Jᵀ * weylGram n κ * J = weylGram n κ'

  mulVec_weylEval (R : Type) [Field R] [CharZero R] :
    J.map (Int.cast : ℤ → R) *ᵥ weylEval n κ' (permArray e) =
      weylEval n κ (permArray fun (τ : Φ) (a : n τ) ↦ (e τ a).rev)

  equivariant {R : Type} [Field R] [CharZero R] (g : ∀ τ : Φ, GL (n τ) R) :
    schur κ (fun τ : Φ ↦ (g τ)⁻¹.valᵀ) * J.map (Int.cast : ℤ → R) =
      J.map (Int.cast : ℤ → R) * weylRep κ' (fun τ : Φ ↦ -(∑ h ∈ Ico 1 (rankAt n τ), κ τ h : ℕ)) g

lemma exists_isDualIsometry (e : ∀ τ : Φ, n τ ≃ Fin (rankAt n τ))
    (hκ : ∀ τ : Φ, ∀ h ∈ Ico 1 (rankAt n τ), κ' τ h = κ τ (rankAt n τ - h)) :
    ∃ J : Matrix (WeylIndexFamily n κ) (WeylIndexFamily n κ') ℤ, IsDualIsometry e J := by sorry

lemma exists_dual_isometry (e e' : ∀ τ : Φ, n τ ≃ Fin (rankAt n τ))
    (h_rev : e' = fun τ : Φ ↦ (e τ).trans Fin.revPerm)
    (hκ : ∀ τ : Φ, ∀ h ∈ Ico 1 (rankAt n τ), κ' τ h = κ τ (rankAt n τ - h)) :
    ∃ (J : Matrix (WeylIndexFamily n κ) (WeylIndexFamily n κ') ℤ)
      (K : Matrix (WeylIndexFamily n κ') (WeylIndexFamily n κ) ℤ),
      J * K = 1 ∧ K * J = 1 ∧
      Jᵀ * weylGram n κ * J = weylGram n κ' ∧
      ∀ (R : Type) [Field R] [CharZero R],
        J.map (Int.cast : ℤ → R) *ᵥ weylEval n κ' (permArray e) = weylEval n κ (permArray e') ∧
        ∀ g : ∀ τ : Φ, GL (n τ) R,
          schur κ (fun τ : Φ ↦ (g τ)⁻¹.valᵀ) * J.map (Int.cast : ℤ → R) =
            J.map (Int.cast : ℤ → R) *
              weylRep κ' (fun τ : Φ ↦ -(∑ h ∈ Ico 1 (rankAt n τ), κ τ h : ℕ)) g := by sorry

lemma GL.exists_weylGram_mul_eq_hookNumber_dual_smul
    (hκ : ∀ τ : Φ, ∀ h ∈ Ico 1 (rankAt n τ), κ' τ h = κ τ (rankAt n τ - h)) :
    ∃ B : Matrix (WeylIndexFamily n κ) (WeylIndexFamily n κ) ℤ,
      weylGram n κ * B = hookNumber κ' (rankAt n) • 1 := by sorry

lemma GL.exists_toPoly_eq_hookNumber_dual_smul {R : Type} [CommRing R]
    (hκ : ∀ τ : Φ, ∀ h ∈ Ico 1 (rankAt n τ), κ' τ h = κ τ (rankAt n τ - h))
    {f : MatrixPoly (Sigma n) R} (hf : f ∈ nablaFamily R n κ) :
    ∃ ζ : WeylIndexFamily n κ → R, toPoly n κ ζ = hookNumber κ' (rankAt n) • f := by sorry

end Duality

section MixedCartan

open Finset Matrix Kronecker Fintype «GL»

variable {Φ : Type _} (n : Type _) [Fintype Φ] [DecidableEq Φ] [Fintype n] [DecidableEq n]
  (kp km l : Φ → ℕ → ℕ)

abbrev mixedWeight (τ : Φ) (i : ℕ) : ℕ := kp τ i + km τ (Fintype.card n - i)

noncomputable abbrev GL.weylEvalAt (R : Type) [CommRing R] (κ : Φ → ℕ → ℕ)
    (p : Fin (Fintype.card n) → ℕ) : WeylIndex n κ → R :=
  weylEval (R := R) (fun _ : Φ ↦ n) κ (permArray fun (_ : Φ) (a : n) ↦ p (Fintype.equivFin n a))

structure GL.MixedCartanEmbedding where

  matrix : Matrix (WeylIndex n kp × WeylIndex n km) (WeylIndex n l) ℤ

  hasLeftInv : HasLeftInv matrix

  gram_eq :
    matrixᵀ * weylGram (fun _ : Φ ↦ n) kp ⊗ₖ weylGram (fun _ : Φ ↦ n) km * matrix =
      weylGram (fun _ : Φ ↦ n) l

  top (R : Type) [Field R] [CharZero R] :
      matrix.map ((↑) : ℤ → R) *ᵥ weylEvalAt n R l Fin.val =
        (vecMulVec (weylEvalAt n R km fun i : Fin (Fintype.card n) ↦ (i.rev : ℕ))
          (weylEvalAt n R kp Fin.val)).vec

  intertwines {R : Type} [Field R] [CharZero R] (g : Φ → GL n R)
    (v : WeylIndexFamily (fun _ : Φ ↦ n) l → R) :
      matrix.map ((↑) : ℤ → R) *ᵥ
          weylRep l (fun τ : Φ ↦ -((∑ i ∈ Ico 1 (Fintype.card n), km τ i : ℕ) : ℤ)) g *ᵥ v =
        schur kp (fun τ : Φ ↦ (g τ : Matrix n n R)) ⊗ₖ schur km (fun τ : Φ ↦ (g τ)⁻¹.valᵀ) *ᵥ
          matrix.map ((↑) : ℤ → R) *ᵥ v

lemma nonempty_mixedCartanEmbedding :
    Nonempty (MixedCartanEmbedding n kp km (mixedWeight n kp km)) := by sorry

noncomputable def mixedCartan : MixedCartanEmbedding n kp km (mixedWeight n kp km) :=
  (nonempty_mixedCartanEmbedding n kp km).some

end MixedCartan

end New

namespace New.Rows

open Finset Matrix Fintype Kronecker Sum «GL»

variable {Φ n N m R L : Type} [CommRing R] [Fintype Φ] [DecidableEq Φ] [Fintype n]
  [Fintype N] [Fintype m] {kp km : Φ → ℕ → ℕ} [NormedField L] [IsUltrametricDist L]

omit [Fintype n] in

lemma _root_.New.map_intCast_mul_mulVec (A : Matrix n m ℤ) (B : Matrix m N ℤ) (v : N → R) :
    (A * B).map (↑) *ᵥ v = A.map (↑) *ᵥ B.map (↑) *ᵥ v := by sorry

noncomputable def mixedCartanLeftInv {Φ : Type} (n : Type) [Fintype Φ] [DecidableEq Φ] [Fintype n]
    [DecidableEq n] (kp km : Φ → ℕ → ℕ) :
    Matrix (WeylIndex n (mixedWeight n kp km)) (WeylIndex n kp × WeylIndex n km) ℤ :=
  (mixedCartan n kp km).hasLeftInv.choose

lemma mixedCartanLeftInv_mul [DecidableEq n] :
    mixedCartanLeftInv n kp km * (mixedCartan n kp km).matrix = 1 := by sorry

lemma mixedCartanLeftInv_mulVec_mixedCartan_mulVec [DecidableEq n]
    {η : WeylIndex n (mixedWeight n kp km) → R} :
    (mixedCartanLeftInv n kp km).map ((↑) : ℤ → R) *ᵥ
      (mixedCartan n kp km).matrix.map (↑) *ᵥ η = η := by sorry

lemma _root_.Matrix.kronecker_mulVec_vec_transpose_vecMulVec {ι ι' κ κ' S : Type} [CommSemiring S]
    [Fintype ι] [Fintype κ] (P : Matrix ι' ι S) (Q : Matrix κ' κ S) (a : ι → S) (b : κ → S) :
    (P ⊗ₖ Q) *ᵥ (vecMulVec a b)ᵀ.vec = (vecMulVec (P *ᵥ a) (Q *ᵥ b))ᵀ.vec := by sorry

lemma _root_.Matrix.star_vec_transpose_vecMulVec_dotProduct {ι κ S : Type} [CommSemiring S]
    [StarRing S] [Fintype ι] [Fintype κ] (a c : ι → S) (b d : κ → S) :
    star (vecMulVec a b)ᵀ.vec ⬝ᵥ (vecMulVec c d)ᵀ.vec = (star a ⬝ᵥ c) * (star b ⬝ᵥ d) := by sorry

lemma norm_schur_mulVec_le [DecidableEq n] [DecidableEq N]
    (hF : FitsRanks (fun _ : Φ ↦ N) (fun _ : Φ ↦ n) kp)
    {A : Φ → Matrix n N L} (hA : ∀ (τ : Φ) (i : n) (j : N), ‖A τ i j‖ ≤ 1)
    (v : WeylIndex N kp → L) : ‖schur kp A *ᵥ v‖ ≤ ‖v‖ := by sorry

abbrev HasColumnsBelow {Φ : Type} (n N : Type) [Fintype n] [Fintype N] (kp : Φ → ℕ → ℕ) : Prop :=
  FitsRanks (fun _ : Φ ↦ N) (fun _ : Φ ↦ n) kp ∧
    schurDetExp (fun _ : Φ ↦ N) (fun _ : Φ ↦ n) kp = 0

omit [Fintype Φ] [DecidableEq Φ] in

lemma HasColumnsBelow.fitsRanks (hkp : HasColumnsBelow n N kp) :
    FitsRanks (fun _ : Φ ↦ N) (fun _ : Φ ↦ n) kp := by sorry

omit [Fintype Φ] [DecidableEq Φ] in

lemma HasColumnsBelow.schurDetExp_eq_zero (hkp : HasColumnsBelow n N kp) :
    schurDetExp (fun _ : Φ ↦ N) (fun _ : Φ ↦ n) kp = 0 := by sorry

variable [DecidableEq n] [DecidableEq N] [DecidableEq m] (ε : N ⊕ m ≃ n)

noncomputable def cartanProduct (g : Φ → GL n R) :
    (WeylIndex N kp → R) →ₗ[R] (WeylIndex m km → R) →ₗ[R] WeylIndex n (mixedWeight n kp km) → R :=
  ((vecMulVecBilin R R).compl₁₂ (schur kp fun τ : Φ ↦ (g τ).val.submatrix id (ε ∘ inl)).mulVecLin
      (schur km fun τ : Φ ↦ (g τ)⁻¹.valᵀ.submatrix id (ε ∘ inr)).mulVecLin).compr₂
    (((mixedCartanLeftInv n kp km).map (↑)).mulVecLin ∘ₗ
      LinearMap.pi fun p : WeylIndex n kp × WeylIndex n km ↦ entryLinearMap R R p.1 p.2)

lemma cartanProduct_apply (g : Φ → GL n R) (y : WeylIndex N kp → R) (η : WeylIndex m km → R) :
    cartanProduct ε g y η = (mixedCartanLeftInv n kp km).map (↑) *ᵥ
      (vecMulVec (schur kp (fun τ : Φ ↦ (g τ).val.submatrix id (ε ∘ inl)) *ᵥ y)
        (schur km (fun τ : Φ ↦ (g τ)⁻¹.valᵀ.submatrix id (ε ∘ inr)) *ᵥ η))ᵀ.vec := by sorry

lemma HasColumnsBelow.schur_mul_schur (hkp : HasColumnsBelow n N kp) (A : Φ → Matrix n N R)
    (B : Φ → Matrix N N R) : schur kp A * schur kp B = schur kp fun τ : Φ ↦ A τ * B τ := by sorry

lemma map_cartanProduct (hkp : HasColumnsBelow n N kp) (hkm : HasColumnsBelow n m km)
    (ε : N ⊕ m ≃ n) {K : Type} [Field K] [CharZero K] (y : WeylIndex N kp → ℂ)
    (η : WeylIndex m km → ℂ) (f : ℂ →+* K) :
    f ∘ cartanProduct ε 1 y η = cartanProduct ε 1 (f ∘ y) (f ∘ η) := by sorry

lemma mixedCartan_mulVec_cartanProduct {Φ n N m : Type} [Fintype Φ] [DecidableEq Φ] [Fintype n]
    [DecidableEq n] [Fintype N] [DecidableEq N] [Fintype m] [DecidableEq m] {kp km : Φ → ℕ → ℕ}
    (hkp : HasColumnsBelow n N kp) (hkm : HasColumnsBelow n m km)
    (ε : N ⊕ m ≃ n) {K : Type} [Field K] [CharZero K] (y : WeylIndexFamily (fun _ : Φ ↦ N) kp → K)
    (η : WeylIndexFamily (fun _ : Φ ↦ m) km → K) :
    (mixedCartan n kp km).matrix.map (↑) *ᵥ cartanProduct ε 1 y η =
      (vecMulVec (schur kp (fun _ : Φ ↦ inclMatrix K (ε ∘ inl)) *ᵥ y)
        (schur km (fun _ : Φ ↦ inclMatrix K (ε ∘ inr)) *ᵥ η))ᵀ.vec := by sorry

lemma weylRep_mulVec_cartanProduct (hkp : HasColumnsBelow n N kp) (hkm : HasColumnsBelow n m km)
    (ε : N ⊕ m ≃ n) {K : Type} [Field K] [CharZero K] (y : WeylIndex N kp → K)
    (η : WeylIndex m km → K) (g : Φ → GL n K) :
    weylRep (mixedWeight n kp km) (fun τ : Φ ↦ -∑ i ∈ Ico 1 (Fintype.card n), km τ i)
        g *ᵥ cartanProduct ε 1 y η = cartanProduct ε g y η := by sorry

lemma weylNormSq_cartanProduct (hkp : HasColumnsBelow n N kp) (hkm : HasColumnsBelow n m km)
    (ε : N ⊕ m ≃ n) (y : WeylIndex N kp → ℂ) (η : WeylIndex m km → ℂ) :
    weylNormSq (cartanProduct ε 1 y η) = weylNormSq y * weylNormSq η := by sorry

end New.Rows

section DualWeights

open NumberField Matrix Finset Fintype

namespace New

section Parameter

variable {Φ n : Type} [Fintype Φ] [Fintype n] {κ κ' : Φ → ℕ → ℕ} {e e' : Φ → ℤ} {l : Φ → n → ℤ}

lemma hcParameter_sub_succ {N p : ℕ} (w : Φ) (hp : p + 1 < N) :
    hcParameter κ e N w p - hcParameter κ e N w (p + 1) = 2 * κ w (p + 1) + 2 := by sorry

lemma IsHCParam.hcParameter_rev (hl : IsHCParam κ e l) (hl_neg : IsHCParam κ' e' (-l)) (w : Φ)
    {p q : ℕ} (hpq : p + q + 1 = card n) :
    hcParameter κ' e' (card n) w p = -hcParameter κ e (card n) w q := by sorry

lemma IsHCParam.columns_eq_of_neg (hl : IsHCParam κ e l) (hl_neg : IsHCParam κ' e' (-l)) (w : Φ)
    {j : ℕ} (hj : j ∈ Ico 1 (card n)) : κ w j = κ' w (card n - j) := by sorry

lemma IsHCParam.add_eq_neg_sum_of_neg [Nonempty n] (hl : IsHCParam κ e l)
    (hl_neg : IsHCParam κ' e' (-l)) (w : Φ) : e' w + e w = -∑ j ∈ Ico 1 (card n), (κ' w j : ℤ) := by sorry

end Parameter

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {κ κ' : InfinitePlace E → ℕ → ℕ} {e e' : InfinitePlace E → ℤ} {l : InfinitePlace E → n → ℤ}

variable (κ κ' e e' l) in

structure IsDualPairing (A : Matrix (WeylIndex n κ') (WeylIndex n κ) ℤ) : Prop where

  invariant (R : Type) [Field R] [CharZero R] (g : InfinitePlace E → GL n R)
    (v' : WeylIndex n κ' → R) (v : WeylIndex n κ → R) :
    weylRep κ' e' g *ᵥ v' ⬝ᵥ A.map (↑) *ᵥ weylRep κ e g *ᵥ v = v' ⬝ᵥ A.map (↑) *ᵥ v

  ofAlgForm_eq_bilin (s : n → ℤˣ) (η : AlgForm n κ' e') (x : GInf E s) (g : Gf E n) :
    ofAlgForm (-l) s η (x, g) = (dotProductBilin ℂ ℂ).compl₂ (A.map (↑)).mulVecLin (η.val g)
      (conjWeylRep κ e x (highestVector κ l))

  exists_mul_eq_hookNumber :
    ∃ C : Matrix (WeylIndex n κ) (WeylIndex n κ') ℤ, ∀ v : WeylIndex n κ → ℂ,
      C.map (↑) *ᵥ A.map (↑) *ᵥ v = (hookNumber κ' (rankAt fun _ ↦ n) : ℂ) • v

  exists_eq_gramForm (v : WeylIndex n κ → ℂ) :
    ∃ v' : WeylIndex n κ' → ℂ, weylNormSq v' = weylNormSq v ∧
      ∀ u : WeylIndex n κ' → ℂ, u ⬝ᵥ A.map (↑) *ᵥ v = gramForm v' u

lemma IsDualPairing.ofAlgForm_apply {A : Matrix (WeylIndex n κ') (WeylIndex n κ) ℤ}
    (hA : IsDualPairing κ κ' e e' l A) (s : n → ℤˣ) (η : AlgForm n κ' e') (x : GInf E s)
    (g : Gf E n) :
    ofAlgForm (-l) s η (x, g) = η.val g ⬝ᵥ A.map (↑) *ᵥ conjWeylRep κ e x (highestVector κ l) := by sorry

lemma exists_isDualPairing_of_isHCParam [Nonempty n] (hl : IsHCParam κ e l)
    (hl_neg : IsHCParam κ' e' (-l)) :
    ∃ A : Matrix (WeylIndex n κ') (WeylIndex n κ) ℤ, IsDualPairing κ κ' e e' l A := by sorry

end New

end DualWeights
