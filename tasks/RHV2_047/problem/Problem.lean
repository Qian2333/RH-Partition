import Lib.GLn.SchurModule.MinorBasis
import Lib.General.Groups.CongruenceSubgroups

namespace New

open MvPolynomial Finset Matrix «GL» Submodule Equiv Fintype Function Sigma

variable {Φ : Type}
  {R S F : Type _} [CommRing R] [CommRing S] [Fintype Φ]
  {n n' : Φ → Type} [∀ τ : Φ, Fintype (n τ)] [∀ τ : Φ, DecidableEq (n τ)]
  [∀ τ : Φ, Fintype (n' τ)] [∀ τ : Φ, DecidableEq (n' τ)] {κ : Φ → ℕ → ℕ}
  (e : Φ → ℕ) (g : ∀ τ : Φ, Matrix (n τ) (n τ) R) (x : ∀ τ : Φ, n τ → R)

omit [∀ τ : Φ, Fintype (n' τ)] [∀ τ : Φ, DecidableEq (n' τ)] in

lemma prod_tableauPoly_mem_nabla [DecidableEq Φ]
    {M : Φ → ℕ} {T : ∀ τ : Φ, Tableau (n' τ) (M τ) (κ τ)} :
    ∏ τ : Φ, tableauPoly R (Sigma.mk τ) (T τ) ∈ nabla R Sigma.fst (diagramWeight M κ) := by sorry

lemma exists_isTableauBasis {ι : Type} [Fintype ι] {M : ℕ} {k : ℕ → ℕ} :
    ∃ s : Finset (Tableau ι M k), IsTableauBasis s := by sorry

lemma isTableauBasis_epsilon {ι : Type} [Fintype ι] {M : ℕ} {k : ℕ → ℕ} :
    IsTableauBasis (Classical.epsilon IsTableauBasis : Finset (Tableau ι M k)) := by sorry

lemma linearIndependent_basisTableau {ι : Type} [Fintype ι] [DecidableEq ι] {M : ℕ} {k : ℕ → ℕ}
    (R : Type) [CommRing R] :
    LinearIndependent R fun T : BasisTableau ι M k ↦ tableauPoly R id T.val := by sorry

lemma exists_sum_basisTableau_smul_eq {ι : Type} [Fintype ι] [DecidableEq ι] {M : ℕ} {k : ℕ → ℕ}
    (R : Type) [CommRing R] (T : Tableau ι M k) :
    ∃ c : BasisTableau ι M k → R,
      ∑ U : BasisTableau ι M k, c U • tableauPoly R id U.val = tableauPoly R id T := by sorry

lemma sum_basisTableau_mul_alternant {ι : Type} [Fintype ι] [DecidableEq ι] {M : ℕ} {k : ℕ → ℕ}
    {a : ℕ} (e : Fin a ≃ ι) (x : ι → ℂ) :
    (∑ T : BasisTableau ι M k, ∏ h : Fin M, ∏ j : Fin (k h), ∏ s : Fin h, x (T.val h j s)) *
        alternant (x ∘ e) 0 =
      alternant (x ∘ e) fun i : ℕ ↦ ∑ h ∈ Finset.Ioo i M, k h := by sorry

lemma linearIndependent_nablaBasis [DecidableEq Φ] : LinearIndependent R (nablaBasis R n κ) := by sorry

omit [∀ τ : Φ, DecidableEq (n τ)] in

lemma isRegular_detPow {e : Φ → ℕ} : IsRegular (detPow R n e) := by sorry

omit [Fintype Φ]
  [∀ τ : Φ, DecidableEq (n τ)] [∀ τ : Φ, Fintype (n' τ)] [∀ τ : Φ, DecidableEq (n' τ)] in

lemma GL.rowSubst_minor (z : ∀ τ : Φ, Matrix (n' τ) (n τ) R) (τ : Φ)
    (I : Fin (Fintype.card (n τ)) → n' τ) :
    rowSubst z (minor R fun a : Fin (Fintype.card (n τ)) ↦ ⟨τ, I a⟩) =
      det ((z τ).submatrix I (rowEquivFin n τ).symm) •
        minor R fun a : Fin (Fintype.card (n τ)) ↦ ⟨τ, (rowEquivFin n τ).symm a⟩ := by sorry

@[simp]
lemma rowSubst_detPow : rowSubst g (detPow R n e) = (∏ τ : Φ, (g τ).det ^ e τ) • detPow R n e := by sorry

variable [DecidableEq Φ]

lemma nabla_le_span_nablaBasis_mul_detPow (e : Φ → ℕ) :
    nabla R Sigma.fst (diagramWeight (rankAt n) κ +
        ∑ τ : Φ, e τ • ∑ i ∈ range (rankAt n τ), Finsupp.single (τ, i) 1) ≤
      (Fintype.linearCombination R fun U : WeylIndexFamily n κ ↦
        nablaBasis R n κ U * detPow R n e).range := by sorry

lemma GL.nablaCombination_injective : Injective (nablaCombination (R := R) (n := n) κ) := by sorry

lemma range_nablaCombination : (nablaCombination κ).range = nablaFamily R n κ := by sorry

lemma sum_coords_nablaBasis {f : MatrixPoly (Sigma n) R} (hf : f ∈ nablaFamily R n κ) :
    ∑ i : WeylIndexFamily n κ, invFun (nablaCombination κ) f i • nablaBasis R n κ i = f := by sorry

lemma GL.linearIndependent_nablaBasis_mul_detPow :
    LinearIndependent R fun i : WeylIndexFamily n κ ↦ nablaBasis R n κ i * detPow R n e := by sorry

lemma GL.coord_mem_of_coeff_mem (A : AddSubgroup R) (e : Φ → ℕ) {f : MatrixPoly (Σ τ : Φ, n τ) R}
    {x : WeylIndexFamily n κ → R}
    (h_sum : ∑ j : WeylIndexFamily n κ, x j • (nablaBasis R n κ j * detPow R n e) = f)
    (h_coeff : ∀ d : (Σ τ : Φ, n τ) × ℕ →₀ ℕ, f.coeff d ∈ A) (i : WeylIndexFamily n κ) :
      x i ∈ A := by sorry

omit [Fintype Φ] [DecidableEq Φ] [∀ τ : Φ, DecidableEq (n τ)] in

@[simp]
lemma FitsRanks.refl : FitsRanks n n κ := by sorry

omit [Fintype Φ] [DecidableEq Φ] [∀ τ : Φ, DecidableEq (n τ)] in

@[simp]
lemma schurDetExp_self : schurDetExp n n κ = 0 := by sorry

lemma GL.schur_eq_of_expansion {M : Matrix (WeylIndexFamily n' κ) (WeylIndexFamily n κ) R}
    {z : ∀ τ : Φ, Matrix (n' τ) (n τ) R}
    (h_expand : ∀ i : WeylIndexFamily n' κ,
      ∑ j : WeylIndexFamily n κ, M i j • (nablaBasis R n κ j * detPow R n (schurDetExp n n' κ)) =
        rowSubst z (nablaBasis R n' κ i)) :
    schur κ z = M := by sorry

@[local simp]
lemma schur_diagonal_eq_prod :
    schur κ (fun τ : Φ ↦ diagonal (x τ)) =
      diagonal fun i : WeylIndexFamily n κ ↦
        ∏ τ : Φ, ∏ h : Fin (rankAt n τ), ∏ j : Fin (κ τ h), ∏ s : Fin h, x τ ((i τ).val h j s) := by sorry

lemma weyl_character {a : Φ → ℕ} (e : ∀ τ : Φ, Fin (a τ) ≃ n τ) (x : ∀ τ : Φ, n τ → ℂ) :
    (schur κ fun τ : Φ ↦ Matrix.diagonal (x τ)).trace *
        ∏ τ : Φ, (vandermonde (x τ ∘ e τ)).det =
      ∏ τ : Φ, det (of fun i j : Fin (a τ) ↦
        x τ (e τ i) ^ (diagramWeight (rankAt n) κ (τ, j.rev) + j)) := by sorry

@[simp]
lemma schur_one (hg : ∀ τ : Φ, g τ = 1) : schur κ g = 1 := by sorry

lemma schur_diagonal :
    schur κ (fun τ : Φ ↦ Matrix.diagonal (x τ)) =
      Matrix.diagonal fun i : WeylIndexFamily n κ ↦
        ∏ τ : Φ, ∏ a : n τ, x τ a ^ tableauWeight i τ a := by sorry

omit [DecidableEq Φ] [∀ τ : Φ, DecidableEq (n τ)] [∀ τ : Φ, DecidableEq (n' τ)] in

lemma GL.diagramWeight_eq_of_fitsRanks (h : FitsRanks n n' κ) :
    diagramWeight (rankAt n') κ =
      diagramWeight (rankAt n) κ +
        ∑ τ : Φ,
          schurDetExp n n' κ τ • ∑ i ∈ Finset.range (rankAt n τ), Finsupp.single ⟨τ, i⟩ 1 := by sorry

@[simp ← low] lemma sum_schur_smul_nablaBasis (h : FitsRanks n n' κ)
    (z : ∀ τ : Φ, Matrix (n' τ) (n τ) R) (i : WeylIndexFamily n' κ) :
    ∑ j : WeylIndexFamily n κ, schur κ z i j •
      (nablaBasis R n κ j * detPow R n (schurDetExp n n' κ)) =
      rowSubst z (nablaBasis R n' κ i) := by sorry

@[simp ←]
lemma schur_map (h_fits : FitsRanks n n' κ) (z : ∀ τ : Φ, Matrix (n' τ) (n τ) R)
    [FunLike F R S] [RingHomClass F R S] (φ : F) :
    schur κ (fun τ : Φ ↦ (z τ).map φ) = (schur κ z).map φ := by sorry

lemma map_schur (h_fits : FitsRanks n n' κ) (z : ∀ τ : Φ, Matrix (n' τ) (n τ) R)
    [FunLike F R S] [RingHomClass F R S] (φ : F) (i : WeylIndexFamily n' κ)
      (j : WeylIndexFamily n κ) :
    φ (schur κ z i j) = schur κ (fun τ : Φ ↦ of fun (a : n' τ) (b : n τ) ↦ φ (z τ a b)) i j := by sorry

@[simp ←]
lemma schur_mul_left (h_fits : FitsRanks n n' κ) (z : ∀ τ : Φ, Matrix (n' τ) (n τ) R)
    (g : ∀ τ : Φ, Matrix (n' τ) (n' τ) R) :
    (schur κ fun τ : Φ ↦ g τ * z τ) = schur κ g * schur κ z := by sorry

lemma schur_mul_right (h_fits : FitsRanks n n' κ) (z : ∀ τ : Φ, Matrix (n' τ) (n τ) R)
    (g : ∀ τ : Φ, Matrix (n τ) (n τ) R) :
    schur κ (fun τ : Φ ↦ z τ * g τ) =
      (∏ τ : Φ, (g τ).det ^ schurDetExp n n' κ τ) • (schur κ z * schur κ g) := by sorry

omit [Fintype Φ] [DecidableEq Φ] [∀ τ : Φ, DecidableEq (n τ)] [∀ τ : Φ, DecidableEq (n' τ)] in

private lemma schurDetExp_unit_eq (τ : Φ) :
    schurDetExp (fun _ : Unit ↦ n τ) (fun _ : Unit ↦ n' τ) (fun _ : Unit ↦ κ τ) () =
      schurDetExp n n' κ τ := by sorry

lemma schur_apply_eq_prod (h_fits : FitsRanks n n' κ) (z : ∀ τ : Φ, Matrix (n' τ) (n τ) R)
    (i : WeylIndexFamily n' κ) (j : WeylIndexFamily n κ) :
    schur κ z i j =
      ∏ τ : Φ, schur (fun _ : Unit ↦ κ τ) (fun _ : Unit ↦ z τ) (fun _ : Unit ↦ i τ)
        fun _ : Unit ↦ j τ := by sorry

lemma schur_smul (h_fits : FitsRanks n n' κ) (t : Φ → R) (z : ∀ τ : Φ, Matrix (n' τ) (n τ) R) :
    (schur κ fun τ : Φ ↦ t τ • z τ) =
      (∏ τ : Φ, t τ ^ ∑ i ∈ range (rankAt n' τ), i * κ τ i) • schur κ z := by sorry

end New

noncomputable def New.weylRep {Φ R : Type} [CommRing R] [Fintype Φ] [DecidableEq Φ]
    {n : Φ → Type} [∀ τ : Φ, Fintype (n τ)] [∀ τ : Φ, DecidableEq (n τ)] (κ : Φ → ℕ → ℕ)
    (e : Φ → ℤ) :
    ((τ : Φ) → GL (n τ) R) →* Matrix (WeylIndexFamily n κ) (WeylIndexFamily n κ) R :=
  MonoidHom.mk
    { toFun := fun g : ∀ τ : Φ, GL (n τ) R ↦
        (∏ τ : Φ, (g τ).det ^ e τ) • schur κ fun τ : Φ ↦ (g τ : Matrix (n τ) (n τ) R)
      map_one' := by simp }
    (by simp [mul_zpow, smul_mul_smul, Finset.prod_mul_distrib])

namespace New

variable {Φ : Type}
  {R : Type} [CommRing R] [Fintype Φ]
  {n : Φ → Type} {n' : Φ → Type _}
  {κ : Φ → ℕ → ℕ} [∀ τ : Φ, Fintype (n τ)] [∀ τ : Φ, DecidableEq (n τ)]
  [∀ τ : Φ, Fintype (n' τ)] [∀ τ : Φ, DecidableEq (n' τ)]

open MvPolynomial Finset Matrix «GL» Equiv Fintype

lemma tableau_col_injective [DecidableEq Φ] (i : WeylIndexFamily n κ) (τ : Φ) (h : Fin (rankAt n τ))
    (j : Fin (κ τ h)) :
    Function.Injective ((i τ).val h j) := by sorry

omit [Fintype Φ] in

lemma sum_tableauWeight (i : WeylIndexFamily n κ) (τ : Φ) :
    ∑ a : n τ, tableauWeight i τ a = ∑ h ∈ range (rankAt n τ), h * κ τ h := by sorry

lemma sum_tableauWeight_le [DecidableEq Φ] (i : WeylIndexFamily n κ) (τ : Φ) (A : Finset (n τ)) :

    ∑ a ∈ A, tableauWeight i τ a ≤ ∑ k ∈ range #A, diagramWeight (rankAt n) κ ⟨τ, k⟩ ∧

    (∑ k ∈ range #A, diagramWeight (rankAt n) κ ⟨τ, k⟩ ≤ ∑ a ∈ A, tableauWeight i τ a →
     ∀ (h : Fin (rankAt n τ)) (j : Fin (κ τ h)) (s : Fin h),
       (h : ℕ) ≤ #A → (i τ).val h j s ∈ A) := by sorry

omit [Fintype Φ] [∀ τ : Φ, DecidableEq (n τ)] [∀ τ : Φ, Fintype (n' τ)]
  [∀ τ : Φ, DecidableEq (n' τ)] in

lemma GL.eval_rowSubst (z : ∀ τ : Φ, Matrix (n' τ) (n τ) R) (y : ((τ : Φ) × n τ) × ℕ → R)
    (f : MatrixPoly ((τ : Φ) × n' τ) R) :
    eval y (rowSubst z f) = eval (fun x : ((τ : Φ) × n' τ) × ℕ ↦
      ∑ a : n x.1.fst, z x.1.fst x.1.snd a * y (⟨x.1.fst, a⟩, x.2)) f := by sorry

lemma schur_mulVec_weylEval [DecidableEq Φ]
    (h_fits : FitsRanks n n' κ) (z : (τ : Φ) → Matrix (n' τ) (n τ) R)
    (y : ((τ : Φ) × n τ) × ℕ → R) :
    (detPow R n (schurDetExp n n' κ)).eval y • schur κ z *ᵥ weylEval n κ y =
      weylEval n' κ fun x : ((τ : Φ) × n' τ) × ℕ ↦
        ∑ a : n x.1.fst, z x.1.fst x.1.snd a * y (⟨x.1.fst, a⟩, x.2) := by sorry

lemma schur_mulVec_weylEval_of_schurDetExp_eq_zero [DecidableEq Φ] (h_fits : FitsRanks n n' κ)
    (h_detExp : schurDetExp n n' κ = 0) (z : (τ : Φ) → Matrix (n' τ) (n τ) R)
    (y : ((τ : Φ) × n τ) × ℕ → R) :
    schur κ z *ᵥ weylEval n κ y =
      weylEval n' κ fun x : ((τ : Φ) × n' τ) × ℕ ↦
        ∑ a : n x.1.fst, z x.1.fst x.1.snd a * y (⟨x.1.fst, a⟩, x.2) := by sorry

omit [∀ τ : Φ, DecidableEq (n τ)] in

lemma weylKernel_mem_nablaFamily [DecidableEq Φ] (y : ((τ : Φ) × n τ) × ℕ → R) :
    weylKernel n κ y ∈ nablaFamily R n κ := by sorry

lemma GL.eval_weylKernel_permArray (e : ∀ τ : Φ, n τ ≃ Fin (rankAt n τ)) :
    (weylKernel n κ (permArray fun (τ : Φ) (a : n τ) ↦ (e τ a : ℕ))).eval
      (permArray fun (τ : Φ) (a : n τ) ↦ (e τ a : ℕ)) =
      (1 : R) := by sorry

lemma nablaBasis_eq_weylEval_smul_weylKernel_of_lt (e : ∀ τ : Φ, n τ ≃ Fin (rankAt n τ))
    (i : WeylIndexFamily n κ)
    (h_lt : ∀ (τ : Φ) (k : Fin (rankAt n τ)) (j : Fin (κ τ k)) (s : Fin k),
      e τ ((i τ).val k j s) < k) :
    nablaBasis R n κ i =
      (weylEval n κ (permArray fun (τ : Φ) (a : n τ) ↦ (e τ a : ℕ)) i : R) •
        weylKernel n κ (permArray fun (τ : Φ) (a : n τ) ↦ (e τ a : ℕ)) := by sorry

lemma weylEval_permArray_eq_zero_of_le (e : ∀ τ : Φ, n τ ≃ Fin (rankAt n τ))
    (i : WeylIndexFamily n κ) (τ : Φ) (k : Fin (rankAt n τ)) (j : Fin (κ τ k)) (s : Fin k)
    (h_le : k ≤ e τ ((i τ).val k j s)) :
    weylEval n κ (permArray fun (τ : Φ) (a : n τ) ↦ (e τ a : ℕ)) i = (0 : R) := by sorry

lemma map_nablaBasis_eq_map_weylKernel_mul_weylEval [DecidableEq Φ]
    (e : ∀ τ : Φ, n τ ≃ Fin (rankAt n τ))
    (i : WeylIndexFamily n κ) (φ : MatrixPoly (Σ τ : Φ, n τ) R →ₗ[R] R)
    (h_wt :
      φ (nablaBasis R n κ i) ≠ 0 →
      ∀ (τ : Φ) (a : n τ), diagramWeight (rankAt n) κ (τ, e τ a) ≤ tableauWeight i τ a) :
    φ (nablaBasis R n κ i) =
      φ (weylKernel n κ (permArray fun (τ : Φ) (a : n τ) ↦ (e τ a : ℕ))) *
        weylEval n κ (permArray fun (τ : Φ) (a : n τ) ↦ (e τ a : ℕ)) i := by sorry

lemma exists_equiv_schur_one_row_eq_symPowMatrix {a : ℕ} {m σ : Type} [Fintype m] [DecidableEq m]
    [Fintype σ] [DecidableEq σ] {k : ℕ → ℕ} (q : σ ≃ m) (h_card : 1 < Fintype.card m)
    (h_k_eq : ∀ i : ℕ, i > 0 → i < Fintype.card m → k i = if i = 1 then a else 0) :
    ∃ φ : WeylIndexFamily (fun _ : Unit ↦ m) (fun () ↦ k) ≃ Monomials σ a,
      ∀ (c : ℂ) (z : Matrix m m ℂ) (i j : WeylIndexFamily (fun _ : Unit ↦ m) fun _ : Unit ↦ k),
        c ^ a * schur (fun () ↦ k) (fun _ ↦ z) i j =
          symPowMatrix a (c • zᵀ.submatrix q q) (φ j) (φ i) := by sorry

end New

@[fun_prop]
lemma New.continuous_schur {Φ : Type} {n : Φ → Type} {κ : Φ → ℕ → ℕ} {R : Type} [Fintype Φ]
    [DecidableEq Φ] [∀ τ : Φ, Fintype (n τ)] [∀ τ : Φ, DecidableEq (n τ)] [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] :
    Continuous (schur κ : (∀ τ : Φ, Matrix (n τ) (n τ) R) →
      Matrix (WeylIndexFamily n κ) (WeylIndexFamily n κ) R) := by sorry

