import Lib.GLn.SchurModule.SchurOrthogonality
import Lib.General.LinearAlgebra.Eigenvalues

noncomputable section

namespace New.Orbital

section LaurentAlternants

open Matrix Finset Int AddMonoidAlgebra UnitAddTorus AddCircle Equiv Function HCParam

variable {n : Type} [Fintype n] [DecidableEq n]

def torusEval (x : n → Circle) : ℂ[n → ℤ] →ₐ[ℂ] ℂ :=
  lift ℂ ℂ (n → ℤ)
    { toFun (γ : Multiplicative (n → ℤ)) := ∏ a : n, (x a : ℂ) ^ γ.toAdd a
      map_one' := by simp
      map_mul' := by simp [zpow_add₀, prod_mul_distrib] }

omit [DecidableEq n] in

lemma torusEval_eq_sum (x : n → Circle) (P : ℂ[n → ℤ]) :
    torusEval x P = P.coeff.sum fun (γ : n → ℤ) (c : ℂ) ↦ c * ∏ a : n, (x a : ℂ) ^ γ a := by sorry

def oppositePairs (ε : n → ℤˣ) : Finset (n × n) :=
  univ.filter (ε · = 1) ×ˢ univ.filter (ε · ≠ 1)

omit [DecidableEq n] in
lemma mem_oppositePairs {ε : n → ℤˣ} {p : n × n} :
    p ∈ oppositePairs ε ↔ ε p.1 = 1 ∧ ε p.2 ≠ 1 := by sorry

def alternant (ε : n → ℤˣ) (l : n → ℤ) : ℂ[n → ℤ] :=
  ∑ w : Perm n, if ε ∘ w = ε then AddMonoidAlgebra.single (l ∘ w) w.sign else 0

def IsWeylAntisymm (ε : n → ℤˣ) (t : (n → ℤ) → ℂ) : Prop :=
  ∀ w : Perm n, ε ∘ w = ε → ∀ γ : n → ℤ, t (γ ∘ w) = w.sign * t γ

def leadingMonomials (l : n → ℤ) : Submonoid (Multiplicative (n → ℤ) × ℂ[n → ℤ]) where
  carrier :=
    {p : Multiplicative (n → ℤ) × ℂ[n → ℤ] |
      p.2.coeff p.1.toAdd = 1 ∧
      ∀ γ : n → ℤ, p.2.coeff γ ≠ 0 → 0 ≤ γ ∧ (γ = p.1.toAdd ∨ l ⬝ᵥ γ < l ⬝ᵥ p.1.toAdd)}
  mul_mem' {a b} := by

    have h_supp (γ : n → ℤ) (hγ : (a.2 * b.2).coeff γ ≠ 0) :
        ∃ y : n → ℤ, a.2.coeff y ≠ 0 ∧ ∃ z : n → ℤ, b.2.coeff z ≠ 0 ∧ y + z = γ := by
      simpa [mem_add] using a.2.support_coeff_mul_subset b.2 (Finsupp.mem_support_iff.2 hγ)
    simp
    grind [UniqueAdd, add_nonneg, coeff_mul_add_of_uniqueAdd, dotProduct_add,
      dotProduct_add l a.1.toAdd b.1.toAdd]
  one_mem' := by simp [← Finsupp.mem_support_iff]

omit [DecidableEq n] in
lemma mem_leadingMonomials_iff (l : n → ℤ) {a : n → ℤ} {P : ℂ[n → ℤ]} :
    (Multiplicative.ofAdd a, P) ∈ leadingMonomials l ↔
      P.coeff a = 1 ∧ ∀ γ : n → ℤ, P.coeff γ ≠ 0 → 0 ≤ γ ∧ (γ = a ∨ l ⬝ᵥ γ < l ⬝ᵥ a) := by sorry

lemma single_sub_single_mem_leadingMonomials (l : n → ℤ) {a b : n} (h_lt : l b < l a) :
    (Multiplicative.ofAdd (Pi.single a 1),
      (.single (Pi.single a 1) 1 - .single (Pi.single b 1) 1 : ℂ[n → ℤ])) ∈ leadingMonomials l := by sorry

variable {ε : n → ℤˣ} (l : HCParam ε) (r : ℤˣ → ℤˣ → Prop) [DecidableRel r]
  {ν : n → ℤ} {P Q : ℂ[n → ℤ]} (w : Perm n)

def _root_.New.HCParam.rootProd : ℂ[n → ℤ] :=
  ∏ a : n, ∏ b : n with r (ε a) (ε b) ∧ l b < l a,
    (.single (Pi.single a 1) 1 - .single (Pi.single b 1) 1)

def _root_.New.HCParam.lowerCount (a : n) : ℤ := (#{b : n | r (ε a) (ε b) ∧ l b < l a} : ℤ)

omit [DecidableEq n] in
lemma _root_.New.HCParam.lowerCount_nonneg (a : n) : 0 ≤ l.lowerCount r a := by sorry

omit [DecidableEq n] in
lemma _root_.New.HCParam.lowerCount_le_card (a : n) : l.lowerCount r a ≤ Fintype.card n := by sorry

lemma rootProd_mem_leadingMonomials (o : n → ℤ) (h_order : ∀ a b : n, l b < l a → o b < o a) :
    (Multiplicative.ofAdd (l.lowerCount r), l.rootProd r) ∈ leadingMonomials o := by sorry

lemma torusEval_rootProd (x : n → Circle) :
    torusEval x (l.rootProd r) =
      ∏ a : n, ∏ b : n with r (ε a) (ε b) ∧ l b < l a, (x a - x b : ℂ) := by sorry

lemma torusEval_rootProd_ne_zero {x : n → Circle} (hx : Injective x) :
    torusEval x (l.rootProd r) ≠ 0 := by sorry

lemma alternant_apply (γ : n → ℤ) :
    (alternant ε ν).coeff γ = ∑ w : Perm n, if ε ∘ w = ε ∧ ν ∘ w = γ then (w.sign : ℂ) else 0 := by sorry

lemma torusEval_alternant (x : n → Circle) :
    torusEval x (alternant ε ν) =
      det (Matrix.of fun a b : n ↦ if ε a = ε b then (x a : ℂ) ^ ν b else 0) := by sorry

section

omit [DecidableEq n]

@[fun_prop]
lemma continuous_torusEval : Continuous fun x : n → Circle ↦ torusEval x P := by sorry

lemma eq_of_torusEval_eq (h_eval : ∀ x : n → Circle, torusEval x P = torusEval x Q) : P = Q := by sorry

lemma denseRange_torusEval :
    DenseRange fun P : ℂ[n → ℤ] ↦ ContinuousMap.mk fun x : n → Circle ↦ torusEval x P := by sorry

lemma torusEval_comp_perm (x : n → Circle) :
    torusEval (x ∘ w) P = torusEval x ⟨P.coeff.equivMapDomain (w.arrowCongr 1)⟩ := by sorry

lemma torusEval_comp_eq_mul_iff {c : ℂ} :
    (∀ x : n → Circle, torusEval (x ∘ w) P = c * torusEval x P) ↔
      ∀ ν : n → ℤ, P.coeff (ν ∘ w) = c * P.coeff ν := by sorry

end

lemma isWeylAntisymm_alternant : IsWeylAntisymm ε (alternant ε ν).coeff := by sorry

lemma apply_comp_perm_of_conj_invariant {w : Perm n} (x : n → Circle) (hw : ε ∘ w = ε)
    {d : maxCompactU ε → ℂ} {f : (n → Circle) → ℂ}
    (h_inv : ∀ (y : maxCompactU ε) (x : n → Circle), d (y * diagTorusK x * y⁻¹) = f x) :
    f (x ∘ w) = f x := by sorry

lemma torusEval_rootProd_noncompact {l : HCParam ε} (hl : l.Injective) (x : n → Circle) :
    torusEval x (l.rootProd Ne) =
      (∏ p ∈ oppositePairs ε, if l p.2 < l p.1 then 1 else -1) *
        ∏ p ∈ oppositePairs ε, (x p.1 - x p.2 : ℂ) := by sorry

lemma torusEval_rootProd_noncompact_comp {l : HCParam ε} {w : Perm n} (hl : l.Injective)
    (hw : ε ∘ w = ε) (x : n → Circle) :
    torusEval (x ∘ w) (l.rootProd Ne) = torusEval x (l.rootProd Ne) := by sorry

lemma alternant_coeff_of_isKDominant {l : HCParam ε} {ν ν' : n → ℤ} (hl : l.Injective)
    (hν : IsKDominant ε (-l) ν) (hν' : IsKDominant ε (-l) ν') :
    (alternant ε (ν + l.lowerCount Eq)).coeff (ν' + l.lowerCount Eq) = if ν' = ν then 1 else 0 := by sorry

lemma exists_perm_comp_eq_and_apply_le_apply {l : HCParam ε} (hl : l.Injective) (γ : n → ℤ) :
    ∃ w : Perm n, ε ∘ w = ε ∧ ∀ a b : n, ε a = ε b → l a ≤ l b → γ (w a) ≤ γ (w b) := by sorry

omit [DecidableEq n] in

lemma isKDominant_sub_lowerCount {l : HCParam ε} (hl : l.Injective) {γ : n → ℤ}
    (h_strict : ∀ a b : n, ε a = ε b → l a < l b → γ a < γ b) :
    IsKDominant ε (-l) (γ - l.lowerCount Eq) := by sorry

lemma exists_sign_isKDominant {l : HCParam ε} (hl : l.Injective) (γ : n → ℤ) :
    ∃ (s : ℤ) (ν : n → ℤ), IsKDominant ε (-l) ν ∧
      ∀ t : (n → ℤ) → ℂ, IsWeylAntisymm ε t → t γ = s * t (ν + l.lowerCount Eq) := by sorry

end LaurentAlternants

section WeylCharacterK

open Matrix Finset Complex DiscreteSeries Equiv HCParam BlockTriangular

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} {l ν : HCParam (n := n) ε}

noncomputable def _root_.New.HCParam.kTypeChar (ν : HCParam ε) : C(maxCompactU ε, ℂ) where
  toFun g := (∫ y : maxCompactU ε, weightMinors ν (y⁻¹ * g * y).1 ∂haarK ε) / ν.kTypeNormSq
  continuous_toFun := by

    rw [← (haarK ε).restrict_univ]
    exact (continuous_parametric_integral_of_continuous (by fun_prop (disch :=
      simp [GeneralLinearGroup.det_ne_zero]))
        isCompact_univ).div_const _

lemma exists_maxCompactU_of_blocks
    (g : ∀ τ : ℤˣ, Matrix {i : n // ε i = τ} {i : n // ε i = τ} ℂ)
    (h : ∀ τ : ℤˣ, (g τ)ᴴ * g τ = 1) :
    ∃ y : maxCompactU ε,
      (y : Matrix n n ℂ) = reindex (sigmaFiberEquiv ε) (sigmaFiberEquiv ε) (blockDiagonal' g) ∧
        (y : Matrix n n ℂ).toSquareBlock ε = g := by sorry

omit [DecidableEq n] in

lemma exists_eq_const_add_partition (hν : IsKDominant ε (-l) ν)
    (q : ∀ τ : ℤˣ, Fin (Fintype.card {i : n // ε i = τ}) ≃ {i : n // ε i = τ})
    (hq : ∀ (τ : ℤˣ) (a b : Fin (Fintype.card {i : n // ε i = τ})),
      l (q τ a) < l (q τ b) ↔ a < b) :
    ∃ (κ : ℤˣ → ℕ → ℕ) (e : ℤˣ → ℤ),
      ∀ (τ : ℤˣ) (k : ℕ) (hk : k < Fintype.card {i : n // ε i = τ}),
        ν (q τ (Fin.rev ⟨k, hk⟩)) =
          e τ + diagramWeight (rankAt fun τ : ℤˣ ↦ {i : n // ε i = τ}) κ (τ, k) := by sorry

lemma prod_weightMinors_toSquareBlock (k : maxCompactU ε) :
    ∏ τ : ℤˣ, weightMinors (fun i : {i : n // ε i = τ} ↦ ν i)
        ((k : Matrix n n ℂ).toSquareBlock ε τ) = weightMinors ν (k : Matrix n n ℂ) := by sorry

lemma kTypeChar_diagTorusK_eq_trace_schur {κ : ℤˣ → ℕ → ℕ} {e : ℤˣ → ℤ}
    (p : ∀ τ : ℤˣ, {i : n // ε i = τ} ≃ Fin (Fintype.card {i : n // ε i = τ}))
    (hν : ∀ (τ : ℤˣ) (i : {i : n // ε i = τ}),
      ν i = e τ + diagramWeight (rankAt fun τ : ℤˣ ↦ {i : n // ε i = τ}) κ (τ, p τ i))
    (x : n → Circle) :
    ν.kTypeChar (diagTorusK x) = (∏ τ : ℤˣ, ∏ a : {i : n // ε i = τ}, (x a : ℂ) ^ e τ) *
      (schur κ fun τ : ℤˣ ↦ diagonal fun a : {i : n // ε i = τ} ↦ (x a : ℂ)).trace := by sorry

omit [DecidableEq n] in

lemma filter_lt_eq_map_Iio
    (q : ∀ τ : ℤˣ, Fin (Fintype.card {i : n // ε i = τ}) ≃ {i : n // ε i = τ})
    (hq : ∀ (τ : ℤˣ) (a b : Fin (Fintype.card {i : n // ε i = τ})),
      l (q τ a) < l (q τ b) ↔ a < b)
    (τ : ℤˣ) (j : Fin (Fintype.card {i : n // ε i = τ})) :
    ({b : n | τ = ε b ∧ l b < l (q τ j)} : Finset n) = (Iio j).map (q τ).asEmbedding := by sorry

lemma torusEval_rootProd_eq_prod_vandermonde
    (q : ∀ τ : ℤˣ, Fin (Fintype.card {i : n // ε i = τ}) ≃ {i : n // ε i = τ})
    (hq : ∀ (τ : ℤˣ) (a b : Fin (Fintype.card {i : n // ε i = τ})),
      l (q τ a) < l (q τ b) ↔ a < b)
    (x : n → Circle) :
    torusEval x (l.rootProd Eq) =
      ∏ τ : ℤˣ, (vandermonde ((fun a : {i : n // ε i = τ} ↦ (x a : ℂ)) ∘ q τ)).det := by sorry

lemma exists_kTypeChar_diagTorusK_eq_trace_schur (hl : l.Injective) (hν : IsKDominant ε (-l) ν) :
    ∃ (q : ∀ τ : ℤˣ, Fin (Fintype.card {i : n // ε i = τ}) ≃ {i : n // ε i = τ})
      (κ : ℤˣ → ℕ → ℕ) (e : ℤˣ → ℤ),
      (∀ (τ : ℤˣ) (a b : Fin (Fintype.card {i : n // ε i = τ})), l (q τ a) < l (q τ b) ↔ a < b) ∧
      (∀ (τ : ℤˣ) (j : Fin (Fintype.card {i : n // ε i = τ})),
        ν (q τ j) = e τ + diagramWeight (rankAt fun τ : ℤˣ ↦ {i : n // ε i = τ}) κ (τ, j.rev)) ∧
      ∀ x : n → Circle, ν.kTypeChar (diagTorusK x) =
        (∏ τ : ℤˣ, ∏ a : {i : n // ε i = τ}, (x a : ℂ) ^ e τ) *
          (schur κ fun τ : ℤˣ ↦ diagonal fun a : {i : n // ε i = τ} ↦ (x a : ℂ)).trace := by sorry

lemma exists_kTypeChar_diagTorusK_eq_torusEval (hl : l.Injective) (hν : IsKDominant ε (-l) ν) :
    ∃ P : AddMonoidAlgebra ℂ (n → ℤ), ∀ x : n → Circle,
      ν.kTypeChar (diagTorusK x) = torusEval x P := by sorry

lemma torusEval_rootProd_mul_kTypeChar_eq_alternant (hl : l.Injective)
    (hν : IsKDominant ε (-l) ν) (x : n → Circle) :
    torusEval x (l.rootProd Eq) * ν.kTypeChar (diagTorusK x) =
      torusEval x (alternant ε (ν + l.lowerCount Eq)) := by sorry

lemma weyl_character_kTypeChar (hl : l.Injective) (hν : IsKDominant ε (-l) ν) :
    (∃ P : AddMonoidAlgebra ℂ (n → ℤ), ∀ x : n → Circle,
      ν.kTypeChar (diagTorusK x) = torusEval x P) ∧
    ∀ x : n → Circle,
      torusEval x (l.rootProd Eq) * ν.kTypeChar (diagTorusK x) =
        torusEval x (alternant ε (ν + l.lowerCount Eq)) := by sorry

lemma weyl_denominator (hl : l.Injective) : l.rootProd Eq = alternant ε (l.lowerCount Eq) := by sorry

lemma exists_conj_diagTorusK (k : maxCompactU ε) :
    ∃ (y : maxCompactU ε) (x : n → Circle), y * diagTorusK x * y⁻¹ = k := by sorry

end WeylCharacterK

end New.Orbital

section WeylDimension

open Finset Complex Nat New Orbital AddCircle HCParam Matrix

lemma New.HCParam.prod_prod_lowerCount_sub {n : Type} [Fintype n] [DecidableEq n]
    {l : HCParam (1 : n → ℤˣ)} (hl : l.Injective) :
    ∏ i : n, ∏ j : n with l j < l i, ((l.lowerCount Eq i : ℂ) - l.lowerCount Eq j) =
      ∏ i ∈ range (Fintype.card n), (i ! : ℂ) := by sorry

seal Finset.sum Finset.prod Finset.univ in

lemma New.weyl_dimension_formula {n : Type} [Fintype n] [DecidableEq n] {l : HCParam (1 : n → ℤˣ)}
    {h : ℕ} (h_gap : l.HasGap h) :
    l.lowestKType.kTypeNormSq⁻¹ = weylDimensionPoly l := by sorry

end WeylDimension

section WeylTrace

open Matrix Finset

namespace New.Variety

variable {a : ℕ} {ι : Type} [Fintype ι]

lemma det_zpow_add {r : Fin a → ℂ} (h_ne : ∀ i : Fin a, r i ≠ 0) (d : ℤ) (k : Fin a → ℤ) :
    (of fun i j : Fin a ↦ r i ^ (d + k j)).det =
      univ.prod r ^ d * (of fun i j : Fin a ↦ r i ^ k j).det := by sorry

lemma trace_weylRep [DecidableEq ι] (κ : ι → ℕ → ℕ) (e : ι → ℤ) {g : ι → GL (Fin a) ℂ}
    {x : ι → Fin a ↪ ℂ} (hg : ∀ (v : ι) (i : Fin a), (g v).val.charpoly.IsRoot (x v i)) :
    (weylRep κ e g).trace * ∏ v : ι, (vandermonde (x v)).det =
      ∏ v : ι, (of fun i j : Fin a ↦
        x v i ^ (e v + ↑(diagramWeight (rankAt fun _ : ι ↦ Fin a) κ (v, j.rev) + j))).det := by sorry

end New.Variety

end WeylTrace

end
