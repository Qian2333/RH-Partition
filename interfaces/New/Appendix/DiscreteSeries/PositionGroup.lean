import New.Appendix.DiscreteSeries.Periods
import New.Appendix.DiscreteSeries.StationaryPosition

noncomputable section

open Finset Matrix MeasureTheory ComplexConjugate Norms.L2Operator

namespace New.DiscreteSeries

variable {n m X : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] {ε : n → ℤˣ}
  {η : m → ℤˣ} {d : ℕ} {v : Matrix n (Fin (d + 1)) ℂ} {i₀ : Matrix n m ℂ}

omit [DecidableEq n] in

lemma mul_initCols {p : Type} (A : Matrix p n ℂ) (v : Matrix n (Fin (d + 1)) ℂ) :
    A * initCols v = (A * v).submatrix id Fin.castSucc := by sorry

lemma mul_initCols_eq {g : Matrix n n ℂ} {N : Matrix (Fin d) (Fin (d + 1)) ℂ}
    (hN : (g - 1) * v = initCols v * N) : g * initCols v = initCols v * (1 + initCols N) := by sorry

lemma LowersFlag.inv {g : (Matrix n n ℂ)ˣ} {σ : ℂ}
    (h_lowers : LowersFlag d v ((g : Matrix n n ℂ) - 1) σ) :
    ∃ σ' : ℂ, LowersFlag d v ((↑g⁻¹ : Matrix n n ℂ) - 1) σ' := by sorry

def positionGroup (ε : n → ℤˣ) (v : Matrix n (Fin (d + 1)) ℂ) : Subgroup (USign ε) where
  carrier := {g : USign ε | ∃ σ : ℂ, LowersFlag d v (g.val.val - 1) σ}
  one_mem' := ⟨0, 0, by simp, by simp, by simp⟩
  mul_mem' := fun ⟨σ₁, h₁⟩ ⟨σ₂, h₂⟩ ↦ ⟨σ₁ + σ₂, h₁.mul h₂⟩
  inv_mem' := fun ⟨_, h⟩ ↦ h.inv

def positionSum (g : positionGroup ε v) : ℂ :=
  Exists.choose g.prop

lemma lowersFlag_positionSum (g : positionGroup ε v) :
    LowersFlag d v ((g : Matrix n n ℂ) - 1) (positionSum g) := by sorry

lemma exists_sub_one_mul_eq_initCols_mul (g : positionGroup ε v) :
    ∃ N : Matrix (Fin d) (Fin (d + 1)) ℂ, ((g : Matrix n n ℂ) - 1) * v = initCols v * N := by sorry

namespace IsPosition

lemma positionSum_mul (hP : IsPosition ε η d v i₀) (g₁ g₂ : positionGroup ε v) :
    positionSum (g₁ * g₂) = positionSum g₁ + positionSum g₂ := by sorry

lemma isClosed_positionGroup (hP : IsPosition ε η d v i₀) :
    IsClosed (positionGroup ε v : Set (USign ε)) := by sorry

lemma vec_orthogonal_sub_one_mul (hP : IsPosition ε η d v i₀) (g : positionGroup ε v) :
    vᴴ * signMatrix ε * (((g : Matrix n n ℂ) - 1) * i₀) = 0 := by sorry

lemma inducesOn (hP : IsPosition ε η d v i₀) (g : positionGroup ε v) :
    InducesOn d v i₀ ((g : Matrix n n ℂ) - 1)
      (formAdjoint ε η i₀ * (g : Matrix n n ℂ) * i₀ - 1) := by sorry

lemma formAdjoint_conj_mul (hP : IsPosition ε η d v i₀) (g₁ g₂ : positionGroup ε v) :
    formAdjoint ε η i₀ * (↑(g₁ * g₂) : Matrix n n ℂ) * i₀ =
      formAdjoint ε η i₀ * (g₁ : Matrix n n ℂ) * i₀ *
        (formAdjoint ε η i₀ * (g₂ : Matrix n n ℂ) * i₀) := by sorry

lemma isometry_formAdjoint_conj (hP : IsPosition ε η d v i₀) (g : positionGroup ε v) :
    (formAdjoint ε η i₀ * (g : Matrix n n ℂ) * i₀)ᴴ * signMatrix η *
      (formAdjoint ε η i₀ * (g : Matrix n n ℂ) * i₀) = signMatrix η := by sorry

def inducedHom (hP : IsPosition ε η d v i₀) : positionGroup ε v →* USign η :=
  MonoidHom.mk'
    (fun g ↦ U.of IsHermitianInvolution.isUnit (formAdjoint ε η i₀ * g.val.val.val * i₀)
      (hP.isometry_formAdjoint_conj g))
    fun g₁ g₂ ↦ Subtype.ext (Units.ext (hP.formAdjoint_conj_mul g₁ g₂))

lemma inducedHom_val (hP : IsPosition ε η d v i₀) (g : positionGroup ε v) :
    (hP.inducedHom g : Matrix m m ℂ) = formAdjoint ε η i₀ * (g : Matrix n n ℂ) * i₀ := by sorry

lemma inducedHom_eq (hP : IsPosition ε η d v i₀) {g : positionGroup ε v} {y : USign η}
    (h_induces : InducesOn d v i₀ ((g : Matrix n n ℂ) - 1) ((y : Matrix m m ℂ) - 1)) :
    hP.inducedHom g = y := by sorry

def periodIntegrand (hP : IsPosition ε η d v i₀) (l : HCParam ε) (k : HCParam η)
    (g : positionGroup ε v) : ℂ :=
  l.dsCoeff (g : Matrix n n ℂ) * conj (k.dsCoeff (hP.inducedHom g : Matrix m m ℂ)) *
    Complex.exp (conj (positionSum g) - positionSum g)

lemma exists_inducedHom_eq (hP : IsPosition ε η d v i₀) (y : USign η) :
    ∃ g : positionGroup ε v, hP.inducedHom g = y ∧
      (g : Matrix n n ℂ) - 1 = i₀ * ((y : Matrix m m ℂ) - 1) * formAdjoint ε η i₀ := by sorry

end IsPosition

theorem IsStationary.isLaplaceDatum [Fintype X] [DecidableEq X] {l : HCParam ε} {k : HCParam η}
    {M M' : ℕ} {e : X ⊕ Fin M ≃ n} {e' : X ⊕ Fin M' ≃ m} {B : ℝ}
    (hP : IsStationary l k e e' d v i₀) (h_steep : IsSteep l B e)
    (h_sign_inl : ∀ x : X, η (e' (Sum.inl x)) = 1)
    (h_weight_inl : ∀ x : X, k.lowestKType (e' (Sum.inl x)) = 0)
    (h_weight_nonneg : ∀ i : m, 0 ≤ k.lowestKType i)
    (h_weight_le : ∀ i i' : m, η i ≠ η i' → k.lowestKType i ≤ 3 * B) :
    IsLaplaceDatum l k ((positionGroup ε v).subtype.prod hP.inducedHom) (e' ∘ Sum.inl) B e
      fun g : positionGroup ε v ↦ positionSum g - conj (positionSum g) := by sorry

theorem IsStationary.integrable_periodIntegrand_and_measure_le [Fintype X] [DecidableEq X]
    [Nonempty n] [Nonempty m] {l : HCParam ε} {k : HCParam η} {M M' L h : ℕ} {e : X ⊕ Fin M ≃ n}
    {e' : X ⊕ Fin M' ≃ m} {B β : ℝ}
    (hP : IsStationary l k e e' d v i₀) (h_steep : IsSteep l B e) (hB : 1 ≤ B)
    (h_sign_inl : ∀ x : X, η (e' (Sum.inl x)) = 1)
    (h_weight_inl : ∀ x : X, k.lowestKType (e' (Sum.inl x)) = 0)
    (h_weight_nonneg : ∀ i : m, 0 ≤ k.lowestKType i)
    (h_weight_le : ∀ i i' : m, η i ≠ η i' → k.lowestKType i ≤ 3 * B)
    (hl_gap : l.HasLargeGap h) (hk_gap : k.HasLargeGap h)
    (hl_le : ∀ a : n, |l a| ≤ L) (hk_le : ∀ a : m, |k a| ≤ L)
    (hβ : 10 ^ 12 ≤ β) (h_card : Fintype.card n + Fintype.card m + L ≤ β)
    (hh : 10 ^ 30 * ((Fintype.card n + Fintype.card m) ^ 2 * β.log) ^ 3 ≤ h)
    (ν : Measure (positionGroup ε v)) [ν.IsMulRightInvariant] [IsFiniteMeasureOnCompacts ν] :
    Integrable (hP.periodIntegrand l k) ν ∧
    ν {g : positionGroup ε v |
        ‖(g : Matrix n n ℂ)‖ ≤ β + 1 ∧ ‖(hP.inducedHom g : Matrix m m ℂ)‖ ≤ β + 1} ≤
      ENNReal.ofReal (β ^ (20 * (Fintype.card n + Fintype.card m) ^ 2) *
        ‖∫ g : positionGroup ε v, hP.periodIntegrand l k g ∂ν‖) := by sorry

theorem IsStationary.period_lower_bound_of_surjective [Fintype X] [DecidableEq X] [Nonempty n]
    [Nonempty m] {l : HCParam ε} {k : HCParam η} {M M' L h : ℕ} {e : X ⊕ Fin M ≃ n}
    {e' : X ⊕ Fin M' ≃ m} {B β : ℝ}
    (hP : IsStationary l k e e' d v i₀) (h_steep : IsSteep l B e) (hB : 1 ≤ B)
    (h_sign_inl : ∀ x : X, η (e' (Sum.inl x)) = 1)
    (h_weight_inl : ∀ x : X, k.lowestKType (e' (Sum.inl x)) = 0)
    (h_weight_nonneg : ∀ i : m, 0 ≤ k.lowestKType i)
    (h_weight_le : ∀ i i' : m, η i ≠ η i' → k.lowestKType i ≤ 3 * B)
    (hl_gap : l.HasLargeGap h) (hk_gap : k.HasLargeGap h)
    (hl_le : ∀ a : n, |l a| ≤ L) (hk_le : ∀ a : m, |k a| ≤ L)
    (hβ : 10 ^ 12 ≤ β) (h_card : Fintype.card n + Fintype.card m + L ≤ β)
    (hh : 10 ^ 30 * ((Fintype.card n + Fintype.card m) ^ 2 * β.log) ^ 3 ≤ h)
    {S : Type} [Group S] [TopologicalSpace S] [MeasurableSpace S] [MeasurableMul S] [BorelSpace S]
    (ν : Measure S) [ν.IsMulRightInvariant] [IsFiniteMeasureOnCompacts ν]
    {j : S →* USign ε × USign η} {σ : S → ℂ} (h_proper : IsProperMap fun s : S ↦ (j s).1)
    (h_onto : ∀ g ∈ positionGroup ε v, ∃ s : S, (j s).1 = g)
    (h_lowers : ∀ s : S, LowersFlag d v (((j s).1 : Matrix n n ℂ) - 1) (σ s))
    (h_induces : ∀ s : S,
      InducesOn d v i₀ (((j s).1 : Matrix n n ℂ) - 1) (((j s).2 : Matrix m m ℂ) - 1)) :
    ν {s : S | ‖((j s).1 : Matrix n n ℂ)‖ ≤ β + 1 ∧ ‖((j s).2 : Matrix m m ℂ)‖ ≤ β + 1} ≤
      ENNReal.ofReal (β ^ (20 * (Fintype.card n + Fintype.card m) ^ 2) *
        ‖∫ s : S, l.laplaceIntegrand k j (fun s : S ↦ σ s - conj (σ s)) s ∂ν‖) := by sorry

end New.DiscreteSeries

end

section RestrictionLemma

open Matrix Fintype MeasureTheory ComplexConjugate Norms.L2Operator

namespace New.DiscreteSeries

variable {n X : Type} [Fintype n] [DecidableEq n] [Fintype X] {ε : n → ℤˣ}

lemma IsPosition.gram_fromCols {v : Matrix (n ⊕ Unit) (Fin 1) ℂ} {i₀ : Matrix (n ⊕ Unit) n ℂ}
    (hP : IsPosition (Sum.elim ε 1) ε 0 v i₀)
    (h_norm : (vᴴ * signMatrix (Sum.elim ε (1 : Unit → ℤˣ)) * v) 0 0 = 1) :
    (fromCols i₀ (replicateCol Unit (v.col 0)))ᴴ * signMatrix (Sum.elim ε 1) *
      fromCols i₀ (replicateCol Unit (v.col 0)) = signMatrix (Sum.elim ε 1) := by sorry

lemma conj_inl_sub_one (w : USign (Sum.elim ε (1 : Unit → ℤˣ))) (g : USign ε) :
    ((w * U.inl ε 1 g * w⁻¹ : USign (Sum.elim ε 1)) : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ) - 1 =
      (w : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ) * fromBlocks ((g : Matrix n n ℂ) - 1) 0 0 0 *
        (↑(w⁻¹) : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ) := by sorry

lemma norm_conj_inl_le (w : USign (Sum.elim ε (1 : Unit → ℤˣ))) {g : USign ε}
    (hg : ‖(g : Matrix n n ℂ) - 1‖ ≤ 1) :
    ‖((w * U.inl ε 1 g * w⁻¹ : USign (Sum.elim ε 1)) : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖ ≤
      1 + ‖(w : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖ ^ 2 := by sorry

lemma conj_inl_sub_one_mul (w : USign (Sum.elim ε (1 : Unit → ℤˣ))) (g : USign ε) :
    (((w * U.inl ε 1 g * w⁻¹ : USign (Sum.elim ε 1)) : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ) - 1) *
        (w : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ) =
      (w : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ) * fromBlocks ((g : Matrix n n ℂ) - 1) 0 0 0 := by sorry

lemma lowersFlag_conj_inl_sub_one {v : Matrix (n ⊕ Unit) (Fin 1) ℂ} {i₀ : Matrix (n ⊕ Unit) n ℂ}
    {w : USign (Sum.elim ε (1 : Unit → ℤˣ))}
    (hw : (w : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ) = fromCols i₀ (replicateCol Unit (v.col 0)))
    (g : USign ε) :
    LowersFlag 0 v
      (((w * U.inl ε 1 g * w⁻¹ : USign (Sum.elim ε 1)) : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ) - 1)
      0 := by sorry

lemma inducesOn_conj_inl_sub_one {v : Matrix (n ⊕ Unit) (Fin 1) ℂ} {i₀ : Matrix (n ⊕ Unit) n ℂ}
    {w : USign (Sum.elim ε (1 : Unit → ℤˣ))}
    (hw : (w : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ) = fromCols i₀ (replicateCol Unit (v.col 0)))
    (g : USign ε) :
    InducesOn 0 v i₀
      (((w * U.inl ε 1 g * w⁻¹ : USign (Sum.elim ε 1)) : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ) - 1)
      ((g : Matrix n n ℂ) - 1) := by sorry

lemma IsPosition.exists_conj_inl_eq {v : Matrix (n ⊕ Unit) (Fin 1) ℂ} {i₀ : Matrix (n ⊕ Unit) n ℂ}
    {w : USign (Sum.elim ε (1 : Unit → ℤˣ))} (hP : IsPosition (Sum.elim ε 1) ε 0 v i₀)
    (hw : (w : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ) = fromCols i₀ (replicateCol Unit (v.col 0)))
    {g : USign (Sum.elim ε (1 : Unit → ℤˣ))} (hg : g ∈ positionGroup (Sum.elim ε 1) v) :
    ∃ y : USign ε, w * U.inl ε 1 y * w⁻¹ = g := by sorry

omit [Fintype X] [DecidableEq n] in

lemma IsSteep.lowestKType_neg_mem {B : ℝ} {l : HCParam ε} {M h : ℕ} {e : X ⊕ Fin M ≃ n}
    (h_steep : IsSteep l B e) (hl_gap : l.HasLargeGap h) (hB : 0 ≤ B) (i : n) :
    ((-l).lowestKType i : ℝ) ∈ Set.Icc 0 (3 * B) := by sorry

lemma sq_norm_fromCols_le {v : Matrix (n ⊕ Unit) (Fin 1) ℂ} {i₀ : Matrix (n ⊕ Unit) n ℂ} {R : ℝ}
    (hv : ∀ (i : n ⊕ Unit) (a : Fin 1), ‖v i a‖ ≤ R)
    (hi₀ : ∀ (i : n ⊕ Unit) (a : n), ‖i₀ i a‖ ≤ R) :
    ‖fromCols i₀ (replicateCol Unit (v.col 0))‖ ^ 2 ≤ card (n ⊕ Unit) ^ 4 * R ^ 2 := by sorry

lemma IsSteep.exists_isStationary_conjTranspose_mul_mul_eq_one {B : ℝ} {l : HCParam ε}
    {l' : HCParam (Sum.elim ε (1 : Unit → ℤˣ))} {M h : ℕ} {e : X ⊕ Fin M ≃ n}
    {e' : X ⊕ Fin (M + 1) ≃ n ⊕ Unit} (hM : Even M) (h_steep : IsSteep l B e)
    (h_steep' : IsSteep (-l') B e') (hB : 1 ≤ B) (hl_gap : l.HasLargeGap h) :
    ∃ (v : Matrix (n ⊕ Unit) (Fin 1) ℂ) (i₀ : Matrix (n ⊕ Unit) n ℂ),
      IsStationary (-l') (-l) e' e 0 v i₀ ∧
      (vᴴ * signMatrix (Sum.elim ε (1 : Unit → ℤˣ)) * v) 0 0 = 1 ∧
      (∀ (i : n ⊕ Unit) (a : Fin 1), ‖v i a‖ ≤ (6 * B) ^ (M + 1)) ∧
      ∀ (i : n ⊕ Unit) (a : n), ‖i₀ i a‖ ≤ (6 * B) ^ (M + 1) := by sorry

theorem IsSteep.exists_volume_le_mul_norm_integral_dsCoeff [Nonempty n] {B β : ℝ} {l : HCParam ε}
    {l' : HCParam (Sum.elim ε (1 : Unit → ℤˣ))} {M L h : ℕ} {e : X ⊕ Fin M ≃ n}
    {e' : X ⊕ Fin (M + 1) ≃ n ⊕ Unit} (hM : Even M)
    (h_steep : IsSteep l B e) (h_steep' : IsSteep (-l') B e') (hB : 1 ≤ B)
    (hl : l.HasLargeGap h) (hl' : l'.HasLargeGap h)
    (hL : ∀ a : n, |l a| ≤ L) (hL' : ∀ a : n ⊕ Unit, |l' a| ≤ L) (hβ : 10 ^ 12 ≤ β)
    (hn : card (n ⊕ Unit) + card n + L ≤ β)
    (h_size : card (n ⊕ Unit) ^ 4 * (6 * B) ^ (2 * M + 2) ≤ β)
    (hh : 10 ^ 30 * ((card (n ⊕ Unit) + card n) ^ 2 * β.log) ^ 3 ≤ h) :
    ∃ y : USign (Sum.elim ε (1 : Unit → ℤˣ)),
      ‖(y : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖ ^ 2 ≤ β ∧
      volume.real {g : USign ε | ‖(g : Matrix n n ℂ) - 1‖ ≤ 1} ≤
        β ^ (20 * (card (n ⊕ Unit) + card n) ^ 2) *
          ‖∫ g : USign ε, l.dsCoeff g *
            conj (l'.dsCoeff (y⁻¹ * U.inl ε 1 g * y : USign (Sum.elim ε 1)))‖ := by sorry

end New.DiscreteSeries

end RestrictionLemma
