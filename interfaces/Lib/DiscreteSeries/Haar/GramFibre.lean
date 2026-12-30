import Lib.DiscreteSeries.Haar.TotalMass
import Lib.General.Measure.FibreMeasure

noncomputable section

namespace New

open Matrix MeasureTheory Measure Complex Fintype ENNReal Norms.L2Operator Filter Topology

variable {ι n n₁ n₂ : Type} [Fintype ι] [Fintype n] [Fintype n₁] [Fintype n₂]
  [DecidableEq ι] [DecidableEq n] [DecidableEq n₁] [DecidableEq n₂]
  {J : Matrix ι ι ℂ} [IsHermitianInvolution J]

variable (J) in

def LeGramFibre (E : Matrix ι n ℂ) (m : Measure (U J)) : Prop :=
  LeFibreMeasure volume volume (gramCoords J) (gramCoords J E)
    (m.map fun g : U J ↦ g.val.val * E)

omit [IsHermitianInvolution J] in

theorem IsGramSection.continuousOn_mul_inv {V : Set (Matrix ι ι ℝ)}
    {σ : Matrix ι ι ℝ → Matrix ι ι ℂ} (hσ : IsGramSection J V σ) :
    ContinuousOn (fun Y : Matrix ι ι ℂ ↦ Y * (σ (gramCoords J Y))⁻¹) (gramCoords J ⁻¹' V) := by sorry

theorem LeGramFibre.le_haar {m : Measure (U J)} (h_fibre : LeGramFibre J (1 : Matrix ι ι ℂ) m) :
    m ≤ ENNReal.ofReal (volU (card ι) / 2 ^ card ι) • volume := by sorry

theorem leGramFibre_haar :
    LeGramFibre J (1 : Matrix ι ι ℂ) (ENNReal.ofReal (volU (card ι) / 2 ^ card ι) • volume) := by sorry

omit [DecidableEq ι] [DecidableEq n] in
theorem sum_norm_sq_eq_re_trace (Y : Matrix ι n ℂ) :
    ∑ a : ι, ∑ b : n, ‖Y a b‖ ^ 2 = (Yᴴ * Y).trace.re := by sorry

omit [DecidableEq ι] in

theorem measurePreserving_mul_add_mul {D : Matrix ι n₁ ℂ} {R : Matrix ι n₂ ℂ} (hD : Dᴴ * D = 1)
    (hR : Rᴴ * R = 1) (hDR : Dᴴ * R = 0) (h_card : card n₁ + card n₂ = card ι) :
    MeasurePreserving fun p : Matrix n₁ n ℂ × Matrix n₂ n ℂ ↦ D * p.1 + R * p.2 := by sorry

omit [Fintype n] in
theorem gramCoords_eq_iff {Y : Matrix ι n ℂ} {t : Matrix n n ℝ} :
    gramCoords J Y = t ↔ Yᴴ * J * Y = hermOfReal t := by sorry

theorem measurePreserving_mul_mul_add_mul {E : Matrix ι n₁ ℂ} {R : Matrix ι n₂ ℂ} (hE : Eᴴ * E = 1)
    (hR : Rᴴ * R = 1) (h_orth : Eᴴ * J * R = 0) (h_card : card n₁ + card n₂ = card ι) :
    MeasurePreserving fun p : Matrix n₁ n ℂ × Matrix n₂ n ℂ ↦ J * E * p.1 + R * p.2 := by sorry

theorem leFibreMeasure_conjTranspose_mul_mul {E : Matrix ι n₁ ℂ} {R : Matrix ι n₂ ℂ}
    (hE : Eᴴ * E = 1)
    (hR : Rᴴ * R = 1) (h_orth : Eᴴ * J * R = 0) (h_card : card n₁ + card n₂ = card ι)
    (M : Matrix n₁ n ℂ) :
    LeFibreMeasure volume volume (fun y : Matrix ι n ℂ ↦ Eᴴ * J * y) M
      (volume.map fun x : Matrix n₂ n ℂ ↦ J * E * M + R * x) := by sorry

theorem map_joinCols_prod_volume (e : n₁ ⊕ n₂ ≃ n) (E₁ : Matrix ι n₁ ℂ) (m : Measure (U J))
    [SFinite m] :
    (volume.prod (m.map fun g : U J ↦ g.val.val * E₁)).map
        (fun p : Matrix ι n₂ ℂ × Matrix ι n₁ ℂ ↦ joinCols e p.swap) =
      (m.prod volume).map fun p : U J × Matrix ι n₂ ℂ ↦ p.1.val.val * joinCols e (E₁, p.2) := by sorry

omit [DecidableEq n₁] [IsHermitianInvolution J] in

theorem map_mul_joinCols_prod_eq_map_mconv {E : Matrix ι n ℂ} {E₁ : Matrix ι n₁ ℂ}
    {E₂ : Matrix ι n₂ ℂ} (e : n₁ ⊕ n₂ ≃ n) (hE : joinCols e (E₁, E₂) = E) {m m' : Measure (U J)}
    [SFinite m] [SFinite m'] (h_fix : ∀ᵐ g : U J ∂m', g.val.val * E₁ = E₁) :
    (m.prod (m'.map fun g : U J ↦ g.val.val * E₂)).map
        (fun p : U J × Matrix ι n₂ ℂ ↦ p.1.val.val * joinCols e (E₁, p.2)) =
      (m ∗ₘ m').map fun g : U J ↦ g.val.val * E := by sorry

theorem LeGramFibre.append {E : Matrix ι n ℂ} {E₁ : Matrix ι n₁ ℂ} {E₂ : Matrix ι n₂ ℂ}
    (e : n₁ ⊕ n₂ ≃ n) (hE : joinCols e (E₁, E₂) = E) {m m' : Measure (U J)} [SFinite m]
    [SFinite m'] (h_first : LeGramFibre J E₁ m)
    (h_rest : LeFibreMeasure volume volume
      (fun y : Matrix ι n₂ ℂ ↦ (E₁ᴴ * J * y, gramCoords J y)) (E₁ᴴ * J * E₂, gramCoords J E₂)
      (m'.map fun g : U J ↦ g.val.val * E₂))
    (h_fix : ∀ᵐ g : U J ∂m', g.val.val * E₁ = E₁) :
    LeGramFibre J E (m ∗ₘ m') := by sorry

theorem LeGramFibre.append_vector {E : Matrix ι n₁ ℂ} {v : ι → ℂ} (e : n₁ ⊕ Unit ≃ n)
    {m m' : Measure (U J)} [SFinite m] [SFinite m'] (h_first : LeGramFibre J E m)
    (h_next : LeFibreMeasure volume volume
      (fun y : ι → ℂ ↦ (Eᴴ *ᵥ J *ᵥ y, (star y ⬝ᵥ J *ᵥ y).re)) (Eᴴ *ᵥ J *ᵥ v, (star v ⬝ᵥ J *ᵥ v).re)
      (m'.map fun g : U J ↦ g.val.val *ᵥ v))
    (h_fix : ∀ᵐ g : U J ∂m', g.val.val * E = E) :
    LeGramFibre J (joinCol e (E, v)) (m ∗ₘ m') := by sorry

omit [IsHermitianInvolution J] in

theorem leGramFibre_dirac [IsEmpty n] (E : Matrix ι n ℂ) : LeGramFibre J E (dirac 1) := by sorry

def subtypeInsertEquiv {α : Type} {p q : α → Prop} {j : α} (hj : ¬p j)
    (hq : ∀ i : α, q i ↔ p i ∨ i = j) : Subtype p ⊕ Unit ≃ Subtype q :=
  .ofBijective (Sum.elim (fun i ↦ ⟨i, (hq i).2 (.inl i.2)⟩) fun _ ↦ ⟨j, (hq j).2 (.inr rfl)⟩) <| by
    simp only [Function.Bijective, Function.Injective, Function.Surjective, Sum.forall,
      Sum.exists, Subtype.forall, Subtype.exists, Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq]
    grind

theorem LeGramFibre.insert {p q : ι → Prop} [DecidablePred p] [DecidablePred q] {j : ι}
    (hj : ¬p j) (hq : ∀ i : ι, q i ↔ p i ∨ i = j) {m m' : Measure (U J)} [SFinite m] [SFinite m']
    (h_first : LeGramFibre J (inclMatrix ℂ (Subtype.val : Subtype p → ι)) m)
    (h_next : LeFibreMeasure volume volume
      (fun y : ι → ℂ ↦ (fun i : Subtype p ↦ (J *ᵥ y) i, (star y ⬝ᵥ J *ᵥ y).re))
      (fun i : Subtype p ↦ J i j, (J j j).re) (m'.map fun g : U J ↦ g.val.val *ᵥ Pi.single j 1))
    (h_fix : ∀ᵐ g : U J ∂m', ∀ i k : ι, p k → g.val.val i k = (1 : Matrix ι ι ℂ) i k) :
    LeGramFibre J (inclMatrix ℂ (Subtype.val : Subtype q → ι)) (m ∗ₘ m') := by sorry

end New

end
