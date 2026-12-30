import Lib.Cohomology.PointClass.NoetherNormalization
import Lib.PadicComparison.Primitive.PeriodCoefficients

noncomputable section

section ProjectiveSpace

open CategoryTheory CommAlgCat Fin Ideal IsLocalRing MvPolynomial MonoidalCategory Subfunctor Set

variable (k : Type) [Field k] (d : ℕ)

def New.Variety.projSpace : CommAlg k ⥤ Type 1 where

  obj A := Quot ((MulAction.orbitRel Aˣ (Fin (d + 1) → A)).comap
    (·.1.1 : @unimodular k _ (d + 1) A → Fin (d + 1) → A))

  map f := ↾Quot.map (unimodular.toFunctor.map f) fun _ _ ⟨u, h⟩ ↦ ⟨u.map _, by
    simpa [Units.smul_def, _root_.funext_iff] using! congr(f ∘ $h)⟩
  map_id _ := by
    ext ⟨⟩
    rfl
  map_comp _ _ := by
    ext ⟨⟩
    rfl

namespace New.Variety.projSpace

variable {k d} {A : CommAlg k} {v w : Fin (d + 1) → A} (i : Fin (d + 1))

lemma exists_isUnit_of_span_eq_top [IsLocalRing A] (hv : span (Set.range v) = ⊤) :
    ∃ i : Fin (d + 1), IsUnit (v i) := by sorry

def mk (v : Fin (d + 1) → A) (h : span (Set.range v) = ⊤) : projSpace k d A :=
  Quot.mk _ ⟨{ down := v }, h⟩

lemma mk_eq_mk_iff_exists_unit {hv : span (Set.range v) = ⊤} {hw : span (Set.range w) = ⊤} :
    mk v hv = mk w hw ↔ ∃ u : Aˣ, u • v = w := by sorry

lemma mk_eq_mk_iff_cross_mul {hv : span (Set.range v) = ⊤} {hw : span (Set.range w) = ⊤} :
    mk v hv = mk w hw ↔ ∀ a b : Fin (d + 1), v a * w b = w a * v b := by sorry

abbrev affinePoint (v : Fin d → A) : projSpace k d A :=
  mk (i.insertNth 1 v) (span_eq_top_of_isUnit i (by simp))

lemma mk_mem_stdChart_iff {hv : span (Set.range v) = ⊤} :
    mk v hv ∈ Subfunctor.range (pointMap (affinePoint (A := of k (MvPolynomial (Fin d) k)) i X)) A ↔
      IsUnit (v i) := by sorry

private lemma map_mk {B : CommAlg k} (f : A ⟶ B) (hv : span (Set.range v) = ⊤) :
    (projSpace k d).map f (mk v hv) = mk (f ∘ v) (unimodular.map f (a := ⟨v⟩) hv) := by sorry

private lemma exists_isUnit_coord_of_mul_eq_zero [CharZero k] [IsLocalRing A] {u : Fin 2 → A}
    (hv : span (Set.range v) = ⊤) (hu : span (Set.range u) = ⊤)
    (h_mul_eq_zero : ∀ i : Fin (d + 1), (u 1 - i * u 0) * v i = 0) :
    ∃ j : Fin (d + 1), IsUnit (v j) ∧ IsUnit (u 0) ∧ j * u 0 = u 1 ∧ ∀ i ≠ j, v i = 0 := by sorry

lemma isUnit_mul_sum_of_mul_eq_zero [CharZero k] [IsLocalRing A] {u : Fin 2 → A}
    (hv : span (Set.range v) = ⊤) (hu : span (Set.range u) = ⊤)
    (h_mul_eq_zero : ∀ i : Fin (d + 1), (u 1 - i * u 0) * v i = 0) :
    IsUnit (u 0 * ∑ i : Fin (d + 1), v i) := by sorry

lemma exists_eq_map_affinePoint_of_mul_eq_zero [CharZero k] [IsLocalRing A] {u : Fin 2 → A}
    (hv : span (Set.range v) = ⊤) (hu : span (Set.range u) = ⊤)
    (h_mul_eq_zero : ∀ i : Fin (d + 1), (u 1 - i * u 0) * v i = 0) :
    ∃ j : Fin (d + 1),
      (mk v hv, mk u hu) =
        (projSpace k d ⊗ projSpace k 1).map structureMap (affinePoint j 0, affinePoint 0 ![j]) := by sorry

lemma isUnit_and_exists_eq_affinePoint_of_mul_eq_zero [CharZero k] [IsLocalRing A] {u : Fin 2 → A}
    (hv : span (Set.range v) = ⊤) (hu : span (Set.range u) = ⊤)
    (h_mul_eq_zero : ∀ i : Fin (d + 1), (u 1 - i * u 0) * v i = 0) :
    IsUnit (u 0 * ∑ i : Fin (d + 1), v i) ∧
    ∃ j : Fin (d + 1),
      (mk v hv, mk u hu) =
        (projSpace k d ⊗ projSpace k 1).map structureMap (affinePoint j 0, affinePoint 0 ![j]) := by sorry

variable (k d)

def stdChart : EtaleChart d (projSpace k d) where
  coordRing := of k (MvPolynomial (Fin d) k)
  point := affinePoint i X
  coordinate := X
  etale := by simpa using .containsIdentities _
  injective A φ ψ h := by

    ext j
    simpa using mk_eq_mk_iff_cross_mul.1 h (i.succAbove j) i
  isOpenSubfunctor A := by

    rintro ⟨v⟩
    exact ⟨span {v.1.down i}, fun B φ ↦ (mk_mem_stdChart_iff i).trans (by simp [map_span])⟩

instance hasAtlas : HasAtlas d (projSpace k d) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["k", "inst._@.Lib.Cohomology.PointClass.ProjectiveSpace.2863479806._hygCtx._hyg.3", "d"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma span_range_cons_mul_eq_top [CharZero k] {u : Fin 2 → A} (hv : span (Set.range v) = ⊤)
    (hu : span (Set.range u) = ⊤) :
    span (Set.range
      (cons (u 0 * ∑ i : Fin (d + 1), v i) fun i : Fin (d + 1) ↦ (u 1 - i * u 0) * v i :
        Fin (d + 2) → A)) = ⊤ := by sorry

def lineProductMap [CharZero k] : projSpace k d ⊗ projSpace k 1 ⟶ projSpace k d.succ where
  app A := ↾fun x ↦ x.1.liftOn₂ x.2
    (fun ⟨⟨v⟩, hv⟩ ⟨⟨w⟩, hw⟩ ↦
      mk (cons (w 0 * ∑ i : Fin (d + 1), v i) fun i ↦ (w 1 - i * w 0) * v i)
        (span_range_cons_mul_eq_top k d hv hw))

    (by
      rintro ⟨⟨v⟩⟩ ⟨⟨w⟩⟩ ⟨w'⟩ ⟨c, rfl⟩
      refine mk_eq_mk_iff_cross_mul.mpr ?_
      simp [forall_fin_succ, Units.smul_def]
      grind)
    (by
      rintro ⟨⟨v⟩⟩ ⟨⟨v'⟩⟩ ⟨w⟩ ⟨c, rfl⟩
      refine mk_eq_mk_iff_cross_mul.mpr ?_
      simp [forall_fin_succ, ← Finset.mul_sum, Units.smul_def]
      grind)
  naturality A B f := by
    ext ⟨⟨v⟩, ⟨w⟩⟩
    exact mk_eq_mk_iff_cross_mul.mpr (by simp [forall_fin_succ])

end New.Variety.projSpace

end ProjectiveSpace

section NormalizationPullback

open MvPolynomial CategoryTheory Ideal Function MonoidalCategory CartesianMonoidalCategory

lemma New.Variety.CutsOutLocus.exists_geometric_point_near_prime {k A : Type} [Field k] [CommRing A]
    [Algebra k A] (hA : IsTest A) (m : Ideal A) [m.IsPrime] :
    ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (_ : Algebra k K) (κ : A →ₐ[k] K),
      ∀ {σ : Type} [Finite σ] {r s : σ → A},
      (∀ l : σ, κ (r l) = κ (s l)) → ∃ a ∉ m, ∀ l : σ, a * r l = a * s l := by sorry

lemma New.Variety.CutsOutLocus.exists_lift_near_prime {k A B σ : Type} [Field k] [CommRing A]
    [Algebra k A] [CommRing B] [Algebra k B] [Finite σ] (hA : IsTest A) (m : Ideal A) [m.IsPrime]
    {f : MvPolynomial σ k →ₐ[k] B} (h_fin : f.toRingHom.Finite) (h_inj : Function.Injective f)
    (w : σ → A) :
    ∃ a ∉ m, ∃ s : B → A, ∀ (C : CommAlg k) (ψ : A →ₐ[k] C), IsUnit (ψ a) → ∃ v : B →ₐ[k] C,
      v ∘ f ∘ X = ψ ∘ w ∧ ∀ y : B, v y = ψ (s y) := by sorry

lemma New.Variety.CutsOutLocus.exists_point_of_isUnit_coord {k ι F : Type} [Field k] [Field F]
    {R : CommRingCat} [Algebra R k] [Finite ι] [Algebra k F] {Y : Over (AlgebraicGeometry.Spec R)}
    {L : LineBundle Y.left ι} [Fact (L.IsProjEmbedding Y.hom)] {ξ : PointsIn Y (CommAlgCat.of k F)}
    {g : ι → F} (hξ : IsCoordsWithUnit L ξ g) {A C : CommAlg k} {v : ι → A} {u : ι → C} {i : ι}
    (hv : IsHomogeneousSolution k g v) (hi : v i ≠ 0) (hu : IsHomogeneousSolution k g u)
    (h_unit : IsUnit (u i)) :
    ∃ y : PointsIn Y C, IsCoordsWithUnit L y u := by sorry

private def New.Variety.CutsOutLocus.galoisCover {k ι G : Type} [Field k] {R : CommRingCat}
    [Algebra R.carrier k] [Finite ι] {Y : Over (AlgebraicGeometry.Spec R)}
    (L : LineBundle Y.left ι) [Fact (L.IsProjEmbedding Y.hom)] {B : CommAlg k} {d : ℕ}
    (f : MvPolynomial (Fin (d + 1)) k →ₐ[k] B) (b : G → ι → B) : CommAlg k ⥤ Type 1 :=
  .mk
    (fun A ↦
      {x : (G → PointsIn Y A) × (B →ₐ[k] A) //
        (∀ σ : G, IsCoordsWithUnit L (x.fst σ) (x.snd ∘ b σ)) ∧
          span (Set.range (x.snd ∘ f ∘ X)) = ⊤})
    fun φ ↦
      ↾fun x ↦
        ⟨(_, φ.hom.comp x.val.snd), fun σ ↦ (x.property.left σ).comp φ,
          unimodular.map φ (a := ⟨_⟩) x.property.right⟩

lemma New.Variety.CutsOutLocus.exists_cover_point_near_prime {k ι F G : Type} [Field k] [Field F]
    [Fintype G] {R : CommRingCat} [Algebra R k] [Finite ι] [Algebra k F]
    {Y : Over (AlgebraicGeometry.Spec R)} {L : LineBundle Y.left ι} [Fact (L.IsProjEmbedding Y.hom)]
    {ξ : PointsIn Y (CommAlgCat.of k F)} {g : ι → F} (hξ : IsCoordsWithUnit L ξ g) {d : ℕ}
    {Λ : Fin (d + 1) → ↥(homogeneousSubmodule ι k 1)} {B : CommAlg k}
    {f : MvPolynomial (Fin (d + 1)) k →ₐ[k] B} {b : G → ι → B}
    (hb_hom : ∀ σ : G, IsHomogeneousSolution k g (b σ))
      (hb_forms : ∀ σ : G, evalForms Λ (b σ) = f ∘ X)
    (h_fin : f.toRingHom.Finite) (h_inj : Injective f) {A : CommAlg k} (hA : IsTest A)
    (m : Ideal A) [hm : m.IsPrime] {w : Fin (d + 1) → A} (hw : span (Set.range w) = ⊤) :
    ∃ a ∉ m, ∀ (C : CommAlg k) (ψ : A ⟶ C), IsUnit (ψ a) →
      ∃ (y : G → PointsIn Y C) (v : B →ₐ[k] C),
        (∀ σ : G, IsCoordsWithUnit L (y σ) (v ∘ b σ)) ∧ v ∘ f ∘ X = ψ ∘ w := by sorry

lemma New.Variety.CutsOutLocus.exists_map_mul_eq_map_near_prime {k ι G : Type} [Field k] [Group G]
    [Finite G] {R : CommRingCat} [Algebra R k] [Finite ι] {Y : Over (AlgebraicGeometry.Spec R)}
    {L : LineBundle Y.left ι} [Fact (L.IsProjEmbedding Y.hom)] {d : ℕ} {B : CommAlg k}
    {f : MvPolynomial (Fin (d + 1)) k →ₐ[k] B} {b : G → ι → B}
    (h_conj : ∀ {K : Type} [Field K] [IsAlgClosed K] [Algebra k K] (φ ψ : B →ₐ[k] K) (u : K),
      u • φ ∘ f ∘ X = ψ ∘ f ∘ X → ∃ τ : G, ∀ σ : G, ψ ∘ b σ = u • φ ∘ b (τ * σ))
    {A : CommAlg k} (hA : IsTest A) (m : Ideal A) [m.IsPrime] {y₀ y₁ : G → PointsIn Y A}
    {v₀ v₁ : B →ₐ[k] A} (hy₀ : ∀ σ : G, IsCoordsWithUnit L (y₀ σ) (v₀ ∘ b σ))
    (hy₁ : ∀ σ : G, IsCoordsWithUnit L (y₁ σ) (v₁ ∘ b σ)) {u : Aˣ}
    (hu : u • v₀ ∘ f ∘ X = v₁ ∘ f ∘ X) :
    ∃ a ∉ m, ∃ τ : G, ∀ (C : CommAlg k) (ψ : A ⟶ C), IsUnit (ψ a) → ∀ ρ : G,
      (y₀ (τ * ρ)).map ψ = (y₁ ρ).map ψ := by sorry

lemma New.Variety.injective_H_map_of_comp_eq_nsmul {C : Type 1} [Category C] (k : Type) [Field k]
    [CharZero k] {F : AbFunctor C} [CoeffAction k F] {N N' Q : AbFunctor C} {α : N' ⟶ N}
    {ν : Q ⟶ N'} {l : Q ⟶ N} {n : ℕ} (hn : n ≠ 0) (h_comp : ν ≫ α = n • l)
    (h_l : IsCohomEquiv F l) (m : ℕ) :
    Injective (H.map F α m) := by sorry

lemma New.Variety.CutsOutLocus.IsNoetherNormalization.pullback_injective {p : ℕ} {k ι F : Type}
    [Field k] [EmbeddedInQpBar p k] [Field F] {R : CommRingCat} [Algebra R.carrier k] [Finite ι]
    [Algebra k F] {g : ι → CommAlgCat.of k F} {d n : ℕ} {Y : Over (AlgebraicGeometry.Spec R)}
    {Λ : Fin (d + 1) → ↥(homogeneousSubmodule ι k 1)} {L : LineBundle Y.left ι}
    [Fact (L.IsProjEmbedding Y.hom)] {ξ : PointsIn Y (CommAlgCat.of k F)}
    (hξ : IsCoordsWithUnit L ξ g) (hΛ : IsNoetherNormalization (k := k) Λ g)
    {Γ : Subfunctor (algPointsOf k R Y ⊗ projSpace k d)} {O : Subfunctor Γ.toFunctor}
    (hO :
      ∀ {A : CommAlg k} {x : PointsIn Y A} {v : ι → A} {hv : span (Set.range (evalForms Λ v)) = ⊤},
        IsHomogeneousSolution k g v → IsCoordsWithUnit L x v →
          ∃ hΓ : (x, projSpace.mk (evalForms Λ v) hv) ∈ Γ.obj A,
        ⟨(x, projSpace.mk (evalForms Λ v) hv), hΓ⟩ ∈ O A) :
    Function.Injective
      (H.map genericCoeff (genericOver.whiskerLeft
        (freeAb.map (O.ι ≫ Γ.ι ≫ snd (algPointsOf k R Y) (projSpace k d)))) n) := by sorry

end NormalizationPullback

end
