import Lib.Cohomology.Etale.FilteredLimits
import Lib.PadicComparison.Completion

noncomputable section

namespace New.Variety

open CategoryTheory AlgebraicGeometry CommRingCat LocallyConstant WittVector Function AddCommGrpCat
  TensorProduct Pi

variable {ℓ : ℕ} [ThePrime ℓ] {n : ℕ} (R : CommRingCat)
  (Ω : Type) [CommRing Ω] [Algebra R Ω]
  (Γ : Type*) [Group Γ] [MulSemiringAction Γ Ω] [SMulCommClass Γ R Ω]

abbrev ellAdicCoeff : AbFunctor TestRing :=
  moduleCoeff (asModules ((testIncl ⋙ locConstAlg) ⋙ wittFunctor ℤ_[ℓ]))

def ellAdicPull (n : ℕ) {M N : AbFunctor TestRing} :
    (M ⟶ N) →+ ℚ_[ℓ] ⊗[ℤ_[ℓ]] H N ellAdicCoeff n →ₗ[ℚ_[ℓ]] ℚ_[ℓ] ⊗[ℤ_[ℓ]] H M ellAdicCoeff n :=
  AddMonoidHom.mk' (fun α : M ⟶ N ↦ (H.mapₗ ℤ_[ℓ] ellAdicCoeff α n).baseChange ℚ_[ℓ])
    (by aesop (add simp [H.mapₗ, H.map, Abelian.Ext.mk₀_add, tmul_add]))

lemma ellAdicPull.comp {M N K : AbFunctor TestRing} (α : M ⟶ N) (β : N ⟶ K)
    (x : ℚ_[ℓ] ⊗[ℤ_[ℓ]] H K ellAdicCoeff n) :
    ellAdicPull (ℓ := ℓ) n α (ellAdicPull n β x) = ellAdicPull n (α ≫ β) x := by sorry

def geomPoints : Over (Spec R) ⥤ PointFunctor where
  obj X := baseChangeOf (pointsToBase X.hom) (ofHom (algebraMap R Ω))

  map {X Y} f :=
    { app B :=
        ↾fun x ↦
          ⟨(ULift.up (x.1.1.1 ≫ f.1), x.1.2), by

            have h_over : (x.1.1.1 ≫ f.1) ≫ Y.hom = x.1.1.1 ≫ X.hom := by simp
            exact (congrArg (fun h ↦ ULift.up (Spec.preimage h)) h_over).trans x.2⟩ }

def ellAdicCohom (n : ℕ) : (Over (Spec R))ᵒᵖ ⥤ ModuleCat ℚ_[ℓ] :=
  (geomPoints R Ω).op ⋙
    { obj X := ModuleCat.of ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] H (freeAb.obj (testIncl ⋙ X.unop)) ellAdicCoeff n)
      map u := ModuleCat.ofHom (ellAdicPull n (freeAb.map (mapOnTests u.unop)))
      map_id := by aesop_cat (add simp [ellAdicPull, H.mapₗ])
      map_comp := by aesop_cat (add simp [ellAdicPull.comp]) }

def ellAdicCohom.galoisAction (X : Over (Spec R)) (n : ℕ) :
    Representation ℚ_[ℓ] Γ (ellAdicCohom R Ω n ⟨X⟩) :=

  MonoidHom.comp
    { toFun (g : Ω ≃ₐ[R] Ω) :=
        ellAdicPull n
          (freeAb.map (mapOnTests (baseChangeTransition _ (CommRingCat.ofHom g) (by aesop))))
      map_one' := congr($((ellAdicCohom R Ω n).map_id (Opposite.op X)).hom)
      map_mul' g g' := by
        ext
        erw [ellAdicPull.comp, ← freeAb.map_comp]
        rfl }
    (MulSemiringAction.toAlgAut Γ R Ω)

lemma ellAdicCohom.map_galoisAction {X Y : Over (Spec R)} (f : X ⟶ Y) (g : Γ)
    (x : ((ellAdicCohom R Ω n).obj (Opposite.op Y))) :
    (ellAdicCohom R Ω n).map f.op (galoisAction R Ω Γ Y n g x) =
      galoisAction R Ω Γ X n g ((ellAdicCohom R Ω n).map f.op x) := by sorry

lemma exists_ellAdicCoeff_modShortExact_pow (k : ℕ) :
    ∃ q : ellAdicCoeff ⟶ locConstCoeff ⟨TruncatedWittVector ℓ k (ZMod ℓ)⟩,
      ModShortExact ↑(ℓ ^ k) q := by sorry

lemma exists_ellAdicCoeff_modShortExact :
    ∃ q : ellAdicCoeff ⟶ locConstCoeff ⟨ZMod ℓ⟩,
      ModShortExact ↑ℓ q ∧
      ∀ (N : AbFunctor TestRing) (n : ℕ), IsDerivedComplete (ℓ : ℤ_[ℓ]) (H N ellAdicCoeff n) := by sorry

lemma finite_H_ellAdicCoeff {N : AbFunctor TestRing}
    (h_finite : Finite (H N (locConstCoeff ⟨ZMod ℓ⟩) n)) :
    Module.Finite ℤ_[ℓ] (H N ellAdicCoeff n) := by sorry

lemma IsCohomEquiv.bijective_ellAdicPull {M N : AbFunctor TestRing} {α : M ⟶ N}
    (h_equiv : IsCohomEquiv (locConstCoeff ⟨ZMod ℓ⟩) α) :
    Bijective (ellAdicPull (ℓ := ℓ) n α) := by sorry

end New.Variety

end
