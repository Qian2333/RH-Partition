import Lib.Cohomology.Hodge.Site

namespace New.Variety

open CategoryTheory Limits Abelian.Ext AddCommGrpCat ShortComplex LinearMap TotalH pushout

variable {C : Type 1} [Category C] {F G F' G' : AbFunctor C}

set_option backward.isDefEq.respectTransparency false

lemma exists_cokernel_map_extClass {S : ShortComplex (AbFunctor C)} (hS : S.ShortExact)
    {A B : AbFunctor C} (α : A ⟶ B) [Mono α] (a : S.X₁ ⟶ A) (b : S.X₂ ⟶ B)
    (h_square : a ≫ α = S.f ≫ b) :
    ∃ c : S.X₃ ⟶ cokernel α,
      S.g ≫ c = b ≫ cokernel.π α ∧
      hS.extClass.comp (mk₀ a) (add_zero 1) =
        (mk₀ c).comp (ShortExact.mk (exact_cokernel α)).extClass (zero_add 1) := by sorry

lemma extClass_anticomm {Ψ Ξ Φ : AbFunctor C ⥤ AbFunctor C} [IsExactFunctor Φ] [IsExactFunctor Ψ]
    [Ξ.Additive] {i : Ψ ⟶ Ξ} {p : Ξ ⟶ Φ} {hw_zero : ∀ K : AbFunctor C, i.app K ≫ p.app K = 0}
    (h_row : ∀ K : AbFunctor C, ShortExact ⟨i.app K, p.app K, hw_zero K⟩)
    {T : ShortComplex (AbFunctor C)} (hT : T.ShortExact) :
    (hT.map_of_exact Φ).extClass.comp (h_row T.X₁).extClass (rfl : 1 + 1 = 2) =
      -(h_row T.X₃).extClass.comp (hT.map_of_exact Ψ).extClass rfl := by sorry

lemma TotalH.extClass_sign_comm {Ψ Ξ Φ : (C ⥤ Ab) ⥤ AbFunctor C} [IsExactFunctor Φ]
    [IsExactFunctor Ψ] [Ξ.Additive] {i : Ψ ⟶ Ξ} {p : Ξ ⟶ Φ}
    {hw_zero : ∀ K : C ⥤ Ab, i.app K ≫ p.app K = 0}
    (h_row : ∀ K : C ⥤ Ab, ShortExact ⟨i.app K, p.app K, hw_zero K⟩) {a : ℕ} (x : H F G a) :
    comp (map Φ (DirectSum.of (H F G) a x)) (h_row G).extClass.toTotalH =
      (-1) ^ a • comp (h_row F).extClass.toTotalH (map Ψ x.toTotalH) := by sorry

lemma abTensor_flip_map_app_comp_eq_zero {E : AbFunctor C} {f : G' ⟶ E} {g : E ⟶ G}
    (hfg : f ≫ g = 0) (K : AbFunctor C) :
    (abTensor.flip.map f).app K ≫ (abTensor.flip.map g).app K = 0 := by sorry

lemma abTensor_shortExact [HasFlatValues G] {E : AbFunctor C} {f : G' ⟶ E} {g : E ⟶ G}
    {hfg : f ≫ g = 0} (hS : ShortExact (ShortComplex.mk f g hfg)) (K : AbFunctor C) :
    ShortExact (ShortComplex.mk ((abTensor.flip.map f).app K) ((abTensor.flip.map g).app K)
      (abTensor_flip_map_app_comp_eq_zero hfg K)) := by sorry

def Gm : AbFunctor CommRingCat :=
  liftCoeff (forget₂ CommRingCat CommMonCat ⋙ CommMonCat.units ⋙ CommGrpCat.toAddCommGrp)

lemma Gm.ext {A : CommRingCat} {u v : Gm A} : u = v ↔ u.down.val = v.down.val := by sorry

structure Cocycle (F G : AbFunctor C) where

  component {c d : C} : (c ⟶ d) → (F.obj c ⟶ G.obj d)

  cocycle_comp {c d e : C} (f : c ⟶ d) (g : d ⟶ e) :
      component (f ≫ g) = component f ≫ G.map g + F.map f ≫ component g

namespace Cocycle

variable (D : Cocycle F G)

@[local simp]
def extension : ShortComplex (AbFunctor C) where
  X₁ := G
  X₂ :=
    { obj c := AddCommGrpCat.of (G.obj c × F.obj c)
      map f :=
        ofHom (((G.map f).hom.coprod (D.component f).hom).prod
          ((F.map f).hom.comp (AddMonoidHom.snd ..)))
      map_id c := by

        have h_zero : D.component (𝟙 c) = 0 := by simpa using D.cocycle_comp (𝟙 c) (𝟙 c)
        aesop
      map_comp := by aesop (add simp [cocycle_comp, add_assoc]) }
  X₃ := F
  f := { app _ := ofHom (AddMonoidHom.inl ..) }
  g := { app _ := ofHom (AddMonoidHom.snd ..) }

lemma shortExact_extension : D.extension.ShortExact := by sorry

noncomputable abbrev cohomClass : TotalH F G := toTotalH D.shortExact_extension.extClass

lemma cohomClass_comp_eq_extClass {S : ShortComplex (AbFunctor C)} (hS : ShortExact S)
    (α : F ⟶ S.X₃) (β : G ⟶ S.X₁) (σ : ∀ c : C, F.obj c ⟶ S.X₂.obj c)
    (h_lift : ∀ c : C, σ c ≫ S.g c = α c)
    (h_cocycle : ∀ (c d : C) (f : c ⟶ d),
      σ c ≫ S.X₂.map f = D.component f ≫ β d ≫ S.f d + F.map f ≫ σ d) :
    D.cohomClass.comp (TotalH.homClass β) = pullbackAlong α hS.extClass.toTotalH := by sorry

lemma cohomClass_naturality (D' : Cocycle F' G') (α : F ⟶ F') (β : G ⟶ G')
    (h_comm : ∀ (c d : C) (f : c ⟶ d), α.app c ≫ D'.component f = D.component f ≫ β.app d) :
    D.cohomClass.comp (TotalH.homClass β) = pullbackAlong α D'.cohomClass := by sorry

lemma map_cohomClass_restrict {φ : C ⥤ C} :
    D.cohomClass.map (restrictAlong φ) =
      cohomClass ⟨fun f ↦ by exact D.component (φ.map f), by simp [cocycle_comp]⟩ := by sorry

end Cocycle

end New.Variety

section Contraction

open ExteriorAlgebra CliffordAlgebra

namespace New.Variety

variable {T T' M M' : Type} [CommRing T] [CommRing T'] [AddCommGroup M] [AddCommGroup M']
  [Module T M] [Module T' M'] {a : T →+* T'} (φ : M →ₛₗ[a] T' × M')

lemma algebraMapInv_exteriorMap (m : M →ₛₗ[a] M') (x : ExteriorAlgebra T M) :
    algebraMapInv (exteriorMap m x) = a (algebraMapInv x) := by sorry

noncomputable def contraction : ExteriorAlgebra T M →ₛₗ[a] ExteriorAlgebra T' M' where
  toFun :=
    ExteriorAlgebra.map (LinearMap.snd T' T' M') ∘
      CliffordAlgebra.contractLeft (LinearMap.fst T' T' M') ∘ exteriorMap φ
  map_add' := by simp
  map_smul' := by simp

@[simp]
lemma contraction_one : contraction φ 1 = 0 := by sorry

noncomputable abbrev exteriorMapSnd : ExteriorAlgebra T M →+* ExteriorAlgebra T' M' :=
  exteriorMap (LinearMap.snd T' T' M' ∘ₛₗ φ)

@[simp]
lemma contraction_ι_mul (m : M) (x : ExteriorAlgebra T M) :
    contraction φ (ExteriorAlgebra.ι T m * x) =
      (φ m).1 • exteriorMapSnd φ x - ExteriorAlgebra.ι T' (φ m).2 * contraction φ x := by sorry

lemma contraction_mul {s : M' →ₗ[T'] M'} (hs : ∀ m : M', s m = -m) (x y : ExteriorAlgebra T M) :
    contraction φ (x * y) =
      exteriorMap s (exteriorMapSnd φ x) * contraction φ y +
        contraction φ x * exteriorMapSnd φ y := by sorry

end New.Variety

end Contraction
