import Lib.Adelic.Hecke.Basic

noncomputable section

namespace New

open MonoidAlgebra

variable {G M : Type*} [Group G] [AddCommGroup M] [Module ℂ M]
  (ρ : Representation ℂ G M) (K : Subgroup G)

lemma asAlgebraHom_mapDomain {H : Type*} [Group H] (f : H →* G) (a : ℂ[H]) :
    ρ.asAlgebraHom (mapDomain f a) = Representation.asAlgebraHom (ρ.comp f) a := by sorry

variable {ρ} in

lemma commute_asAlgebraHom {T : Module.End ℂ M} (hT : ∀ g : G, Commute T (ρ g)) (a : ℂ[G]) :
    Commute T (ρ.asAlgebraHom a) := by sorry

def levelAlgebra : Subalgebra ℂ ℂ[G] where
  carrier := {a : ℂ[G] | ∀ y ∈ levelSpace ρ K, ρ.asAlgebraHom a y ∈ levelSpace ρ K}
  mul_mem' {a b} ha hb y hy := by
    simpa using ha _ (hb y hy)
  add_mem' {a b} ha hb y hy := by
    simpa using add_mem (ha y hy) (hb y hy)
  algebraMap_mem' c y hy := by
    simpa using Submodule.smul_mem (levelSpace ρ K) c hy

variable {ρ K} in
lemma mem_levelAlgebra {a : ℂ[G]} :
    a ∈ levelAlgebra ρ K ↔ ∀ y ∈ levelSpace ρ K, ρ.asAlgebraHom a y ∈ levelSpace ρ K := by sorry

def levelAction : levelAlgebra ρ K →ₐ[ℂ] Module.End ℂ (levelSpace ρ K) where
  toFun a := (ρ.asAlgebraHom a).restrict a.2
  map_one' := by simp [LinearMap.ext_iff, Subtype.ext_iff]
  map_mul' a b := by
    ext y
    exact LinearMap.congr_fun (map_mul ρ.asAlgebraHom a.1 b.1) y
  map_zero' := by simp [LinearMap.ext_iff, Subtype.ext_iff]
  map_add' a b := by
    ext y
    exact LinearMap.congr_fun (map_add ρ.asAlgebraHom a.1 b.1) y
  commutes' c := by
    ext y
    simp

variable {ρ K} in

@[simp] lemma coe_levelAction_apply (a : levelAlgebra ρ K) (y : levelSpace ρ K) :
    (levelAction ρ K a y : M) = ρ.asAlgebraHom a y := by sorry

def universalLevelAlgebra : Subalgebra ℂ ℂ[G] :=
  ⨅ (M : Type) (_ : AddCommGroup M) (_ : Module ℂ M) (ρ : Representation ℂ G M), levelAlgebra ρ K

variable {K} in

lemma mem_universalLevelAlgebra {a : ℂ[G]} :
    a ∈ universalLevelAlgebra K ↔ ∀ (M : Type) [AddCommGroup M] [Module ℂ M]
      (ρ : Representation ℂ G M), a ∈ levelAlgebra ρ K := by sorry

lemma universalLevelAlgebra_le {M : Type} [AddCommGroup M] [Module ℂ M] (ρ : Representation ℂ G M) :
    universalLevelAlgebra K ≤ levelAlgebra ρ K := by sorry

end New

end
