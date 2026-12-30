import Lib.Adelic.TraceFormula.LevelAlgebra
import New.UpperBound.Objects.Rows

noncomputable section

namespace New

open Submodule MonoidAlgebra Representation Gf Module ComplexOrder

section General

variable {E n : Type} [Field E] [NumberField E] [NumberField.IsCMField E] [Fintype n]
  [DecidableEq n] {S : Set (FinPlace E)}

lemma mem_levelSpace_iff_forall_apply_eq {G M : Type*} [Group G] [AddCommGroup M] [Module ℂ M]
    {ρ : Representation ℂ G M} {K : Subgroup G} {y : M} :
    y ∈ levelSpace ρ K ↔ ∀ k ∈ K, ρ k y = y := by sorry

lemma commute_asAlgebraHom_mapDomain_trivialOn {W : Type} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (Gf E n) W) {k : Gf E n} (hk : k ∈ supportedOn n S)
    (a : ℂ[trivialOn n S]) :
    Commute (ρ k) (ρ.asAlgebraHom (mapDomain (trivialOn n S).subtype a)) := by sorry

lemma mapDomain_mem_universalLevelAlgebra {J : Subgroup (Gf E n)} (hJ_le : J ≤ stdLevel E n)
    (hJ_ge : stdLevel E n ⊓ trivialOn n S ≤ J) {a : ℂ[trivialOn n S]}
    (ha : a ∈ universalLevelAlgebra ((stdLevel E n).subgroupOf (trivialOn n S))) :
    mapDomain (trivialOn n S).subtype a ∈ universalLevelAlgebra J := by sorry

end General

namespace Data

variable {P : Parameters} (D : Data P) {s : D.RowIndex → ℤˣ} (V : Space D.E D.RowIndex s)

structure IsSplitOffLevel (w : FinPlace D.E) : Prop where

  isSplit : w.IsSplit

  notMem_conjClosure : w ∉ (Set.range D.chosenPlace).conjClosure

protected lemma IsSplitOffLevel.star {D : Data P} {w : FinPlace D.E}
    (hw : D.IsSplitOffLevel w) : D.IsSplitOffLevel (star w) := by sorry

abbrev offLevelGroup : Subgroup (Gf D.E D.RowIndex) :=
  trivialOn D.RowIndex (Set.range D.chosenPlace)

lemma IsSplitOffLevel.ofSplitPlace_mem {D : Data P} {w : FinPlace D.E} (hw : D.IsSplitOffLevel w)
    (g : GL D.RowIndex (LocField w)) : ofSplitPlace hw.isSplit g ∈ D.offLevelGroup := by sorry

lemma principalForms_le_sphericalAt {w : FinPlace D.E} (hw : D.IsSplitOffLevel w) :
    D.principalForms V ≤ sphericalAt (V.formRep (typeKernel D.paramW s)) w := by sorry

lemma heckeSplit_mem_principalForms {w : FinPlace D.E} (hw : D.IsSplitOffLevel w) (i : ℕ)
    {y : V.Form (typeKernel D.paramW s)} (hy : y ∈ D.principalForms V) :
    heckeSplit (V.formRep (typeKernel D.paramW s)) hw.isSplit i y ∈ D.principalForms V := by sorry

def principalHeckeSplit {w : FinPlace D.E} (hw : D.IsSplitOffLevel w) (i : ℕ) :
    End ℂ (D.principalForms V) :=
  (heckeSplit (V.formRep (typeKernel D.paramW s)) hw.isSplit i).restrict
    fun _ hy ↦ D.heckeSplit_mem_principalForms V hw i hy

lemma coe_principalHeckeSplit_apply {w : FinPlace D.E} (hw : D.IsSplitOffLevel w) (i : ℕ)
    (y : D.principalForms V) :
    (D.principalHeckeSplit V hw i y).val =
      heckeSplit (V.formRep (typeKernel D.paramW s)) hw.isSplit i y := by sorry

def sphericalAlgebra : Subalgebra ℂ ℂ[D.offLevelGroup] :=
  (universalLevelAlgebra D.chosenLevel).comap (mapDomainAlgHom ℂ ℂ D.offLevelGroup.subtype)

lemma mem_sphericalAlgebra {a : ℂ[D.offLevelGroup]} :
    a ∈ D.sphericalAlgebra ↔
      mapDomain D.offLevelGroup.subtype a ∈ universalLevelAlgebra D.chosenLevel := by sorry

lemma mem_sphericalAlgebra_of_mem_universalLevelAlgebra {a : ℂ[D.offLevelGroup]}
    (ha : a ∈ universalLevelAlgebra ((stdLevel D.E D.RowIndex).subgroupOf D.offLevelGroup)) :
    a ∈ D.sphericalAlgebra := by sorry

def heckeAlgebra : Subalgebra ℂ
    (∀ {s : D.RowIndex → ℤˣ} (V : Space D.E D.RowIndex s), End ℂ (D.principalForms V)) where
  carrier := {T | ∃ a ∈ D.sphericalAlgebra,
    ∀ {s : D.RowIndex → ℤˣ} (V : Space D.E D.RowIndex s) (y : D.principalForms V),
      (T V y).val = (V.formRep (typeKernel D.paramW s)).asAlgebraHom
        (mapDomain D.offLevelGroup.subtype a) y}
  mul_mem' := by
    rintro S T ⟨a, ha, hS⟩ ⟨b, hb, hT⟩
    exact ⟨a * b, mul_mem ha hb,
      fun V y ↦ by simp only [mapDomain_mul, map_mul, End.mul_apply, Pi.mul_apply, hS, hT]⟩
  add_mem' := by
    rintro S T ⟨a, ha, hS⟩ ⟨b, hb, hT⟩
    exact ⟨a + b, add_mem ha hb, fun V y ↦ by simp [mapDomain_add, hS, hT]⟩
  algebraMap_mem' c := ⟨c • 1, D.sphericalAlgebra.smul_mem (one_mem _) c,
    fun V y ↦ by simp [one_def, Algebra.algebraMap_eq_smul_one]⟩

lemma mem_heckeAlgebra
    {T : ∀ {s : D.RowIndex → ℤˣ} (V : Space D.E D.RowIndex s), End ℂ (D.principalForms V)} :
    (fun {s : D.RowIndex → ℤˣ} (V : Space D.E D.RowIndex s) ↦ T V) ∈ D.heckeAlgebra ↔
      ∃ a ∈ D.sphericalAlgebra,
        ∀ {s : D.RowIndex → ℤˣ} (V : Space D.E D.RowIndex s) (y : D.principalForms V),
          (T V y).val = (V.formRep (typeKernel D.paramW s)).asAlgebraHom
            (mapDomain D.offLevelGroup.subtype a) y := by sorry

lemma exists_heckeAlgebra_eq_asAlgebraHom {a : ℂ[D.offLevelGroup]} (ha : a ∈ D.sphericalAlgebra) :
    ∃ T : D.heckeAlgebra,
      ∀ {s : D.RowIndex → ℤˣ} (V : Space D.E D.RowIndex s) (y : D.principalForms V),
        (T.val V y).val = (V.formRep (typeKernel D.paramW s)).asAlgebraHom
          (mapDomain D.offLevelGroup.subtype a) y := by sorry

lemma exists_asAlgebraHom_eq_heckeSplit {w : FinPlace D.E} (hw : D.IsSplitOffLevel w) (i : ℕ) :
    ∃ a : ℂ[D.offLevelGroup], ∀ (W : Type) [AddCommGroup W] [Module ℂ W]
      (ρ : Representation ℂ (Gf D.E D.RowIndex) W),
      ρ.asAlgebraHom (mapDomain D.offLevelGroup.subtype a) = heckeSplit ρ hw.isSplit i := by sorry

lemma principalHeckeSplit_mem_heckeAlgebra {w : FinPlace D.E} (hw : D.IsSplitOffLevel w) (i : ℕ) :
    (fun {s : D.RowIndex → ℤˣ} (V : Space D.E D.RowIndex s) ↦ D.principalHeckeSplit V hw i) ∈
      D.heckeAlgebra := by sorry

open scoped Classical in

def heckeOperator (x : FinPlace D.E × ℕ) : D.heckeAlgebra :=
  if hx : D.IsSplitOffLevel x.1 then
    ⟨fun V ↦ D.principalHeckeSplit V hx x.2, D.principalHeckeSplit_mem_heckeAlgebra hx x.2⟩
  else 0

lemma coe_heckeOperator_apply {w : FinPlace D.E} (hw : D.IsSplitOffLevel w) (i : ℕ)
    (y : D.principalForms V) :
    ((D.heckeOperator (w, i)).val V y).val =
      heckeSplit (V.formRep (typeKernel D.paramW s)) hw.isSplit i y := by sorry

def eigenPart (p : FinPlace D.E × ℕ → ℂ) : Submodule ℂ (D.principalForms V) :=
  ⨅ x : FinPlace D.E × ℕ, ((D.heckeOperator x).val V).eigenspace (p x)

lemma mem_eigenPart {p : FinPlace D.E × ℕ → ℂ} {y : D.principalForms V} :
    y ∈ D.eigenPart V p ↔ ∀ x : FinPlace D.E × ℕ, (D.heckeOperator x).val V y = p x • y := by sorry

lemma hasHeckePolynomial_of_mem_eigenPart {p : FinPlace D.E × ℕ → ℂ} {y : D.principalForms V}
    {w : FinPlace D.E} (hy : y ∈ D.eigenPart V p) (hw : D.IsSplitOffLevel w) :
    HasHeckePolynomial (V.formRep (typeKernel D.paramW s)) hw.isSplit
      (heckePolyEval D.RowIndex w fun i : ℕ ↦ p (w, i)) y.val := by sorry

lemma smul_mul_heckeOperator_sub_smul_apply {d : FinPlace D.E × ℕ → ℂ} {y : D.principalForms V}
    (hy : y ∈ D.eigenPart V d) (T : D.heckeAlgebra) (x : FinPlace D.E × ℕ) (a b : ℂ) :
    (a • (T * D.heckeOperator x - b • T)).val V y = (a * (d x - b)) • T.val V y := by sorry

open scoped Classical in

lemma exists_hecke_proj_eigenPart (q : FinPlace D.E × ℕ → ℂ) (F : Finset (FinPlace D.E × ℕ → ℂ)) :
    ∃ T : D.heckeAlgebra, ∀ d ∈ insert q F,
      ∀ {s : D.RowIndex → ℤˣ} {V : Space D.E D.RowIndex s}, ∀ y ∈ D.eigenPart V d,
        T.val V y = if d = q then y else 0 := by sorry

lemma coe_principalRep_apply (g : D.chosenGL) (y : D.principalForms V) :
    (D.principalRep V g y).val = V.formRep (typeKernel D.paramW s) (liftResidue g).val y := by sorry

def liftGroupAlgebra (x : ℂ[D.chosenGL]) : ℂ[Gf D.E D.RowIndex] :=
  mapDomain (fun g ↦ (liftResidue g).val) x

lemma liftGroupAlgebra_add (x x' : ℂ[D.chosenGL]) :
    D.liftGroupAlgebra (x + x') = D.liftGroupAlgebra x + D.liftGroupAlgebra x' := by sorry

lemma coe_principalRep_asAlgebraHom_apply (x : ℂ[D.chosenGL]) (y : D.principalForms V) :
    ((D.principalRep V).asAlgebraHom x y).val =
      (V.formRep (typeKernel D.paramW s)).asAlgebraHom (D.liftGroupAlgebra x) y := by sorry

lemma liftResidue_apply_mem_levelSpace {M : Type} [AddCommGroup M] [Module ℂ M]
    {ρ : Representation ℂ (Gf D.E D.RowIndex) M} (g : D.chosenGL) {y : M}
    (hy : y ∈ levelSpace ρ D.chosenLevel) :
    ρ (liftResidue g).val y ∈ levelSpace ρ D.chosenLevel := by sorry

lemma liftGroupAlgebra_mem_universalLevelAlgebra (x : ℂ[D.chosenGL]) :
    D.liftGroupAlgebra x ∈ universalLevelAlgebra D.chosenLevel := by sorry

lemma commute_heckeAlgebra_principalRep (T : D.heckeAlgebra) (x : ℂ[D.chosenGL]) :
    Commute (T.val V) ((D.principalRep V).asAlgebraHom x) := by sorry

def heckeOnGood : D.heckeAlgebra →* End ℂ (D.goodForms V) where
  toFun T := (T.val V).restrict <| by

    rintro _ ⟨y, rfl⟩
    exact ⟨T.val V y, LinearMap.congr_fun (D.commute_heckeAlgebra_principalRep V T D.e₀).eq.symm y⟩
  map_one' := rfl
  map_mul' _ _ := rfl

lemma coe_heckeOnGood_apply (T : D.heckeAlgebra) (y : D.goodForms V) :
    (D.heckeOnGood V T y).val = T.val V y := by sorry

lemma principalRep_mem_eigenPart {p : FinPlace D.E × ℕ → ℂ} {y : D.principalForms V}
    (hy : y ∈ D.eigenPart V p) (x : ℂ[D.chosenGL]) :
    (D.principalRep V).asAlgebraHom x y ∈ D.eigenPart V p := by sorry

lemma iSupIndep_eigenPart : iSupIndep (D.eigenPart V) := by sorry

lemma finite_setOf_inf_eigenPart_ne_bot [Module.Finite ℂ (D.principalForms V)]
    (N : Submodule ℂ (D.principalForms V)) :
    {p : FinPlace D.E × ℕ → ℂ | N ⊓ D.eigenPart V p ≠ ⊥}.Finite := by sorry

lemma exists_mem_eigenPart_of_heckeSplit_eq_smul {y : D.principalForms V}
    (hy : ∀ (w : FinPlace D.E) (hw : D.IsSplitOffLevel w) (i : ℕ), ∃ c : ℂ,
      heckeSplit (V.formRep (typeKernel D.paramW s)) hw.isSplit i y = c • y.val) :
    ∃ p : FinPlace D.E × ℕ → ℂ, y ∈ D.eigenPart V p := by sorry

lemma iSup_eigenPart_eq_top (D : Data P) {s : D.RowIndex → ℤˣ} (V : Space D.E D.RowIndex s)
    [Module.Finite ℂ (D.principalForms V)] :
    ⨆ p : FinPlace D.E × ℕ → ℂ, D.eigenPart V p = ⊤ := by sorry

end Data

end New

end
