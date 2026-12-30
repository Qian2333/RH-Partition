import Lib.GaloisRep.LocalGlobal.LocalFormTypes
import Lib.GaloisRep.Main.AllRanks

noncomputable section

namespace New.Patching

open Gf NumberField Module Algebra NormedField

variable {ℓ : ℕ} (E J : Type)
  {n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  (V : Space E n 1) (κ : Weight E) (m : ℕ)

structure TaylorWilesPlaces (E J : Type) [Field E] [NumberField E] [IsCMField E] (m : ℕ)
    [Algebra E Ω] where

  frobData : J → FrobeniusDatum E

  apart : IsConjApart (frobData · |>.place)

  dvd_q_sub_one (j : J) : m ∣ (frobData j).place.q - 1

variable {E J}

abbrev TaylorWilesPlaces.place {E : Type} [Field E] [NumberField E] [IsCMField E]
    {m : ℕ} [Algebra E Ω] (Q : TaylorWilesPlaces E J m) (j : J) :
    FinPlace E :=
  (Q.frobData j).place

attribute [instance] TaylorWilesPlaces.apart

structure BaseLevel where

  places : Finset (FinPlace E)

  forms : Submodule ℂ (V.forms κ)

  map_mem_forms (T : V.forms κ →ₗ[ℂ] V.forms κ) :
    (∀ k : stdLevel E n, Commute (V.formTranslation κ (componentOn n places k)) T) → forms ≤
      forms.comap T

  exists_level :
    ∃ (K : Subgroup (Gf E n)) (χ : K →* ℂ),
      K.IsOpen ∧ forms ≤ levelSpace ((V.formTranslation κ).comp (componentOn n places)) K χ

  card_aut_dvd (g : Gf E n) : Nat.card (classAut V.Γf (stdLevel E n) g) ∣ m

variable {V κ m} {D : BaseLevel V κ m} (L : J → FinPlace E)

namespace BaseLevel

def ellIntegralForms [ThePrime ℓ] [PadicIso ℓ] : Submodule EllAdicIntegers (V.forms κ) where
  carrier :=
    {f : ↥(V.forms κ) |
      ∀ g ∈ integralAbove n ℓ, ∀ i : WeylIndex n κ.1, ιℓ (f.1 g i) ∈ valuation.integer}
  add_mem' := by simp_all [add_mem]
  zero_mem' := by simp

  smul_mem' c f hf g hg i := by
    have h_val :
        ιℓ ((c • f).1 g i) = algebraMap EllAdicIntegers (PadicAlgCl ℓ) c * ιℓ (f.1 g i) := by
      simp [smul_def, iota_ell_algebraMap]
    rw [h_val]
    exact mul_mem c.2 (hf g hg i)

lemma localGroupAlgebra_le_endPreserving [ThePrime ℓ] [PadicIso ℓ] {w : FinPlace E}
    (hw : ↑ℓ ∉ w.asIdeal) :
    localGroupAlgebra w ≤ endPreserving (W := V.forms κ) ellIntegralForms := by sorry

abbrev repOff : Gf E n →* V.forms κ →ₗ[ℂ] V.forms κ :=
  (V.formTranslation κ).comp (componentOn n (Set.conjClosure D.places)ᶜ)

abbrev formsOfLevel : Submodule ℂ ↥(V.forms κ) :=
  D.forms ⊓ levelSpace D.repOff (levelOf L ⊥)

def Eigensystem : Set (Isotypic V κ) :=
  {x : Isotypic V κ | ∃ f ∈ x.val ⊓ D.formsOfLevel L, f ≠ 0}

def IsOffLevel [ThePrime ℓ] (w : FinPlace E) : Prop :=

  w ∉ D.places ∧
  star w ∉ D.places ∧
  ↑ℓ ∉ w.asIdeal ∧

  ∀ x ∈ D.Eigensystem L, x.val ⊓ D.formsOfLevel L ≤ eigenformsAt V κ w (x.heckeEigenvalues w)

lemma repOff_eq_of_mem_trivialOn (k : Gf E n) (hk : k ∈ trivialOn n D.places) :
    D.repOff k = V.formTranslation κ k := by sorry

@[reducible]
def FormEnd [ThePrime ℓ] [PadicIso ℓ] : Type := End ℂ (D.formsOfLevel L)
  deriving Semiring, Ring, Algebra EllAdicIntegers

abbrev integralEnd [ThePrime ℓ] [PadicIso ℓ] : Subalgebra EllAdicIntegers (D.FormEnd L) :=
  endPreserving (ellIntegralForms.comap ((formsOfLevel L).subtype.restrictScalars EllAdicIntegers))

lemma formsOfLevel_base_le : D.formsOfLevel ![] ≤ D.formsOfLevel L := by sorry

end BaseLevel

end New.Patching

namespace New.Patching.BaseLevel

open NumberField Module Filter LinearMap Submodule Gf DFinsupp

variable {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ]
  {E : Type} [Field E] [CMType E] {n : Type} [Fintype n] [DecidableEq n]
  {V : Space E n 1} {κ : Weight E} {c : ℕ} {D : BaseLevel (n := n) V κ c} {J : Type} [Finite J]
  {L : J → FinPlace E} (t : D.Eigensystem L → PadicAlgCl ℓ)

open scoped Classical in

instance : FiniteDimensional ℂ (D.formsOfLevel L) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.GaloisRep.TaylorWiles.3518811095._hygCtx._hyg.12", "inst._@.Lib.GaloisRep.TaylorWiles.3518811095._hygCtx._hyg.15", "n", "inst._@.Lib.GaloisRep.TaylorWiles.3518811095._hygCtx._hyg.19", "inst._@.Lib.GaloisRep.TaylorWiles.3518811095._hygCtx._hyg.22", "V", "κ", "c", "D", "J", "inst._@.Lib.GaloisRep.TaylorWiles.3518811095._hygCtx._hyg.40", "L"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : Fintype (D.Eigensystem L) := by

  refine Set.Finite.fintype ?_
  have h_exists : ∀ x : D.Eigensystem L,
      ∃ f ∈ (x : Isotypic V κ).val ⊓ D.formsOfLevel L, f ≠ 0 :=
    fun x ↦ x.prop
  choose f hf hf_ne using h_exists
  have h_indep : LinearIndependent ℂ fun x : Eigensystem L ↦ (⟨f x, (hf x).2⟩ : D.formsOfLevel L) :=
    .of_comp (formsOfLevel L).subtype
      (Isotypic.iSupIndep_val.linearIndependent _ (fun x ↦ (hf x).1) hf_ne)
  exact h_indep.finite

lemma _root_.New.Patching.Isotypic.eventually_le_eigenformsAt_of_fg (x : Isotypic V κ)
    (U : Submodule ℂ (V.forms κ)) (hU : U.FG) :
    U ≤ x.val → ∀ᶠ w : FinPlace E in cofinite, U ≤ eigenformsAt V κ w (x.heckeEigenvalues w) := by sorry

omit [PadicIso ℓ] in

lemma eventually_isOffLevel : ∀ᶠ w : FinPlace E in cofinite, D.IsOffLevel L w := by sorry

open scoped Classical in

lemma formsOfLevel_le_levelSpace :
    D.formsOfLevel L ≤
      levelSpace (V.formTranslation κ)
        (stdLevel E n ⊓ trivialOn n ↑((Set.finite_range L).toFinset ∪ D.places)) := by sorry

open scoped Classical in

@[irreducible]
def diagOp : End ℂ (V.forms κ) :=
  DFinsupp.lsum ℕ (fun x ↦ ιℓ.symm (t x) • x.1.1.subtype) ∘ₗ
    (DFinsupp.lsum ℕ fun x : D.Eigensystem L ↦ x.1.1.subtype).leftInverse

omit [Finite J] in

lemma diagOp_apply (x : Eigensystem L) {f : ↥(V.forms κ)} (hf : f ∈ (x : Isotypic V κ).val) :
    diagOp t f = ιℓ.symm (t x) • f := by sorry

seal Finset.univ in

lemma formsOfLevel_le_of_eigensystem {N : Submodule ℂ (V.forms κ)}
    (hN : ∀ x : D.Eigensystem L, (x : Isotypic V κ).val ⊓ D.formsOfLevel L ≤ N) :
    D.formsOfLevel L ≤ N := by sorry

lemma formEnd_ext {a b : D.FormEnd L}
    (h_agree :
      ∀ (x : D.Eigensystem L) (y : D.formsOfLevel L), ↑y ∈ (x : Isotypic V κ).val → a y = b y) :
    a = b := by sorry

def systemAction : (D.Eigensystem L → PadicAlgCl ℓ) →ₐ[EllAdicIntegers] D.FormEnd L where
  toFun t :=
    (diagOp t).restrict <|
      formsOfLevel_le_of_eigensystem fun x _ ⟨hf_iso, hf⟩ ↦
        Submodule.mem_comap.2 (diagOp_apply t x hf_iso ▸ smul_mem (formsOfLevel (m := c) (D := D) L)
          (ιℓ.symm (t x)) hf)

  map_one' := formEnd_ext fun x f hf ↦ Subtype.ext (by simp [diagOp_apply _ x hf])
  map_mul' _ _ :=
    formEnd_ext fun x f hf ↦ Subtype.ext (by simp [diagOp_apply _ x hf, smul_smul, mul_comm])
  map_zero' := formEnd_ext fun x f hf ↦ Subtype.ext (by simp [diagOp_apply _ x hf])
  map_add' _ _ := formEnd_ext fun x f hf ↦ Subtype.ext (by simp [diagOp_apply _ x hf, add_smul])
  commutes' _ :=
    formEnd_ext fun x f hf ↦ Subtype.ext (by simp [diagOp_apply _ x hf, ← iota_ell_algebraMap])

def heckeAlgebra (L : J → FinPlace E) :
    Subalgebra EllAdicIntegers (Eigensystem (m := c) (D := D) L → PadicAlgCl ℓ) :=
  (D.integralEnd (J := J) L).comap systemAction

def heckeAction : D.heckeAlgebra L →ₐ[EllAdicIntegers] D.integralEnd L :=
  (systemAction.comp (heckeAlgebra L).val).codRestrict (D.integralEnd L) fun t ↦ t.2

lemma isClosed_heckeAlgebra :
    IsClosed (D.heckeAlgebra L : Set (D.Eigensystem L → PadicAlgCl ℓ)) := by sorry

end New.Patching.BaseLevel

section AuxPlaceOperators

namespace New.Patching.BaseLevel

open Pi Fintype Polynomial Algebra Gf stdLevel MonoidHom Subgroup MulAction Module

variable {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ]
  {E : Type} [Field E] [CMType E] {n : Type} [Fintype n] [DecidableEq n]
  {V : Space E n 1} {κ : Weight E} {J : Type} [Fintype J] {ν c : ℕ}
  (D : BaseLevel V κ c) [Algebra E Ω]
  (Q : TaylorWilesPlaces E J (ℓ ^ ν)) (j : J)

abbrev reindexResidueGL {E : Type} [Field E] [NumberField E] [NumberField.IsCMField E] [Algebra E Ω]
    (Q : TaylorWilesPlaces E J (ℓ ^ ν)) :
    ((j : J) → GL (Fin (card n)) (ResField (Q.place j))) ≃*
      ((j : J) → GL n (ResField (Q.place j))) :=
  MulEquiv.piCongrRight fun j ↦ (reindexGL (R := ResField (Q.place j)) (equivFin n)).symm

def localOperators : Subalgebra EllAdicIntegers (D.integralEnd Q.place) where
  carrier :=
    {a : integralEnd Q.place |
      ∃ b : localGroupAlgebra (Q.place j), ∀ y : ↥(formsOfLevel Q.place), (a.1 y).1 = b.1 y}
  mul_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨a * b, by simp [ha, hb]⟩
  add_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨a + b, by simp [ha, hb]⟩
  algebraMap_mem' r := ⟨r • 1, by simp⟩

def residueRep : (∀ j : J, GL (Fin (card n)) (ResField (Q.place j))) →* D.integralEnd Q.place :=

  let R := levelRep (H := ⊥) D.repOff 1 (reindexResidueGL Q).toMonoidHom (by simp)
  { toFun g :=
      ⟨(D.repOff (liftResidue ((reindexResidueGL Q).toMonoidHom g))).restrict fun y hy ↦

          ⟨D.map_mem_forms _ (fun _ ↦ Commute.map (Gf.ext (by aesop)) (V.formTranslation κ)) hy.1,
            (R g ⟨y, hy.2⟩).2⟩,

        fun y hy x hx ↦ hy _ (mul_mem hx (stdLevel_le_localLevel
          (componentOn_mem_stdLevel (by simp))))⟩
    map_one' := by
      ext y : 3
      exact (congrArg Subtype.val (LinearMap.congr_fun R.map_one ⟨_, y.2.2⟩) :)
    map_mul' g h := by
      ext y : 3
      exact (congrArg Subtype.val (LinearMap.congr_fun (R.map_mul g h) ⟨_, y.2.2⟩) :) }

variable {D Q j}

private lemma residueRep_apply_coe (g : ∀ j : J, GL (Fin (card n)) (ResField (Q.place j)))
    (y : ↥(formsOfLevel Q.place)) :
    ((D.residueRep Q g).val y : V.forms κ) =
      D.repOff (liftResidue ((reindexResidueGL Q).toMonoidHom g)) y := by sorry

lemma mem_formsOfLevel_empty_iff_residueRep_fixed {y : ↥(formsOfLevel Q.place)} :
    ↑y ∈ D.formsOfLevel ![] ↔
      ∀ g : (j : J) → GL (Fin (card n)) (ResField (Q.place j)), (D.residueRep Q g).val y = y := by sorry

lemma localOperators.commute_heckeAction {a : integralEnd Q.place} (ha : a ∈ D.localOperators Q j)
    (t : heckeAlgebra Q.place) :
    Commute (heckeAction t) a := by sorry

lemma residueRep_mulSingle [DecidableEq J] (hQ : ∀ j : J, D.IsOffLevel ![] (Q.place j))
    (k : localIntGL (Fin (card n)) (Q.place j)) (y : ↥(formsOfLevel Q.place)) :
    ((D.residueRep Q (Pi.mulSingle j (reduceGL k))).val y).val =
      localFormRep V κ (Q.apart.star_ne j j) k y := by sorry

lemma residueRep_mem_localOperators [DecidableEq J] (hQ : ∀ j : J, D.IsOffLevel ![] (Q.place j))
    (g : GL (Fin (card n)) (ResField (Q.place j))) :
    D.residueRep Q (Pi.mulSingle j g) ∈ D.localOperators Q j := by sorry

omit [ThePrime ℓ] [PadicIso ℓ] [Fintype J] in

private lemma reindexGL_atPlace_mem_proIwahori_of_mem_levelOf {k : Gf E n}
    (hk : k ∈ levelOf Q.place ⊥) : reindexGL (equivFin n) (k.atPlace (Q.place j)) ∈ proIwahori := by sorry

omit [Fintype J] in

lemma exists_localOperators_aeval_hecke (hQ : ∀ j : J, D.IsOffLevel ![] (Q.place j))
    {a : D.integralEnd Q.place} (ha : a ∈ D.localOperators Q j)
    (g : GL (Fin (card n)) (LocField (Q.frobData j).place)) (G : EllAdicIntegers[X]) :
    let ρ := localFormRep V κ (Q.apart.star_ne j j)
    (∀ y : ↥(formsOfLevel Q.place), (a.val y).val ∈ levelSpace ρ.ρ proIwahori) →
    ∃ b ∈ D.localOperators Q j,
      ∀ y : ↥(formsOfLevel Q.place),
        (b.val y).val = aeval (heckeCoset ρ.ρ proIwahori g) G (a.val y).val := by sorry

lemma exists_orbit_weight {G H Δ : Type*} [Group G] [Group H] [Group Δ] [Fintype Δ]
    {Γ K : Subgroup G} (π : K →* H) {ψ : Δ →* H} (hψ : Function.Injective ψ) {c : ℕ}
    (h_aut : ∀ g : G, Nat.card (classAut Γ K g) ∣ c) :
    ∃ u : G ⧸ Γ → Δ → ℕ,
      (∀ (q : G ⧸ Γ) (y : K) (d : Δ), π y = ψ d⁻¹ → u (y⁻¹ • q) 1 = u q d) ∧
      ∀ q : G ⧸ Γ, ∑ d : Δ, u q d = c := by sorry

lemma exists_higman_operator (hQ : ∀ j : J, D.IsOffLevel ![] (Q.place j))
    {Δ : Type*} [Group Δ] [Fintype Δ]
    (φ : Δ →* ∀ j : J, GL (Fin (card n)) (ResField (Q.place j))) (hφ : Function.Injective φ) :
    ∃ Ψ : D.integralEnd Q.place, ∑ g : Δ,
      D.residueRep Q (φ g⁻¹) * Ψ * D.residueRep Q (φ g) = c := by sorry

end New.Patching.BaseLevel

end AuxPlaceOperators

end
