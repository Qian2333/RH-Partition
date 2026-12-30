import Lib.Cohomology.Hodge.DepthVanishing
import Lib.General.Groups.CongruenceSubgroups
import Lib.PadicComparison.HodgeTate.ExtCocycles

noncomputable section

namespace New.Variety

section LocusEquations

open CategoryTheory RingHom Set Ideal

variable {k : Type} [Field k] {X : CommAlg k ⥤ Type 1} {d : ℕ} {R K : CommAlg k}

lemma eq_comp_structureMap_of_ker_le {ζ : R ⟶ CommAlgCat.of k k} {φ : R ⟶ K}
    (h_ker : ker ζ.hom ≤ ker φ.hom) :
    φ = ζ ≫ structureMap := by sorry

def CutsOutLocus (X : CommAlg k ⥤ Type 1) (P : (K : CommAlg k) → X.obj K → Prop) (x : X.obj R)
    (f : Fin d → R) : Prop :=
  ∀ (C : CommAlg k) (α : R ⟶ C), span (Set.range f) ≤ ker α.hom ↔ P C (X.map α x)

section OffPoints

variable {x : X.obj K} {s : Set (X.obj (CommAlgCat.of k k))}

lemma mem_offPoints_iff [IsSeparatedFunctor X] (hK : IsField K) :
    x ∈ offPoints s K ↔ ¬ComesFromPoints (X := X) s K x := by sorry

end OffPoints

section CutsOut

variable {g : Fin d → R} {x : X.obj R} {P : (K : CommAlg k) → X.obj K → Prop}

lemma CutsOutLocus.preimage_fieldLocus_not (h : CutsOutLocus X P x g) :
    (fieldLocus fun (K : CommAlg k) (y : X.obj K) ↦ ¬P K y).preimage (pointMap x) =
      unimodular.preimage (pointMap ⟨g⟩) := by sorry

end CutsOut

end LocusEquations

section GrothendieckSymbol

open CategoryTheory Function MonoidalCategory TensorProduct Finset Abelian Ext RingHom TrivSqZeroExt
  Matrix exteriorPower Set Ideal Fin ULift witnessed HodgeTest Comparison H TotalH freeAb

set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k]
  {d : ℕ} {V : HodgeTest k ⥤ Type 1} (f : V ⟶ HodgeTest.sqZeroExt ⋙ affineSpace k d)

def jouanolouRel :
    Subfunctor (V ⊗ CategoryTheory.Functor.mk (·.baseAlg) (·.fst) ⋙ affineSpace k d) where
  obj c := {(v, l) | l.down ⬝ᵥ TrivSqZeroExt.fst ∘ (f.app c v).down = 1}
  map {c c' : HodgeTest k} (φ : c ⟶ c') x hx := by

    change (φ.fst ∘ x.snd.down) ⬝ᵥ fst ∘ (f.app c' (V.map φ x.fst)).down = 1
    rw [f.naturality_apply]
    have h_image := congrArg φ.fst.hom.toRingHom
      (hx : x.snd.down ⬝ᵥ TrivSqZeroExt.fst ∘ (f.app c x.fst).down = 1)
    rw [map_one, map_dotProduct] at h_image
    exact h_image

lemma exists_jouanolouRel_of_unimodular (c : HodgeTest k)
    (v : (HodgeTest.sqZeroExt ⋙ affineSpace k d).obj c)
    (h : v ∈ ((unimodular : Subfunctor (affineSpace k d)).whisker HodgeTest.sqZeroExt).obj c) :
    ∃ l, (v, l) ∈ (jouanolouRel (𝟙 (HodgeTest.sqZeroExt ⋙ affineSpace k d))).obj c := by sorry

variable {R : Subfunctor (V ⊗ CategoryTheory.Functor.mk (·.baseAlg) (·.fst) ⋙ affineSpace k d)}
  (ω : freeAb.obj V ⟶ hodgeCoeff) {c : HodgeTest k}

instance : Module c.baseAlg (hodgeCoeff.obj c) := module' (M := ExteriorAlgebra ..)

@[simp]
def detCochain : freeAb.obj (witnessed R d) ⟶ hodgeCoeff :=
  desc (Y := witnessed R d)
    (fun c t ↦ det (fun i ↦ (t.val.snd i).down) • ω.app c (FreeAbelianGroup.of t.val.fst))
    fun c c' φ t ↦ by

      refine congrArg up (.symm ((exteriorMap_smul ..).trans (congrArg₂ _ (map_det ..) ?_)))
      exact (congrArg ULift.down (ω.naturality_apply φ (FreeAbelianGroup.of t.val.fst))).symm

lemma sum_minor_eq_mul_det (t : Matrix (Fin (d + 1)) (Fin (d + 1)) c.baseAlg)
    (f : Fin (d + 1) → c.baseAlg) (i : Fin (d + 1)) (h : ∀ j : Fin (d + 1), t j ⬝ᵥ f = 1) :
    ∑ j : Fin d.succ, (-1) ^ (j.val + i.val) • (t.submatrix j.succAbove i.succAbove).det =
      f i * t.det := by sorry

def detCocycle : abCoker (boundary (jouanolouRel f) d) ⟶ hodgeCoeff :=
  abCoker.desc (detCochain ω) <|
    freeAb.hom_ext fun c ⟨⟨v, l⟩, hl_one⟩ ↦ by

      have h_rows (j : Fin (d + 1)) :
          vecCons 0 (l j).down ⬝ᵥ vecCons 0 (TrivSqZeroExt.fst ∘ (f.app c v).down) = 1 := by
        have h_row : (l j).down ⬝ᵥ TrivSqZeroExt.fst ∘ (f.app c v).down = 1 := hl_one j
        simpa using h_row

      have h_minor (j : Fin (d + 1)) :
          (submatrix (fun j ↦ vecCons 0 (l j).down) j.succAbove succ).det =
            det fun i ↦ (l (j.succAbove i)).down :=
        rfl
      have h_sum :
          ∑ j : Fin (d + 1), (-1) ^ (j : ℕ) * (det fun i ↦ (l (j.succAbove i)).down) = 0 := by
        simpa [h_minor] using sum_minor_eq_mul_det (fun j ↦ vecCons 0 (l j).down) _ 0 h_rows

      simpa [boundary, sum_app_apply, -NatTrans.app_sum, ← smul_assoc, sum_smul, reindexWitness]
        using congrArg (· • ω.app c (.of v)) h_sum

@[simp]
lemma pi_comp_detCocycle :
    abCoker.π (boundary (jouanolouRel f) d) ≫ detCocycle f ω = detCochain ω := by sorry

def volumeForm : freeAb.obj (HodgeTest.sqZeroExt ⋙ affineSpace k d) ⟶ hodgeCoeff :=
  desc (fun c v ↦ ⟨(ιMulti c.baseAlg d (TrivSqZeroExt.snd ∘ v.down)).val⟩) fun _ _ _ _ ↦
    congrArg up (exteriorMap_iotaMulti ..).symm

def symbolClass : HodgeH (relFreeAb (unimodular : Subfunctor (affineSpace k d))) d :=
  cocycleClass exists_jouanolouRel_of_unimodular
    (detCocycle (𝟙 (HodgeTest.sqZeroExt ⋙ affineSpace k d)) volumeForm)

abbrev IsInducedByCoords (v : Fin d → c.baseAlg)
    (f : Fin d → TrivSqZeroExt c.baseAlg (c.Index → c.baseAlg))
    (α : relFreeAb (someUnitLocus v) ⟶ relFreeAb ((unimodular (d := d)).whisker sqZeroExt)) :
    Prop :=
  ∀ (C : HodgeTest k) (σ : (reprBy c).obj C), α.app C (relFreeAb.mk (someUnitLocus v) σ) =
    relFreeAb.mk (unimodular.whisker sqZeroExt) ⟨sqZeroExt.map σ.down ∘ f⟩

abbrev unimodularLocus (g : Fin d → TrivSqZeroExt c.baseAlg (c.Index → c.baseAlg)) :
    Subfunctor (reprBy c) :=
  ((unimodular (d := d)).whisker sqZeroExt).preimage (pointMap ⟨g⟩)

lemma someUnitLocus_le_unimodularLocus {v : Fin d → c.baseAlg}
    {g : Fin d → TrivSqZeroExt c.baseAlg (c.Index → c.baseAlg)}
    {M : Matrix (Fin d) (Fin d) c.baseAlg} (hM : v = M *ᵥ fst ∘ g) :
    someUnitLocus v ≤ unimodularLocus g := by sorry

section Symbol

variable {U : Subfunctor (reprBy c)} {f g : Fin d → TrivSqZeroExt c.baseAlg (c.Index → c.baseAlg)}

def grothendieckSymbol (g : Fin d → TrivSqZeroExt c.baseAlg (c.Index → c.baseAlg))
    (hg : U ≤ unimodularLocus g) : H (relFreeAb U) hodgeCoeff d :=
  H.map hodgeCoeff (relFreeAb.map (U := unimodular.whisker sqZeroExt) (pointMap ⟨g⟩) hg) d
    symbolClass

lemma exists_jouanolouRel_of_le_unimodularLocus (hf : U ≤ unimodularLocus f) (C : HodgeTest k) :
    ∀ σ ∈ U.obj C, ∃ l, (σ, l) ∈ (jouanolouRel (pointMap ⟨f⟩)).obj C := by sorry

def formOfExteriorPower (x : ⋀[c.baseAlg]^d (c.Index → c.baseAlg)) :
    freeAb.obj (reprBy c) ⟶ hodgeCoeff :=
  ((homReprEquiv c hodgeCoeff).trans .ulift).symm x.val

def fractionClass (hf : U ≤ unimodularLocus f) :
    ⋀[c.baseAlg]^d (c.Index → c.baseAlg) →+ H (relFreeAb U) hodgeCoeff d :=
  (cocycleClass (exists_jouanolouRel_of_le_unimodularLocus hf)).comp
    (.mk' (fun x ↦ detCocycle (pointMap ⟨f⟩) (formOfExteriorPower x)) fun x y ↦
      (cancel_epi (abCoker.π _)).1 (hom_ext (by simp [formOfExteriorPower])))

seal Finset.sum in

lemma smul_grothendieckSymbol_eq_fractionClass (hf : U ≤ unimodularLocus f)
    (hg : U ≤ unimodularLocus g) {M : Matrix (Fin d) (Fin d) c.baseAlg}
    (hM : fst ∘ f = M *ᵥ fst ∘ g) (a : k) :
    a • grothendieckSymbol g hg =
      fractionClass hf ((algebraMap k c.baseAlg a * M.det) • ιMulti c.baseAlg d (snd ∘ g)) := by sorry

lemma fractionClass_smul_eq_zero (hf : U ≤ unimodularLocus f) {r : c.baseAlg}
    (hr : r ∈ span (Set.range (fst ∘ f))) (m : Fin d → c.Index → c.baseAlg) :
    fractionClass hf (r • ιMulti c.baseAlg d m) = 0 := by sorry

lemma grothendieckSymbol_transformation (hf : U ≤ unimodularLocus f) (hg : U ≤ unimodularLocus g)
    (M N : Matrix (Fin d) (Fin d) c.baseAlg) (a : k) (hM : fst ∘ f = M *ᵥ fst ∘ g)
    (hN : ∀ (i : Fin d) (j : c.Index),
      (f i).snd j - ∑ l, N i l * (g l).snd j ∈ span (Set.range (fst ∘ f)))
    (ha : N.det - algebraMap k c.baseAlg a * M.det ∈ span (Set.range (fst ∘ f))) :
    grothendieckSymbol f hf = a • grothendieckSymbol g hg := by sorry

lemma IsInducedByCoords.map_symbolClass {v : Fin d → c.baseAlg}
    {α : relFreeAb (someUnitLocus v) ⟶ relFreeAb ((unimodular (d := d)).whisker sqZeroExt)}
    (hα : IsInducedByCoords v f α) (hf : someUnitLocus v ≤ unimodularLocus f) :
    H.map hodgeCoeff α d symbolClass = grothendieckSymbol f hf := by sorry

lemma symbolClass_transformation {v : Fin d → c.baseAlg}
    {α β : relFreeAb (someUnitLocus v) ⟶ relFreeAb ((unimodular (d := d)).whisker sqZeroExt)}
    (hα : IsInducedByCoords v f α) (hβ : IsInducedByCoords v g β) (hf : fst ∘ f = v)
    (M N : Matrix (Fin d) (Fin d) c.baseAlg) (a : k) (hM : v = M *ᵥ fst ∘ g)
    (hN : ∀ (i : Fin d) (j : c.Index),
      (f i).snd j - ∑ l, N i l * (g l).snd j ∈ span (Set.range v))
    (ha : N.det - algebraMap k c.baseAlg a * M.det ∈ span (Set.range v)) :
    H.map hodgeCoeff α d symbolClass = a • H.map hodgeCoeff β d symbolClass := by sorry

end Symbol

section

variable (k : Type) [Field k] (d : ℕ)

seal Finset.sum in

lemma symbolClass_one :
    ∃ ω : HodgeTest.sqZeroExt ⋙ freeAb.obj (unimodular : Subfunctor (affineSpace k 1)).toFunctor ⟶
        hodgeCoeff,

    (∀ (c : HodgeTest k) (v : unimodular.toFunctor.obj (HodgeTest.sqZeroExt.obj c)),
      ∃ w : c.Index → c.baseAlg, (v.val.down 0).fst • w = (v.val.down 0).snd ∧
        ω.app c (FreeAbelianGroup.of v) = ⟨ExteriorAlgebra.ι c.baseAlg w⟩) ∧

    symbolClass (k := k) (d := 1) = (relFreeAb.shortExact
      (unimodular.whisker HodgeTest.sqZeroExt)).2.extClass.comp (Ext.mk₀ ω) rfl := by sorry

@[simp]
def affineSpace.snoc : affineSpace k d ⊗ affineSpace k 1 ⟶ affineSpace k d.succ where
  app _ := ↾fun v ↦ ⟨Fin.snoc v.1.1 (v.2.1 0)⟩
  naturality := by aesop_cat (add simp [affineSpace, comp_snoc])

abbrev unimodularSup : Subfunctor (affineSpace k d ⊗ affineSpace k 1) :=
  (unimodular (d := d)).preimage
      (CartesianMonoidalCategory.fst (affineSpace k d) (affineSpace k 1)) ⊔
    (unimodular (d := 1)).preimage
      (CartesianMonoidalCategory.snd (affineSpace k d) (affineSpace k 1))

lemma unimodularSup_le_preimage_snoc :
    unimodularSup k d ≤ unimodular.preimage (affineSpace.snoc k d) := by sorry

abbrev snocRel :
    Subfunctor ((sqZeroExt ⋙ (affineSpace k d ⊗ affineSpace k 1 : CommAlg k ⥤ Type 1)) ⊗
      ((.mk (·.baseAlg) (·.fst) : HodgeTest k ⥤ CommAlg k) ⋙ affineSpace k d.succ)) :=
  jouanolouRel (sqZeroExt.whiskerLeft (affineSpace.snoc k d)) ⊓
    { obj c := {p | p.fst.snd ∈ (unimodular.whisker sqZeroExt).obj c ∨ p.snd.down (last d) = 0}
      map φ _ hx := hx.imp ((unimodular.whisker sqZeroExt).map φ ·) fun h_last ↦ by
        simpa using! congrArg φ.fst h_last }

end

section

variable {k : Type} [Field k] {d : ℕ} {c : HodgeTest k}

lemma exists_snocRel (c : HodgeTest k) :
    ∀ x : (sqZeroExt ⋙ (affineSpace k d ⊗ affineSpace k 1)).obj c,
      x ∈ ((unimodularSup k d).whisker sqZeroExt).obj c → ∃ l, (x, l) ∈ (snocRel k d).obj c := by sorry

lemma relFreeAb.tmul_mk_congr {V : HodgeTest k ⥤ Type 1} {c : HodgeTest k} {G : Subfunctor V}
    {B : Ab.{1}} {x : V.obj c} {a b : B} (h_eq : x ∉ G.obj c → a = b) :
    a ⊗ₜ[ℤ] relFreeAb.mk G x = b ⊗ₜ[ℤ] relFreeAb.mk G x := by sorry

abbrev snocRel.firstPoint {m : ℕ} (t : (witnessed (snocRel k d) m).obj c) :
    (sqZeroExt ⋙ affineSpace k d).obj c :=
  t.val.fst.fst

abbrev snocRel.lastPoint {m : ℕ} (t : (witnessed (snocRel k d) m).obj c) :
    (sqZeroExt ⋙ affineSpace k 1).obj c :=
  t.val.fst.snd

def snocRel.dropLast {m : ℕ} (t : (witnessed (snocRel k d) m).obj c)
    (hx : lastPoint t ∉ (unimodular.whisker sqZeroExt).obj c) :
    (witnessed (jouanolouRel (𝟙 (sqZeroExt ⋙ affineSpace k d))) m).obj c :=
  ⟨(firstPoint t, fun i ↦ ⟨init (t.val.snd i).down⟩), fun i ↦ by
    have h_last : (t.val.snd i).down (last d) = 0 := (t.property i).right.resolve_left hx
    simpa [h_last] using! (sum_univ_castSucc _).symm.trans (t.property i).left⟩

end

section

variable (k : Type) [Field k] (d : ℕ)

open scoped Classical in

def snocRel.split (m : ℕ) : freeAb.obj (witnessed (snocRel k d) m) ⟶
    (abTensor.flip.obj (relFreeAb ((unimodular (d := 1)).whisker sqZeroExt))).obj
      (freeAb.obj (witnessed (jouanolouRel (𝟙 (sqZeroExt ⋙ affineSpace k d))) m)) :=
  desc
    (fun c t ↦
      (if hx : lastPoint t ∈ (unimodular.whisker sqZeroExt).obj c then 0 else .of (dropLast t hx))
        ⊗ₜ relFreeAb.mk (unimodular.whisker sqZeroExt) (lastPoint t))
    fun _ _ φ t ↦ relFreeAb.tmul_mk_congr fun hx ↦ by
      erw [dite_eq_right hx, dite_eq_right fun h ↦ hx ((unimodular.whisker sqZeroExt).map φ h)]
      rfl

lemma snocRel.reindexWitness_comp_split (m n : ℕ) (g : Fin m → Fin n) :
    freeAb.map (reindexWitness (snocRel k d) g) ≫ split k d m =
      split k d n ≫ (abTensor.flip.obj (relFreeAb (unimodular.whisker sqZeroExt))).map
        (freeAb.map (reindexWitness (jouanolouRel (𝟙 (sqZeroExt ⋙ affineSpace k d))) g)) := by sorry

def snocRel.detTensor : freeAb.obj (witnessed (snocRel k d) d) ⟶
    (abTensor.obj hodgeCoeff).obj (freeAb.obj (sqZeroExt ⋙ affineSpace k 1)) :=
  desc
    (fun c ⟨⟨⟨v, x⟩, l⟩, _⟩ ↦ ((-1) ^ d • (detCochain (R := ⊤) volumeForm).app c
      (.of ⟨(v, fun i ↦ ⟨init (l i).down⟩), by simp⟩)) ⊗ₜ .of x)
    fun _ _ _ _ ↦ .symm congr($(((_ : ℤ) • detCochain _).naturality_apply ..) ⊗ₜ _).symm

end

section

variable {k : Type} [Field k] {d : ℕ} {c : HodgeTest k}

lemma snocRel.exists_detTensor_boundary_eq
    {ω : freeAb.obj ((unimodular (d := 1)).whisker sqZeroExt).toFunctor ⟶ hodgeCoeff}
    (hω : ∀ (c : HodgeTest k) (x : ((unimodular (d := 1)).whisker sqZeroExt).toFunctor.obj c),
      ∃ w : c.Index → c.baseAlg, (x.val.down 0).fst • w = (x.val.down 0).snd ∧
        ω.app c (.of x) = ⟨.ι c.baseAlg w⟩)
    (t : (witnessed (snocRel k d) (d + 1)).obj c) :
    ∃ s, ((abTensor.obj hodgeCoeff).map (freeAb.map (unimodular.whisker sqZeroExt).ι)).app c s =
        (detTensor k d).app c ((boundary (snocRel k d) d).app c (.of t)) ∧
      ((abTensor.obj hodgeCoeff).map ω ≫ exteriorAlg.mulPairing).app c s =
        det (fun i ↦ (t.val.snd i).down) • volumeForm.app c
          (.of ((sqZeroExt.whiskerLeft (affineSpace.snoc k d)).app c t.val.fst)) := by sorry

end

section

variable (k : Type) [Field k] [CharZero k] (d : ℕ)

lemma symbolClass_succ :
    ∃ h_le : unimodularSup k d ≤ unimodular.preimage (affineSpace.snoc k d),
      HodgeH.map (relFreeAb.prod (unimodular (d := d)) (unimodular (d := 1)))
          (cup exteriorAlg.mulPairing (symbolClass (k := k) (d := d)) symbolClass
            (add_comm 1 d) :) =
        HodgeH.map (relFreeAb.map (affineSpace.snoc k d) h_le) symbolClass := by sorry

lemma map_cup_symbolClass_eq_map_symbolClass :
    HodgeH.map (relFreeAb.prod (unimodular (d := d)) (unimodular (d := 1)))
        (cup exteriorAlg.mulPairing (symbolClass (k := k) (d := d)) symbolClass
          (add_comm 1 d) :) =
      HodgeH.map (relFreeAb.map (affineSpace.snoc k d) (unimodularSup_le_preimage_snoc k d))
        symbolClass := by sorry

end

end GrothendieckSymbol

section PointClass

open CategoryTheory Function Ideal TrivSqZeroExt relFreeAb Field HodgeTest

variable {k : Type} [Field k]
  {X X' : CommAlg k ⥤ Type 1} {d e : ℕ} {R R' : CommAlg k} {U : Subfunctor X} {g : Fin d → R}
  {m : k} {ξ : HodgeH (relFreeAb U) d} (a : EtaleChart e X) {z : X (CommAlgCat.of k k)}

seal H.map

lemma EtaleChart.exists_section_isCohomEquiv : ∃ μ : a.coordRing ⟶ HodgeTest.sqZeroExt ⟨_, Fin e⟩,
    LeftInverse fst μ ∧
    ∀ {d : ℕ} {f : Fin d → a.coordRing} {S},
      S = (unimodular (k := k)).preimage (pointMap ⟨f⟩) → ∃ h,
      IsCohomEquiv hodgeCoeff (relFreeAb.map (U' := someUnitLocus (c := ⟨_, Fin e⟩) f) (𝟙 _) h ≫
        relFreeAb.map (U := S.whisker HodgeTest.sqZeroExt) (pointMap ⟨μ⟩) le_rfl) := by sorry

lemma EtaleChart.symbolClass_eq_of_cutsOutLocus {f g : Fin d → a.coordRing}
    {P : (K : CommAlg k) → X'.obj K → Prop} {x : X'.obj a.coordRing} (hf : CutsOutLocus X' P x f)
    (hg : CutsOutLocus X' P x g) :
    symbolClass.map (relFreeAb.map _ hf.preimage_fieldLocus_not.le) =
      symbolClass.map (relFreeAb.map _ hg.preimage_fieldLocus_not.le) := by sorry

lemma hodge_excision {u : X' ⟶ X} [Mono u] (hu_open : IsOpenSubfunctor (Subfunctor.range u))
    (h_cover : ∀ K : CommAlg k, IsField K.carrier → ∀ x ∉ Subfunctor.range u K, ∃ O : Subfunctor X,
      IsOpenSubfunctor O ∧ x ∈ O K ∧ O ≤ U)
    {U' : Subfunctor X'} (hU' : U' = U.preimage u) :
    IsCohomEquiv hodgeCoeff (sqZeroExt.whiskerLeft (relFreeAb.map u hU'.le)) := by sorry

@[local simp ←]
lemma HodgeH.map_comp {N : CommAlg k ⥤ AddCommGrpCat} {N' M : AbFunctor (CommAlg k)} (α : M ⟶ N')
    (β : N' ⟶ N) (x : HodgeH (k := k) N d) :
    x.map (α ≫ β) = (x.map β).map α := by sorry

@[simp]
lemma HodgeH.map_zero {N : AbFunctor (CommAlg k)} : ξ.map (N' := N) 0 = 0 := by sorry

def IsLocalSymbol (ξ : HodgeH (relFreeAb U) d) (y : X.obj R) (P : (K : CommAlg k) → X.obj K → Prop)
    (g : Fin d → R) (m : k) : Prop :=
  ∃ᵉ (D : CutsOutLocus X P y g) (h),
    HodgeH.map (relFreeAb.map (pointMap (A := R) y) (U := U) h) ξ =
      m • HodgeH.map (relFreeAb.map _ D.preimage_fieldLocus_not.le) (symbolClass (k := k) (d := d))

lemma IsLocalSymbol.map {y : X.obj R} {P : (K : CommAlg k) → X.obj K → Prop}
    (h_symbol : IsLocalSymbol ξ y P g m) (φ : R ⟶ R') :
    IsLocalSymbol ξ (X.map φ y) P (φ ∘ g) m := by sorry

def IsPointSum (s : Set (X (CommAlgCat.of k k))) (n : X (CommAlgCat.of k k) → k)
    (ξ : HodgeH (relFreeAb U) d) :
    Prop :=
  ∀ z ∈ s, ∃ᵉ (a : EtaleChart d X) (g : Fin d → a.coordRing),
    z ∈ a.locus (CommAlgCat.of k k) ∧ IsLocalSymbol ξ a.point (ComesFromPoints {z}) g (n z)

noncomputable def pointClass (d : ℕ) (z : X (CommAlgCat.of k k)) : HodgeH (freeAb.obj X) d :=
  HodgeH.map (q := d) (π (offPoints {z})) (Classical.epsilon (IsPointSum {z} 1))

variable [IsSeparatedFunctor X]

lemma exists_isOpenSubfunctor_le_offPoints (hz : z ∈ U.obj (CommAlgCat.of k k)) ⦃K : CommAlg k⦄
    (hK : IsField K.carrier) ⦃x : X.obj K⦄ (hx : x ∉ U K) :
    ∃ O : Subfunctor X, IsOpenSubfunctor O ∧ x ∈ O K ∧ O ≤ offPoints {z} := by sorry

lemma EtaleChart.exists_isLocalSymbol {g : Fin e → a.coordRing}
    (h_cut : CutsOutLocus X (ComesFromPoints {z}) a.point g)
    (hz : z ∈ a.locus.obj (CommAlgCat.of k k)) :
    ∃ ξ : HodgeH (relFreeAb (offPoints {z})) e,
      IsLocalSymbol ξ a.point (ComesFromPoints {z}) g 1 ∧ IsPointSum {z} 1 ξ := by sorry

lemma IsPointSum.map_eq_smul_pointClass {n : X.obj (CommAlgCat.of k k) → k}
    {ξ : HodgeH (relFreeAb (offPoints {z})) d} (h_mult : IsPointSum {z} n ξ) :
    HodgeH.map (π (offPoints {z})) ξ = n z • pointClass d z := by sorry

lemma IsPointSum.map_eq_pointClass {d : ℕ} {z : X (CommAlgCat.of k k)}
    {ξ₀ : HodgeH (relFreeAb (offPoints {z})) d} (h_mult : IsPointSum {z} 1 ξ₀) :
    HodgeH.map (π (offPoints {z})) ξ₀ = pointClass d z := by sorry

lemma IsPointSum.map_eq_sum_pointClass {s : Finset (X (CommAlgCat.of k k))}
    {n : X.obj (CommAlgCat.of k k) → k} (h_mult : IsPointSum s n ξ) (hU : U = offPoints s) :
    HodgeH.map (π U) ξ = ∑ z ∈ s, n z • pointClass d z := by sorry

end PointClass

end New.Variety

end
