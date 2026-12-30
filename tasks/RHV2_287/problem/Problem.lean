import Lib.Shimura.AbelianScheme.IsogenyFlatness
import Lib.Shimura.HeckeTower.HeckeData
import Lib.Shimura.ThetaModuli.ThetaFamilyRigidity
import Lib.Shimura.Uniformisation.LieExponential
import Lib.Weil.Unramified.SplitHecke

noncomputable section

section Model

open NumberField CategoryTheory AlgebraicGeometry Fintype Module

structure New.Variety.Model {E : Type} [Field E] [CMBase E] (n : Type)
    [Fintype n] [DecidableEq n] (d₀ : ℕ) [HasQuadSubfield d₀ E] (𝔑 : 𝓞 E) (ν : ℕ)
    (R : Subalgebra (𝓞 E) E) where

  base : Over (Spec ⟨R⟩)

  cover : Finset (nonZeroDivisors (𝓞 E) × GUPlus E n) → Over (Spec ⟨R⟩)

  legIndices (i : Finset (nonZeroDivisors (𝓞 E) × GUPlus E n)) : Set (GL n (𝔸f E))

  leg (i : Finset (nonZeroDivisors (𝓞 E) × GUPlus E n)) :
    GL n (𝔸f E) ⧸ levelGU n 𝔑 → (cover i ⟶ base)

  one_mem (i : Finset (nonZeroDivisors (𝓞 E) × GUPlus E n)) : 1 ∈ legIndices i

  eventually_translate {g : GL n (𝔸f E)} (j : Finset (nonZeroDivisors (𝓞 E) × GUPlus E n)) :
    g ∈ GUPlus E n →
      ∀ᶠ i in Filter.atTop, g ∈ legIndices i ∧ ∃ f, ∀ q ∈ legIndices j, f ≫ leg j q = leg i (g * q)

  deckGroup (i : Finset (nonZeroDivisors (𝓞 E) × GUPlus E n)) : FiniteGrp

  deck (i : Finset (nonZeroDivisors (𝓞 E) × GUPlus E n)) :
    deckGroup i →* CategoryTheory.End (cover i)

  deck_comp_leg (i : Finset (nonZeroDivisors (𝓞 E) × GUPlus E n)) (δ : (deckGroup i).toGrp) :
    ∃ κ : levelGU n 𝔑, ∀ q ∈ legIndices i, (deck i δ).asHom ≫ leg i q = leg i (κ.1 * q)

  mulMap (α : Fin ν → 𝓞 E) : base ⟶ base

  point (i : Finset (nonZeroDivisors (𝓞 E) × GUPlus E n)) :
    ModuliPoint E n ν → (specOver R ℂ ⟶ cover i)

  point_surjective (i : Finset (nonZeroDivisors (𝓞 E) × GUPlus E n)) : (point i).Surjective

  point_eq_iff (i : Finset (nonZeroDivisors (𝓞 E) × GUPlus E n)) (a b : ModuliPoint E n ν) :
    point i a ≫ leg i ⟦1⟧ = point i b ≫ leg i ⟦1⟧ ↔
      ∃ z : GL n E, a.IsLevelIso (levelGU n 𝔑) z b

  point_leg {i : Finset (nonZeroDivisors (𝓞 E) × GUPlus E n)} g (α : Fin ν → 𝓞 E)
    (a : ModuliPoint E n ν) : ↑g ∈ legIndices i →
    point i a ≫ leg i g.1 ≫ mulMap α = point i (a.act g α) ≫ leg i ⟦1⟧

  dimension : ℕ

  smooth : SmoothOfRelativeDimension dimension base.hom

  [proper : IsProper base.hom]

  [projective (i : Finset (nonZeroDivisors (𝓞 E) × GUPlus E n)) : HasProjEmbedding (cover i).hom]

  [isReduced (i : Finset (nonZeroDivisors (𝓞 E) × GUPlus E n)) :
      AlgebraicGeometry.IsReduced (cover i).left]

  covering (i : Finset (nonZeroDivisors (𝓞 E) × GUPlus E n)) : IsGaloisCovering (leg i ⟦1⟧) (deck i)

  tangent (i : Finset (nonZeroDivisors (𝓞 E) × GUPlus E n)) (g : GUPlus E n) (α : Fin ν → 𝓞 E)
    (a : ModuliPoint E n ν) (z : GL n E) (μ : n) :
    g.1 ∈ legIndices i → z.val.charpoly.Separable → a.reflection = markedReflection z μ →
      (a.act g α).IsLevelIso (levelGU n 𝔑) z a →
      IsTangentPoly dimension ((algPoints (ℂ) (CommRingCat.of R)).map (leg i ⟦1⟧))
        ((algPoints (ℂ) (CommRingCat.of R)).map (leg i g.1 ≫ mulMap α))
        ⟨point i a⟩ (localTerm α z.val.charpoly μ)

  congruence (w : SplitFinPlace E) : IsSafe 𝔑 w.1 →
    ∀ i (𝔭 : Set R), (∀ c ∈ w.1.1, algebraMap (𝓞 E) R c ∈ 𝔭) →
      (∀ A, invHeckeIsogeny w A ∈ legIndices i) →
      let r (A : Submodule (ResField (w : FinPlace E)) (n → ResField (w : FinPlace E))) :=
        finrank (ResField w.1) A
      ∀ ⦃p f : ℕ⦄ [Fact p.Prime], w.1.q = p ^ f →
        CongruenceRelation (fun A ↦ (-1) ^ r A * w.1.q ^ (r A).choose 2) 𝔭 p
          (fun A ↦ (card n - r A) * f)
          (leg i <| invHeckeIsogeny w ·)

end Model

section LocalHecke

open NumberField Matrix CategoryTheory Set Module WithZero Valued

namespace New.Variety

section

variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {n : Type} [Fintype n] [DecidableEq n]
  {𝔑 : 𝓞 E} {d₀ : ℕ} [HasQuadSubfield d₀ E]
  {k W : Type} [CommRing k] [AddCommGroup W] [Module k W]
  {π : Representation k (GL n (𝔸f E)) W} {w : SplitFinPlace E} (g : GL n (LocField w.1))
  (s s' : SafePlace 𝔑 × ℕ) {x : W}

def entryConj {R : Type*} [CommRing R] [StarRing R] :
    U (1 : Matrix n n R) →* U (1 : Matrix n n R) :=
  (invTransposeGL.toMonoidHom.comp (U 1).subtype).codRestrict (U (1 : Matrix n n R)) fun g ↦

    mul_eq_one_comm.1 (by
      show g⁻¹.1.1ᵀ * (g⁻¹.1.1ᵀᴴ * 1) = 1
      simpa [U, -coe_units_inv, conjTranspose, transpose_map] using
        congrArg Matrix.transpose g⁻¹.2)

@[simp]
lemma conjAtSplit_unitary : (conjAtSplit w g).1ᴴ * conjAtSplit w g = 1 := by sorry

@[simp]
lemma conjAtSplit_mem_GU : conjAtSplit w g ∈ GU E n := by sorry

@[simp]
lemma evalAt_conjAtSplit : (conjAtSplit w g).map (evalAt w.1) = invTransposeGL g := by sorry

lemma evalAt_conjAtSplit_of_ne {u : FinPlace E} (hu : u ≠ w.val) (hu' : star u ≠ w) :
    (conjAtSplit w g).map (evalAt u) = 1 := by sorry

@[simp]
lemma dualComponent_conjAtSplit : dualComponent w (conjAtSplit w g) = g := by sorry

lemma conj_conjAtSplit {g : GL n (𝔸f E)} (hg : g ∈ GU E n) (m : GL n (LocField (w : FinPlace E))) :
    g * conjAtSplit w m * g⁻¹ = conjAtSplit w (dualComponent w g * m * (dualComponent w g)⁻¹) := by sorry

lemma commute_conjAtSplit {g : GL n (𝔸f E)} (hg : g ∈ GU E n ⊓ (dualComponent w).ker)
    (m : GL n (LocField w.1)) : Commute g (conjAtSplit w m) := by sorry

lemma conjAtSplit_mem_intGL_iff {g : GL n (LocField (w : FinPlace E))} :
    conjAtSplit w g ∈ intGL n (Ô E) ↔ g ∈ localIntGL n w.1 := by sorry

lemma mem_levelGU_of_map_evalAt_eq {g : GL n (𝔸f E)} (hGU : g ∈ GU E n) (hint : g ∈ intGL n (Ô E))
    (h_places : ∀ u : FinPlace E, 𝔑 ∈ u.asIdeal → ∃ κ ∈ levelGU n 𝔑,
      g.map (evalAt u) = κ.map (evalAt u)) :
    g ∈ levelGU n 𝔑 := by sorry

lemma isOpen_comap_conjAtSplit (h𝔑 : 𝔑 ≠ 0) :
    IsOpen ((levelGU n 𝔑).comap (conjAtSplit w)).carrier := by sorry

lemma conjAtSplit_dualComponent_mem_levelGU (h_notMem : 𝔑 ∉ (star w.val).asIdeal)
    {κ : GL n (𝔸f E)} (hκ : κ ∈ levelGU n 𝔑) :
    conjAtSplit w (dualComponent w κ) ∈ levelGU n 𝔑 := by sorry

lemma commute_inv_conjAtSplit_dualComponent_mul {κ : GL n (𝔸f E)} (hκ_GU : κ ∈ GU E n)
    (m : GL n (LocField w.1)) :
    Commute ((conjAtSplit w (dualComponent w κ))⁻¹ * κ) (conjAtSplit w m) := by sorry

lemma conjAtSplit_dualComponent (h_notMem : 𝔑 ∉ (star w.val).asIdeal) {κ : GL n (𝔸f E)}
    (hκ : κ ∈ levelGU n 𝔑) :
    conjAtSplit w (dualComponent w κ) ∈ levelGU n 𝔑 ∧
    ∀ m : GL n (LocField (w : FinPlace E)),
      Commute ((conjAtSplit w (dualComponent w κ))⁻¹ * κ) (conjAtSplit w m) := by sorry

lemma mem_heckeAlgebra_of_mem_fixedToEigen (h_notMem : 𝔑 ∉ (star w.val).asIdeal)
    {D : Set (GL n (𝔸f E))} {b : MonoidAlgebra k (GL n (𝔸f E))} (hb : b ∈ spanOn k D)
    (hD_GUPlus_comm : ∀ g ∈ D, g ∈ GUPlus E n ∧
      ∀ d : GL n (𝔸f E), (∀ m : GL n (LocField (w : FinPlace E)), Commute d (conjAtSplit w m)) →
        Commute d g)
    (h_fixed : b ∈ fixedToEigen (levelGU n 𝔑) (conjAtSplit w)) :
    b ∈ heckeAlgebra n k 𝔑 := by sorry

omit [IsCMField E] in
lemma commute_scalar_GL (z : (𝔸f E)ˣ) (g : GL n (𝔸f E)) : Commute g (.scalar n z) := by sorry

private lemma conjTranspose_centralScalar_mul_centralScalar (x : (𝔸f (QuadField d₀))ˣ) :
    ((centralScalar (n := n) x : GL n (𝔸f E)) : Matrix n n (𝔸f E))ᴴ *
        (centralScalar (n := n) x : GL n (𝔸f E)) =
      finAdeleIncl ℚ E ((x.map (adeleNorm ℚ (QuadField d₀)) : (𝔸f ℚ)ˣ) : 𝔸f ℚ) • 1 := by sorry

lemma mem_GU_centralScalar (x : (𝔸f (QuadField d₀))ˣ) : centralScalar x ∈ GU E n := by sorry

lemma isScalarFrame_centralScalar (x : (𝔸f (QuadField d₀))ˣ) {c : ℚ}
    (hc : c = finIdeleAbs (x.map (adeleNorm ℚ (QuadField d₀)))) :
    IsScalarFrame (centralScalar x : GL n (𝔸f E)) c := by sorry

lemma centralScalar_mem_GU (x : (𝔸f (QuadField d₀))ˣ) :
    centralScalar x ∈ GU E n ∧
    ∀ c : ℚ,
      c = finIdeleAbs (x.map (adeleNorm ℚ (QuadField d₀))) →
      IsScalarFrame (centralScalar x : GL n (𝔸f E)) c := by sorry

lemma heckeSum_mem_spanOn {j : ℕ} : heckeSum n k w j ∈ spanOn k (range (invHeckeIsogeny w)) := by sorry

lemma evalAt_centralScalar_of_ne {w u : FinPlace E}
    (h_below : u.below (QuadField d₀) ≠ star (w.below (QuadField d₀))) (x : (LocField w)ˣ) :
    (centralScalar (n := n) ((locIdele w x).map (adeleNorm (QuadField d₀) E))).map
      (evalAt u) = 1 := by sorry

private lemma val_inv_centralScalar (x : (𝔸f (QuadField d₀))ˣ) :
    (((centralScalar (n := n) x)⁻¹ : GL n (𝔸f E)) : Matrix n n (𝔸f E)) =
      diagonal fun _ : n ↦
        starRingEnd (𝔸f E) (finAdeleIncl (QuadField d₀) E ((x⁻¹ : (𝔸f (QuadField d₀))ˣ) : 𝔸f _)) := by sorry

private lemma val_inv_conjAtSplit (g : GL n (LocField (w : FinPlace E))) :
    (((conjAtSplit w g)⁻¹ : GL n (𝔸f E)) : Matrix n n (𝔸f E)) =
      ((singleGL (w : FinPlace E) g : Matrix n n (𝔸f E)) *
        star (singleGL (w : FinPlace E) g⁻¹ : Matrix n n (𝔸f E)))ᵀ := by sorry

lemma invHeckeIsogeny_mem_GUPlus (w : SplitFinPlace E)
    (U : Submodule (ResField (w : FinPlace E)) (n → ResField (w : FinPlace E))) :
    invHeckeIsogeny w U ∈ GUPlus E n := by sorry

lemma SafePlace.mem_levelSpace_conjAtSplit (hx : x ∈ levelSpace π (levelGU n 𝔑)) :
    x ∈ levelSpace (π.comp (conjAtSplit s.1)) (localIntGL n (s.1.val : FinPlace E)) := by sorry

lemma asAlgebraHom_heckeSum (h : x ∈ levelSpace π (levelGU n 𝔑)) :
    π.asAlgebraHom (heckeSum n k s.1 s.2) x =
      π (centralScalar (uniformizerNorm s.1.val ^ s.2)⁻¹)
        (heckeGL (π.comp (conjAtSplit s.1)) s.2 x) := by sorry

lemma heckeSum_mem_heckeAlgebra : heckeSum n k s.1 s.2 ∈ heckeAlgebra n k 𝔑 := by sorry

def tauHecke : heckeAlgebra n k 𝔑 := ⟨heckeSum n k s.1 s.2, heckeSum_mem_heckeAlgebra s⟩

lemma asAlgebraHom_tauHecke_mem_levelSpace (h : x ∈ levelSpace π (levelGU n 𝔑)) :
    π.asAlgebraHom (tauHecke s).val x ∈ levelSpace π (levelGU n 𝔑) := by sorry

lemma asAlgebraHom_tauHecke_comm (h : x ∈ levelSpace π (levelGU n 𝔑)) :
    π.asAlgebraHom (tauHecke s).val (π.asAlgebraHom (tauHecke s').val x) =
      π.asAlgebraHom (tauHecke s').val (π.asAlgebraHom (tauHecke s).val x) := by sorry

end

open LinearMap Submodule

variable {E : Type} [Field E] [CMBase E] {n : Type} [Fintype n] [DecidableEq n] {𝔑 : 𝓞 E} {d₀ : ℕ}
  [HasQuadSubfield d₀ E] {k : Type} [CommRing k] {ν : ℕ} {R : Subalgebra (𝓞 E) E}
  (T : Model n d₀ 𝔑 ν R)
  (F : (Over (AlgebraicGeometry.Spec (CommRingCat.of R)))ᵒᵖ ⥤ ModuleCat.{2} k)

def Model.legPullback (i : Finset (nonZeroDivisors (𝓞 E) × GUPlus E n))
    (q : GL n (𝔸f E) ⧸ levelGU n 𝔑) : F.obj (Opposite.op T.base) →ₗ[k] F.obj
      (Opposite.op (T.cover i)) :=
  (F.map (T.leg i q).op).hom

structure Model.IsHeckeAction (I : SafePlace 𝔑 → Finset (nonZeroDivisors (𝓞 E) × GUPlus E n))
    (t : SafePlace 𝔑 × ℕ → Module.End k (F.obj (Opposite.op T.base))) : Prop where

  commute (s s' : SafePlace 𝔑 × ℕ) : Commute (t s) (t s')

  legPullback_comp (w : SafePlace 𝔑) (j : ℕ) :
    T.legPullback F (I w) ⟦1⟧ ∘ₗ t (w, j) = cosetSum (T.legPullback F (I w)) (heckeSum n k w j)

  eventually_cosetSum_mul_prod (k' : Type) [CommRing k'] (L : List (SafePlace 𝔑 × ℕ))
      {b : MonoidAlgebra k' (GL n (𝔸f E))} (hb : b ∈ spanOn k' (GUPlus E n)) :
    ∀ᶠ i : Finset (nonZeroDivisors (𝓞 E) × GUPlus E n) in Filter.atTop,
      ∀ {N : Type 2} [AddCommGroup N] [Module k' N]
      (Ψ : (F.obj (Opposite.op T.base) →ₗ[k] F.obj (Opposite.op (T.cover i))) →+ N),
      cosetSum (fun q : GL n (𝔸f E) ⧸ levelGU n 𝔑 ↦ Ψ (T.legPullback F i q))
        (b * (L.map tauHecke).prod.val) =
        cosetSum (fun q : GL n (𝔸f E) ⧸ levelGU n 𝔑 ↦ Ψ (T.legPullback F i q ∘ₗ (L.map t).prod)) b

variable {T : Model n d₀ 𝔑 ν R}
  {F : (Over (AlgebraicGeometry.Spec (CommRingCat.of R)))ᵒᵖ ⥤ ModuleCat.{2} k}

lemma Model.eventually_cosetSum_mul_prod_of_legPullback_comp
    {I : SafePlace 𝔑 → Finset (nonZeroDivisors (𝓞 E) × GUPlus E n)}
    (hI : ∀ (w : SafePlace 𝔑) (U : Submodule (ResField (w.val : FinPlace E))
      (n → ResField (w.val : FinPlace E))), invHeckeIsogeny w.val U ∈ T.legIndices (I w))
    {t : SafePlace 𝔑 × ℕ → Module.End k (F.obj (Opposite.op T.base))}
    (ht : ∀ (w : SafePlace 𝔑) (j : ℕ),
      T.legPullback F (I w) ⟦1⟧ ∘ₗ t (w, j) = cosetSum (T.legPullback F (I w)) (heckeSum n k w j))
    (k' : Type) [CommRing k'] (L : List (SafePlace 𝔑 × ℕ))
    {b : MonoidAlgebra k' (GL n (𝔸f E))} (hb : b ∈ spanOn k' (GUPlus E n)) :
    ∀ᶠ i : Finset (nonZeroDivisors (𝓞 E) × GUPlus E n) in Filter.atTop,
      ∀ {N : Type 2} [AddCommGroup N] [Module k' N]
      (Ψ : (F.obj (Opposite.op T.base) →ₗ[k] F.obj (Opposite.op (T.cover i))) →+ N),
      cosetSum (fun q : GL n (𝔸f E) ⧸ levelGU n 𝔑 ↦ Ψ (T.legPullback F i q))
        (b * (L.map tauHecke).prod.val) =
        cosetSum (fun q ↦ Ψ (T.legPullback F i q ∘ₗ (L.map t).prod)) b := by sorry

lemma Model.exists_isHeckeAction
    (h_inj : ∀ i : Finset (nonZeroDivisors (𝓞 E) × GUPlus E n),
      Function.Injective (T.legPullback F i ⟦1⟧))
    (h_descent : ∀ (i : Finset (nonZeroDivisors (𝓞 E) × GUPlus E n))
      (y : F.obj (Opposite.op (T.cover i))),
      (∀ δ : T.deckGroup i, F.map (T.deck i δ).asHom.op y = y) → y ∈ (T.legPullback F i ⟦1⟧).range)
    {I : SafePlace 𝔑 → Finset (nonZeroDivisors (𝓞 E) × GUPlus E n)}
    (hI : ∀ (w : SafePlace 𝔑) (U : Submodule (ResField (w.val : FinPlace E))
      (n → ResField (w.val : FinPlace E))), invHeckeIsogeny w.val U ∈ T.legIndices (I w)) :
    ∃ t : SafePlace 𝔑 × ℕ → Module.End k (F.obj (Opposite.op T.base)), T.IsHeckeAction F I t := by sorry

end New.Variety

end LocalHecke

namespace New

open CategoryTheory AlgebraicGeometry AddSubgroup NumberField Submodule Variety FractionalIdeal
  Module LinearMap Ideal Nat MonoidalCategory

section

variable {E : Type} [Field E] [NumberField E] {n : Type} [Fintype n]

lemma card_torsionBySet_adelicTorsion {I : Ideal (𝓞 E)} (hI : I ≠ ⊥) :
    Nat.card (torsionBySet (𝓞 E) (AdelicTorsion E n) I) = I.absNorm ^ Fintype.card n := by sorry

end

variable {E : Type} [Field E] [CMBase E] {D : PEL E} {R : CommRingCat} {Z : Scheme}
  {τ : Z ⟶ Spec (CommRingCat.of (𝓞 E))} {X : ThetaFamily D Z τ} (y : ThetaObject X (Spec R))
  [IsLocalRing R] (x : ThetaObject X (Spec ⟨ℂ⟩))

lemma ThetaObject.isIsogeny_smul_id {a : 𝓞 E} (ha : a ≠ 0) :
    IsIsogeny (a • 𝟙 y.groupScheme) := by sorry

lemma ThetaObject.exists_apply_eq_of_torsion
    {f : AdelicTorsion E D.Index →ₗ[𝓞 E] 𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ x.groupScheme}
    (hf : Function.Injective f) (y : 𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ x.groupScheme)
    (hy_torsion : ∃ m : ℕ, m ≠ 0 ∧ m • y = 0) : ∃ l : AdelicTorsion E D.Index, f l = y := by sorry

end New

section TowerLevels

open NumberField Subgroup Submodule nonZeroDivisors

namespace New.Variety

variable {E n : Type} [Field E] [NumberField E] [IsCMField E] [Fintype n] [DecidableEq n] {𝔑 : 𝓞 E}
  (𝔪 : (𝓞 E)⁰)

@[simp]
lemma levelGU_inf_one : levelGU n 𝔑 ⊓ levelGU n 1 = levelGU n 𝔑 := by sorry

open scoped Classical in

lemma exists_level_conj_mem (h𝔑 : 𝔑 ≠ 0) (s : Finset ((𝓞 E)⁰ × GUPlus E n)) :
    ∃ m : (𝓞 E)⁰, ∀ x ∈ insert (m, 1) (insert 1 s), ∀ k ∈ levelGU n (m : 𝓞 E),
      (x.2 : GL n (𝔸f E))⁻¹ * k * x.2 ∈ levelGU n 𝔑 ⊓ levelGU n x.1 := by sorry

abbrev NonzeroTorsion (n : Type) : Type := {s : torsionBy (𝓞 E) (AdelicTorsion E n) 𝔪.val // s ≠ 0}

instance finite_torsionBy : Finite (torsionBy (𝓞 E) (AdelicTorsion E n) 𝔪.1) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "n", "inst._@.Lib.Shimura.HeckeTower.Model.4062412698._hygCtx._hyg.4", "inst._@.Lib.Shimura.HeckeTower.Model.4062412698._hygCtx._hyg.7", "inst._@.Lib.Shimura.HeckeTower.Model.4062412698._hygCtx._hyg.13", "𝔪"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance : ((levelGU n 𝔪).subgroupOf (levelGU n 𝔑)).FiniteIndex := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "n", "inst._@.Lib.Shimura.HeckeTower.Model.2012104384._hygCtx._hyg.4", "inst._@.Lib.Shimura.HeckeTower.Model.2012104384._hygCtx._hyg.7", "inst._@.Lib.Shimura.HeckeTower.Model.2012104384._hygCtx._hyg.10", "inst._@.Lib.Shimura.HeckeTower.Model.2012104384._hygCtx._hyg.13", "inst._@.Lib.Shimura.HeckeTower.Model.2012104384._hygCtx._hyg.16", "𝔑", "𝔪"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

end New.Variety

end TowerLevels

end
