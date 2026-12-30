import Lib.Adelic.Adeles.LocalFactors
import Lib.General.LinearAlgebra.IdempotentRadical
import Lib.Weil.Unramified.HeckeGL

open NumberField Polynomial Matrix Finset IsLocalRing Multiplicative

namespace New

section Group

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

abbrev TestFunction (G : Type) [TopologicalSpace G] : Submodule ℂ (G → ℂ) :=
  schwartzBruhat (Set.univ : Set G)

lemma TestFunction.comp_mul_mem {f : G → ℂ} (hf : f ∈ TestFunction G) (a b : G) :
    (f ∘ fun x : G ↦ a⁻¹ * x * b) ∈ TestFunction G := by sorry

def TestFunction.translate : Representation ℂ (G × G) (TestFunction G) where
  toFun g := (LinearMap.funLeft ℂ ℂ fun x : G ↦ g.1⁻¹ * x * g.2).restrict
    fun _ hf ↦ TestFunction.comp_mul_mem hf g.1 g.2
  map_one' := by
    ext f x
    simp
  map_mul' g h := by
    ext f x
    simp [mul_assoc]

@[simp] lemma TestFunction.translate_apply (g : G × G) (f : TestFunction G) (x : G) :
    (translate g f : G → ℂ) x = (f : G → ℂ) (g.1⁻¹ * x * g.2) := by sorry

noncomputable def TestFunction.indicator {K : Subgroup G} (hK_open : IsOpen (K : Set G))
    (hK_compact : IsCompact (K : Set G)) : TestFunction G :=
  ⟨Set.indicator K 1,
    (LocallyConstant.indicator 1 ⟨K.isClosed_of_isOpen hK_open, hK_open⟩).isLocallyConstant,
    HasCompactSupport.intro hK_compact fun _ hx ↦ Set.indicator_of_notMem hx _, Set.subset_univ _⟩

noncomputable def convIndicator {K : Subgroup G} (hK_open : IsOpen (K : Set G))
    (hK_compact : IsCompact (K : Set G)) : MonoidAlgebra ℂ G →ₗ[ℂ] TestFunction G :=
  (Representation.asAlgebraHom (TestFunction.translate.comp (.inl G G))).toLinearMap.flip
    (TestFunction.indicator hK_open hK_compact)

open scoped Classical in

lemma convIndicator_single {K : Subgroup G} (hK_open : IsOpen (K : Set G))
    (hK_compact : IsCompact (K : Set G)) (b : G) (c : ℂ) (x : G) :
    (convIndicator hK_open hK_compact (.single b c) : G → ℂ) x =
      if b⁻¹ * x ∈ K then c else 0 := by sorry

lemma convIndicator_single_mul {K : Subgroup G} (hK_open : IsOpen (K : Set G))
    (hK_compact : IsCompact (K : Set G)) (b : G) (c : ℂ) (a : MonoidAlgebra ℂ G) (x : G) :
    (convIndicator hK_open hK_compact (.single b c * a) : G → ℂ) x =
      c * (convIndicator hK_open hK_compact a : G → ℂ) (b⁻¹ * x) := by sorry

instance [WeaklyLocallyCompactSpace G] : IsSmoothRep (TestFunction.translate (G := G)) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["G", "inst._@.Lib.Adelic.TraceFormula.TestFunction.1354794427._hygCtx._hyg.3", "inst._@.Lib.Adelic.TraceFormula.TestFunction.1354794427._hygCtx._hyg.6", "inst._@.Lib.Adelic.TraceFormula.TestFunction.1354794427._hygCtx._hyg.9", "inst._@.Lib.Adelic.TraceFormula.TestFunction.1354794427._hygCtx._hyg.12", "inst._@.Lib.Adelic.TraceFormula.TestFunction.1354794427._hygCtx._hyg.15"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

end Group

section Radical

variable {n k : Type} [Fintype n] [DecidableEq n] [CommRing k] (T : Finset n)

noncomputable def coordProjector : Matrix n n k := diagonal fun i : n ↦ if i ∈ T then 1 else 0

lemma isIdempotentElem_coordProjector : IsIdempotentElem (coordProjector (k := k) T) := by sorry

lemma map_radicalHom_coordProjector {k' : Type} [CommRing k'] (f : k →+* k') (Z : Matrix n n k) :
    GeneralLinearGroup.map f (radicalHom (isIdempotentElem_coordProjector T) (ofAdd Z)) =
      radicalHom (isIdempotentElem_coordProjector T) (ofAdd (Z.map f)) := by sorry

end Radical

variable {E n : Type} [Field E] [NumberField E] [IsCMField E] [Fintype n] [DecidableEq n]
  {w : FinPlace E}

def IsCuspidalAt (hw : w.IsSplit) (φ : TestFunction (Gf E n)) : Prop :=
  ∀ T : Finset n, T ≠ ∅ → T ≠ univ → ∀ (t : GL n (ResField w))
    (lift : Matrix n n (ResField w) → localIntGL n w),
    (∀ Z : Matrix n n (ResField w),
      reduceGL (lift Z) = radicalHom (isIdempotentElem_coordProjector T) (ofAdd Z) * t) →
    ∀ g : Gf E n, ∑ᶠ Z : Matrix n n (ResField w), φ.1 (g * ofSplitPlace hw (lift Z)) = 0

omit [IsCMField E] in

lemma exists_radicalHom_reduceGL_eq (T : Finset n) (Z : Matrix n n (ResField w)) :
    ∃ (Y : Matrix n n (LocField w)) (hY :
      radicalHom (isIdempotentElem_coordProjector T) (ofAdd Y) ∈ localIntGL n w),
      reduceGL ⟨radicalHom (isIdempotentElem_coordProjector T) (ofAdd Y), hY⟩ =
        radicalHom (isIdempotentElem_coordProjector T) (ofAdd Z) := by sorry

lemma IsCuspidalAt.exists_sum_translate_eq_zero {hw : w.IsSplit} {φ : TestFunction (Gf E n)}
    (hφ : IsCuspidalAt hw φ) {T : Finset n} (hT_empty : T ≠ ∅) (hT_univ : T ≠ univ) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι)
      (κ : ι → Multiplicative (Matrix n n (LocField w))), ∀ k ∈ localIntGL n w,
      ∑ i : ι, TestFunction.translate
        (1, ofSplitPlace hw (radicalHom (isIdempotentElem_coordProjector T) (κ i) * k)) φ = 0 := by sorry

lemma IsCuspidalAt.convIndicator_mul {hw : w.IsSplit} {K : Subgroup (Gf E n)}
    {hK_open : IsOpen (K : Set (Gf E n))} {hK_compact : IsCompact (K : Set (Gf E n))}
    {a : MonoidAlgebra ℂ (Gf E n)} (ha : IsCuspidalAt hw (convIndicator hK_open hK_compact a))
    (b : MonoidAlgebra ℂ (Gf E n)) :
    IsCuspidalAt hw (convIndicator hK_open hK_compact (b * a)) := by sorry

def HasSimpleZero (g : GL n (LocField w)) : Prop :=
  (∀ i j : n, Valued.v (g i j) ≤ 1) ∧ (g.1.map residueOrZero).charpoly.rootMultiplicity 0 = 1

lemma exists_eq_pow_of_monic_of_map_eq_pow {R K : Type} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [Field K] [Algebra R K] [IsFractionRing R K] {p : R[X]}
    (hp : p.Monic) {Q : K[X]} {j : ℕ} (hj : j ≠ 0) (h_map : p.map (algebraMap R K) = Q ^ j) :
    ∃ P : R[X], p = P ^ j := by sorry

omit [IsCMField E] in

lemma HasSimpleZero.charpoly_ne_pow {g : GL n (LocField w)} (hg : HasSimpleZero g)
    (Q : (LocField w)[X]) {j : ℕ} (hj : 1 < j) : g.1.charpoly ≠ Q ^ j := by sorry

end New
