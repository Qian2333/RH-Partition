import Lib.Adelic.AutomorphicForms.HeckeEigenforms
import Lib.Adelic.TraceFormula.LevelCut
import Lib.Adelic.TraceFormula.TraceComparison

noncomputable section

namespace New

open NumberField Module LinearMap MonoidAlgebra Filter Variety Fintype

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]

lemma eventually_mem_spanOn_atPlace_mem_localIntGL (a : ℂ[Gf E n]) :
    ∀ᶠ v : FinPlace E in cofinite, a ∈ spanOn ℂ {g : Gf E n | g.atPlace v ∈ localIntGL n v} := by sorry

variable [HasPrimitiveRoot5040 E]

lemma exists_auxiliary_place {K : Subgroup (Gf E n)} (hK : K.IsOpen) (a : ℂ[Gf E n])
    (w : FinPlace E) :
    ∃ v : FinPlace E, v.IsSplit ∧
      v ∉ Set.conjClosure {w} ∧
      maxCompactAt n v ≤ K ∧
      a ∈ spanOn ℂ {g : Gf E n | g.atPlace v ∈ localIntGL n v} := by sorry

variable [Nonempty n] {s s' : n → ℤˣ}

theorem trace_eq_of_isCuspidalAt (hE : Even (Core.numInfPlaces E)) (hn : 2 ≤ card n)
    (V : Space E n s) (V' : Space E n s') {l : InfinitePlace E → n → ℤ}
    (h_gap : ∀ v : InfinitePlace E, (toHCParam s (l v)).HasLargeGap (10 * card n ^ 5))
    (h_gap' : ∀ v : InfinitePlace E, (toHCParam s' (l v)).HasLargeGap (10 * card n ^ 5))
    {K : Subgroup (Gf E n)} [hK : IsLevel K] {a : ℂ[Gf E n]} (ha : a ∈ universalLevelAlgebra K)
    {w : FinPlace E} (hw : w.IsSplit)
    (h_cusp : IsCuspidalAt hw (convIndicator hK.isOpen hK.isCompact a))
    {T : End ℂ (levelSpace (V.formRep (typeKernel l s)) K)}
    (hT : ∀ y : levelSpace (V.formRep (typeKernel l s)) K,
      (T y).1 = (V.formRep (typeKernel l s)).asAlgebraHom a y.1)
    {T' : End ℂ (levelSpace (V'.formRep (typeKernel l s')) K)}
    (hT' : ∀ y : levelSpace (V'.formRep (typeKernel l s')) K,
      (T' y).1 = (V'.formRep (typeKernel l s')).asAlgebraHom a y.1) :
    trace ℂ (levelSpace (V.formRep (typeKernel l s)) K) T =
      trace ℂ (levelSpace (V'.formRep (typeKernel l s')) K) T' := by sorry

end New

end
