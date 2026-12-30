import Lib.Adelic.TraceFormula.TestFunction
import Lib.LocalGL.Green.LabelCharacters

open NumberField MonoidAlgebra Matrix Multiplicative Finset Polynomial

namespace New

section FiniteField

variable {n k : Type} [Fintype n] [DecidableEq n] [Field k] [Finite k]

noncomputable def upperRightBlock (T : Finset n) :
    Matrix n n k →+ (({i // i ∉ T} → k) →ₗ[k] ({i // ¬i ∉ T} → k)) :=
  AddMonoidHom.mk' (fun Z : Matrix n n k ↦ toLin' (Z.submatrix Subtype.val Subtype.val))
    fun Y Z : Matrix n n k ↦ by simp [submatrix_add]

omit [Finite k] in

lemma upperRightBlock_surjective (T : Finset n) :
    Function.Surjective (upperRightBlock (k := k) T) := by sorry

omit [Finite k] in

lemma simClassOf_radicalHom (T : Finset n) (Z : Matrix n n k) :
    simClassOf (toLin' (radicalHom (isIdempotentElem_coordProjector T) (ofAdd Z)).1) =
      simClassOf (blockTriangularEnd 1 1 (upperRightBlock T Z)) := by sorry

lemma finMean_comp_upperRightBlock (T : Finset n)
    (f : (({i // i ∉ T} → k) →ₗ[k] ({i // ¬i ∉ T} → k)) → ℂ) :
    finMean (fun Z : Matrix n n k ↦ f (upperRightBlock T Z)) = finMean f := by sorry

lemma finMean_labelChar_radicalHom {c : k[X]} (hc_monic : c.Monic) (hc_irr : Irreducible c)
    {T : Finset n} (hT_empty : T ≠ ∅) (hT_univ : T ≠ univ) :
    finMean (fun Z : Matrix n n k ↦ (labelChar (faithfulChar k) c).evalGL
      (radicalHom (isIdempotentElem_coordProjector T) (ofAdd Z))) = 0 := by sorry

lemma sum_coeff_labelIdem_radicalHom {c : k[X]} (hc : IsLabel (Fintype.card n) c)
    (hc_irr : Irreducible c) {T : Finset n} (hT_empty : T ≠ ∅) (hT_univ : T ≠ univ) (y z : GL n k) :
    ∑ᶠ Z : Matrix n n k,
      (labelIdem n c).coeff (y * (radicalHom (isIdempotentElem_coordProjector T) (ofAdd Z) * z)) =
        0 := by sorry

end FiniteField

variable {E n ι : Type} [Field E] [NumberField E] [IsCMField E] [Fintype n] [DecidableEq n]
  {w : ι → FinPlace E} [Fintype ι]

omit [Fintype ι] in
lemma coe_mem_levelOf_bot {k : stdLevel E n} :
    k.1 ∈ levelOf w ⊥ ↔ stdLevel.reduceFamily w k = 1 := by sorry

lemma convIndicator_mapDomain_liftResidue [hw : IsConjApart w]
    {hK_open : IsOpen (levelOf (n := n) w ⊥ : Set (Gf E n))}
    {hK_compact : IsCompact (levelOf (n := n) w ⊥ : Set (Gf E n))}
    (a : ℂ[∀ i : ι, GL n (ResField (w i))]) (k : stdLevel E n) :
    (convIndicator hK_open hK_compact
      (mapDomain (fun s : ∀ i : ι, GL n (ResField (w i)) ↦ (liftResidue s).1) a)).1 k.1 =
      a.coeff (stdLevel.reduceFamily w k) := by sorry

lemma convIndicator_mapDomain_liftResidue_of_notMem [hw : IsConjApart w]
    {hK_open : IsOpen (levelOf (n := n) w ⊥ : Set (Gf E n))}
    {hK_compact : IsCompact (levelOf (n := n) w ⊥ : Set (Gf E n))}
    (a : ℂ[∀ i : ι, GL n (ResField (w i))]) {g : Gf E n} (hg : g ∉ stdLevel E n) :
    (convIndicator hK_open hK_compact
      (mapDomain (fun s : ∀ i : ι, GL n (ResField (w i)) ↦ (liftResidue s).1) a)).1 g = 0 := by sorry

variable [DecidableEq ι]

lemma sum_coeff_tupleIdem_radicalHom {k : ι → Type} [∀ i : ι, Field (k i)]
    [∀ i : ι, Finite (k i)] {c : ∀ i : ι, (k i)[X]} {x : ι}
    (hc : IsLabel (Fintype.card n) (c x)) (hc_irr : Irreducible (c x))
    {T : Finset n} (hT_empty : T ≠ ∅) (hT_univ : T ≠ univ)
    (s : ∀ i : ι, GL n (k i)) (t : GL n (k x)) :
    ∑ᶠ Z : Matrix n n (k x), (tupleIdem n c).coeff
      (s * Pi.mulSingle x (radicalHom (isIdempotentElem_coordProjector T) (ofAdd Z) * t)) = 0 := by sorry

theorem isCuspidalAt_convIndicator_tupleIdem [hw : IsConjApart w]
    {hK_open : IsOpen (levelOf (n := n) w ⊥ : Set (Gf E n))}
    {hK_compact : IsCompact (levelOf (n := n) w ⊥ : Set (Gf E n))}
    {c : ∀ i : ι, (ResField (w i))[X]} {x : ι}
    (hc : IsLabel (Fintype.card n) (c x)) (hc_irr : Irreducible (c x)) (b : ℂ[Gf E n]) :
    IsCuspidalAt (hw.star_ne x x) (convIndicator hK_open hK_compact
      (b * mapDomain (fun s : ∀ i : ι, GL n (ResField (w i)) ↦ (liftResidue s).1)
        (tupleIdem n c))) := by sorry

end New
