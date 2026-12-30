import Lib.Weil.DualPair.FiniteAction
import Lib.Weil.Periods.GradedLattice
import New.UpperBound.Seesaw.StandardLines

open Matrix Pointwise Valued

noncomputable section

namespace New

open Seesaw Gf Space

variable {E X X' ι ι' : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι] [Fintype ι']
  [DecidableEq ι'] [Fintype X] [DecidableEq X] [DecidableEq X']
  {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {s : ℕ} {N : E} {V : Space E ι ε} {V' : Space E ι' ε'}

namespace Grading

section Splitting

def LatticeSplitsAt (Y : Grading V N X s) (w : FinPlace E) (x : Gf E ι) : Prop :=
  (idem {w} : 𝔸f E) • Y.latticePlus x ≤ Y.latticeMinus x

lemma LatticeSplitsAt.conj {Y : Grading V N X s} {w : FinPlace E} {x : Gf E ι}
    (h_split : Y.LatticeSplitsAt w x) : Y.LatticeSplitsAt (star w) x := by sorry

lemma inclXFin_scalarFin_mulVec {Y : Grading V N X s} (z : unitary (𝔸f E)) (y : ι → 𝔸f E) :
    V.ratCoordMatrixFin (Y.inclXFin (scalarFin X z)) *ᵥ y =
      y + (z.val - 1) • (y - Y.stringProj y) := by sorry

omit [Fintype X] in

lemma LatticeSplitsAt.idem_smul_sub_stringProj_mem {Y : Grading V N X s} {w : FinPlace E}
    {x : Gf E ι} (h_split : Y.LatticeSplitsAt w x) {y : ι → 𝔸f E} (hy : y ∈ V.lattice x) :
    (idem {w} : 𝔸f E) • (y - Y.stringProj y) ∈ V.lattice x := by sorry

lemma inclXFin_scalarFin_map_evalAt {Y : Grading V N X s} {z : unitary (𝔸f E)} {u : FinPlace E}
    (hz : z.val u = 1) :
    (V.xFin * Y.inclXFin (scalarFin X z) * V.xFin⁻¹).map (evalAt u) = 1 := by sorry

lemma LatticeSplitsAt.conj_scalarFin_mem {Y : Grading V N X s} {w : FinPlace E} {x : Gf E ι}
    (h_split : Y.LatticeSplitsAt w x) (hw : star w ≠ w)
    {z : unitary (𝔸f E)} (hz_int : z.val ∈ Ô E)
    (hz_off : ∀ u : FinPlace E, u ≠ w → star u ≠ w → z.val u = 1) :
    x⁻¹ * (Y.inclXFin (scalarFin X z) * x) ∈ maxCompactAt ι w := by sorry

end Splitting

lemma smul_latticeMinus_le_of_map_latticePlus {Y : Grading V N X s} {Y' : Grading V' N X' (s - 1)}
    {a q : (𝔸f E)ˣ} {k : ℕ} {x : Gf E ι} {x' : Gf E ι'}
    (h_shift_one_eq : (Y.latticePlus 1).map ((Y.stringMapFin Y').restrictScalars (Ô E)) =
      a.val • Y'.latticeMinus 1)
    (h_upper : q.val ^ k • Y.latticeMinus x ≤ Y.latticeMinus 1)
    (h_shift_le : (star q / a).val •
      (Y.latticePlus x).map ((Y.stringMapFin Y').restrictScalars (Ô E)) ≤ Y'.latticeMinus x') :
    star q.val ^ (k + 1) • Y'.latticeMinus 1 ≤ Y'.latticeMinus x' := by sorry

omit [Fintype X] in

lemma latticeSplitsAt_of_generates {Y : Grading V N X s} {q : (𝔸f E)ˣ} {k : ℕ} {x : Gf E ι}
    {w : FinPlace E} {y : ι → 𝔸f E}
    (h_lower : star q.val ^ k • Y.latticeMinus 1 ≤ Y.latticeMinus x)
    (h_dual : q.val ^ k • Y.latticePlus x ≤ Y.latticePlus 1)
    (hy : y ∈ Y.latticeMinus x) (hq : v (q.val w) = 1) (hq_star : v (q.val (star w)) = 1)
    (h_gen : ∀ z ∈ Y.latticePlus 1,
      ∃ c ∈ Ô E, (idem {w} : 𝔸f E) • (z - c • q.val ^ k • y) ∈ Y.latticeMinus 1) :
    Y.LatticeSplitsAt w x := by sorry

lemma SpansLattice.hasLatticeBounds_or_latticeSplitsAt {Y : Grading V N (X ⊕ Unit) s}
    {a π q : (𝔸f E)ˣ} {u : unitary (𝔸f E)} {P : Finset (FinPlace E)} {k : ℕ} {x : Gf E ι}
    (hL : Y.SpansLattice a π u) (hπ : IsSplitSquarefree P N π)
    (hq : ∀ w : FinPlace E, w ∈ P ∨ star w ∈ P → v (q.val w) = 1)
    (h_lower : star q.val ^ k • Y.latticeMinus 1 ≤ Y.latticeMinus x) :
    Y.HasLatticeBounds q.val k x ∨ Odd s ∧ ∃ w ∈ P, Y.LatticeSplitsAt w x := by sorry

lemma HasBoundedOrbit.of_forall [HasPrimitiveRoot5040 E] {Y : Grading V N X s} {q : 𝔸f E} {k : ℕ}
    {x : Gf E ι} (h_bounds : ∀ r ∈ Y.besselFin,
      Y.IsGraded (V.lattice (r * x)) → Y.HasLatticeBounds q k (r * x)) :
    Y.HasBoundedOrbit q k x := by sorry

lemma SpansLattice.hasBoundedOrbit_zero {Y : Grading V N (X ⊕ Unit) s} {a π : (𝔸f E)ˣ}
    {u : unitary (𝔸f E)} (hL : Y.SpansLattice a π u) (q : 𝔸f E) {r x : Gf E ι}
    (hr : r ∈ Y.besselFin) (hx : r * x ∈ stdLevel E ι) : Y.HasBoundedOrbit q 0 x := by sorry

end Grading

end New

end
