import Lib.Cohomology.Hodge.GrothendieckSymbol

namespace New.Variety

open CategoryTheory MonoidalCategory Ideal Set EtaleChart

variable {k : Type} [Field k] {X : CommAlg k ⥤ Type 1} {d : ℕ}

lemma EtaleChart.isCohomEquiv_relFreeAb_map_pointMap (c : EtaleChart d X) (U : Subfunctor X)
    {W : Subfunctor X} (hc : c.locus = W) :
    IsCohomEquiv hodgeCoeff (HodgeTest.sqZeroExt.whiskerLeft (relFreeAb.map (U := U.preimage W.ι)
      (pointMap (A := c.coordRing) ⟨c.point, hc.le c.coordRing c.point_mem_locus⟩) le_rfl)) := by sorry

lemma EtaleChart.subsingleton_hodgeH_offDiagonal (c : EtaleChart (d + d) (X ⊗ X))
    (h_cut : CutsOutLocus (X ⊗ X) (fun (C : CommAlg k) (p : (X ⊗ X).obj C) ↦ p.fst = p.snd) c.point
      (c.coordinate ∘ Fin.castAdd d - c.coordinate ∘ Fin.natAdd d))
    {m : ℕ} (hm : m < d) :
    Subsingleton (HodgeH (relFreeAb ((offDiagonal X).preimage c.locus.ι)) m) := by sorry

structure IsDiagonalSymbolOn [CharZero k]
    (δ : HodgeH (relFreeAb (offDiagonal X)) d) (a : EtaleChart d X)
    (O : Subfunctor (X ⊗ X)) : Prop where

  fst_mem_locus {B : CommAlg k} {p : (X ⊗ X).obj B} (hp : p ∈ O.obj B) : p.fst ∈ a.locus.obj B

  snd_mem_locus {B : CommAlg k} {p : (X ⊗ X).obj B} (hp : p ∈ O.obj B) : p.snd ∈ a.locus.obj B

  isLocalSymbol {B : CommAlg k} {p : (X ⊗ X).obj B} (hp : p ∈ O.obj B) {φ ψ : a.coordRing ⟶ B}
    (hφ : X.map φ a.point = p.fst) (hψ : X.map ψ a.point = p.snd) :
    IsLocalSymbol δ p (fun (C : CommAlg k) (q : (X ⊗ X).obj C) ↦ q.fst = q.snd)
      (fun i : Fin d ↦ φ (a.coordinate i) - ψ (a.coordinate i)) 1

lemma EtaleChart.exists_chart_near_diagonal (a : EtaleChart d X) :
    ∃ (V : EtaleChart (d + d) (X ⊗ X)) (φ ψ : a.coordRing ⟶ V.coordRing),
      V.point = (X.map φ a.point, X.map ψ a.point) ∧
      V.coordinate ∘ Fin.castAdd d = φ ∘ a.coordinate ∧
      V.coordinate ∘ Fin.natAdd d = ψ ∘ a.coordinate ∧
      CutsOutLocus (X ⊗ X) (fun (C : CommAlg k) (p : (X ⊗ X).obj C) ↦ p.fst = p.snd) V.point
        (V.coordinate ∘ Fin.castAdd d - V.coordinate ∘ Fin.natAdd d) ∧
      ∀ (K : CommAlg k), ∀ z ∈ a.locus.obj K, (z, z) ∈ V.locus.obj K := by sorry

lemma exists_isLocalSymbol_of_charts_near_diagonal [IsSeparatedFunctor X] {r : ℕ}
    (V : Fin r → EtaleChart (d + d) (X ⊗ X))
    (h_cut : ∀ i : Fin r,
      CutsOutLocus (X ⊗ X) (fun (C : CommAlg k) (p : (X ⊗ X).obj C) ↦ p.fst = p.snd)
      (V i).point ((V i).coordinate ∘ Fin.castAdd d - (V i).coordinate ∘ Fin.natAdd d))
    (h_near : ∀ K : CommAlg k, IsField K.carrier →
      ∀ z : X.obj K, ∃ i : Fin r, (z, z) ∈ (V i).locus.obj K) :
    ∃ δ : HodgeH (relFreeAb (offDiagonal X)) d, ∀ i : Fin r,
      IsLocalSymbol δ (V i).point (fun (C : CommAlg k) (p : (X ⊗ X).obj C) ↦ p.fst = p.snd)
        ((V i).coordinate ∘ Fin.castAdd d - (V i).coordinate ∘ Fin.natAdd d) 1 := by sorry

lemma exists_diagonal_class [CharZero k] (hX : HasAtlas d X) :
    ∃ δ : HodgeH (relFreeAb (offDiagonal X)) d,
      ∀ (K : CommAlg k) (z : X.obj K), IsField K.carrier →
        ∃ (a : EtaleChart d X) (O : Subfunctor (X ⊗ X)),
          IsOpenSubfunctor O ∧
          (z, z) ∈ O.obj K ∧
          IsDiagonalSymbolOn δ a O := by sorry

end New.Variety
