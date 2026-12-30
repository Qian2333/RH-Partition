import Lib.Adelic.TraceFormula.TestFunction
import Lib.Shimura.HeckeTower.HeckeData
import Lib.Weil.Unramified.SplitHecke

open NumberField MonoidAlgebra

namespace New

open Variety

variable {E n : Type} [Field E] [NumberField E] [IsCMField E] [Fintype n] [DecidableEq n]
  {v w : FinPlace E}

noncomputable def offPlace (hv : v.IsSplit) : Gf E n →* Gf E n :=
  MonoidHom.mk' (fun g ↦ g * (ofSplitPlace hv (g.atPlace v))⁻¹) fun g h ↦ by
    have h_comm : Commute (ofSplitPlace hv (g.atPlace v)) (h * (ofSplitPlace hv (h.atPlace v))⁻¹) :=
      Gf.commute_supportedOn_trivialOn (ofSplitPlace_mem_supportedOn hv _) (by simp)
    simp only [map_mul, mul_inv_rev, mul_assoc, h_comm.inv_left.eq]

lemma offPlace_apply (hv : v.IsSplit) (g : Gf E n) :
    offPlace hv g = g * (ofSplitPlace hv (g.atPlace v))⁻¹ := by sorry

@[simp] lemma atPlace_offPlace (hv : v.IsSplit) (g : Gf E n) : (offPlace hv g).atPlace v = 1 := by sorry

variable {K : Subgroup (Gf E n)} {J : Subgroup (GL n (LocField v))}

open scoped Classical in

lemma convIndicator_mapDomain_offPlace {hK_open : IsOpen (K : Set (Gf E n))}
    {hK_compact : IsCompact (K : Set (Gf E n))}
    {hK'_open : IsOpen (↑(K ⊓ J.comap (Gf.atPlace v)) : Set (Gf E n))}
    {hK'_compact : IsCompact (↑(K ⊓ J.comap (Gf.atPlace v)) : Set (Gf E n))}
    (hv : v.IsSplit) (hK_max : maxCompactAt n v ≤ K) {a : ℂ[Gf E n]}
    (ha : a ∈ spanOn ℂ {x : Gf E n | x.atPlace v ∈ localIntGL n v}) (g : Gf E n) :
    (convIndicator hK'_open hK'_compact (mapDomain (offPlace hv) a)).1 g =
      if g.atPlace v ∈ J then (convIndicator hK_open hK_compact a).1 g else 0 := by sorry

lemma IsCuspidalAt.convIndicator_offPlace {hK_open : IsOpen (K : Set (Gf E n))}
    {hK_compact : IsCompact (K : Set (Gf E n))}
    {hK'_open : IsOpen (↑(K ⊓ J.comap (Gf.atPlace v)) : Set (Gf E n))}
    {hK'_compact : IsCompact (↑(K ⊓ J.comap (Gf.atPlace v)) : Set (Gf E n))}
    {hw : w.IsSplit} (hv : v.IsSplit) (h_ne : v ≠ w) (h_star_ne : star v ≠ w)
    (hK_max : maxCompactAt n v ≤ K) {a : ℂ[Gf E n]}
    (ha : a ∈ spanOn ℂ {x : Gf E n | x.atPlace v ∈ localIntGL n v})
    (h_cusp : IsCuspidalAt hw (convIndicator hK_open hK_compact a)) :
    IsCuspidalAt hw (convIndicator hK'_open hK'_compact (mapDomain (offPlace hv) a)) := by sorry

lemma exists_atPlace_eq_of_convIndicator_ne_zero
    {hK'_open : IsOpen (↑(K ⊓ J.comap (Gf.atPlace v)) : Set (Gf E n))}
    {hK'_compact : IsCompact (↑(K ⊓ J.comap (Gf.atPlace v)) : Set (Gf E n))}
    (hv : v.IsSplit) {S : Set (GL n (LocField v))}
    {u : ℂ[GL n (LocField v)]} (hu : u ∈ spanOn ℂ S) (b : ℂ[Gf E n]) {g : Gf E n}
    (hg : (convIndicator hK'_open hK'_compact
      (mapDomain (ofSplitPlace hv) u * mapDomain (offPlace hv) b)).1 g ≠ 0) :
    ∃ x ∈ S, ∃ k ∈ J, g.atPlace v = x * k := by sorry

end New
