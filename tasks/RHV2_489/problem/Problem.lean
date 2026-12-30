import Lib.Weil.Periods.PointLattice

open Matrix Pointwise Valued

noncomputable section

namespace New

variable {E X ι : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι]
  [DecidableEq X] {ε : ι → ℤˣ} {s : ℕ} {N : E} {V : Space E ι ε}

namespace Space

lemma isOpen_lattice (x : Gf E ι) : IsOpen (V.lattice x : Set (ι → 𝔸f E)) := by sorry

lemma isCompact_lattice (x : Gf E ι) : IsCompact (V.lattice x : Set (ι → 𝔸f E)) := by sorry

variable {x x' : Gf E ι} {y : ι → 𝔸f E} {T : Set (FinPlace E)}

lemma idem_smul_mem_lattice : idem T • y ∈ V.lattice x ↔
    ∀ i : ι, ∀ w ∈ T, v (((V.xFin * x.val)⁻¹.val *ᵥ y) i w) ≤ 1 := by sorry

lemma idem_smul_mem_lattice_congr (h_atPlace : ∀ w ∈ T, x.atPlace w = x'.atPlace w) :
    idem T • y ∈ V.lattice x ↔ idem T • y ∈ V.lattice x' := by sorry

lemma smul_idem_smul_mem_lattice {c : 𝔸f E} (hc : ∀ w ∈ T, v (c w) = 1) :
    c • idem T • y ∈ V.lattice x ↔ idem T • y ∈ V.lattice x := by sorry

lemma mem_lattice_iff_idem_smul (T : Set (FinPlace E)) :
    y ∈ V.lattice x ↔ idem T • y ∈ V.lattice x ∧ idem Tᶜ • y ∈ V.lattice x := by sorry

end Space

namespace Grading

variable {Y : Grading V N X s}

variable (Y) in

lemma finite_image_latticeMinus (q : (𝔸f E)ˣ) (k : ℕ) :
    (Y.latticeMinus '' {x : Gf E ι | Y.HasLatticeBounds q.val k x}).Finite := by sorry

lemma HasLatticeBounds.latticeMinus_componentOn {V : Space E ι ε} {Y : Grading V N X s}
    {q : 𝔸f E} {k : ℕ} {x : Gf E ι} (h_bounds : Y.HasLatticeBounds q k x) {Q : Set (FinPlace E)}
    (hq : ∀ w : FinPlace E, w ∉ Q → v (q w) = 1) :
    Y.latticeMinus (Gf.componentOn ι Q x) = Y.latticeMinus x := by sorry

variable (Y) in

lemma exists_finite_representatives [Fintype X] [HasPrimitiveRoot5040 E] (q : (𝔸f E)ˣ) (k : ℕ)
    {Q : Set (FinPlace E)} (hq : ∀ w : FinPlace E, w ∉ Q → v (q.val w) = 1) :
    ∃ T : Set (Gf E ι), T.Finite ∧ T ⊆ Gf.supportedOn ι Q ∧
      ∀ x : Gf E ι, Y.HasBoundedOrbit q.val k x →
        ∃ r ∈ Y.besselFin, r * x ∈ T * (stdLevel E ι : Set (Gf E ι)) := by sorry

end Grading

end New

end
