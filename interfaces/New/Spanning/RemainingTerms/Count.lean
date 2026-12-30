import New.Spanning.RemainingTerms.Gain
import New.Spanning.RemainingTerms.LatticesOfCorank

namespace New.Filling

open NumberField Matrix Module Fintype ENNReal Pointwise

variable {E : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E] {𝔰 : Shape} {S : Filling E 𝔰}

lemma tsum_le_tsum_mul_of_encard_le {I Y : Type} {v : I → ℝ≥0∞} {w : Y → ℝ≥0∞} {x : ℝ≥0∞}
    (R : I → Y → Prop) (h_cover : ∀ i : I, ∃ y : Y, R i y ∧ v i = w y)
    (h_fibre : ∀ y : Y, {i : I | R i y}.encard ≤ x) : ∑' i : I, v i ≤ (∑' y : Y, w y) * x := by sorry

lemma two_mul_count_exponent_le {n f l : ℕ} (hn : 0 < n) (hl : l ≤ n ^ 3) :
    2 * (2000 * n ^ 6 * (l + 1) * f) ≤ 10 ^ 5 * n ^ 9 * f := by sorry

variable (S) in

structure IsLabelledPair (c c' : S.Classes) (t : S.reducedImage besselS) (γ γ' : S.G E) : Prop where

  isNearTermAt_left : S.IsNearTermAt c t (c', γ)

  isNearTermAt_right : S.IsNearTermAt c t (c', γ')

  le_termLattice_left : S.pairLattice c c' γ γ' ≤ S.termLattice c c' γ

  le_termLattice_right : S.pairLattice c c' γ γ' ≤ S.termLattice c c' γ'

  le_classLatticeX₀ : S.pairLattice c c' γ γ' ≤ S.classLatticeX₀ c

  isLatticeOfRank : IsLatticeOfRank (finrank E (commonLink γ γ')) (S.pairLattice c c' γ γ')

lemma exists_isLabelledPair_of_isNearPairOverAgreeingBlock [S.IsAdmissible] {c c' : S.Classes}
    {γ γ' : S.G E} (h_pair : S.IsNearPairOverAgreeingBlock c c' (γ, γ')) :
    ∃ t : S.reducedImage besselS, S.IsLabelledPair c c' t γ γ' := by sorry

variable (S) in

abbrev ClassBoundedDiscLattice (c : S.Classes) (r : ℕ) : Type :=
  {L : Submodule (Ô E) (𝔰.κ → 𝔸f E) // IsLatticeOfRank r L ∧
    L ≤ S.classLatticeX₀ c ∧ discriminant r L ≤ S.discriminantBound}

variable (S) in

def boundedDiscNearPairs (l : ℕ) (c c' : S.Classes) : Set (S.G E × S.G E) :=
  {q : S.G E × S.G E | S.IsNearPairOverAgreeingBlock c c' q ∧
    finrank E (commonLink q.1 q.2) + l = 𝔰.k ∧
    S.pairDiscriminant c c' q.1 q.2 ≤ S.discriminantBound}

lemma sum_pairDiscriminant_inv_le_tsum [S.IsAdmissible] {c : S.Classes} {r l : ℕ}
    (hl_le : l ≤ 𝔰.n ^ 3) (h_rank : r + l = 𝔰.k) :
    ∑ c' : S.Classes, ∑' q : S.boundedDiscNearPairs l c c',
        ENNReal.ofReal (S.pairDiscriminant c c' q.val.fst q.val.snd ^ 𝔰.k)⁻¹ ≤
      Nat.card (S.reducedImage besselS) *
        (∑' L : S.ClassBoundedDiscLattice c r,
          ENNReal.ofReal (discriminant r (L : Submodule (Ô E) (𝔰.κ → 𝔸f E)) ^ 𝔰.k)⁻¹) *
        ENNReal.ofReal S.tailScale := by sorry

theorem sum_pairDiscriminant_inv_le [S.IsAdmissible] {l : ℕ} (hl_le : l ≤ 𝔰.n ^ 3) :
    ∑ c : S.Classes, ∑ c' : S.Classes, ∑' q : S.boundedDiscNearPairs l c c',
        ENNReal.ofReal (S.pairDiscriminant c c' q.val.fst q.val.snd ^ 𝔰.k)⁻¹ ≤
      ENNReal.ofReal (S.tailScale ^ (l + 2) * S.pairCountScale) := by sorry

end New.Filling
