import Lib.GaloisRep.Main.QuadraticStep
import Lib.Shimura.HeckeTower.Model

namespace New.Variety

open NumberField InfinitePlace FractionalIdeal Algebra Ideal Nat ThetaNull AddSubgroup QuadField
  Quotient

lemma exists_lagrangian {V G : Type*} [AddCommGroup V] [CommGroup G] (e : V → V → G)
    (h_sub_div : ∀ x y z : V, e (x - y) z = e x z / e y z ∧ e z (x - y) = e z x / e z y)
    (h_alt : ∀ x : V, e x x = 1) (S : Set V) (hS : IsChain (fun x y : V ↦ e x y = 1) S) :
    ∃ Λ : AddSubgroup V, S ⊆ Λ ∧ ∀ x : V, x ∈ Λ ↔ ∀ y ∈ Λ, e x y = 1 := by sorry

open Filter Fin Finset in

lemma eventually_hasPadding {E : Type} [Field E] [NumberField E] [IsCMField E] (c : 𝓞 E) :
    ∀ᶠ r : ℕ in atTop, HasPadding E r c := by sorry

lemma exists_star_eq_neg_and_im_pos {E : Type} [Field E] [CMBase E]
    [HasPrimitiveRoot5040 E] {s : ℕ} (hs : s ≠ 0) :
    ∃ (ξ : E) (c : 𝓞 E),

      star ξ = -ξ ∧ (∀ v : InfinitePlace E, 0 < (Φ v ξ).im) ∧

      (∀ u ∈ Ô E, ψf E (u * algebraMap E (𝔸f E) ξ) = 1) ∧

      ∃ m ∈ differentIdeal ℤ (𝓞 E), algebraMap (𝓞 E) E (s * c - 1) = m • ξ := by sorry

lemma exists_cmBase_restrict_ne {d : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
    [HasQuadSubfield d E] [HasPrimitiveRoot5040 E] (σ : E →+* ℂ) :
    ∃ Ψ : CMBase E,
      Ψ.Φ Ψ.v₀ = σ ∧
      ∀ v : InfinitePlace E, v ≠ Ψ.v₀ →
        (Ψ.Φ v).comp (algebraMap (QuadField d) E) ≠
          (Ψ.Φ Ψ.v₀).comp (algebraMap (QuadField d) E) := by sorry

private lemma mapRingHom_algebraMap_eq {d : ℕ} {E : Type} [Field E] [NumberField E]
    [HasQuadSubfield d E] :
    RingOfIntegers.mapRingHom (algebraMap (QuadField d) E) = algebraMap (𝓞 (QuadField d)) (𝓞 E) := by sorry

lemma pel_good_of_safe {d : ℕ} {E : Type} [Field E] [CMBase E]
    [HasQuadSubfield d E] [HasPrimitiveRoot5040 E] (D : PEL E)
    (hβ : D.β = algebraMap (𝓞 (QuadField d)) (𝓞 E) (betaK d)) {w : FinPlace E}
      (hw : IsSafe D.level w)
    (hr_notMem : ↑D.paddedNorm ∉ w.asIdeal) (hT_notMem : ↑(Nat.card D.dualTorsion) ∉ w.asIdeal) :
    D.IsGoodAt w.asIdeal := by sorry

lemma ψf_xiForm_eq_one_of_torsionClass_eq_zero {E : Type} [Field E] [NumberField E] [IsCMField E]
    {m : Type} [Fintype m] {ξ : E} (hξ : ∀ u ∈ Ô E, ψf E (u * algebraMap E (𝔸f E) ξ) = 1) {r : ℕ}
    {x y : m → 𝔸f E} (hx : torsionClass (r • x) = 0) (hy : torsionClass (r • y) = 0) :
    ψf E (xiForm (r ^ 2 * ξ) x y) = 1 := by sorry

lemma coprime_card_of_le_torsionBySet {E : Type} [Field E] [NumberField E] {m : Type} [Fintype m]
    {s : ℕ} {c : 𝓞 E} {T : AddSubgroup (AdelicTorsion E m)}
    (hT :
      T ≤ (Submodule.torsionBySet (𝓞 E) (AdelicTorsion E m)
          (span {(s * c - 1) * (s.succ : 𝓞 E) ^ 2})).toAddSubgroup) :
    s.Coprime (Nat.card T) := by sorry

private lemma exists_lagrangian_xiForm {E : Type} [Field E] [NumberField E] [IsCMField E]
    {n r : ℕ} {ξ : E} (hξ_star : star ξ = -ξ)
    (hξ_int : ∀ u ∈ Ô E, ψf E (u * algebraMap E (𝔸f E) ξ) = 1) :
    ∃ Λ : AddSubgroup (Fin n → 𝔸f E),
      {x : Fin n → 𝔸f E | torsionClass (r • x) = 0} ⊆ (Λ : Set (Fin n → 𝔸f E)) ∧
      ∀ x : Fin n → 𝔸f E, x ∈ Λ ↔ ∀ y ∈ Λ, ψf E (xiForm (r ^ 2 * ξ) x y) = 1 := by sorry

private noncomputable def dualOfIntegral {E : Type} [Field E] [NumberField E] [IsCMField E] (n : ℕ)
    (ξ : E) : AddSubgroup (Fin n → 𝔸f E) :=
  ofSub {x : Fin n → 𝔸f E | ∀ z : Fin n → 𝔸f E, torsionClass z = 0 → ψf E (xiForm ξ x z) = 1}
    ⟨0, by simp [xiForm]⟩
    (by simp +contextual [← sub_eq_add_neg, xiForm, mul_sub, AddChar.map_sub_eq_div])

private lemma map_dualOfIntegral_le_torsionBySet {E : Type} [Field E] [NumberField E] [IsCMField E]
    {n s r : ℕ} {ξ : E} {c m : 𝓞 E} (hm : m ∈ differentIdeal ℤ (𝓞 E))
    (hmξ : algebraMap (𝓞 E) E (s * c - 1) = m • ξ) :
    (dualOfIntegral n ((r : E) ^ 2 * ξ)).map torsionClass.toAddMonoidHom ≤
      (Submodule.torsionBySet (𝓞 E) (AdelicTorsion E (Fin n))
        (span {(s * c - 1) * (r : 𝓞 E) ^ 2})).toAddSubgroup := by sorry

private lemma re_Φ_eq_zero_of_star_eq_neg {E : Type} [Field E] [CMBase E] {ξ : E}
    (hξ_star : star ξ = -ξ) (v : InfinitePlace E) : (Φ v ξ).re = 0 := by sorry

private lemma conjugate_comp_eq_of_comp_ne {d : ℕ} {E : Type} [Field E] [CMBase E]
    [HasQuadSubfield d E] {v : InfinitePlace E}
    (h_ne : (Φ v).comp (algebraMap (QuadField d) E) ≠ (Φ v₀).comp (algebraMap (QuadField d) E)) :
    ComplexEmbedding.conjugate ((Φ v).comp (algebraMap (QuadField d) E)) =
      (Φ v₀).comp (algebraMap (QuadField d) E) := by sorry

private lemma natCast_notMem_of_coprime {E : Type} [Field E] [NumberField E] {s N : ℕ}
    (w : FinPlace E) (h_dvd : w.q ∣ s) (h_coprime : s.Coprime N) :
    (N : 𝓞 E) ∉ w.asIdeal := by sorry

structure IsSafeGoodPEL (d n : ℕ) {E : Type} [Field E] [CMBase E]
    [HasQuadSubfield d E] (𝔑 : 𝓞 E) (D : PEL E) : Prop where

  rank_eq : D.rank = n

  level_eq : D.level = 𝔑

  beta_eq : D.β = algebraMap (𝓞 (QuadField d)) (𝓞 E) (betaK d)

  isGoodAt_of_isSafe : ∀ w : FinPlace E, IsSafe 𝔑 w → D.IsGoodAt w.asIdeal

private lemma exists_forall_dvd_exists_isSafeGoodPEL (n : ℕ) {d : ℕ} {E : Type} [Field E] [CMBase E]
    [HasQuadSubfield d E] [NeZero n] [HasPrimitiveRoot5040 E]
    (h_restrict : ∀ v : InfinitePlace E, v ≠ v₀ →
      (Φ v).comp (algebraMap (QuadField d) E) ≠ (Φ v₀).comp (algebraMap (QuadField d) E))
    (B : Finset (FinPlace E)) :
    ∃ N : ℕ+, (∀ w ∈ B, ↑N ∉ w.asIdeal) ∧
      ∀ 𝔑 : 𝓞 E, 𝔑 ≠ 0 → ↑N ∣ 𝔑 → ∃ D : PEL E, IsSafeGoodPEL d n 𝔑 D := by sorry

lemma exists_pel (n : ℕ) {d : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
    [HasQuadSubfield d E] [NeZero n] [HasPrimitiveRoot5040 E] (σ : E →+* ℂ)
    (B : Finset (FinPlace E)) :
    ∃ Ψ : CMBase E,
      (Ψ.Φ Ψ.v₀ = σ ∧
       ∀ v : InfinitePlace E, v ≠ Ψ.v₀ →
         (Ψ.Φ v).comp (algebraMap (QuadField d) E) ≠
           (Ψ.Φ Ψ.v₀).comp (algebraMap (QuadField d) E)) ∧
      ∃ N : ℕ+, (∀ w ∈ B, ↑N ∉ w.asIdeal) ∧
        ∀ 𝔑 : 𝓞 E, 𝔑 ≠ 0 → ↑N ∣ 𝔑 → ∃ D : PEL E, IsSafeGoodPEL d n 𝔑 D := by sorry

end New.Variety
