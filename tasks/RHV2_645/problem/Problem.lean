import New.Congruences.Lifting.CupOrthogonalityBounds
import New.Congruences.LocalLoss.Basic

namespace New.Selmer

export Lift (InClass)

open Lift Period crysCocycles Module Set Multiset Finset DFunLike Submodule Finite TensorProduct

variable {ℓ : ℕ} [ThePrime ℓ] {O : CoeffRing ℓ} {Γ : Type} {n : Type} [Group Γ] [Fintype n]
  [DecidableEq n] [𝒥 : OverGp Γ ℓ] {R : Type} [CommRing R] [Algebra ℤ_[ℓ] R] [TopologicalSpace Γ]
  {L : GalLattice O Γ}

noncomputable abbrev matrixLattice (ρ : Γ →* Matrix n n R) : GalLattice R Γ where
  Carrier := n → R
  ρ := actionRep R (n → R) ρ

open scoped Classical in

lemma finrank_crysCocycles_eq_add_neg_jumps {E : Type*} [Field E] [CMFieldWithRoot5040 E]
    {e : E →+* PadicAlgCl ℓ} [PadicIso ℓ] (h_group : IsCompletionGroup e 𝒥.toGp)
    (h_crys : IsPotentiallyCrystalline L.ρ) {J : (E →+* ℂ) → Multiset ℤ}
    (hJ : ∀ g : Gp ℓ, HasJumps L.ρ (coefficientEmbedding O g) (J (complexEmbeddingOf e g))) :
    finrank O (crysCocycles L.ρ) =
      finrank O L + ∑ σ : E →+* ℂ with ∃ g : Gp ℓ, complexEmbeddingOf e g = σ,
        (J σ).countP (· < 0) := by sorry

lemma normLength_dualDefect_le_of_hasCupExponent {k : ℕ} (hL : IsPotentiallyCrystalline L.ρ)
    {𝒬 : GalLattice O Γ → Prop} {y : NNReal}
    (hy : finrank O L * (2 * k) ≤ y) (h_exp : HasCupExponent 𝒬 L k) :
    O.normLength (dualDefect 𝒬 L) ≤ 𝒥.toGp.range.index * y := by sorry

end New.Selmer

section CrystallineBound

open New Lift Nat Module Finset Period Real

lemma New.Selmer.le_crystallineLoss_of_pow_dvd {ℓ h b n : ℕ} [ThePrime ℓ]
    (hn : ℓ ^ n ∣ (2 * b)! * (∏ k ∈ Ioc (b - 30 * h ^ 3) (b + 30 * h ^ 3), k) ^ h ^ 3) :
    n ≤ crystallineLoss h b ℓ := by sorry

lemma New.Selmer.two_mul_lt_mul_crystallineLoss_succ {ℓ : ℕ} [hp : ThePrime ℓ] (h b : ℕ) :
    2 * b < ℓ * (crystallineLoss h b ℓ + 1) := by sorry

lemma New.Selmer.cube_le_crystallineLoss_of_dvd {ℓ h b n : ℕ} [ThePrime ℓ]
    (hn : n ∈ Ioc (b - 30 * h ^ 3) (b + 30 * h ^ 3)) (hℓ : ℓ ∣ n) : h ^ 3 ≤ crystallineLoss h b ℓ := by sorry

lemma New.Selmer.natLog_lt_of_two_mul_log_lt {ℓ H b m : ℕ} [hp : ThePrime ℓ]
    (hm : 2 * Real.log (4 * b : ℝ) < m) (hH : H ≤ 4 * b) : ℓ.log H < m := by sorry

lemma New.Selmer.noMultipleNear_of_forall_not_dvd {ℓ n G b c δ a : ℕ} (h_large : G + δ + n < ℓ)
    (hc : δ + n < c) (h_not : ∀ u ∈ Ioc (b - c) (b + c), ¬ℓ ∣ u) (ha : a = b + δ ∨ a = G + δ) :
    Lift.NoMultipleNear ℓ n a := by sorry

structure New.Selmer.CrystallineSizes (Q m h G b δ η W : ℕ) : Prop where

  bound_pos : 0 < Q

  sq_le : 99 * (Q * Q + (W + 1) * Q + Q + W + m) ≤ h

  cube_le : 99 * h ^ 3 ≤ G

  mul_cube_le : 99 * (G * h ^ 3 + G) ≤ b

  log_lt : 2 * Real.log (4 * b : ℝ) < m

  shift_lt : δ < η

  low_le : 99 * ((η + W) * Q + η + h) ≤ h ^ 3

structure New.Selmer.HasFewLowJumps {ℓ : ℕ} [ThePrime ℓ] {Γ : Type} [Group Γ] [OverGp Γ ℓ]
    {O : CoeffRing ℓ} (L : GalLattice O Γ) (h μ η : ℕ) (U U' : (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Finset ℤ) :
    Prop where

  two_mul_le (g : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) (u : ℤ) (hu : u < 0) (h_mem : u ∈ U g ∨ u ∈ U' g) :
    2 * u ≤ -h

  sum_jump_le (g : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) : ∑ u ∈ Icc (-η : ℤ) η, jump L.ρ g u ≤ μ

structure New.Selmer.LettersReadThick {ℓ : ℕ} [ThePrime ℓ] {Γ : GroupOverGp ℓ}
    (k : KummerChart Γ) {ι : Type} (letter : ι → ℂ_[ℓ]) (th : ι → Prop) (ε : ι → ℤˣ) (Q h : ℕ)
    (T : ℂ_[ℓ] → Prop) (s : ℂ_[ℓ] → ℤˣ) : Prop where

  e_mul_f_eq_index : k.e * k.f = Γ.overGp.toGp.range.index

  e_le : k.e ≤ h

  thick_iff (g : ι) (hg : th g ∨ Q < ℓ) : th g ↔ T (letter g)

  sign_eq (g : ι) (hg : th g ∨ Q < ℓ) : ε g = s (letter g)

  isUnramified_or_sign_eq : k.IsUnramified ∧ 7 ≤ ℓ ∨ ℓ ≤ Q ∧ ∀ z z' : ℂ_[ℓ], s z = s z'

  not_thick_pow (hℓ : ℓ ≤ Q) (z : ℂ_[ℓ]) (a : ℕ) (ha : a ∈ Icc 1 (ℓ.log (h ^ 3))) (a' : ℕ)
    (ha' : a' ∈ Icc 1 (ℓ.log (h ^ 3))) (hz : T z) (hz' : T (z ^ ℓ ^ a)) : ¬T (z ^ ℓ ^ (a + a'))

open scoped Classical in

lemma New.Selmer.fitsWindows_letterJumps {ℓ : ℕ} [ThePrime ℓ] [Γ : GroupOverGp ℓ]
    {O : CoeffRing ℓ} {k : KummerChart Γ} {ζ : k.LetterRoot O} {Q G b δ η W : ℕ}
    {th : (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Prop} {ε : (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → ℤˣ}
    {U : (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Finset ℤ} {T : ℂ_[ℓ] → Prop} {s : ℂ_[ℓ] → ℤˣ}
    (h_thick : ∀ g : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ], th g ∨ Q < ℓ → (th g ↔ T (g ζ)))
    (h_sign : ∀ g : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ], th g ∨ Q < ℓ → ε g = s (g ζ))
    (hU : ∀ g : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ], FitsWindows η (ε g) ((if th g then b else G) + δ) W (U g))
    (hη : η ≤ G) (hW : δ + W ≤ G) (i : k.Letter) :
    FitsWindows (if ℓ ≤ Q then 2 * G else η) (s (theta (k.letterTeich i)))
      (if T (theta (k.letterTeich i)) then b + δ else G + δ) W (k.letterJumps ζ U i) := by sorry

lemma New.Selmer.CrystallineSizes.differentBound_mul_add_log_le {ℓ : ℕ} [ThePrime ℓ]
    [Γ : GroupOverGp ℓ] {k : KummerChart Γ} {Q m h G b δ η W K : ℕ}
    (h_sizes : CrystallineSizes Q m h G b δ η W) (he : k.e ≤ h) (hK : 2 * (b + δ) < h ^ 2 * K) :
    20 * (ℓ.log (h ^ 3) + 1 + k.differentBound) * (2 * G) +
      ℓ.log (2 * (b + δ + 5 * (2 * G))) ≤ K := by sorry

lemma New.Selmer.LettersReadThick.hasCupExponent_of_le {ℓ : ℕ} [hp : ThePrime ℓ]
    [Γ : GroupOverGp ℓ] [TopologicalSpace Γ] {O : CoeffRing ℓ} {L : GalLattice O Γ}
    {U U' : (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Finset ℤ} {k : KummerChart Γ} {ι : Type} {letter : ι → ℂ_[ℓ]}
    {th : ι → Prop} {ε : ι → ℤˣ} {Q m h G b δ η W K : ℕ} {T : ℂ_[ℓ] → Prop} [DecidablePred T]
    {s : ℂ_[ℓ] → ℤˣ} (h_chart : LettersReadThick k letter th ε Q h T s)
    (h_sizes : CrystallineSizes Q m h G b δ η W) (hℓ : ℓ ≤ Q) (hK : 2 * (b + δ) < h ^ 2 * K)
    (ζ : k.LetterRoot O) (h_open : Topology.IsOpenEmbedding Γ.overGp.toGp) (hL : InClass ⊤ ⊥ U' L)
    (hU : ∀ i : k.Letter, FitsWindows (2 * G) (-s (theta (k.letterTeich i)))
      (if T (theta (k.letterTeich i)) then b + δ else G + δ) W (k.letterJumps ζ U i))
    (hU' : ∀ i : k.Letter, FitsWindows (2 * G) (s (theta (k.letterTeich i)))
      (if T (theta (k.letterTeich i)) then b + δ else G + δ) W (k.letterJumps ζ U' i)) :
    HasCupExponent (InClass ⊤ ⊥ U) L (10 ^ 4 * (K * (ℓ.log (h ^ 3) + 1))) := by sorry

lemma New.Selmer.CrystallineSizes.hasCupExponent_of_cube_le {ℓ : ℕ} [ThePrime ℓ]
    [Γ : GroupOverGp ℓ] [TopologicalSpace Γ] {O : CoeffRing ℓ} {L : GalLattice O Γ}
    {Q m h G b δ η W v K : ℕ} {U U' : (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Finset ℤ}
    (h_sizes : CrystallineSizes Q m h G b δ η W) {k : KummerChart Γ} (h_un : k.IsUnramified)
    (h_seven : 7 ≤ ℓ) (hℓ : Q < ℓ) (ζ : k.LetterRoot O)
    (h_open : Topology.IsOpenEmbedding Γ.overGp.toGp) (hL : InClass ⊤ ⊥ U' L)
    {T : k.Letter → Prop} [DecidablePred T] {s : k.Letter → ℤˣ}
    (hU : ∀ i : k.Letter,
      FitsWindows η (-s i) (if T i then b + δ else G + δ) W (k.letterJumps ζ U i))
    (hU' : ∀ i : k.Letter,
      FitsWindows η (s i) (if T i then b + δ else G + δ) W (k.letterJumps ζ U' i))
    (h_loss : 2 * b < ℓ * (v + 1)) (hv : h ^ 3 ≤ v) (hK : 2 * v < K * Q + Q) :
    HasCupExponent (InClass ⊤ ⊥ U) L (10 ^ 4 * (K * m)) := by sorry

lemma New.Selmer.CrystallineSizes.noMultipleNear {ℓ Q m h G b δ η W v a : ℕ}
    (h_sizes : CrystallineSizes Q m h G b δ η W) (h_loss : 2 * b < ℓ * (v + 1)) (hv : v < h ^ 3)
    (h_not : ∀ u ∈ Ioc (b - 30 * h ^ 3) (b + 30 * h ^ 3), ¬ℓ ∣ u) (ha : a = b + δ ∨ a = G + δ) :
    NoMultipleNear ℓ (6 * (2 * (v + 1) + η + W)) a := by sorry

lemma New.Selmer.normLength_dualDefect_le_of_noMultipleNear {ℓ : ℕ} [ThePrime ℓ] [Γ : GroupOverGp ℓ]
    [TopologicalSpace Γ] {O : CoeffRing ℓ} {L : GalLattice O Γ} {Q m h μ G b δ η W v K : ℕ}
    {U U' : (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Finset ℤ} (h_sizes : CrystallineSizes Q m h G b δ η W)
    {k : KummerChart Γ} (h_un : k.IsUnramified) (h_seven : 7 ≤ ℓ)
    (h_index : k.f = Γ.overGp.toGp.range.index) (ζ : k.LetterRoot O)
    (h_open : Topology.IsOpenEmbedding Γ.overGp.toGp) (hL : InClass ⊤ ⊥ U' L)
    {T : k.Letter → Prop} [DecidablePred T] {s : k.Letter → ℤˣ}
    (hU : ∀ i : k.Letter,
      FitsWindows η (-s i) (if T i then b + δ else G + δ) W (k.letterJumps ζ U i))
    (hU' : ∀ i : k.Letter,
      FitsWindows η (s i) (if T i then b + δ else G + δ) W (k.letterJumps ζ U' i))
    (h_jumps : HasFewLowJumps L h μ η U U' ∨ ∀ g : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ], U' g ⊆ Icc (-η : ℤ) 0)
    (h_loss : 2 * b < ℓ * (v + 1)) (hv : v < h ^ 3) (hK : 2 * v < K * Q + Q)
    (h_gap : ∀ i : k.Letter,
      NoMultipleNear ℓ (6 * (2 * (v + 1) + η + W)) (if T i then b + δ else G + δ : ℕ))
    {y : NNReal} (hy : (10 ^ 5 * (finrank O L * (K * m) + μ * v) : ℕ) ≤ y) :
    O.normLength (dualDefect (InClass ⊤ ⊥ U) L) ≤ Γ.overGp.toGp.range.index * y := by sorry

open scoped Classical in

lemma New.Selmer.normLength_dualDefect_le_of_crystallineSizes {ℓ : ℕ} [hp : ThePrime ℓ]
    [Γ : GroupOverGp ℓ] [TopologicalSpace Γ] {O : CoeffRing ℓ} {L : GalLattice O Γ}
    (Q m h μ : ℕ) {G b δ η W : ℕ} {th : (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Prop} {ε : (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → ℤˣ}
    {U U' : (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Finset ℤ} (h_sizes : CrystallineSizes Q m h G b δ η W)
    (hU : ∀ g : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ], FitsWindows η (-ε g) ((if th g then b else G) + δ) W (U g))
    (hU' : ∀ g : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ], FitsWindows η (ε g) ((if th g then b else G) + δ) W (U' g))
    (hL : InClass ⊤ ⊥ U' L)
    (h_jumps : HasFewLowJumps L h μ η U U' ∨ ∀ g : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ], U' g ⊆ Icc (-η : ℤ) 0)
    {y : NNReal}
    (hy : (10 ^ 5 * (finrank O L * (2 * crystallineLoss h b ℓ / Q * m) +
      μ * crystallineLoss h b ℓ) : ℕ) ≤ y)
    (h_open : Topology.IsOpenEmbedding Γ.overGp.toGp)
    (k : KummerChart Γ) (ζ : k.LetterRoot O) {T : ℂ_[ℓ] → Prop} {s : ℂ_[ℓ] → ℤˣ}
    (h_chart : LettersReadThick k (fun g : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ] ↦ g ζ) th ε Q h T s) :
    O.normLength (dualDefect (InClass ⊤ ⊥ U) L) ≤ Γ.overGp.toGp.range.index * y := by sorry

end CrystallineBound
