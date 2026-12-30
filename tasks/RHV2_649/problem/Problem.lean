import New.Determinant.Exchange.MatchingPartners

namespace New.Exchange

open RingHom Matrix Pi WeilData SemilocalField Fintype SplitTameChar GeneralLinearGroup

variable {E : Type} [Field E] [CMType E] [WeilData E]
  {n a b : Type} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  {s : n → ℤˣ} {t : a → ℤˣ} {t' : b → ℤˣ} {μ : NumberField.InfinitePlace E → ℤ} (W : Space E n s)
  (V : Space E a t) (V' : Space E b t') (𝔠 : SplitTameChar E μ)

noncomputable abbrev thetaSmall
    (v : (Fock.isVacuum_realVac (ε := realSigns E (homSigns s t))).Model)
    (Ψ : Matrix n a (LocProd 𝔠.ramifiedPlaces) → ℂ) : G E s → ℂ :=
  thetaIntegral W V (rankTwist 𝔠.character n) (upsilonU1 ^ card a)
    (localDatum W V v (fun y : Matrix a n (LocProd 𝔠.ramifiedPlaces) ↦ Ψ yᵀ) 𝔠.readsAt.star)

lemma IsTargetBounded.pairWeil_one_left {W : Space E n s} {V : Space E a t} {f : 𝒮 (W.hom V)}
    (hf : IsTargetBounded W V f) (α β : AutChar E) (k : G E t) :
    IsTargetBounded W V (pairWeil W V α β (1, k) f) := by sorry

lemma thetaIntegral_smul (α β : AutChar E) (c : ℂ) (f : 𝒮 (W.hom V)) (x : G E s) :
    thetaIntegral W V α β (c • f) x = c * thetaIntegral W V α β f x := by sorry

lemma ReadsAt.pairWeil_localDatum_of_mem_supportedOn {F : Type} [SemilocalField F]
    {A : Set (FinPlace E)} {π : 𝔸f E →+* F} (hπ : ReadsAt A π) (α β : AutChar E)
    (v : PairFock E s t) {U : Set (Matrix a n F)} {φ : Matrix a n F → ℂ}
    (hφ : φ ∈ schwartzBruhat U) {g : Gf E n} {h : Gf E a} (hg : g ∈ Gf.supportedOn n A)
    (hh : h ∈ Gf.supportedOn a A) :
    pairWeil W V α β ((1, g), 1, h) (localDatum W V v φ hπ) =
      ((α.spaceChar (card n)).val (detOn A h.val) / (β.spaceChar (card a)).val (detOn A g.val) *
          √(ideleAbs (detOn A g.val)) ^ card a / √(ideleAbs (detOn A h.val)) ^ card n : ℂ) •
        localDatum W V v
        (fun x : Matrix a n F ↦ φ (h⁻¹.val.val.map π * x * g.val.val.map π)) hπ := by sorry

lemma pairWeil_inv_localDatum (hn : 2 ∣ card n) (v : PairFock E s t)
    {Φ : Matrix a n (LocProd 𝔠.ramifiedPlaces) → ℂ} (hΦ : Φ ∈ schwartzBruhat fun x ↦ HasLeftInv xᵀ)
    {k : Gf E a} (hk : k ∈ Gf.supportedOn a 𝔠.ramifiedPlaces) :
    pairWeil W V (rankTwist 𝔠.character⁻¹ n) (rankTwist 𝔠.character⁻¹ n) ((1, 1), 1, k⁻¹)
        (localDatum W V v Φ 𝔠.readsAt) =
      localChar 𝔠.ramifiedPlaces 𝔠.character.baseChange (card n)
        (atPlaces 𝔠.ramifiedPlaces k).val.det •
        localDatum W V v (fun x ↦ Φ ((atPlaces 𝔠.ramifiedPlaces k).val * x)) 𝔠.readsAt := by sorry

lemma thetaLarge_translate_mul (σ : b ⊕ a ≃ n) (hn : 2 ∣ card n) (v : PairFock E s t)
    {Φ : Matrix a n (LocProd 𝔠.ramifiedPlaces) → ℂ} {Ψ : Matrix n b (LocProd 𝔠.ramifiedPlaces) → ℂ}
    (hp : (Φ, Ψ) ∈ sameSectionPairs (localChar 𝔠.ramifiedPlaces 𝔠.character.baseChange (card n)) σ)
    {g : Gf E n} (hg : g ∈ Gf.supportedOn n 𝔠.ramifiedPlaces) (x : G E s) :
    thetaLarge W V 𝔠 v
        (localChar 𝔠.ramifiedPlaces 𝔠.character.baseChange (card n)
          (atPlaces 𝔠.ramifiedPlaces g⁻¹).val.det •
          fun y : Matrix a n (LocProd 𝔠.ramifiedPlaces) ↦
            Φ (y * (atPlaces 𝔠.ramifiedPlaces g⁻¹).val)) (x * (1, g)) =
      thetaLarge W V 𝔠 v Φ x / localChar 𝔠.ramifiedPlaces υ 1 (atPlaces 𝔠.ramifiedPlaces g).val.det
        ^ card b := by sorry

lemma thetaSmall_translate_mul (v' : PairFock E s t')
    {Ψ : Matrix n b (LocProd 𝔠.ramifiedPlaces) → ℂ}
    {g : Gf E n} (hg : g ∈ Gf.supportedOn n 𝔠.ramifiedPlaces)
    (hΨ : (fun y : Matrix n b (LocProd 𝔠.ramifiedPlaces) ↦
      Ψ ((atPlaces 𝔠.ramifiedPlaces g).val * y)) ∈
      schwartzBruhat HasLeftInv) (x : G E s) :
    thetaSmall W V' 𝔠 v' (fun y ↦ Ψ ((atPlaces 𝔠.ramifiedPlaces g).val * y)) (x * (1, g)) =
      thetaSmall W V' 𝔠 v' Ψ x / localChar 𝔠.ramifiedPlaces υ 1
        (atPlaces 𝔠.ramifiedPlaces g).val.det ^ card b := by sorry

lemma thetaLarge_mul_of_mem_stdLevel (v : PairFock E s t)
    {Φ : Matrix a n (LocProd 𝔠.ramifiedPlaces) → ℂ}
    (hΦ : Φ ∈ schwartzBruhat fun x : Matrix a n (LocProd 𝔠.ramifiedPlaces) ↦ HasLeftInv xᵀ)
    {k : Gf E n}
    (hk_int : k ∈ stdLevel E n) (hk_triv : k ∈ Gf.trivialOn n 𝔠.ramifiedPlaces) (x : G E s) :
    thetaLarge W V 𝔠 v Φ (x * (1, k)) = thetaLarge W V 𝔠 v Φ x := by sorry

lemma thetaSmall_mul_of_mem_stdLevel (v' : PairFock E s t')
    {Ψ : Matrix n b (LocProd 𝔠.ramifiedPlaces) → ℂ}
    (hΨ : Ψ ∈ schwartzBruhat HasLeftInv) {k : Gf E n}
    (hk_int : k ∈ stdLevel E n) (hk_triv : k ∈ Gf.trivialOn n 𝔠.ramifiedPlaces) (x : G E s) :
    thetaSmall W V' 𝔠 v' Ψ (x * (1, k)) = thetaSmall W V' 𝔠 v' Ψ x := by sorry

lemma exists_linear_thetaSmall {v' : PairFock E s t'} (hv' : IsSchwartzVector v') :
    ∃ T : (Matrix n b (LocProd 𝔠.ramifiedPlaces) → ℂ) →ₗ[ℂ] G E s → ℂ,
      ∀ Ψ ∈ schwartzBruhat HasLeftInv, T Ψ = thetaSmall W V' 𝔠 v' Ψ := by sorry

lemma exists_linear_thetaLarge (σ : b ⊕ a ≃ n) (hn : 2 ∣ card n) {v : PairFock E s t}
    (hv : IsSchwartzVector v) :
    ∃ T : (Matrix n b (LocProd 𝔠.ramifiedPlaces) → ℂ) →ₗ[ℂ] G E s → ℂ,
      ∀ (Φ : Matrix a n (LocProd 𝔠.ramifiedPlaces) → ℂ)
        (Ψ : Matrix n b (LocProd 𝔠.ramifiedPlaces) → ℂ),
        (Φ, Ψ) ∈ sameSectionPairs (localChar 𝔠.ramifiedPlaces 𝔠.character.baseChange (card n)) σ →
          T Ψ = thetaLarge W V 𝔠 v Φ := by sorry

lemma exists_isEquivariantLift_eq_thetaLarge_sub_smul (σ : b ⊕ a ≃ n) (hn : 2 ∣ card n)
    {v : PairFock E s t}
    {v' : PairFock E s t'} (hv : IsSchwartzVector v) (hv' : IsSchwartzVector v') (c : ℂ) :
    ∃ (M : Submodule ℂ (Matrix n b (LocProd 𝔠.ramifiedPlaces) → ℂ))
      (𝒟 : (Matrix n b (LocProd 𝔠.ramifiedPlaces) → ℂ) →ₗ[ℂ] G E s → ℂ),

      IsEquivariantLift 𝔠 W M 𝒟 ∧

      ∀ {Φ : Matrix a n (LocProd 𝔠.ramifiedPlaces) → ℂ}
        {Ψ : Matrix n b (LocProd 𝔠.ramifiedPlaces) → ℂ},
        IsLocallyConstant Ψ → AreMatched O σ 𝔠.semilocalChar Φ Ψ →
          Ψ ∈ M ∧ 𝒟 Ψ = thetaLarge W V 𝔠 v Φ - c • thetaSmall W V' 𝔠 v' Ψ := by sorry

end New.Exchange
