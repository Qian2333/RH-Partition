import New.Congruences.FirstOrder.RibetLemma
import New.Congruences.FirstOrder.TraceRelations

namespace New.Selmer

section RibetColumns

open Matrix Polynomial Fintype Module Filter ENNReal Finset CoeffRing

open IsDiscreteValuationRing (addVal)

variable {ℓ : ℕ} [ThePrime ℓ] {P : Parameters} {D : Data P}
  {K Y n r : Type} [Fintype n] [DecidableEq n] [Fintype Y] [Fintype r] [DecidableEq r]

lemma eventually_exists_map_eq (H : (intQpBar ℓ)[X]) : ∀ᶠ O : CoeffRing ℓ in atTop,
    ∃ H' : O[X], H'.map (algebraMap O (PadicAlgCl ℓ)) = H.map (intQpBar ℓ).subtype := by sorry

lemma eventually_exists_map_eq_and_eval_one [Finite K] {H : K → (intQpBar ℓ)[X]}
    (hH : ∀ j : K, (H j).eval 1 = 1) :
    ∀ᶠ O : CoeffRing ℓ in atTop, ∃ H' : K → O[X],
      (∀ j : K, (H' j).map (algebraMap O (PadicAlgCl ℓ)) = (H j).map (intQpBar ℓ).subtype) ∧
      ∀ j : K, (H' j).eval 1 = 1 := by sorry

lemma IsTameGeneratorFamily.dvd_eval_cyclotomicInv_sub_one {ν : ℕ} {w : K → FinPlace D.E}
    {τ φ : K → AbsGal D} {O : CoeffRing ℓ} (hw : IsTameGeneratorFamily ν w τ φ)
    {H : O[X]} (hH : H.eval 1 = 1) (e : ℕ) (k : K × Bool) :
    (ℓ ^ ν : ↑O) ∣ H.eval (cyclotomicInv ℓ D.E O (withConjInv φ k) ^ e) - 1 := by sorry

lemma normLength_addVal_pow {O : CoeffRing ℓ} (m : ℕ) :
    O.normLength (addVal O (ℓ ^ m)) = m := by sorry

lemma ellVal_add_le_of_addVal_le {O : CoeffRing ℓ} {t' h k nTest nDetect : ℕ} (ht' : t' ≤ D.t)
    (h_le : h ≤ padicValNat ℓ D.chosenGroupOrder)
    (h_points : (k + nTest) * (D.halfGap * h) ≤ D.halfGap ^ 22 * h)
    (h_detect : nDetect ≤ 2 * (k + nTest))
    {lossT selT tame : ℕ∞} {lossχ odd : Fin t' → ℕ∞} {loc sel ram : ℝ≥0∞}
    (h_loc : O.normLength lossT + ∑ e : Fin t', O.normLength (lossχ e) ≤ loc)
    (h_sel : O.normLength selT ≤ sel) (h_odd : ∀ e : Fin t', odd e ≤ addVal O (oddClassBound D))
    (h_tame : O.normLength tame ≤ 2 * ram + 8 * D.f * padicValNat ℓ D.chosenGroupOrder) {d : ↑O}
    (hd : addVal O d ≤ lossT + selT + (∑ e : Fin t', (lossχ e + odd e) +
      t' * (tame + 2 * nDetect * addVal O (ℓ ^ (D.halfGap * h))) +
      (k + 1) * addVal O (ℓ ^ (D.halfGap * h)))) :
    ellVal d.1 + 2 * padicValNat ℓ D.chosenGroupOrder ≤
      sel + 2 * t' * ram + loc + denominatorError D ℓ := by sorry

lemma eventually_exists_twistedLattice_and_block_lattices [PadicIso ℓ] {t : ℕ}
    {u : Y → GalRep ℓ D.E n} (hu : ∀ x : Y, IsConjSelfDual t (u x))
    {ψ : AbsGal D →* PadicAlgCl ℓ} {𝓧 : Set Y}
    {J : 𝓧 → (D.E →+* ℂ) → Multiset ℤ} {R : 𝓧 → GalRep ℓ D.E r}
    (h_summand : ∀ x : 𝓧, IsMainSummandLike D t (J x) (R x))
    (h_trace : ∀ (x : 𝓧) (g : AbsGal D), (u x g).val.trace =
      ψ g * (R x g).val.trace + ∑ e ∈ range t, cyclotomicInv ℓ D.E (PadicAlgCl ℓ) g ^ e)
    {γ : 𝓧 → AbsGal D} {ζ : 𝓧 → intQpBar ℓ}
    {Good : 𝓧 → ∀ O : CoeffRing ℓ, (AbsGal D →* Matrix r r O) → (AbsGal D →* O) → Prop}
    (h_model : ∀ x : 𝓧, ∀ᶠ O : CoeffRing ℓ in atTop,
      ∃ (R₀ : AbsGal D →* Matrix r r O) (ψ' : AbsGal D →* O) (ζ' : ↑O),
        IsTwistedLattice ψ (R x) (γ x) (ζ x) R₀ ψ' ζ' ∧ Good x O R₀ ψ')
    (ϵ : Sigma (SummandCoordIndex r (t := t)) ≃ n) :
    ∀ᶠ O : CoeffRing ℓ in atTop,
      ∃ (R₀ : 𝓧 → AbsGal D →* Matrix r r O) (ψ' : 𝓧 → AbsGal D →* O) (ζ' : 𝓧 → ↑O)
        (u' : Y → AbsGal D →* Matrix n n O),
        (∀ x : 𝓧,
          IsTwistedLattice ψ (R x) (γ x) (ζ x) (R₀ x) (ψ' x) (ζ' x) ∧ Good x O (R₀ x) (ψ' x)) ∧
        (∀ x : 𝓧, Submodule.span O (.range (twistRep (.id O) (ψ' x) (R₀ x))) = ⊤) ∧
        (∀ x : Y, IsLatticeIn (u x) (u' x)) ∧
        ∀ (x : 𝓧) (g : AbsGal D), u' x g = reindex ϵ ϵ (blockDiagonal' fun i : Option (Fin t) ↦
          summandRep (twistRep (.id O) (ψ' x) (R₀ x)) i g) := by sorry

lemma IsLatticeIn.det_one_sub {O : CoeffRing ℓ} {R : GalRep ℓ D.E n}
    {R₀ : AbsGal D →* Matrix n n O} (hR₀ : IsLatticeIn R R₀) (g : AbsGal D) :
    (1 - (R g).val).det = algebraMap O (PadicAlgCl ℓ)
      ((Finsupp.single g (-1 : ↑O)).linearCombination O fun g' : AbsGal D ↦ R₀ g' - 1).det := by sorry

lemma exists_length_le_loss_add_crystallineSelmerLength {ν : ℕ} {w : K → FinPlace D.E}
    {τ φ : K → AbsGal D} {O : CoeffRing ℓ} (hw : IsTameGeneratorFamily ν w τ φ)
    {t : ℕ} {Q : Finset (FinPlace D.E)} {T : AbsGal D →* Matrix r r O}
    {u : Y → AbsGal D →* Matrix n n O}
    {F : ∀ v : placesDividing D.E ℓ, Filter (decompGroup (AbsGal D) (placeOver v.val))}
    {C : ∀ v : placesDividing D.E ℓ, decompGroup (AbsGal D) (placeOver v.val) → O[X] → Prop}
    {U : placesDividing D.E ℓ → (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Finset ℤ}
    (hu_cl : ∀ (v : placesDividing D.E ℓ) (x : Y), InClass (F v) (C v) (U v) (localLattice (u x) v))
    (hT_cl : ∀ (v : placesDividing D.E ℓ) (i : Option (Fin t)),
      InClass (F v) (C v) (U v) (localLattice (summandRep T i) v))
    (h_sum : ∑ i : Option (Fin t), ∑ v : placesDividing D.E ℓ, O.normLength
      (Lift.dualDefect (InClass (F v) (C v) (U v)) (localLattice (summandRep T i) v).tateDual) ≤
      card r * localDefectBound D ℓ)
    (hu_cont : ∀ x : Y, Continuous (u x))
    (hu_unr : ∀ g ∈ inertiaAbove (placesDividing D.E ℓ ∪ placesAboveM D ∪
      (.conjClosure Q ∪ (Set.range w).conjClosure))ᶜ, ∀ x : Y, u x g = 1)
    (hT_unr : ∀ g ∈ inertiaAbove (placesDividing D.E ℓ ∪ placesAboveM D ∪ .conjClosure Q)ᶜ, T g = 1)
    (γ : AbsGal D) {sel : ℝ≥0∞} (h_selT : O.normLength (crystallineSelmerLength T Q γ) ≤ sel)
    (h_fin : sel ≠ ⊤) :
    ∃ (b₀ : ℕ) (lossT : ℕ∞),
      length O (ribetCocyclesVanishingOn u T (DivisibleQuot O) (.range (withConjInv τ)) γ) ≤ b₀ ∧
      (b₀ : ℕ∞) = lossT + crystallineSelmerLength T Q γ ∧
      O.normLength lossT +
          ∑ e : Fin t, O.normLength (crystallineColength (tateTwist ℓ D.E O e) u ν) ≤
        card r * localDefectBound D ℓ := by sorry

lemma ribet_columns {ν : ℕ} {w : K → FinPlace D.E} {τ φ : K → AbsGal D}
    [PadicIso ℓ] {V : DescentPair D.E r n}
    {c : ∀ i : V.ChosenIndex, (ResField (V.chosenPlace i))[X]} {ϑ : D.Twist}
    (hc : IsLiftSetting V c ϑ)
    {ψ : AbsGal D →* PadicAlgCl ℓ} {Q : Finset (FinPlace D.E)} {ram : ℝ≥0∞}
    (h_twist : IsAuxTwist (badPlaces D ℓ) Q ψ ram)

    [Fintype K] [LinearOrder K] {ty : K →o {e : Fin V.rankDiff // 0 < e.val}} {g₀ : AbsGal D}
    {h : ℕ} (h_le : h ≤ padicValNat ℓ D.chosenGroupOrder)
    (h_tri : IsPrimeTriangle ν w τ φ g₀ V.rankDiff ty (D.halfGap * h) (D.halfGap ^ 22 * h))

    {u : Y → GalRep ℓ D.E n} {J' : (D.E →+* ℂ) → Multiset ℤ}
    (h_type : ∀ x : Y, IsRepOfType V V.rankDiff J'
      (fun i : V.ChosenIndex ↦ scaledTypePoly V c i * (X - 1) ^ V.rankDiff)
      (.conjClosure Q ∪ (Set.range w).conjClosure) (u x))
    (h_quad : ∀ x : Y, ∀ g ∈ inertiaAbove (Set.conjClosure Q),
      ((u x g).val - ψ g • 1) * ((u x g).val - 1) = 0)

    {𝓧 : Set Y} {J : 𝓧 → (D.E →+* ℂ) → Multiset ℤ} {R : 𝓧 → GalRep ℓ D.E r}
    (h_summand : ∀ x : 𝓧, IsMainSummandLike D V.rankDiff (J x) (R x))
    (h_trace : ∀ (x : 𝓧) (g : AbsGal D), (u x g).val.trace =
      ψ g * (R x g).val.trace + ∑ e ∈ range V.rankDiff, cyclotomicInv ℓ D.E (PadicAlgCl ℓ) g ^ e)
    {γ : 𝓧 → AbsGal D} {ζ : 𝓧 → intQpBar ℓ}
    (h_lat : ∀ x : 𝓧, HasTwistedLattice ψ (R x) (γ x) (ζ x))

    {S : Subalgebra (intQpBar ℓ) (Y → MvPolynomial K (PadicAlgCl ℓ))}
    {𝒥 : Submodule S (Y → MvPolynomial K (PadicAlgCl ℓ))} {H : K → (intQpBar ℓ)[X]}
    (h𝒥 : IsTraceIdeal 𝒥 (fun (x : Y) (g : AbsGal D) ↦ (u x g).val) (ℓ ^ ν) τ φ id H)
    (hH : ∀ j : K, (H j).eval 1 = 1)

    (π : 𝓧) {sel : ℝ≥0∞} (h_sel : HasDivisibleSelmerLengthLe ψ (R π) Q (γ π) (ζ π) sel)
    (h_fin : sel ≠ ⊤) :
    ∃ d : PadicAlgCl ℓ,
      IsCommonRibetElement 𝒥 (fun (g : AbsGal D) (x : Y) ↦ (1 - (u x g).val).det) π d ∧
      ellVal d + 2 * padicValNat ℓ D.chosenGroupOrder ≤
        sel + 2 * V.rankDiff * ram + card r * localDefectBound D ℓ + denominatorError D ℓ := by sorry

end RibetColumns

end New.Selmer
