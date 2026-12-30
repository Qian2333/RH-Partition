import Lib.Shimura.CongruenceRelation.KernelReduction
import Lib.Shimura.IntegralModel.UniversalFamily

namespace New.Variety

open NumberField Matrix IsDedekindDomain HeightOneSpectrum Submodule Nat Set QuadField
  GeneralLinearGroup

section

variable {E n : Type} [Field E] [NumberField E] [Fintype n]

lemma exists_residue_torsion_emb (w : HeightOneSpectrum (𝓞 E)) :
    ∃ ρ : (n → ResField w) →ₗ[𝓞 E] AdelicTorsion E n,

      (⇑ρ).Injective ∧
      ρ.range = Submodule.torsionBySet (𝓞 E) (AdelicTorsion E n) w.asIdeal ∧

      ∀ x : n → ResField w, ∃ v : n → 𝔸f E,
        ρ x = torsionClass v ∧
        ∀ g : Matrix n n (Ô E),
          torsionClass (g.map (fun a : Ô E ↦ a.val) *ᵥ v) = 0 ↔
            x ∈ residueKer (g.map (fun a : Ô E ↦ a.val w)) := by sorry

end

variable {E n : Type} [Field E] [CMBase E] [Fintype n] [DecidableEq n] {D : PEL E} {d₀ : ℕ}
  [HasQuadSubfield d₀ E] {v : n → 𝔸f E} {w : SplitFinPlace E}
  {C : Submodule (ResField w.val) (n → ResField w.val)}

omit [Fintype n] [DecidableEq n] in

lemma smul_torsionClass_eq_zero_iff {a : 𝓞 E} :
    a • torsionClass v = 0 ↔
      ∀ (i : n) (u : HeightOneSpectrum (𝓞 E)), u.intValuation a * Valued.v (v i u) ≤ 1 := by sorry

lemma invHeckeIsogeny_inv_at_eq_basicCosetRep {I : 𝓞 E} (hw : IsSafe I w.val) :
    (invHeckeIsogeny w C)⁻¹.val.map (evalAt w.val) = (basicCosetRep C).val := by sorry

lemma invHeckeIsogeny_inv_mulVec_of_ne {u : FinPlace E} (hu : u ≠ w.val)
    (h_below : u.below (QuadField d₀) ≠ star (w.val.below (QuadField d₀))) (i : n) :
    ((invHeckeIsogeny w C)⁻¹.val *ᵥ v) i u = v i u := by sorry

lemma isScalarFrame_invHeckeIsogeny :
    IsScalarFrame (invHeckeIsogeny w C) (w.val.q ^ Module.finrank (ResField w.val) C : ℕ) := by sorry

lemma torsionClass_inv_mulVec_eq_of_mem_levelTorsion
    (C : Submodule (ResField w.val) (D.Index → ResField w.val)) (v : D.Index → 𝔸f E)
    (hw : IsSafe D.level w) (hv : torsionClass v ∈ D.levelTorsion) :
    torsionClass ((invHeckeIsogeny w C)⁻¹.val *ᵥ v) = torsionClass v := by sorry

lemma mem_torsionBySet_of_pow_smul_eq_zero_of_torsionClass_inv_mulVec_eq_zero
    (C : Submodule (ResField w.val) (D.Index → ResField w.val)) (v : D.Index → 𝔸f E)
    (hβ : D.β = (algebraMap (𝓞 (QuadField d₀)) (𝓞 E)) (betaK d₀)) (hw : IsSafe D.level w) {b : ℤ}
    (h_coprime : IsCoprime (D.β - b) (star D.β - b)) (hb : D.β - b ∈ w.val.asIdeal) (N : ℕ)
    (hN : (D.β - b) ^ N • torsionClass v = 0)
    (h_zero : torsionClass ((invHeckeIsogeny w C)⁻¹.val *ᵥ v) = 0) :
    torsionClass v ∈ torsionBySet (𝓞 E) (AdelicTorsion E D.Index) w.val.asIdeal := by sorry

end New.Variety

section CongruenceStep

open Module Matrix CategoryTheory FiniteField NumberField Over New CartesianMonoidalCategory
  ThetaObject Obj Pic QuadField IsGroupBaseChange Category AddSubgroup AlgebraicGeometry

namespace New.Variety

lemma mul_card_preimage_singleton {G H : Type} [AddCommGroup G] [AddCommGroup H] [Finite G]
    (Φ : G →+ H) (n : ℕ) (a : H) [Decidable (a ∈ Φ.range)] :
    n * Nat.card (Φ ⁻¹' {a}) = if a ∈ Φ.range then n * Nat.card G / Nat.card Φ.range else 0 := by sorry

variable {E k : Type} [Field E] [CMBase E] [Field k] {D : PEL E}

lemma q_pow_smul_torsionClass_eq_zero {d₀ : ℕ} [HasQuadSubfield d₀ E] {w : SplitFinPlace E}
    {C : Submodule (ResField w.val) (D.Index → ResField w.val)} {v : D.Index → 𝔸f E}
    (hv : torsionClass ((invHeckeIsogeny w C)⁻¹.val *ᵥ v) = 0) :
    w.val.q ^ finrank (ResField w.val) C • torsionClass v = 0 := by sorry

lemma pow_smul_conj_pow_smul_eq_zero {d₀ : ℕ} [HasQuadSubfield d₀ E]
    (hβ : D.β = algebraMap (𝓞 (QuadField d₀)) (𝓞 E) (betaK d₀)) {l : ℕ} [CharP k l]
    {ρ : 𝓞 E →+* k} {b : ℤ} (hb : D.β - b ∈ RingHom.ker ρ) {N : Type} [AddCommGroup N]
    [Module (𝓞 E) N] {n : ℕ} {s : N} (hs : l ^ n • s = 0) :
    (D.β - b) ^ n • (star D.β - b) ^ n • s = 0 := by sorry

lemma iterateFrobenius_comp_eq_of_ker_eq {w : FinPlace E} {ρ : 𝓞 E →+* k}
    (h_ker : w.asIdeal = RingHom.ker ρ) {l f r : ℕ} [Fact l.Prime] [CharP k l]
    (h_pow : l ^ f = w.q ^ r) : (iterateFrobenius k l f).comp ρ = ρ := by sorry

variable {Z : Scheme} {τ : Z ⟶ Spec (CommRingCat.of (𝓞 E))} {X : ThetaFamily D Z τ}

lemma comp_nsmul_id_eq_zero_of_torsionPoint {V : ValuationSubring ℂ}
    {y y' : ThetaObject X (Spec (CommRingCat.of V))} (e : y.FullLevelStructure)
    (ψ : y.groupScheme ⟶ y'.groupScheme) [IsIsogeny ψ] {μ : ℕ}
    (h_tor : ∀ s : AdelicTorsion E D.Index, e.torsionPoint s ≫ ψ = 0 → μ • s = 0)
    {T : Over (Spec (CommRingCat.of V))} (a : T ⟶ y.groupScheme) (ha : a ≫ ψ = 0) :
    a ≫ (μ • 𝟙 y.groupScheme) = 0 := by sorry

section HeckeIsogenyTorsion

variable {d₀ : ℕ} [HasQuadSubfield d₀ E] {V : Type} [CommRing V]
  {y y' : ThetaObject X (Spec (CommRingCat.of V))} {e : y.FullLevelStructure}
  {e' : y'.FullLevelStructure} {ψ : y.groupScheme ⟶ y'.groupScheme} {w : SplitFinPlace E}
  {C : Submodule (ResField w.val) (D.Index → ResField w.val)}

lemma torsionPoint_comp_eq_of_mem_levelTorsion
    (hψ : ∀ v : D.Index → 𝔸f E, e.torsionPoint (torsionClass v) ≫ ψ =
      e'.torsionPoint (torsionClass ((invHeckeIsogeny w C)⁻¹.val *ᵥ v)))
    (h_safe : IsSafe D.level w.val) {s : AdelicTorsion E D.Index} (hs : s ∈ D.levelTorsion) :
    e.torsionPoint s ≫ ψ = e'.torsionPoint s := by sorry

lemma nsmul_eq_zero_of_torsionPoint_comp_eq_zero
    (hψ : ∀ v : D.Index → 𝔸f E, e.torsionPoint (torsionClass v) ≫ ψ =
      e'.torsionPoint (torsionClass ((invHeckeIsogeny w C)⁻¹.val *ᵥ v)))
    {s : AdelicTorsion E D.Index} (hs : e.torsionPoint s ≫ ψ = 0) :
    w.val.q ^ finrank (ResField w.val) C • s = 0 := by sorry

lemma mem_torsionBySet_of_pow_smul_eq_zero_of_torsionPoint_comp_eq_zero
    (hψ : ∀ v : D.Index → 𝔸f E, e.torsionPoint (torsionClass v) ≫ ψ =
      e'.torsionPoint (torsionClass ((invHeckeIsogeny w C)⁻¹.val *ᵥ v)))
    (hβ : D.β = algebraMap (𝓞 (QuadField d₀)) (𝓞 E) (betaK d₀)) (h_safe : IsSafe D.level w.val)
    {b : ℤ} (h_cop : IsCoprime (D.β - b) (star D.β - b)) (hb : D.β - b ∈ w.val.asIdeal)
    {s : AdelicTorsion E D.Index} {N : ℕ} (hN : (D.β - b) ^ N • s = 0)
    (hs : e.torsionPoint s ≫ ψ = 0) :
    s ∈ Submodule.torsionBySet (𝓞 E) (AdelicTorsion E D.Index) w.val.asIdeal := by sorry

lemma torsionPoint_comp_of_heckeIsogeny {d₀ : ℕ} [HasQuadSubfield d₀ E] {V : Type} [CommRing V]
    {y y' : ThetaObject X (Spec (CommRingCat.of V))} {e : y.FullLevelStructure}
    {e' : y'.FullLevelStructure} {ψ : y.groupScheme ⟶ y'.groupScheme} {w : SplitFinPlace E}
    {C : Submodule (ResField w.val) (D.Index → ResField w.val)}
    (hψ : ∀ v : D.Index → 𝔸f E, e.torsionPoint (torsionClass v) ≫ ψ =
      e'.torsionPoint (torsionClass ((invHeckeIsogeny w C)⁻¹.val *ᵥ v)))
    (hβ : D.β = algebraMap (𝓞 (QuadField d₀)) (𝓞 E) (betaK d₀)) (h_safe : IsSafe D.level w.val)
    {b : ℤ} (h_cop : IsCoprime (D.β - b) (star D.β - b)) (hb : D.β - b ∈ w.val.asIdeal)
    (s : AdelicTorsion E D.Index) :
    (s ∈ D.levelTorsion → e.torsionPoint s ≫ ψ = e'.torsionPoint s) ∧
    (e.torsionPoint s ≫ ψ = 0 → w.val.q ^ finrank (ResField w.val) C • s = 0) ∧
    (∀ N : ℕ, (D.β - b) ^ N • s = 0 → e.torsionPoint s ≫ ψ = 0 →
      s ∈ Submodule.torsionBySet (𝓞 E) (AdelicTorsion E D.Index) w.val.asIdeal) := by sorry

lemma torsionPoint_comp_eq_zero_iff_mem {d₀ : ℕ} [HasQuadSubfield d₀ E] {V : Type} [CommRing V]
    {y y' : ThetaObject X (Spec (CommRingCat.of V))} {e : y.FullLevelStructure}
    {e' : y'.FullLevelStructure} {ψ : y.groupScheme ⟶ y'.groupScheme} {w : SplitFinPlace E}
    {C : Submodule (ResField w.val) (D.Index → ResField w.val)}
    (hψ : ∀ v : D.Index → 𝔸f E, e.torsionPoint (torsionClass v) ≫ ψ =
      e'.torsionPoint (torsionClass ((invHeckeIsogeny w C)⁻¹.val *ᵥ v)))
    (h_safe : IsSafe D.level w.val) {σ : (D.Index → ResField w.val) →ₗ[𝓞 E] AdelicTorsion E D.Index}
    {rep : (D.Index → ResField w.val) → D.Index → 𝔸f E}
    (hσ_rep : ∀ v : D.Index → ResField w.val, σ v = torsionClass (rep v))
    (hσ_ker : ∀ (v : D.Index → ResField w.val) (g : Matrix D.Index D.Index (Ô E)),
      torsionClass (g.map (fun a : Ô E ↦ a.val) *ᵥ rep v) = 0 ↔
        v ∈ residueKer (g.map (fun a : Ô E ↦ a.val w.val)))
    (v : D.Index → ResField w.val) :
    e.torsionPoint (σ v) ≫ ψ = 0 ↔ v ∈ C := by sorry

end HeckeIsogenyTorsion

section Multiplier

variable [IsAlgClosed k] {x₀ x x' : ThetaObject X (Spec (CommRingCat.of k))} {μ : ℕ}
  {g : x₀.groupScheme ⟶ x.groupScheme} {g' : x₀.groupScheme ⟶ x'.groupScheme}
  [IsIsogeny g] [IsIsogeny g'] [IsLinear g] [IsLinear g']

omit [IsIsogeny g'] in

lemma pairing_smul_eq_of_comp_eq_smul
    (hg : pull g.left x.lineBundle.picClass = μ • x₀.lineBundle.picClass)
    (hg' : pull g'.left x'.lineBundle.picClass = μ • x₀.lineBundle.picClass)
    {j : x.groupScheme ⟶ x'.groupScheme} (c : 𝓞 E) (hj : g ≫ j = c • g')
    ⦃T : Over (Spec (CommRingCat.of k))⦄ (u : T ⟶ x.groupScheme) (v : T ⟶ x₀.groupScheme) :
    x.lineBundle.picClass.pairing (u ≫ (c • 𝟙 x.groupScheme)) (v ≫ g) =
      x'.lineBundle.picClass.pairing (u ≫ j) (v ≫ g') := by sorry

lemma exists_factor_of_conj_pow_smul_factors {l n : ℕ} [Fact l.Prime] [CharP k l] {b : ℤ}
    (h_cop : IsCoprime (D.β - b) (star D.β - b)) (h_rigid : x.HasSpanningCoords)
    (hg : pull g.left x.lineBundle.picClass = μ • x₀.lineBundle.picClass)
    (hg' : pull g'.left x'.lineBundle.picClass = μ • x₀.lineBundle.picClass)
    (h_killed : ∀ (B : Type) [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Algebra k B]
      (u : specOver k B ⟶ x₀.groupScheme), u ≫ g' = 0 → u ≫ (l ^ n • 𝟙 x₀.groupScheme) = 0)
    {ν : x.groupScheme ⟶ x'.groupScheme} (hν : g ≫ ν = (star D.β - b) ^ n • g')
    {ν' : x'.groupScheme ⟶ x.groupScheme} [IsAdditive ν']
    (hν' : g' ≫ ν' = (star D.β - b) ^ n • g) :
    ∃ j : x'.groupScheme ⟶ x.groupScheme, IsAdditive j ∧ g' ≫ j = g := by sorry

omit [IsIsogeny g] in

lemma eq_of_comp_eq_of_pull_picClass_eq (h_rigid : x'.HasSpanningCoords)
    (hg : pull g.left x.lineBundle.picClass = μ • x₀.lineBundle.picClass)
    (hg' : pull g'.left x'.lineBundle.picClass = μ • x₀.lineBundle.picClass)
    (h_base : x'.baseHom = x.baseHom) {j : x'.groupScheme ⟶ x.groupScheme} [IsAdditive j]
    (hj : g' ≫ j = g) (h_level : ∀ s : D.levelTorsion, x'.levelPoints s ≫ j = x.levelPoints s) :
    x' = x ∧ j.left ≫ x.toFamily.left = x'.toFamily.left := by sorry

end Multiplier

section TwistedReduction

variable {V : Type} [CommRing V]

noncomputable def frobeniusTwist (π : V →+* k) (l : ℕ) [Fact l.Prime] [CharP k l] (f : ℕ) :
    Over.map (specMap ((iterateFrobenius k l f).comp π)) ⟶ Over.map (specMap π) where
  app T := homMk (absFrobenius f T) (by
    have h_frob : absFrobenius f T ≫ T.hom = T.hom ≫ specMap (iterateFrobenius k l f) :=
      (absFrobenius_comm ..).trans
        (T.hom ≫= by simpa using! comp_absFrobenius f (.mk (𝟙 _)) (𝟙 _))
    simpa [specMap] using! h_frob =≫ specMap π)
  naturality := by simp [absFrobenius_comm, OverMorphism.ext_iff]

variable {π : V →+* k} {l f : ℕ} [Fact l.Prime] [CharP k l]
  {y y' : ThetaObject X (Spec (CommRingCat.of V))} {x₀ x : ThetaObject X (Spec (CommRingCat.of k))}

open scoped MonoidalCategory in

structure IsTwistedReduction (hx₀ : x₀.IsPullbackAlong (specMap π) y)
    (hx : x.IsPullbackAlong (specMap ((iterateFrobenius k l f).comp π)) y')
    (ψ : y.groupScheme ⟶ y'.groupScheme) (g : x₀.groupScheme ⟶ x.groupScheme) : Prop where

  pointEquiv_comp {T : Over (Spec (CommRingCat.of k))} (u : T ⟶ x₀.groupScheme) :
    hx.isGroupBaseChange.pointEquiv (u ≫ g) =
      (frobeniusTwist π l f).app T ≫ hx₀.isGroupBaseChange.pointEquiv u ≫ ψ

  isLinear : IsLinear g

  pullSection_comp (a : 𝟙_ (Over (Spec (CommRingCat.of V))) ⟶ y.groupScheme) :
    hx₀.isGroupBaseChange.pullSection a ≫ g = hx.isGroupBaseChange.pullSection (a ≫ ψ)

variable {hx₀ : x₀.IsPullbackAlong (specMap π) y}
  {hx : x.IsPullbackAlong (specMap ((iterateFrobenius k l f).comp π)) y'}
  {ψ : y.groupScheme ⟶ y'.groupScheme} {g : x₀.groupScheme ⟶ x.groupScheme}

variable (hx₀ hx ψ) in

lemma exists_isTwistedReduction [IsLinear ψ] :
    ∃ g : x₀.groupScheme ⟶ x.groupScheme, IsTwistedReduction hx₀ hx ψ g := by sorry

lemma IsTwistedReduction.pull_picClass_eq_nsmul (hg : IsTwistedReduction hx₀ hx ψ g) {r : ℕ}
    (hψ : pull ψ.left y'.lineBundle.picClass = r • y.lineBundle.picClass) :
    pull g.left x.lineBundle.picClass = (l ^ f * r) • x₀.lineBundle.picClass := by sorry

lemma IsTwistedReduction.surjective [IsAlgClosed k] (hg : IsTwistedReduction hx₀ hx ψ g)
    (hπ : Function.Surjective π) [Surjective ψ.left] : Surjective g.left := by sorry

lemma IsTwistedReduction.comp_nsmul_id_eq_zero (hg : IsTwistedReduction hx₀ hx ψ g)
    (h_rigid : x₀.HasSpanningCoords) {μ : ℕ}
    (h_cls : pull g.left x.lineBundle.picClass = μ • x₀.lineBundle.picClass)
    (h_ker : ∀ {T : Over (Spec (CommRingCat.of V))} (a : T ⟶ y.groupScheme),
      a ≫ ψ = 0 → a ≫ (μ • 𝟙 y.groupScheme) = 0)
    (B : Type) [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Algebra k B]
    (u : specOver k B ⟶ x₀.groupScheme) (hu : u ≫ g = 0) : u ≫ (μ • 𝟙 x₀.groupScheme) = 0 := by sorry

lemma exists_isTwistedReduction_isIsogeny [IsAlgClosed k] (hπ : Function.Surjective π)
    (hx₀ : x₀.IsPullbackAlong (specMap π) y) (ψ : y.groupScheme ⟶ y'.groupScheme) [IsIsogeny ψ]
    [IsLinear ψ] {r M : ℕ} [NeZero M]
    (hψ_cls : pull ψ.left y'.lineBundle.picClass = r • y.lineBundle.picClass)
    (h_mul : l ^ f * r = M) :
    ∃ (x : ThetaObject X (Spec (CommRingCat.of k)))
      (hx : x.IsPullbackAlong (specMap ((iterateFrobenius k l f).comp π)) y')
      (g : x₀.groupScheme ⟶ x.groupScheme), IsTwistedReduction hx₀ hx ψ g ∧
        pull g.left x.lineBundle.picClass = M • x₀.lineBundle.picClass ∧ IsIsogeny g := by sorry

end TwistedReduction

lemma IsTwistedReduction.exists_comp_eq_smul [IsAlgClosed k] {V : ValuationSubring ℂ}
    {π : V →+* k} {l f f' : ℕ} [Fact l.Prime] [CharP k l]
    {y y₁ y₂ : ThetaObject X (Spec (CommRingCat.of V))}
    {x₀ x₁ x₂ : ThetaObject X (Spec (CommRingCat.of k))} {hx₀ : x₀.IsPullbackAlong (specMap π) y}
    {hx₁ : x₁.IsPullbackAlong (specMap ((iterateFrobenius k l f).comp π)) y₁}
    {hx₂ : x₂.IsPullbackAlong (specMap ((iterateFrobenius k l f').comp π)) y₂}
    {ψ : y.groupScheme ⟶ y₁.groupScheme} {ψ' : y.groupScheme ⟶ y₂.groupScheme}
    {g : x₀.groupScheme ⟶ x₁.groupScheme} {g' : x₀.groupScheme ⟶ x₂.groupScheme}
    [IsIsogeny ψ] [IsIsogeny ψ'] [IsIsogeny g] (hg : IsTwistedReduction hx₀ hx₁ ψ g)
    (hg' : IsTwistedReduction hx₀ hx₂ ψ' g') (e : y.FullLevelStructure) {b : ℤ}
    (hb : D.β - b ∈ RingHom.ker x₀.baseHom) (h_cop : IsCoprime (D.β - b) (star D.β - b))
    {ι ι' : Type} {c : ι → AdelicTorsion E D.Index} {c' : ι' → AdelicTorsion E D.Index}
    (hc_inj : Function.Injective c) (hc'_inj : Function.Injective c')
    (hc_mem : ∀ i : ι, c i ∈
      Submodule.torsionBySet (𝓞 E) (AdelicTorsion E D.Index) (RingHom.ker x₀.baseHom))
    (hc'_mem : ∀ i : ι', c' i ∈
      Submodule.torsionBySet (𝓞 E) (AdelicTorsion E D.Index) (RingHom.ker x₀.baseHom))
    {υ : 𝓞 E} {n : ℕ}
    (h_into : ∀ s : AdelicTorsion E D.Index, e.torsionPoint s ≫ ψ = 0 → υ • s ∈ Set.range c)
    (h_kills : ∀ i : ι', e.torsionPoint (c' i) ≫ ψ' = 0)
    (h_killed : ∀ (B : Type) [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Algebra k B]
      (u : specOver k B ⟶ x₀.groupScheme), u ≫ g = 0 → (D.β - b) ^ n • υ • u = 0)
    (h_count : ∀ a : (Over.map (specMap π)).obj (specOver k k) ⟶ y.groupScheme,
      l ^ f * sectionCount e c a = l ^ f' * sectionCount e c' a) :
    ∃ ν : x₁.groupScheme ⟶ x₂.groupScheme, IsAdditive ν ∧ g ≫ ν = υ • g' := by sorry

lemma IsTwistedReduction.eq_of_conj_pow_smul_factors [IsAlgClosed k] {V : ValuationSubring ℂ}
    {π : V →+* k} {l f₁ f₂ n : ℕ} [Fact l.Prime] [CharP k l]
    {y y₁ y₂ : ThetaObject X (Spec (CommRingCat.of V))}
    {x₀ x₁ x₂ : ThetaObject X (Spec (CommRingCat.of k))} {hx₀ : x₀.IsPullbackAlong (specMap π) y}
    {hx₁ : x₁.IsPullbackAlong (specMap ((iterateFrobenius k l f₁).comp π)) y₁}
    {hx₂ : x₂.IsPullbackAlong (specMap ((iterateFrobenius k l f₂).comp π)) y₂}
    {ψ₁ : y.groupScheme ⟶ y₁.groupScheme} {ψ₂ : y.groupScheme ⟶ y₂.groupScheme}
    {g₁ : x₀.groupScheme ⟶ x₁.groupScheme} {g₂ : x₀.groupScheme ⟶ x₂.groupScheme}
    [IsIsogeny g₁] [IsIsogeny g₂] [IsLinear g₁] [IsLinear g₂]
    (hg₁ : IsTwistedReduction hx₀ hx₁ ψ₁ g₁) (hg₂ : IsTwistedReduction hx₀ hx₂ ψ₂ g₂)
    (e : y.FullLevelStructure) (e₁ : y₁.FullLevelStructure) (e₂ : y₂.FullLevelStructure)
    (h_level₁ : ∀ s ∈ D.levelTorsion, e.torsionPoint s ≫ ψ₁ = e₁.torsionPoint s)
    (h_level₂ : ∀ s ∈ D.levelTorsion, e.torsionPoint s ≫ ψ₂ = e₂.torsionPoint s)
    (h_rigid₁ : x₁.HasSpanningCoords) (h_rigid₂ : x₂.HasSpanningCoords)
    (hg₁_cls : pull g₁.left x₁.lineBundle.picClass = l ^ n • x₀.lineBundle.picClass)
    (hg₂_cls : pull g₂.left x₂.lineBundle.picClass = l ^ n • x₀.lineBundle.picClass)
    (h_killed₂ : ∀ (B : Type) [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Algebra k B]
      (u : specOver k B ⟶ x₀.groupScheme), u ≫ g₂ = 0 → u ≫ (l ^ n • 𝟙 x₀.groupScheme) = 0)
    (h_base : x₂.baseHom = x₁.baseHom) {b : ℤ} (h_cop : IsCoprime (D.β - b) (star D.β - b))
    {ν : x₁.groupScheme ⟶ x₂.groupScheme} (hν : g₁ ≫ ν = (star D.β - b) ^ n • g₂)
    {ν' : x₂.groupScheme ⟶ x₁.groupScheme} [IsAdditive ν']
    (hν' : g₂ ≫ ν' = (star D.β - b) ^ n • g₁) :
    ∃ j : x₂.groupScheme ⟶ x₁.groupScheme,
      g₂ ≫ j = g₁ ∧ x₂ = x₁ ∧ j.left ≫ x₁.toFamily.left = x₂.toFamily.left := by sorry

lemma exists_apply_eq_conj_pow_smul_of_comp_eq_zero {d₀ : ℕ} [HasQuadSubfield d₀ E]
    (hβ : D.β = algebraMap (𝓞 (QuadField d₀)) (𝓞 E) (betaK d₀)) {l : ℕ} [CharP k l]
    {ρ : 𝓞 E →+* k} {b : ℤ} (hb : D.β - b ∈ RingHom.ker ρ) {V : Type} [CommRing V]
    {y y' : ThetaObject X (Spec (CommRingCat.of V))} {e : y.FullLevelStructure}
    {ψ : y.groupScheme ⟶ y'.groupScheme} [IsLinear ψ] {w : SplitFinPlace E}
    {C : Submodule (ResField w.val) (D.Index → ResField w.val)}
    {σ : (D.Index → ResField w.val) →ₗ[𝓞 E] AdelicTorsion E D.Index} {M : ℕ}
    (h_range : ∀ (s : AdelicTorsion E D.Index) (N : ℕ), (D.β - b) ^ N • s = 0 →
      e.torsionPoint s ≫ ψ = 0 → s ∈ σ.range)
    (h_tor_killed : ∀ s : AdelicTorsion E D.Index, e.torsionPoint s ≫ ψ = 0 → l ^ M • s = 0)
    (h_ker_res : ∀ v : D.Index → ResField w.val, e.torsionPoint (σ v) ≫ ψ = 0 ↔ v ∈ C)
    (s : AdelicTorsion E D.Index) (hs : e.torsionPoint s ≫ ψ = 0) :
    ∃ v : C, σ v = (star D.β - b) ^ M • s := by sorry

lemma _root_.New.PEL.IsGoodAt.exists_coprime {w : Ideal (𝓞 E)} (h_good : D.IsGoodAt w) :
    ∃ b : ℤ, D.β - b ∈ w ∧ IsCoprime (D.β - b) (star D.β - b) := by sorry

private lemma pow_mul_sectionCount_eq_of_sup_span_eq {V : ValuationSubring ℂ} {π : V →+* k}
    {y : ThetaObject X (Spec (CommRingCat.of V))} (e : y.FullLevelStructure) {w : SplitFinPlace E}
    (σ : (D.Index → ResField w.val) →ₗ[𝓞 E] AdelicTorsion E D.Index) {t : D.Index → ResField w.val}
    (ht_red : toUnit ((Over.map (specMap π)).obj (specOver k k)) ≫ e.torsionPoint (σ t) = 0)
    {l : ℕ} {m : Submodule (ResField w.val) (D.Index → ResField w.val) → ℕ}
    (h_split : ∀ B : Submodule (ResField w.val) (D.Index → ResField w.val),
      l ^ m B * w.val.q ^ finrank (ResField w.val) B = l ^ m ⊥)
    {A A' : Submodule (ResField w.val) (D.Index → ResField w.val)}
    (h_sup : A' ⊔ (ResField w.val ∙ t) = A ⊔ (ResField w.val ∙ t))
    (a : (Over.map (specMap π)).obj (specOver k k) ⟶ y.groupScheme) :
    l ^ m A * sectionCount e (fun v : A ↦ σ v) a =
      l ^ m A' * sectionCount e (fun v : A' ↦ σ v) a := by sorry

private lemma exists_comp_eq_and_eq_of_sectionCount_eq [IsAlgClosed k] {d₀ : ℕ}
    [HasQuadSubfield d₀ E] (hβ : D.β = algebraMap (𝓞 (QuadField d₀)) (𝓞 E) (betaK d₀))
    {w : SplitFinPlace E} {V : ValuationSubring ℂ} {π : V →+* k} {l : ℕ} [Fact l.Prime] [CharP k l]
    {y : ThetaObject X (Spec (CommRingCat.of V))} (e : y.FullLevelStructure)
    {x₀ : ThetaObject X (Spec (CommRingCat.of k))} {hx₀ : x₀.IsPullbackAlong (specMap π) y}
    (h_rigid₀ : x₀.HasSpanningCoords) {b : ℤ} (hb : D.β - b ∈ RingHom.ker x₀.baseHom)
    (h_cop : IsCoprime (D.β - b) (star D.β - b))
    {σ : (D.Index → ResField w.val) →ₗ[𝓞 E] AdelicTorsion E D.Index}
    (hσ_inj : Function.Injective σ)
    (hσ_range : σ.range =
      Submodule.torsionBySet (𝓞 E) (AdelicTorsion E D.Index) (RingHom.ker x₀.baseHom))
    {m : Submodule (ResField w.val) (D.Index → ResField w.val) → ℕ} {M : ℕ}
    {y' : Submodule (ResField w.val) (D.Index → ResField w.val) →
      ThetaObject X (Spec (CommRingCat.of V))}
    (e' : ∀ B : Submodule (ResField w.val) (D.Index → ResField w.val), (y' B).FullLevelStructure)
    {ψ : ∀ B : Submodule (ResField w.val) (D.Index → ResField w.val),
      y.groupScheme ⟶ (y' B).groupScheme}
    [∀ B : Submodule (ResField w.val) (D.Index → ResField w.val), IsIsogeny (ψ B)]
    [∀ B : Submodule (ResField w.val) (D.Index → ResField w.val), IsLinear (ψ B)]
    (h_level : ∀ B : Submodule (ResField w.val) (D.Index → ResField w.val), ∀ s ∈ D.levelTorsion,
      e.torsionPoint s ≫ ψ B = (e' B).torsionPoint s)
    (h_tor_killed : ∀ (B : Submodule (ResField w.val) (D.Index → ResField w.val))
      (s : AdelicTorsion E D.Index), e.torsionPoint s ≫ ψ B = 0 → l ^ M • s = 0)
    (h_place : ∀ (B : Submodule (ResField w.val) (D.Index → ResField w.val))
      (s : AdelicTorsion E D.Index) (N : ℕ),
      (D.β - b) ^ N • s = 0 → e.torsionPoint s ≫ ψ B = 0 → s ∈ σ.range)
    (h_ker_res : ∀ (B : Submodule (ResField w.val) (D.Index → ResField w.val))
      (v : D.Index → ResField w.val),
      e.torsionPoint (σ v) ≫ ψ B = 0 ↔ v ∈ B)
    {x : Submodule (ResField w.val) (D.Index → ResField w.val) →
      ThetaObject X (Spec (CommRingCat.of k))}
    {hx : ∀ B : Submodule (ResField w.val) (D.Index → ResField w.val),
      (x B).IsPullbackAlong (specMap ((iterateFrobenius k l (m B)).comp π)) (y' B)}
    {g : ∀ B : Submodule (ResField w.val) (D.Index → ResField w.val),
      x₀.groupScheme ⟶ (x B).groupScheme}
    [∀ B : Submodule (ResField w.val) (D.Index → ResField w.val), IsIsogeny (g B)]
    [∀ B : Submodule (ResField w.val) (D.Index → ResField w.val), IsLinear (g B)]
    (hg : ∀ B : Submodule (ResField w.val) (D.Index → ResField w.val),
      IsTwistedReduction hx₀ (hx B) (ψ B) (g B))
    (hg_cls : ∀ B : Submodule (ResField w.val) (D.Index → ResField w.val),
      pull (g B).left (x B).lineBundle.picClass = l ^ M • x₀.lineBundle.picClass)
    (h_rigid : ∀ B : Submodule (ResField w.val) (D.Index → ResField w.val), (x B).HasSpanningCoords)
    (h_baseHom : ∀ B : Submodule (ResField w.val) (D.Index → ResField w.val),
      (x B).baseHom = x₀.baseHom)
    {A A' : Submodule (ResField w.val) (D.Index → ResField w.val)}
    (h_count : ∀ a : (Over.map (specMap π)).obj (specOver k k) ⟶ y.groupScheme,
      l ^ m A * sectionCount e (fun v : A ↦ σ v) a =
        l ^ m A' * sectionCount e (fun v : A' ↦ σ v) a) :
    ∃ j : (x A').groupScheme ⟶ (x A).groupScheme,
      g A' ≫ j = g A ∧ x A' = x A ∧ j.left ≫ (x A).toFamily.left = (x A').toFamily.left := by sorry

end New.Variety

lemma New.Variety.UniversalFamily.exists_ne_bot_factorsThrough_sup {E k : Type} {d d₀ : ℕ} [Field E]
  [CMBase E]
    {D : PEL E} {R : Subalgebra (𝓞 E) E} [HasQuadSubfield d₀ E] (U : UniversalFamily D R)
    (hβ : D.β = algebraMap (𝓞 (QuadField d₀)) (𝓞 E) (betaK d₀))

    {V : ValuationSubring ℂ} {z : ModuliPoint E D.Index d}
    {s : Spec (CommRingCat.of V) ⟶ (U.family.fibrePower (NonzeroTorsion 1 D.Index ⊕ Fin d)).left}
    (h_point : U.family.IsPointOf 1 z s)

    {w : SplitFinPlace E} [Field k] [IsAlgClosed k] {π : V →+* k} (hπ : Function.Surjective π)
    {x₀ : ThetaObject U.family (Spec (CommRingCat.of k))}
    (hx₀ : x₀.IsPullbackAlong (specMap π)
      (s ≫ (U.family.fibrePower (NonzeroTorsion 1 D.Index ⊕ Fin d)).hom))

    (h_ker : w.val.asIdeal = RingHom.ker x₀.baseHom) (h_good : D.IsGoodAt w.val.asIdeal)
    (h_safe : IsSafe D.level w.val)

    {l : ℕ} [Fact l.Prime] [CharP k l]
    {m : Submodule (ResField w.val) (D.Index → ResField w.val) → ℕ}
    {α : Submodule (ResField w.val) (D.Index → ResField w.val) →
      (Spec (CommRingCat.of V) ⟶ (U.family.fibrePower (NonzeroTorsion 1 D.Index ⊕ Fin d)).left)}
    (h_exp : ∀ A : Submodule (ResField w.val) (D.Index → ResField w.val),
      l ^ m A = w.val.q ^ (D.rank - finrank (ResField w.val) A))
    (h_nbr : ∀ A : Submodule (ResField w.val) (D.Index → ResField w.val),
      U.family.IsPointOf 1 (z.act ⟨invHeckeIsogeny w A, invHeckeIsogeny_mem_GUPlus w A⟩) (α A)) :
    ∃ W : Submodule (ResField w.val) (D.Index → ResField w.val), W ≠ ⊥ ∧
      Function.FactorsThrough
        (fun A : Submodule (ResField w.val) (D.Index → ResField w.val) ↦
          specMap ((iterateFrobenius k l (m A)).comp π) ≫ α A)
        (fun A : Submodule (ResField w.val) (D.Index → ResField w.val) ↦ A ⊔ W) := by sorry

end CongruenceStep
