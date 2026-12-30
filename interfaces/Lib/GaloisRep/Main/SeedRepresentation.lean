import Lib.ClassField.Avatar.HeckeBaseChange
import Lib.GaloisRep.KillingPolynomials
import Lib.GaloisRep.Main.CuspidalTypes
import Lib.Shimura.Eigenspace
import Lib.Shimura.IntegralModel.PELDataExistence
import Lib.Shimura.IntegralModel.TowerExistence
import Lib.Shimura.ThetaModuli.UniversalFamily
import Lib.Shimura.Transfer.WeightOccurs

open NumberField Matrix New Variety Period IsLocalization RingHom Subgroup Gf

private lemma New.GaloisRep.invTransposeGL_ofSplitPlace_eq_conjAtSplit {E : Type} [Field E]
    [CMBase E] {n : Type} [Fintype n] [DecidableEq n] {w : SplitFinPlace E}
    (g : GL n (LocField (w : FinPlace E))) :
    invTransposeGL (ofSplitPlace w.prop g).val = conjAtSplit w g := by sorry

private lemma New.GaloisRep.exists_forall_mk_eq_mk_mul_conjAtSplit {E : Type} [Field E] [CMBase E]
    {n : Type} [Fintype n] [DecidableEq n] [Nonempty n] {𝔑 : 𝓞 E} {y₀ : GL n E} {u₀ : Gf E n}
    {x : GL n (𝔸f E)}
    (h_coset : (⟦toFinGL y₀ * invTransposeGL u₀.val⟧ : GL n (𝔸f E) ⧸ levelGU n 𝔑) = ⟦x⟧)
    {w : SplitFinPlace E} (hw : 𝔑 ∉ (star w.val).asIdeal) :
    ∃ c : GL n (LocField (w : FinPlace E)),
      ∀ (y : GL n E) (g : GL n (LocField (w : FinPlace E))),
        (⟦toFinGL (y * y₀) * invTransposeGL (u₀ * ofSplitPlace w.prop (c * g)).val⟧ :
            GL n (𝔸f E) ⧸ levelGU n 𝔑) =
          ⟦toFinGL y * (x * conjAtSplit w g)⟧ := by sorry

lemma New.GaloisRep.exists_frame_extension {E : Type} [Field E] [CMBase E] {n W : Type} [Fintype n]
    [DecidableEq n] [Nonempty n] [AddCommGroup W] [Module ℂ W] (ξ : Representation ℂ (GL n E) W)
    {f : Gf E n → W} {𝔑 : 𝓞 E}
    (h_rat : ∀ y ∈ U (1 : Matrix n n E), ∃ c : Gf E n,
      (∀ u : Gf E n, f (c * u) = ξ y (f u)) ∧ invTransposeGL c.val = toFinGL y)
    (h_level : ∀ u : Gf E n, invTransposeGL u.val ∈ levelGU n 𝔑 → u ∈ rightStabilizer f) :
    ∃ φ : GL n (𝔸f E) → W,
      (∀ g : Gf E n, φ (invTransposeGL g.val) = f g) ∧
      (∀ x : GL n (𝔸f E), ∀ k ∈ levelGU n 𝔑, φ (x * k) = φ x) ∧
      (∀ x : GL n (𝔸f E), ¬IsSignedFrame x 1 → φ x = 0) ∧
      ∀ w : SplitFinPlace E, 𝔑 ∉ (star w.val).asIdeal → ∀ x : GL n (𝔸f E),
        ∃ L : (Gf E n → W) →ₗ[ℂ] W, ∀ (y : GL n E) (g : GL n (LocField (w : FinPlace E))),
        φ (toFinGL y * (x * conjAtSplit w g)) =
          ξ y (L (rightRegular ℂ (Gf E n) W (ofSplitPlace w.2 g) f)) := by sorry

lemma New.GaloisRep.exists_central_eigenform {E : Type} [Field E] [CMBase E] {d : ℕ}
    [HasQuadSubfield d E] {n W : Type} [Fintype n] [DecidableEq n] [Nonempty n] [AddCommGroup W]
    [Module ℂ W] [Module.Finite ℂ W] (ξ : Representation ℂ (GL n E) W) {f : Gf E n → W} (hf : f ≠ 0)
    {𝔑 : 𝓞 E} (h_neat : IsNeat n 𝔑) (w₀ : SplitFinPlace E) (hw₀ : 𝔑 ∉ (star w₀.val).asIdeal)
    (h_rat : ∀ y ∈ U (1 : Matrix n n E), ∃ c : Gf E n,
      (∀ u : Gf E n, f (c * u) = ξ y (f u)) ∧ invTransposeGL c.val = toFinGL y)
    (h_level : ∀ u : Gf E n, invTransposeGL u.val ∈ levelGU n 𝔑 → u ∈ rightStabilizer f) :
    ∃ ψ ∈ Variety.definiteForms 𝔑 ξ,
      ψ ≠ 0 ∧
      (∃ ω : (𝔸f (QuadField d))ˣ →* ℂ, ∀ x : (𝔸f (QuadField d))ˣ,
        rightRegular ℂ (GL n (𝔸f E)) W (centralScalar x) ψ = ω x • ψ) ∧
      ∀ w : SplitFinPlace E, 𝔑 ∉ (star w.val).asIdeal → ∃ L : (Gf E n → W) →ₗ[ℂ] GL n (𝔸f E) → W,
        ∀ g : GL n (LocField (w : FinPlace E)),
        rightRegular ℂ (GL n (𝔸f E)) W (conjAtSplit w g) ψ =
          L (rightRegular ℂ (Gf E n) W (ofSplitPlace w.2 g) f) := by sorry

lemma New.GaloisRep.isSplitPrimeToDisc_below_of_prime_norm {E : Type} [Field E] [NumberField E]
    {d : ℕ}
    [HasQuadSubfield d E] {w : FinPlace E} (hq_prime : w.q.Prime) (hd_notMem : ↑d ∉ w.asIdeal) :
    IsSplitPrimeToDisc (w.below (QuadField d)) := by sorry

private lemma New.GaloisRep.card_eq_and_eventually_charpoly_eq_of_hasNoSmallRelations {ℓ : ℕ}
    {E : Type} {a b : ℕ} [ThePrime ℓ] [PadicIso ℓ] [Field E] [CMType E] [EmbeddedNumberField E]
    [NeZero a] (κ : Weight E) {P : FinPlace E → Polynomial (PadicAlgCl ℓ)} (r : GalRep ℓ E (Fin b))
    (hr : Continuous r)
    (h_diag : ∀ v : Fin b → PadicAlgCl ℓ,
      diagonal v ∈ Submodule.span (PadicAlgCl ℓ) (Set.range fun g : Gal(Ω/E) ↦ (r g).val))
    (h_kill : ∀ᶠ y : FrobeniusDatum E in mostFrobenii E,
      (P y.place).aeval (r y.frob).val = 0 ∧ (P y.place).IsMonicOfDegree a)
    {ε : Ω →+* PadicAlgCl ℓ} {e : Fin a → ℤ} (he_free : HasNoSmallRelations e)
    (he_jumps : ∀ i : Fin a, e i ∈ jumps κ a (RingHom.comp ιℓ.symm (ε.comp (algebraMap E Ω))))
    (h_good : IsGoodAt r ((intQpBar ℓ).comap ε))
    (h_jump : JumpsRelAt r ((intQpBar ℓ).comap ε) OccursIn (jumps κ a)) :
    Fintype.card (Fin b) = a ∧
      ∀ᶠ y : FrobeniusDatum E in mostFrobenii E, (r y.frob).val.charpoly = P y.place := by sorry

lemma New.GaloisRep.exists_galRep_charpoly_eq_of_forall_embedding {ℓ : ℕ} {E : Type} {a : ℕ}
    [ThePrime ℓ] [PadicIso ℓ] [Field E] [CMType E] [EmbeddedNumberField E] [NeZero a] (κ : Weight E)
    {P : FinPlace E → Polynomial (PadicAlgCl ℓ)}
    (h_monic : ∀ᶠ y : FrobeniusDatum E in mostFrobenii E,
      ↑ℓ ∉ y.place.asIdeal ∧ (P y.place).IsMonicOfDegree a)
    {ε : Ω →+* PadicAlgCl ℓ} {e : Fin a → ℤ} (he_free : HasNoSmallRelations e)
    (he_jumps : ∀ i : Fin a, e i ∈ jumps κ a (RingHom.comp ιℓ.symm (ε.comp (algebraMap E Ω))))
    {F : Filter (FinPlace E)} (hF : pure (placeOfEmb (ε.comp (algebraMap E Ω))) ≤ F)
    (h_one : ∀ τ₀ : E →+* ℂ, ∃ ρ : PadicRep Gal(Ω/E) ℓ,
      Continuous ρ.rep ∧
      ∀ᶠ w : FinPlace E in (mostFrobenii E).map (fun y : FrobeniusDatum E ↦ y.place) ⊔ F,
        IsSphericalAbove ρ.rep OccursIn (Set.indicator {τ₀} (jumps κ a)) w (P w)) :
    ∃ r : GalRep ℓ E (Fin a),
      Continuous r ∧
      (∀ᶠ y : FrobeniusDatum E in mostFrobenii E, (r y.frob).val.charpoly = P y.place) ∧
      ∀ᶠ w : FinPlace E in F, IsSphericalAbove r Eq (jumps κ a) w (P w) := by sorry

lemma New.GaloisRep.disjoint_iInf_primeCompl_iff {E : Type} [Field E] [NumberField E] [IsCMField E]
    (G : FinPlace E → Prop) (w : FinPlace E) :
    Disjoint (⨅ (u : FinPlace E) (_ : G u), u.asIdeal.primeCompl : Submonoid (𝓞 E)).carrier
        w.asIdeal ↔ G w := by sorry

lemma New.GaloisRep.centralChar_mem_algHeckeChars_and_charUnramifiedAt {E : Type} [Field E]
    [CMBase E]
    [EmbeddedNumberField E] {d : ℕ} [HasQuadSubfield d E] {n W : Type} [Fintype n] [DecidableEq n]
    [Nonempty n] [AddCommGroup W] [Module ℂ W] {ξ : Representation ℂ (GL n E) W} {𝔑 : 𝓞 E}
    (h𝔑 : 𝔑 ≠ 0) {ψ : GL n (𝔸f E) → W} (hψ_mem : ψ ∈ Variety.definiteForms 𝔑 ξ) (hψ_ne : ψ ≠ 0)
    {ω : (𝔸f (QuadField d))ˣ →* ℂ}
    (hψ_cen : ∀ x : (𝔸f (QuadField d))ˣ,
      rightRegular ℂ (GL n (𝔸f E)) W (centralScalar x) ψ = ω x • ψ)
    {A : (QuadField d →+* ℂ) → ℤ}
    (hξ_centre : ∀ x : (QuadField d)ˣ,
      ξ (GeneralLinearGroup.scalar n (star (x.map (algebraMap (QuadField d) E)))) =
        (∏ s : QuadField d →+* ℂ, s x ^ (-A s)) • 1) :
    ∃ hω : (ω.toHomUnits, Multiplicative.ofAdd A) ∈ algHeckeChars (QuadField d), ∀ w : FinPlace E,
      IsSafe 𝔑 w →
      New.CharUnramifiedAt (AlgHeckeChar.baseChange (E := E)
        ⟨(ω.toHomUnits, Multiplicative.ofAdd A), hω⟩).val.1 w := by sorry

open Classical in

private noncomputable def New.GaloisRep.levelPlaces {E : Type} [Field E] [NumberField E]
    [IsCMField E] (d : ℕ) [HasQuadSubfield d E] (S : Finset (FinPlace E)) (w₀ w₁ w' : FinPlace E) :
    Finset (FinPlace E) :=
  insert w₁ {u ∈ S ∪ S.image star |
    star (u.below (QuadField d)) ∉ [w₀.below (QuadField d), w'.below (QuadField d)]}

open Classical in

private lemma New.GaloisRep.mem_or_star_mem_insert_filter_of_isSplitPrimeToDisc {ℓ : ℕ} {E : Type}
    {d : ℕ} [ThePrime ℓ] [PadicIso ℓ] [Field E] [CMType E] [EmbeddedNumberField E]
    [HasQuadSubfield d E] {S : Finset (FinPlace E)} {w₀ w₁ v w' : FinPlace E}
    (hw₀_split : IsSplitPrimeToDisc (w₀.below (QuadField d)))
    (hw' : IsSplitPrimeToDisc (w'.below (QuadField d)) ∧
      (↑ℓ ∈ w'.asIdeal → w'.below (QuadField d) = w₀.below (QuadField d)))
    (hv : v ∉ S ∧ star v ∉ S ∧ v.below (QuadField d) = w₀.below (QuadField d))
    {ε : Ω →+* PadicAlgCl ℓ} (hε : placeOfEmb (ε.comp (algebraMap E Ω)) = v) :
    ∀ w ∈ insert w₁ S,
      w ∈ insert w₁ {u ∈ S ∪ S.image star |
          star (u.below (QuadField d)) ∉ [w₀.below (QuadField d), w'.below (QuadField d)]} ∨
        star w ∈ insert w₁ {u ∈ S ∪ S.image star |
          star (u.below (QuadField d)) ∉ [w₀.below (QuadField d), w'.below (QuadField d)]} := by sorry

private lemma New.GaloisRep.exists_apply_mul_eq_of_mem_unitary {E : Type} [Field E] [CMType E]
    {a : ℕ} {κ : Weight E} {f : Gf E (Fin a) → WeylIndex (Fin a) κ.1 → ℂ}
    (hf : f ∈ (stdSpace E (Fin a)).forms κ)
    {ξ : Representation ℂ (GL (Fin a) E) (WeylIndex (Fin a) κ.1 → ℂ)}
    (hξ : ∀ y : U (1 : Matrix (Fin a) (Fin a) E),
      (stdSpace E (Fin a)).weightRep κ.1 κ.2 (entryConj y) = ξ y.val)
    (y : GL (Fin a) E) (hy : y ∈ U (1 : Matrix (Fin a) (Fin a) E)) :
    ∃ c : Gf E (Fin a),
      (∀ u : Gf E (Fin a), f (c * u) = ξ y (f u)) ∧ invTransposeGL c.val = toFinGL y := by sorry

private lemma New.GaloisRep.comp_algebraMap_eq_of_isSafe {ℓ : ℕ} {E : Type} {d : ℕ} [ThePrime ℓ]
    [PadicIso ℓ] [Field E] [CMType E] [EmbeddedNumberField E] [HasQuadSubfield d E]
    [HasPrimitiveRoot5040 E] {𝔑 : 𝓞 E} {w w₀ v : FinPlace E} (hw : IsSafe 𝔑 w)
    (h𝔑_w₀ : 𝔑 ∈ w₀.asIdeal)
    (hv_below : v.below (QuadField d) = w₀.below (QuadField d)) {ε : Ω →+* PadicAlgCl ℓ}
    (hε : placeOfEmb (ε.comp (algebraMap E Ω)) = v) {s : E →+* ℂ} (hs : inducedPrime s = w) :
    s.comp (algebraMap (QuadField d) E) =
      (ιℓ.symm.toRingHom.comp (ε.comp (algebraMap E Ω))).comp (algebraMap (QuadField d) E) := by sorry

open Classical in

private lemma New.GaloisRep.exists_padicRep_of_pel {ℓ : ℕ} {E : Type} {d : ℕ}
    [ThePrime ℓ] [PadicIso ℓ] [Field E] [CMBase E] [EmbeddedNumberField E] [HasQuadSubfield d E]
    [HasPrimitiveRoot5040 E] {D : PEL E} [NeZero D.rank] (h_neat : IsNeat (Fin D.rank) D.level)
    (hD_β : D.β = algebraMap (𝓞 (QuadField d)) (𝓞 E) (QuadField.betaK d))
    (hD_good : ∀ w : FinPlace E, IsSafe D.level w → D.IsGoodAt w.asIdeal) {v : FinPlace E}
    (hv_safe : IsSafe D.level v) (ν : ℕ) (θ : SafePlace D.level → ℕ → ℂ) (J : Multiset ℤ)
    (hJ_nonneg : ∀ u ∈ J, 0 ≤ u)
    (hJ_occurs : ∀ h : ℕ, (h : ℤ) ∈ J → OccursInWeight D.rank ν.succ θ h) :
    ∃ ρ : PadicRep Gal(Ω/E) ℓ,
      Continuous ρ.rep ∧
      ∀ w : SafePlace D.level,
        IsSphericalAbove ρ.rep OccursIn
          (fun τ : E →+* ℂ ↦ if algebraMap E ℂ = τ then J else 0) w.val.val
          (heckePoly w.val.val.q D.rank fun j : ℕ ↦ ιℓ (θ w j)) := by sorry

open Classical in

private lemma New.GaloisRep.isSafe_and_mem_of_mem_iff {ℓ : ℕ} {E : Type} {d : ℕ}
    [ThePrime ℓ] [PadicIso ℓ] [Field E] [CMType E] [EmbeddedNumberField E] [HasQuadSubfield d E]
    [HasPrimitiveRoot5040 E] {S : Finset (FinPlace E)} {w₀ w₁ v w' : FinPlace E} {N : ℕ+} {𝔑 : 𝓞 E}
    (h𝔑_mem : ∀ w : FinPlace E,
      𝔑 ∈ w.asIdeal ↔ ((N : ℕ) : 𝓞 E) ∈ w.asIdeal ∨ w ∈ levelPlaces d S w₀ w₁ w')
    (hN : ∀ w ∈ ({w₀, w'} : Finset (FinPlace E)), ((N : ℕ) : 𝓞 E) ∉ w.asIdeal) (hS : w₀ ∈ S)
    (hw₀_split : IsSplitPrimeToDisc (w₀.below (QuadField d)))
    (hv : v ∉ S ∧ star v ∉ S ∧ v.below (QuadField d) = w₀.below (QuadField d))
    (hw' : IsSplitPrimeToDisc (w'.below (QuadField d)) ∧
      (↑ℓ ∈ w'.asIdeal → w'.below (QuadField d) = w₀.below (QuadField d)))
    (hw₁ : w₁.IsSplit)
    (hw₁_far : w₁.below (QuadField d) ∉ (insert w' S).image (FinPlace.below (QuadField d)) ∧
      star (w₁.below (QuadField d)) ∉ (insert w' S).image (FinPlace.below (QuadField d)) ∧
      ((N : ℕ) : 𝓞 (QuadField d)) ∉ (w₁.below (QuadField d)).asIdeal) :
    (∀ᶠ w : FinPlace E in
      pure v ⊔ Filter.principal {w : FinPlace E | w' = w ∧ w' ∉ S ∧ star w' ∉ S}, IsSafe 𝔑 w) ∧
    𝔑 ∉ (star w₀).asIdeal ∧ 𝔑 ∈ w₁.asIdeal ∧ 𝔑 ∉ (star w₁).asIdeal := by sorry

open Classical in

private lemma New.GaloisRep.isSafe_of_notMem_image_below {ℓ : ℕ} {E : Type} {d : ℕ}
    [ThePrime ℓ] [PadicIso ℓ] [Field E] [CMType E] [EmbeddedNumberField E] [HasQuadSubfield d E]
    [HasPrimitiveRoot5040 E] {S : Finset (FinPlace E)} {w₀ w₁ w' u : FinPlace E} {N : ℕ+} {𝔑 : 𝓞 E}
    (h𝔑_mem : ∀ w : FinPlace E,
      𝔑 ∈ w.asIdeal ↔ ((N : ℕ) : 𝓞 E) ∈ w.asIdeal ∨ w ∈ levelPlaces d S w₀ w₁ w')
    (hu_split : IsSplitPrimeToDisc (u.below (QuadField d)))
    (hu_far : u.below (QuadField d) ∉ (insert w₁ S).image (FinPlace.below (QuadField d)) ∧
      star (u.below (QuadField d)) ∉ (insert w₁ S).image (FinPlace.below (QuadField d)) ∧
      ((N : ℕ) : 𝓞 (QuadField d)) ∉ (u.below (QuadField d)).asIdeal) :
    IsSafe 𝔑 u := by sorry

open Classical in

private lemma New.GaloisRep.mem_and_notMem_of_isSafe {ℓ : ℕ} {E : Type} {d : ℕ}
    [ThePrime ℓ] [PadicIso ℓ] [Field E] [CMType E] [EmbeddedNumberField E] [HasQuadSubfield d E]
    [HasPrimitiveRoot5040 E] {S : Finset (FinPlace E)} {w₀ w₁ w' : FinPlace E} {N : ℕ+} {𝔑 : 𝓞 E}
    (h𝔑_mem : ∀ w : FinPlace E,
      𝔑 ∈ w.asIdeal ↔ ((N : ℕ) : 𝓞 E) ∈ w.asIdeal ∨ w ∈ levelPlaces d S w₀ w₁ w')
    (h_cover : ∀ w ∈ insert w₁ S, w ∈ levelPlaces d S w₀ w₁ w' ∨ star w ∈ levelPlaces d S w₀ w₁ w')
    (hS : w₀ ∈ S) (h𝔑 : 𝔑 ∉ (star w₀).asIdeal ∧ 𝔑 ∈ w₁.asIdeal ∧ 𝔑 ∉ (star w₁).asIdeal)
    (w : FinPlace E) : IsSafe 𝔑 w → 𝔑 ∈ w₀.asIdeal ∧ w ∉ S ∧ star w ∉ S := by sorry

open Classical in

private lemma New.GaloisRep.exists_levelGU_le_rightStabilizer {ℓ : ℕ} {E : Type} {d : ℕ}
    [ThePrime ℓ] [PadicIso ℓ] [Field E] [CMType E] [EmbeddedNumberField E] [HasQuadSubfield d E]
    [HasPrimitiveRoot5040 E] {a : ℕ} {W : Type} {f : Gf E (Fin a) → W → ℂ}
    (hf_open : IsOpen ((rightStabilizer f : Subgroup (Gf E (Fin a))) : Set (Gf E (Fin a))))
    {S : Finset (FinPlace E)} (hf_off : ∀ k ∈ stdLevel E (Fin a) ⊓ Gf.trivialOn (Fin a) S,
      rightRegular ℂ (Gf E (Fin a)) (W → ℂ) k f = f)
    {w₀ w₁ w' : FinPlace E} (hS : w₀ ∈ S)
    (h_cover : ∀ w ∈ insert w₁ S, w ∈ levelPlaces d S w₀ w₁ w' ∨ star w ∈ levelPlaces d S w₀ w₁ w')
    (N : ℕ+) :
    ∃ 𝔑 : 𝓞 E, ((N : ℕ) : 𝓞 E) ∣ 𝔑 ∧
      (∀ w : FinPlace E, 𝔑 ∈ w.asIdeal ↔ ((N : ℕ) : 𝓞 E) ∈ w.asIdeal ∨
        w ∈ levelPlaces d S w₀ w₁ w') ∧
      ∀ u : Gf E (Fin a), invTransposeGL u.val ∈ levelGU (Fin a) 𝔑 →
        u ∈ rightStabilizer f ∧ Gf.atPlace w₀ u ∈ localCongruence (Fin a) w₀ 0 ∧
          Gf.atPlace w₁ u ∈ proIwahori := by sorry

private lemma New.GaloisRep.asAlgebraHom_heckeSum_eq_smul {E : Type} {d : ℕ} [Field E] [CMBase E]
    [EmbeddedNumberField E] [HasQuadSubfield d E] {n W : Type} [Fintype n] [DecidableEq n]
    [AddCommGroup W] [Module ℂ W] {𝔑 : 𝓞 E} {f : Gf E n → W}
    {ξ : Representation ℂ (GL n E) W} {ψ : GL n (𝔸f E) → W}
    (hψ_mem : ψ ∈ Variety.definiteForms 𝔑 ξ) {ω : (𝔸f (QuadField d))ˣ →* ℂ}
    (hψ_cen : ∀ x : (𝔸f (QuadField d))ˣ,
      rightRegular ℂ (GL n (𝔸f E)) W (centralScalar x) ψ = ω x • ψ)
    (L : (w : SplitFinPlace E) → 𝔑 ∉ (star w.val).asIdeal → (Gf E n → W) →ₗ[ℂ] GL n (𝔸f E) → W)
    (hL : ∀ (w : SplitFinPlace E) (hw : 𝔑 ∉ (star w.val).asIdeal)
      (g : GL n (LocField (w : FinPlace E))),
      rightRegular ℂ (GL n (𝔸f E)) W (conjAtSplit w g) ψ =
        L w hw (rightRegular ℂ (Gf E n) W (ofSplitPlace w.prop g) f))
    {t : SafePlace 𝔑 → ℕ → ℂ}
    (ht_eig : ∀ (w : SafePlace 𝔑) (j : ℕ),
      heckeSplit (rightRegular ℂ (Gf E n) W) w.val.prop j f = t w j • f)
    (w : SafePlace 𝔑) (j : ℕ) :
    (rightRegular ℂ (GL n (𝔸f E)) W).asAlgebraHom (heckeSum n ℂ w.val j) ψ =
      (t w j * (ω (uniformizerNorm w.val))⁻¹ ^ j) • ψ := by sorry

private lemma New.GaloisRep.exists_padicRep_of_cuspidal_type_at_embedding {ℓ : ℕ} {E : Type}
    {a d : ℕ} [ThePrime ℓ] [PadicIso ℓ] [Field E] [CMType E] [EmbeddedNumberField E]
    [HasQuadSubfield d E] [HasPrimitiveRoot5040 E]
    (ha : Odd a) {κ : Weight E} {f : Gf E (Fin a) → WeylIndex (Fin a) κ.1 → ℂ}
    (hf : f ∈ (stdSpace E (Fin a)).forms κ) {S : Finset (FinPlace E)}
    {P : FinPlace E → Polynomial ℂ} (hP : IsSphericalOff S f P) {w₀ v : FinPlace E} (hS : w₀ ∈ S)
    (hw₀_split : IsSplitPrimeToDisc (w₀.below (QuadField d)))
    {χ : localCongruence (Fin a) w₀ 0 →* ℂ}
    (hχ_type : IsCuspidalType (localCongruence (Fin a) w₀ 0) χ)
    (hχ : ∀ j : localCongruence (Fin a) w₀ 0,
      rightRegular ℂ (Gf E (Fin a)) (WeylIndex (Fin a) κ.1 → ℂ)
        (ofSplitPlace hw₀_split.isSplit_of_below j.val) f = χ j • f)
    (hv : v ∉ S ∧ star v ∉ S ∧ v.below (QuadField d) = w₀.below (QuadField d))
    {ε : Ω →+* PadicAlgCl ℓ} (hε : placeOfEmb (ε.comp (algebraMap E Ω)) = v) (w' : FinPlace E)
    (hw' : IsSplitPrimeToDisc (w'.below (QuadField d)) ∧
      (↑ℓ ∈ w'.asIdeal → w'.below (QuadField d) = w₀.below (QuadField d))) (τ₀ : E →+* ℂ) :
    ∃ ρ : PadicRep Gal(Ω/E) ℓ,
      Continuous ρ.rep ∧
      ∀ᶠ w : FinPlace E in (mostFrobenii E).map (fun y : FrobeniusDatum E ↦ y.place) ⊔
          (pure v ⊔ Filter.principal {w : FinPlace E | w' = w ∧ w' ∉ S ∧ star w' ∉ S}),
        IsSphericalAbove ρ.rep OccursIn (Set.indicator {τ₀} (jumps κ a)) w ((P w).map ιℓ) := by sorry

lemma New.GaloisRep.exists_rep_of_cuspidal_type {ℓ : ℕ} {E : Type} {a d : ℕ} [ThePrime ℓ]
    [PadicIso ℓ] [Field E] [CMType E] [EmbeddedNumberField E] [HasQuadSubfield d E]
    [HasPrimitiveRoot5040 E]
    (ha : Odd a) {κ : Weight E} {f : Gf E (Fin a) → WeylIndex (Fin a) κ.1 → ℂ}
    (hf : f ∈ (stdSpace E (Fin a)).forms κ) {S : Finset (FinPlace E)}
    {P : FinPlace E → Polynomial ℂ} (hP : IsSphericalOff S f P) {w₀ v : FinPlace E} (hS : w₀ ∈ S)
    (hw₀_split : IsSplitPrimeToDisc (w₀.below (QuadField d)))
    {χ : localCongruence (Fin a) w₀ 0 →* ℂ}
    (hχ_type : IsCuspidalType (localCongruence (Fin a) w₀ 0) χ)
    (hχ : ∀ j : localCongruence (Fin a) w₀ 0,
      rightRegular ℂ (Gf E (Fin a)) (WeylIndex (Fin a) κ.1 → ℂ)
        (ofSplitPlace hw₀_split.isSplit_of_below j.val) f = χ j • f)
    (hv : v ∉ S ∧ star v ∉ S ∧ v.below (QuadField d) = w₀.below (QuadField d))
    {ε : Ω →+* PadicAlgCl ℓ} (hε : placeOfEmb (ε.comp (algebraMap E Ω)) = v) {e : Fin a → ℤ}
    (he_free : HasNoSmallRelations e)
    (he_jumps : ∀ i : Fin a, e i ∈ jumps κ a (RingHom.comp ιℓ.symm (ε.comp (algebraMap E Ω))))
    (w' : FinPlace E) (hw' : IsSplitPrimeToDisc (w'.below (QuadField d)) ∧
      (↑ℓ ∈ w'.asIdeal → w'.below (QuadField d) = w₀.below (QuadField d))) :
    ∃ r : GalRep ℓ E (Fin a),
      Continuous r ∧

      (∀ᶠ y : FrobeniusDatum E in mostFrobenii E, (r y.frob).val.charpoly = (P y.place).map ιℓ) ∧

      (w' ∉ S ∧ star w' ∉ S → IsSphericalAbove r Eq (jumps κ a) w' ((P w').map ιℓ)) := by sorry

