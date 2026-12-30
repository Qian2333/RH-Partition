import New.Determinant.Exchange.MatchingPartners

namespace New.Exchange

open Matrix MeasureTheory SemilocalField schwartzBruhat IsIntMatrix Finset Function

variable {F a b m n : Type} [V : SemilocalField F] [Fintype a] [Fintype b] [DecidableEq b]
  [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] {χ : MulChar F ℂ}
  {P : Submodule ℂ (Matrix n b F → ℂ)} {Φ : Matrix a n F → ℂ} {Ψ : Matrix n b F → ℂ}
  [hχ : TameLocalChar χ] {e : b ⊕ a ≃ n} {U : Set (Matrix n b F)}

lemma IntegralFrame.exists_stdRowDatum_eq_stdDatum (A : IntegralFrame F n m b) (σ : b ⊕ b ⊕ m ≃ n) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ stdRowDatum σ χ A.dualL =
      A.stdDatum fun x : Matrix (b ⊕ m) (b ⊕ m) F ↦ c * invOnUnits χ x.det := by sorry

lemma exists_pow_smul_add_eq (hΨ : IsLocallyConstant Ψ) (hΦΨ : AreMatched V.O e χ Φ Ψ) :
    ∃ c : ℕ, ∀ t : Matrix n b F, IsIntMatrix O t →
      ∀ y : Matrix n b F, Ψ (V.ϖ ^ c • t + y) = Ψ y := by sorry

lemma match_mul_stdColDatum_translate (hΦΨ : AreMatched V.O e χ Φ Ψ) {p : Matrix n b F → ℂ}
    {x : Matrix n b F} {s : Matrix b n F} (hx : IsIntMatrix O x) (hs : IsIntMatrix O s)
    (hsx : s * x = 1) {r : Matrix n b F → ℕ}
    (hp_eq : ∀ y : Matrix n b F, p y = r y • stdColDatum χ s y) {c : ℕ}
    (hc : ∀ t : Matrix n b F, IsIntMatrix O t → ∀ y : Matrix n b F, Ψ (V.ϖ ^ c • t + y) = Ψ y)
    {d : GL n F} (hd : d.val = (V.ϖ ^ c)⁻¹ • (1 - x * (s - V.ϖ ^ c • s)))
    (k : intGL n V.O) (y : Matrix n b F) :
    Ψ ((↑k⁻¹ : GL n F).val * x) * p ((d * k : GL n F).val * y) =
      ‖p ((d * k : GL n F).val * y)‖ * Ψ y := by sorry

lemma match_mem_of_stdColDatum
    (hP_stable : ∀ g : GL n F, ∀ f ∈ P, (fun y : Matrix n b F ↦ f (g.val * y)) ∈ P)
    (hP_le : P ≤ schwartzBruhat U) (hΨ : IsLocallyConstant Ψ) (hΦΨ : AreMatched V.O e χ Φ Ψ)
    {p : Matrix n b F → ℂ} {x : Matrix n b F} {s : Matrix b n F} (hp : p ∈ P)
    (hx : IsIntMatrix O x) (hs : IsIntMatrix O s) (hsx : s * x = 1) (r : Matrix n b F → ℕ)
    (hp_eq : ∀ y : Matrix n b F, p y = r y • stdColDatum χ s y) (hr : r x ≠ 0) : Ψ ∈ P := by sorry

omit [TameLocalChar χ] in

lemma IntegralFrame.stdColDatum_shear_of_isIntMatrix (A : IntegralFrame F n m b)
    {z : Matrix b b F} (hz : IsIntMatrix O z) :
    (fun y : Matrix n b F ↦ stdColDatum χ A.dualK (y + A.L * z * (A.dualK * y))) =
      stdColDatum χ A.dualK := by sorry

lemma sum_mul_addChar_lift_eq_zero {R : Type} [CommRing R] [Fintype R] [DecidableEq R]
    {π : V.O →+* R} {η : MulChar R ℂ} (h_prim : IsPrimitiveMulChar η)
    {φ : AddChar R ℂ} (hφ : φ.IsPrimitive) {ψ : AddChar F ℂ}
    (hφπ : ∀ x : V.O, φ (π x) = ψ (V.ϖ⁻¹.1 * x)) {l : Matrix b b R → Matrix b b V.O}
    (hl : ∀ r : Matrix b b R, (l r).map π = r) {T : Matrix b b V.O}
    (h_det : η (T.map π).det = 0) :
    ∑ r : Matrix b b R, η r.det * ψ (↑V.ϖ⁻¹ * (T.map Subtype.val * (l r).map Subtype.val).trace) =
      0 := by sorry

lemma invOnUnits_det_eq_resChar_det (N : Matrix b b V.O) :
    invOnUnits χ (N.map Subtype.val).det = hχ.resChar (N.map hχ.reduction).det := by sorry

lemma IntegralFrame.stdColDatum_mul_sub_smul (A : IntegralFrame F n m b) (r : Matrix b b V.O)
    {x : Matrix n b F} (hx : IsIntMatrix O x) :
    stdColDatum χ A.dualL (A.L * (r.map Subtype.val * (A.dualK * x)) - V.ϖ.1 • x) =
      hχ.resChar (r.map hχ.reduction).det * stdColDatum χ A.dualK x := by sorry

lemma IntegralFrame.match_mem_of_isPrimitiveMatrix_vanishing
    (hP_stable : ∀ g : GL n F, ∀ f ∈ P, (fun y : Matrix n b F ↦ f (g.val * y)) ∈ P)
    (hP_le : P ≤ schwartzBruhat U) (hΨ : IsLocallyConstant Ψ) (hΦΨ : AreMatched V.O e χ Φ Ψ)
    (A : IntegralFrame F n m b) {ψ : AddChar F ℂ} {M : Submodule ℂ (Matrix n b F → ℂ)}
    (hψ : HasIntegralConductor ψ)
    (h_shear_mem : ∀ z : Matrix b b F,
      (fun y : Matrix n b F ↦ stdColDatum χ A.dualK (y + A.L * z * (A.dualK * y))) ∈ M)
    (h_kill : ∀ f ∈ M, (∀ (T : Matrix b b F) (Λ : (Matrix n b F → ℂ) →ₗ[ℂ] ℂ),
      (∀ z : Matrix b b F, Λ (fun y : Matrix n b F ↦
        stdColDatum χ A.dualK (y + A.L * z * (A.dualK * y))) =
        ψ (T * z).trace • Λ (stdColDatum χ A.dualK)) →
      (IsPrimitiveMatrix O T → Λ (stdColDatum χ A.dualK) = 0) → Λ f = 0) → f ∈ P) :
    Ψ ∈ P := by sorry

end New.Exchange

section StandardCoefficients

open Matrix Prod New Exchange SemilocalField G Space Splitting Gf RingHom WeilData

lemma New.Exchange.IsEquivariantLift.apply_eq_zero_of_centreCoeff_eq_zero
    {E : Type} [Field E] [CMType E] [H : WeilData E] {n b m : Type}
    [Fintype n] [DecidableEq n] [Fintype b] [DecidableEq b] [Fintype m] [DecidableEq m]
    {s : n → ℤˣ} {r : m → ℤˣ} {μ : NumberField.InfinitePlace E → ℤ} {𝔠 : SplitTameChar E μ}
    {X : Space E m r} {W₁ : Space E n s}
    {M : Submodule ℂ (Matrix m b (LocProd 𝔠.ramifiedPlaces) → ℂ)}
    {𝒟 : (Matrix m b (LocProd 𝔠.ramifiedPlaces) → ℂ) →ₗ[ℂ] G E r → ℂ}
    (h_lift : IsEquivariantLift 𝔠 X M 𝒟) (D : X.Splitting W₁ b) [IsBaseAdapted D]
    (h_frame : stdColDatum 𝔠.semilocalChar (adaptedFrame 𝔠.readsAt D).dualL ∈ M)
    {p : Type} [Fintype p] {σ : b ⊕ p ≃ m} {Φ : Matrix p m (LocProd 𝔠.ramifiedPlaces) → ℂ}
    {Ψ : Matrix m b (LocProd 𝔠.ramifiedPlaces) → ℂ}
    (hΨ : IsLocallyConstant Ψ) (hΦΨ : AreMatched O σ 𝔠.semilocalChar Φ Ψ)
    (h_coeff : ∀ T : Matrix b b E, Tᴴ = -T →
      IsPrimitiveMatrix O (((invDifferentIdele E)⁻¹.val • T.map toAdele).map (componentsAt 𝔠)) →
      ∀ g ∈ Gf.trivialOn m 𝔠.ramifiedPlaces,
        D.centreCoeff T (𝒟 (stdColDatum 𝔠.semilocalChar (adaptedFrame 𝔠.readsAt D).dualL)) (1, g) =
          0) :
    𝒟 Ψ = 0 := by sorry

lemma New.Exchange.SplitTameChar.isIntMatrix_glue_hermitian {E : Type} [Field E] [CMType E]
    {μ : NumberField.InfinitePlace E → ℤ} (𝔠 : SplitTameChar E μ) {ι : Type*} [Fintype ι]
    {S : Set (FinPlace E)} (hS : S = (𝔠.ramifiedPlaces : Set (FinPlace E)).conjClosureᶜ)
    {P Q : Matrix ι ι (𝔸 E)} (hQ : Qᴴ = Q) (P_int : IsIntMatrix (closureIntegers S) P)
    (Q_int : IsIntMatrix O (Q.map (componentsAt 𝔠))) :
    let e : 𝔸 E := idemAdele S.conjClosure
    IsIntMatrix (Ô E) ((e • P + (1 - e) • Q).map Prod.snd) := by sorry

def New.Exchange.IsSelfDualTestPair {E : Type} [Field E] [CMType E] [H : WeilData E]
    {b : Type} [Fintype b] [DecidableEq b] {t' : b → ℤˣ} (V' : Space E b t') (T : Matrix b b E)
    (q : GL b (𝔸 E)) : Prop :=
  (∃ Y : GL b (𝔸 E), ∃ k ∈ intGL b (Ô E),
    scaleIdele E • V'.x * Y = q ∧
      Y.map (RingHom.snd (NumberField.InfinitePlace E → ℂ) (𝔸f E)) * k ∈ U 1 ∧ V'.J = T) ∨
  IsUnit T ∧ ¬RepresentedBy t' (T.map toAdele)

def New.Space.Splitting.VanishesAtSelfDual
    {E : Type} [Field E] [CMType E] [H : WeilData E] {n b m : Type}
    [Fintype n] [DecidableEq n] [Fintype b] [DecidableEq b] [Fintype m] [DecidableEq m]
    {s : n → ℤˣ} {r : m → ℤˣ} {X : Space E m r} {W₁ : Space E n s}
    (D : X.Splitting W₁ b) {t' : b → ℤˣ} (V' : Space E b t') (f : G E r → ℂ) : Prop :=
  ∀ (T : Matrix b b E) (c : Matrix n b (𝔸 E)) (z : Matrix b b (𝔸 E)) (q : GL b (𝔸 E))
      (g : G E s),
    IsSelfDualTestPair V' T q → D.centreCoeff (H.j • T) f (D.radicalElement c z * D.levi (q, g)) = 0

lemma New.Space.Splitting.centreCoeff_eq_zero_of_orthonormal
    {E : Type} [Field E] [CMType E] [H : WeilData E] {n b m : Type}
    [Fintype n] [DecidableEq n] [Fintype b] [DecidableEq b] [Fintype m] [DecidableEq m]
    {s : n → ℤˣ} {r : m → ℤˣ} {X : Space E m r} {W₁ : Space E n s} (D : X.Splitting W₁ b)
    {t' : b → ℤˣ} (V' : Space E b t') {f : G E r → ℂ} (h_aut : IsAutFunction X f)
    (h_van : D.VanishesAtSelfDual V' f) {β : Matrix b b E} (hdet : β.det ≠ 0) {q : GL b (𝔸 E)}
    {k : GL b (𝔸f E)} (k_int : k ∈ intGL b (Ô E))
    (h_orth : k.valᴴ * ((q.valᴴ * (β.map toAdele * q.val)).map Prod.snd * k.val) = 1)
    (l : Matrix n b (𝔸 E)) (z : Matrix b b (𝔸 E)) (g : G E s) :
    D.centreCoeff (H.j • β) f (D.radicalElement l z * D.levi (scaleIdele E • q, g)) = 0 := by sorry

section PartialMeans

variable {E : Type} [Field E] [CMType E] [H : WeilData E] {n a b m : Type} [Fintype n]
  [DecidableEq n] [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype m]
  [DecidableEq m]
variable {s : n → ℤˣ} {t : a → ℤˣ} {r : m → ℤˣ} {μ : NumberField.InfinitePlace E → ℤ}
  {𝔠 : SplitTameChar E μ} {X : Space E m r} {W₁ : Space E n s} {W : Space E a t}

lemma New.Exchange.IsEquivariantLift.partialMean_shear
    {M : Submodule ℂ (Matrix m b (LocProd 𝔠.ramifiedPlaces) → ℂ)}
    {𝒟 : (Matrix m b (LocProd 𝔠.ramifiedPlaces) → ℂ) →ₗ[ℂ] G E r → ℂ}
    (h_lift : IsEquivariantLift 𝔠 X M 𝒟) {W₀ : Space E ((b ⊕ b) ⊕ a) (hyperbolicSigns b ⊕ᵥ t)}
    (A : X.Splitting W₀ Unit) (B : W₀.Splitting W b) (D : X.Splitting W₁ b) (T : Matrix b b E)
    {Ψ : Matrix m b (LocProd 𝔠.ramifiedPlaces) → ℂ} (hΨ : Ψ ∈ M) {ν : G E r}
    {u : Matrix m Unit (𝔸 E)} {c : Matrix Unit m (𝔸 E)} {N : Matrix m m (𝔸 E)}
    (hν : ν.adeleMatrix = 1 + ((idemAdele 𝔠.ramifiedPlaces : 𝔸 E) • (u * c) -
      star (idemAdele 𝔠.ramifiedPlaces : 𝔸 E) • N))
    (hc : c * u = 0) (x : G E r) :
    let Ψ' (y : Matrix m b (LocProd 𝔠.ramifiedPlaces)) : ℂ :=
      Ψ (y + (x⁻¹.adeleMatrix * u).map (componentsAt 𝔠) *
        ((c * x.adeleMatrix).map (componentsAt 𝔠) * y))
    Ψ' ∈ M ∧ A.partialMean B D T (𝒟 Ψ') x = A.partialMean B D T (𝒟 Ψ) (ν⁻¹ * x) := by sorry

lemma New.Exchange.IsEquivariantLift.exists_linear_partialMean
    {M : Submodule ℂ (Matrix m b (LocProd 𝔠.ramifiedPlaces) → ℂ)}
    {𝒟 : (Matrix m b (LocProd 𝔠.ramifiedPlaces) → ℂ) →ₗ[ℂ] G E r → ℂ}
    (h_lift : IsEquivariantLift 𝔠 X M 𝒟) {W₀ : Space E ((b ⊕ b) ⊕ a) (hyperbolicSigns b ⊕ᵥ t)}
    {A : X.Splitting W₀ Unit} {B : W₀.Splitting W b} {D : X.Splitting W₁ b}
    (hD : D.kAdelic = A.iAdelic * B.kAdelic) (T : Matrix b b E) (x : G E r) :
    ∃ L : (Matrix m b (LocProd 𝔠.ramifiedPlaces) → ℂ) →ₗ[ℂ] ℂ, ∀ Ψ ∈ M,
      L Ψ = A.partialMean B D T (𝒟 Ψ) x ∧
      ∀ w : Matrix Unit b (LocProd 𝔠.ramifiedPlaces),
        L (fun y : Matrix m b (LocProd 𝔠.ramifiedPlaces) ↦
          Ψ (y + (x⁻¹.adeleMatrix * A.kAdelic).map (componentsAt 𝔠) *
            (w * ((D.lCoord * x.adeleMatrix).map (componentsAt 𝔠) * y)))) = L Ψ := by sorry

lemma New.Exchange.IsEquivariantLift.shearInvariant_stdColDatum
    {M : Submodule ℂ (Matrix m b (LocProd 𝔠.ramifiedPlaces) → ℂ)}
    {𝒟 : (Matrix m b (LocProd 𝔠.ramifiedPlaces) → ℂ) →ₗ[ℂ] G E r → ℂ}
    (h_lift : IsEquivariantLift 𝔠 X M 𝒟) (D : X.Splitting W₁ b) [IsBaseAdapted D]
    (h_frame : stdColDatum 𝔠.semilocalChar (adaptedFrame 𝔠.readsAt D).dualL ∈ M) (T : Matrix b b E)
    (A : X.Splitting (hyperbolicSum b W) Unit)
    (hA : D.kAdelic = A.iAdelic * (removePlanes b W).kAdelic)
    {S : Set (FinPlace E)} (hS : S = (𝔠.ramifiedPlaces : Set (FinPlace E)).conjClosureᶜ) (g : G E r)
    (hg : g ∈ D.frameStabilizer (1 - idemAdele S.conjClosure)) :
    A.ShearInvariant (removePlanes b W) D T
      (𝒟 (stdColDatum 𝔠.semilocalChar (adaptedFrame 𝔠.readsAt D).dualL))
      (idemAdele (star (𝔠.ramifiedPlaces : Set (FinPlace E)))) g := by sorry

end PartialMeans

theorem New.Exchange.IsEquivariantLift.apply_eq_zero_of_areMatched
    {E : Type} [Field E] [CMType E] [H : WeilData E] {n a b m : Type}
    [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype m] [DecidableEq m] {s : n → ℤˣ} {t : a → ℤˣ} {r : m → ℤˣ}
    {μ : NumberField.InfinitePlace E → ℤ} {𝔠 : SplitTameChar E μ}
    {X : Space E m r} {W₁ : Space E n s} {W : Space E a t}
    {M : Submodule ℂ (Matrix m b (LocProd 𝔠.ramifiedPlaces) → ℂ)}
    {𝒟 : (Matrix m b (LocProd 𝔠.ramifiedPlaces) → ℂ) →ₗ[ℂ] G E r → ℂ}
    (h_lift : IsEquivariantLift 𝔠 X M 𝒟) (D : X.Splitting W₁ b) (D₁ : W₁.Splitting W Unit)
    [IsBaseAdapted D] [IsBaseAdapted D₁] {t' : b → ℤˣ} (V' : Space E b t')
    (h_van : D.VanishesAtSelfDual V'
      (𝒟 (stdColDatum 𝔠.semilocalChar (adaptedFrame 𝔠.readsAt D).dualL)))
    (h_frame : stdColDatum 𝔠.semilocalChar (adaptedFrame 𝔠.readsAt D).dualL ∈ M)
    {p : Type} [Fintype p] {σ : b ⊕ p ≃ m} {Φ : Matrix p m (LocProd 𝔠.ramifiedPlaces) → ℂ}
    {Ψ : Matrix m b (LocProd 𝔠.ramifiedPlaces) → ℂ}
    (hΨ : IsLocallyConstant Ψ) (hΦΨ : AreMatched O σ 𝔠.semilocalChar Φ Ψ) :
    𝒟 Ψ = 0 := by sorry

end StandardCoefficients
