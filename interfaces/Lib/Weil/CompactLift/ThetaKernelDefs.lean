import Lib.Weil.DualPair.WeilAction

noncomputable section

namespace New

open NumberField Matrix MvPolynomial Space Fock Finset GeneralLinearGroup G Fintype Subgroup

lemma coeff_aeval_smul_X {σ : Type*} (Q : MvPolynomial σ ℂ) (t : ℂ) (m : σ →₀ ℕ) :
    (Q.aeval fun x : σ ↦ t • X x : MvPolynomial σ ℂ).coeff m = t ^ m.degree * Q.coeff m := by sorry

lemma isHomogeneous_iff_aeval_smul_X {σ : Type*} {Q : MvPolynomial σ ℂ} {d : ℕ} :
    Q.IsHomogeneous d ↔ ∀ t : ℂ, t ≠ 0 → Q.aeval (fun x : σ ↦ t • X x) = t ^ d • Q := by sorry

def IsLiftWeight {Φ : Type} (n n' : Type) [Fintype n] [Fintype n'] (κ : Φ → ℕ → ℕ) (eb e : Φ → ℤ) :
    Prop :=

  FitsRanks (fun _ ↦ n) (fun _ ↦ n') κ ∧
  Fintype.card n < Fintype.card n' ∧

  e = fun τ ↦ eb τ + κ τ (Fintype.card n)

section

variable {E n n' : Type} [Field E] [CMType E] [WeilData E] [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} {κ : InfinitePlace E → ℕ → ℕ} {eb e : InfinitePlace E → ℤ}
  (V : Space E n s) (T : Space E n' s') (a b : AutChar E) (ea : InfinitePlace E → ℤ)
  (A : WeylIndex n' κ → ℂ) (ξ : WeylIndex n κ → ℂ)

def schurCoeffPoly {E : Type} [Field E] [NumberField E] {κ : InfinitePlace E → ℕ → ℕ}
    (A : WeylIndex n' κ → ℂ) (ξ : WeylIndex n κ → ℂ) : MvPolynomial (InfinitePlace E × n' × n) ℂ :=
  C ∘ A ⬝ᵥ schur κ (fun τ : InfinitePlace E ↦ of fun (b : n') (c : n) ↦ X (τ, b, c)) *ᵥ C ∘ ξ

@[simps! apply_coe]
def Space.heisenbergFinPart (x : n → 𝔸f E) : Module.End ℂ V.finitePart :=
  LinearMap.restrict (V.finHeisenbergOp x) fun _ ↦ finHeisenbergOp_mem_finitePart x

@[simps! apply_apply_coe]
def pairWeilFinite : Gf E n × Gf E n' →* Module.End ℂ (V.hom T).finitePart where
  toFun p :=
    LinearMap.restrict (pairWeil V T a b ((1, p.1), 1, p.2)).1 fun f hf ↦ by

      refine (finitePart _).smul_mem _ ?_
      erw [onHom_fin]
      exact omega_mem_finitePart _ hf
  map_one' := by
    ext
    simp [Prod.mk_one_one]
  map_mul' p q := by
    ext f : 2
    change _ = pairWeil V T a b _ (pairWeil V T a b _ f)
    simp [rep_apply_apply]

variable (n n' κ e) in

structure Kernel (K : Subgroup (Gf E n)) (S : Type*) [AddCommGroup S] [Module ℂ S] where

  ω : Representation ℂ (Gf E n × Gf E n') S

  jetMap : S →ₗ[ℂ] (WeylIndex n κ → ℂ) →ₗ[ℂ] WeylIndex n' κ → ℂ

  equivariant (γ : U (stdSpace E n).J) (δ : U (stdSpace E n').J) (Φ : S) (v : WeylIndex n κ → ℂ) :
      jetMap (ω (stdEmbFin γ, stdEmbFin δ) Φ) ((stdSpace E n).weightRep κ e γ v) =
        (stdSpace E n').weightRep κ ea δ (jetMap Φ v)

  isOpen_stabilizer (Φ : S) : (rightStabilizer (ω · Φ)).IsOpen

end

variable {E n n' : Type} [Field E] [CMType E] [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] {κ : InfinitePlace E → ℕ → ℕ}
  {eb e ea : InfinitePlace E → ℤ} {K : Subgroup (Gf E n)} {S : Type*} [AddCommGroup S] [Module ℂ S]
  (k : Kernel n n' κ e ea K S)

@[local simp]
lemma Kernel.omega_omega (p q : Gf E n × Gf E n') (Φ : S) : k.ω p (k.ω q Φ) = k.ω (p * q) Φ := by sorry

@[simp]
lemma Kernel.integrand_mem_smoothInvariants (Φ : S) (φ : AlgForm n κ e) (h : Gf E n') :
    (fun g : Gf E n ↦ k.jetMap (k.ω (g, h) Φ) (φ.val g)) ∈ smoothInvariants stdRatPoints := by sorry

variable [IsLevel K]

def Kernel.lift : S →ₗ[ℂ] AlgForm n κ e →ₗ[ℂ] AlgForm n' κ ea := by
  refine LinearMap.mk₂ ℂ
    (fun Φ φ ↦
      ⟨fun h ↦ classIntegral stdRatPoints K fun g ↦ k.jetMap (k.ω (g, h) Φ) (φ.1 g), ?_,
        fun γ h ↦ ?_⟩)
    (fun Φ Φ' φ ↦ ?_) (fun c Φ φ ↦ ?_) (fun Φ φ φ' ↦ ?_) fun c Φ φ ↦ ?_
  ·
    refine (comap (.inr _ _) (rightStabilizer fun g ↦ k.ω g Φ)).isOpen_mono (fun a ha h ↦ ?_)
      ((k.isOpen_stabilizer Φ).preimage (.prodMk_right 1))
    simp [← (ha ⟨·, h⟩)]
  ·

    exact classIntegral_map_mul_right (weightRep κ ea _ γ).toAddMonoidHom 1
      (k.integrand_mem_smoothInvariants Φ φ h) (by simp [← k.equivariant 1])

  · ext : 2
    simp [classIntegral_add, ← Pi.add_def]
  · ext h : 2
    exact classIntegral_map_mul_right (DistribSMul.toAddMonoidHom _ c) 1
      (k.integrand_mem_smoothInvariants Φ φ h) (by simp)
  · ext : 2
    simp [classIntegral_add, ← Pi.add_def]
  · ext h : 2
    exact classIntegral_map_mul_right (DistribSMul.toAddMonoidHom _ c) 1
      (k.integrand_mem_smoothInvariants Φ φ h) (by simp)

lemma Kernel.lift_equivariant (a : Gf E n) (b : Gf E n') (Φ : S) (φ : AlgForm n κ e) :
    k.lift (k.ω (a, b) Φ) (algFormRep κ e a φ) = algFormRep κ ea b (k.lift Φ φ) := by sorry

lemma coe_map_conj_inv_eq_transpose (u : USign (1 : n → ℤˣ)) :
    (u.val⁻¹.map (starRingEnd ℂ)).val = uᵀ := by sorry

lemma dotProduct_schurJet_mulVec (A : WeylIndex n' κ → ℂ) (ξ : WeylIndex n κ → ℂ)
    (F : MvPowerSeries (InfinitePlace E × n' × n) ℂ) :
    A ⬝ᵥ schurJet κ F *ᵥ ξ = jet ℂ (schurCoeffPoly A ξ) F := by sorry

lemma map_schurJet (hκ : IsLiftWeight n n' κ eb e) {R S : Type} [CommRing R] [CommRing S]
    (i' : WeylIndex n' κ) (i : WeylIndex n κ) (φ : R →+* S)
    (F : MvPowerSeries (InfinitePlace E × n' × n) R) :
    φ (schurJet κ F i' i) = schurJet κ (F.map φ) i' i := by sorry

lemma eval_schurCoeffPoly (hκ : IsLiftWeight n n' κ eb e) (z : InfinitePlace E × n' × n → ℂ)
    (A : WeylIndex n' κ → ℂ) (ξ : WeylIndex n κ → ℂ) :
    eval z (schurCoeffPoly A ξ) =
      A ⬝ᵥ schur κ (fun τ : InfinitePlace E ↦ of fun (b : n') (c : n) ↦ z ⟨τ, b, c⟩) *ᵥ ξ := by sorry

lemma realPairWeil_schurCoeffPoly (hκ : IsLiftWeight n n' κ eb e) {ea : InfinitePlace E → ℤ}
    (x : GInf E (1 : n → ℤˣ)) (y : GInf E (1 : n' → ℤˣ)) (A : WeylIndex n' κ → ℂ)
    (ξ : WeylIndex n κ → ℂ) :
    realPairWeil (s := 1) (s' := 1) ea eb (x, y) (schurCoeffPoly A ξ) =
      schurCoeffPoly (A ᵥ* conjWeylMatrix κ ea y⁻¹) (conjWeylRep κ e x ξ) := by sorry

variable [WeilData E]

lemma aeval_smul_X_schur {Φ : Type} [Fintype Φ] [DecidableEq Φ] {κ : Φ → ℕ → ℕ}
    (h_fits : FitsRanks (fun _ ↦ n) (fun _ ↦ n') κ) (c : ℂ) (i' : WeylIndex n' κ)
    (i : WeylIndex n κ) :
    aeval (R := ℂ) (fun x : Φ × n' × n ↦ c • X (R := ℂ) x)
        (schur κ (fun τ : Φ ↦ of fun (b : n') (a : n) ↦ X (τ, b, a)) i' i) =
      c ^ boxes κ (card n') •
        schur κ (fun τ : Φ ↦ of fun (b : n') (a : n) ↦ X (τ, b, a)) i' i := by sorry

lemma isHomogeneous_schur {Φ : Type} [Fintype Φ] [DecidableEq Φ] {κ : Φ → ℕ → ℕ}
    (h_fits : FitsRanks (fun _ ↦ n) (fun _ ↦ n') κ) (i' : WeylIndex n' κ) (i : WeylIndex n κ) :
    (schur κ (fun τ : Φ ↦ of fun (b : n') (a : n) ↦ X (τ, b, a)) i' i :
      MvPolynomial (Φ × n' × n) ℂ).IsHomogeneous (boxes κ (card n')) := by sorry

lemma schurJet_jetSeries_eq_smul (hκ : IsLiftWeight n n' κ eb e) (c : ℂ)
    (f : 𝒮 ((stdSpace E n).hom (stdSpace E n'))) :
    schurJet κ (jetSeries ((stdSpace E n).hom (stdSpace E n')) c f) =
      c ^ boxes κ (Fintype.card n') •
        schurJet κ (jetSeries ((stdSpace E n).hom (stdSpace E n')) 1 f) := by sorry

lemma theta_pairWeil_schurCoeffPoly (hκ : IsLiftWeight n n' κ eb e) (c : ℂ) {a b : AutChar E}
    {ψ ψ' : (w : FinPlace E) → MulChar (ResField w) ℂ} (ha : a.HasWeight ea ψ)
    (hb : b.HasWeight eb ψ') (x : GInf E (1 : n → ℤˣ)) (g : Gf E n) (y : GInf E (1 : n' → ℤˣ))
    (h : Gf E n') (A : WeylIndex n' κ → ℂ) (ξ : WeylIndex n κ → ℂ)
    (f : 𝒮 ((stdSpace E n).hom (stdSpace E n'))) :
    c ^ boxes κ (card n') * ((stdSpace E n).hom (stdSpace E n')).θ
        (pairWeil (stdSpace E n) (stdSpace E n') a b ((x, g), y, h)
          (integrated ((stdSpace E n).hom (stdSpace E n'))
            (polyVector (realSigns E (homSigns 1 1)) (schurCoeffPoly A ξ)) f)) =
      A ⬝ᵥ conjWeylRep κ ea y⁻¹
        (schurJet κ (jetSeries ((stdSpace E n).hom (stdSpace E n')) c
          (pairWeil (stdSpace E n) (stdSpace E n') a b ((1, g), 1, h) f)) *ᵥ
            conjWeylRep κ e x ξ) := by sorry

def thetaKernel (hκ : IsLiftWeight n n' κ eb e) (c : ℂ) {a b : AutChar E} {ea : InfinitePlace E → ℤ}
    {ψ ψ' : (w : FinPlace E) → MulChar (ResField w) ℂ} (ha : a.HasWeight ea ψ)
    (hb : b.HasWeight eb ψ') (K : Subgroup (Gf E n)) :
    Kernel n n' κ e ea K ((stdSpace E n).hom (stdSpace E n')).finitePart where
  ω := pairWeilFinite (stdSpace E n) (stdSpace E n') a b
  jetMap := Matrix.toLin'.1 ∘ₗ schurJet κ ∘ₗ jetSeries ((stdSpace E n).hom (stdSpace E n')) c ∘ₗ
    (finitePart ((stdSpace E n).hom (stdSpace E n'))).subtype
  equivariant γ γ' f v := by

    let V : Space E (n' × n) (homSigns 1 1) := (stdSpace E n).hom (stdSpace E n')
    have h_inv (F : 𝒮 V) :
        V.θ (pairWeil (stdSpace E n) (stdSpace E n') a b
          ((stdSpace E n).ratEmbed γ, (stdSpace E n').ratEmbed γ') F) = V.θ F := by
      simpa using pairWeil_of_mem_Gamma _ _ a b ⟨γ, rfl⟩ ⟨γ', rfl⟩ F 0
    let x : GInf E (1 : n → ℤˣ) := ((stdSpace E n).ratEmbed γ).1
    let y : GInf E (1 : n' → ℤˣ) := ((stdSpace E n').ratEmbed γ').1
    let f' : 𝒮 V :=
      pairWeil (stdSpace E n) (stdSpace E n') a b ((1, stdEmbFin γ), 1, stdEmbFin γ') f.val
    have h_coeff (A : WeylIndex n' κ → ℂ) :
        A ⬝ᵥ conjWeylRep κ ea y⁻¹ (schurJet κ (V.jetSeries c f') *ᵥ conjWeylRep κ e x v) =
          A ⬝ᵥ schurJet κ (V.jetSeries c f.val) *ᵥ v := by
      let F : 𝒮 V := V.integrated (polyVector (realSigns E (homSigns 1 1)) (schurCoeffPoly A v)) f
      calc
        _ = c ^ boxes κ (card n') * V.θ (pairWeil (stdSpace E n) (stdSpace E n') a b
              ((stdSpace E n).ratEmbed γ, (stdSpace E n').ratEmbed γ') F) :=
          (theta_pairWeil_schurCoeffPoly hκ c ha hb x (stdEmbFin γ) y (stdEmbFin γ') A v f).symm
        _ = c ^ boxes κ (card n') * V.θ F := by rw [h_inv]
        _ = _ := by
          simpa only [Prod.mk_one_one, map_one, inv_one, Module.End.one_apply,
            one_apply_eq_self]
            using theta_pairWeil_schurCoeffPoly hκ c ha hb 1 1 1 1 A v f
    change schurJet κ (V.jetSeries c f') *ᵥ conjWeylRep κ e x v =
      conjWeylRep κ ea y (schurJet κ (V.jetSeries c f.val) *ᵥ v)
    have h_eq : conjWeylRep κ ea y⁻¹ (schurJet κ (V.jetSeries c f') *ᵥ conjWeylRep κ e x v) =
        schurJet κ (V.jetSeries c f.val) *ᵥ v :=
      dotProduct_eq _ _ fun A ↦ by rw [dotProduct_comm, h_coeff, dotProduct_comm]
    rw [← h_eq, Representation.self_inv_apply]
  isOpen_stabilizer f := by

    obtain ⟨L, L', h_fix⟩ := exists_level_pairWeil a b f.2
    refine isOpen_mono ?_ (L.prod L').2
    simp_all [LE.le, mem_prod, Subtype.ext_iff]

end New

end
