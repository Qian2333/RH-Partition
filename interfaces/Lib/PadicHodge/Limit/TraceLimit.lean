import Lib.GaloisRep.Main.LocalConditions
import Lib.General.LinearAlgebra.TensorChains
import Lib.PadicHodge.Limit.CrystallineLimit

section HodgeTateProjectors

open Module Matrix IsScalarTower RingHom Function Algebra Submodule.Quotient New.Period.BdRPlus
  algebraMap

lemma New.Period.exists_norm_thetaBdR_mul_le {p : ℕ} [ThePrime p] (R : CoeffRing p) {e : Amax}
    (he_ne_zero : algebraMap Amax BdR e ≠ 0) :
    ∃ κ : BdRPlus,
      thetaBdR κ ≠ 0 ∧
      ∀ {z : BdRPlus} {y : TensorProduct ℤ_[p] Amax R},
        (toAlgHom ℤ_[p] R BdRPlus).liftEquiv ℤ_[p] Amax R BdRPlus y = e • z →
          ‖thetaBdR (κ * z)‖ ≤ 1 := by sorry

private def New.Period.jumpProjector {α A : Type*} [DecidableEq α] [Ring A] (w : ℤ) (k : α → ℤ) :
    Matrix α α A :=
  diagonal fun i ↦ if w = k i then 1 else 0

private lemma New.Period.sum_thetaBdR_mul_trace_eq_jump_of_isHodgeFrame {p : ℕ} [ThePrime p]
    {Γ : Type} [Group Γ] [OverGp Γ p] {T ι : Type} [AddCommGroup T] [Module ℤ_[p] T] [Fintype ι]
    [DecidableEq ι] (ε : Basis ι ℤ_[p] T) {ρ : Representation ℤ_[p] Γ T} (x : T) (w : ℤ)
    {U : Matrix ι ι BdR} {Y : SpecialLinearGroup ι (PadicAlgCl p)} {W : (Matrix ι ι BdRPlus)ˣ}
    {k : ι → ℤ} (hF : IsHodgeFrame (⊤ : Filter Γ) (fun g : Γ ↦ (ρ g).toMatrix ε ε) U Y W k)
    {z : ι → BdRPlus} (hz : z = ↑W *ᵥ jumpProjector w k *ᵥ ↑W⁻¹ *ᵥ (↑) ∘ ε.repr x)
    (γ : PadicAlgCl p →ₐ[ℤ_[p]] ℂ_[p]) (r : PadicRep Γ p)
    (u : T →ₗ[ℤ_[p]] Matrix r.Index r.Index (PadicAlgCl p))
    (hu : ∀ (g : Γ) (y : T), u (ρ g y) = (r.rep g).val * u y) (hx : u x = 1)
    (h_pcr : IsPotentiallyCrystalline (matrixRep r.rep)) :
    ∑ s : ι, thetaBdR (z s) * γ (u (ε s)).trace = jump (matrixRep r.rep) γ w := by sorry

private lemma New.Period.map_mulVec_apply_eq_smul_of_isHodgeFrame {p : ℕ} [ThePrime p] {Γ : Type}
    [Group Γ] [OverGp Γ p] {T ι : Type} [AddCommGroup T] [Module ℤ_[p] T] [Fintype ι]
    [DecidableEq ι] (ε : Basis ι ℤ_[p] T) {ρ : Representation ℤ_[p] Γ T} (x : T) (w : ℤ)
    {R : CoeffRing p} (O : TensorProduct ℤ_[p] Amax R →ₐ[Amax] BdRPlus) {e : Amax}
    {U U' : Matrix ι ι Amax} (hUU' : U * U' = e • 1) {Y : Matrix ι ι (PadicAlgCl p)}
    (hY_det : Y.det = 1) {W : (Matrix ι ι BdRPlus)ˣ} {k : ι → ℤ}
    (hF : IsHodgeFrame (⊤ : Filter Γ) (fun g : Γ ↦ (ρ g).toMatrix ε ε)
      ((algebraMap Amax BdR).mapMatrix U) ⟨Y, hY_det⟩ W k)
    {y : Matrix ι ι (TensorProduct ℤ_[p] Amax R)}
    (hy : O.mapMatrix y = (algebraMap (PadicAlgCl p) BdRPlus).mapMatrix Y) (s : ι) :
    O (((U.map (↑) * y * jumpProjector w k * y.adjugate * U'.map (↑)) *ᵥ (↑) ∘ ε.repr x) s) =
      e • (↑W *ᵥ jumpProjector w k *ᵥ ↑W⁻¹ *ᵥ (↑) ∘ ε.repr x) s := by sorry

lemma New.Period.exists_uniform_trace_sum_eq_jump {p : ℕ} [ThePrime p] (Γ : Type) [Group Γ]
    [𝒥 : OverGp Γ p] (n : ℕ) (w : ℤ) :
    ∃ t : ℂ_[p],
      ∀ {T ι : Type} [AddCommGroup T] [Module ℤ_[p] T] [Fintype ι] (ε : Basis ι ℤ_[p] T)
        {ρ : Representation ℤ_[p] Γ T} (x : T),
      IsCrystallineUpTo (R := ℤ_[p]) n ρ →
      ∃ z : ι → ℂ_[p],
        (∀ s : ι, ‖z s‖ ≤ 1) ∧
        ∀ (γ : PadicAlgCl p →ₐ[ℤ_[p]] ℂ_[p]) (r : PadicRep Γ p)
          (u : T →ₗ[ℤ_[p]] Matrix r.Index r.Index (PadicAlgCl p)),
          (∀ (g : Γ) (y : T), u (ρ g y) = (r.rep g).val * u y) →
          u x = 1 →
          IsPotentiallyCrystalline (matrixRep r.rep) →
          t * ∑ s : ι, z s * γ (u (ε s)).trace = jump (matrixRep r.rep) γ w := by sorry

end HodgeTateProjectors

section LocalLimit

open Matrix Polynomial MonoidAlgebra Finset Module Metric IsUltrametricDist Submodule Set New.Period
  hodgeTateMaps TensorProduct Function LinearMap Amax Filter

lemma New.GaloisRep.eventually_trace_sub_sum_mem_closedBall {ℓ : ℕ} [ThePrime ℓ] {G m I : Type}
    [Group G] [Fintype m] [DecidableEq m] {r : G →* GL m (PadicAlgCl ℓ)} {ι : I → Type}
    [∀ η : I, Fintype (ι η)] {F : Filter I} {a : (η : I) → ι η → PadicAlgCl ℓ}
    {ρ : (η : I) → ι η → PadicRep G ℓ} {b : PadicAlgCl ℓ}
    (h_conv : TendstoUniformly
      (fun (η : I) (g : G) ↦ ∑ x : ι η, a η x * ((ρ η x).rep g).val.trace)
      (fun g : G ↦ b * (r g).val.trace) F)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ η : I in F, ∀ y : ℤ_[ℓ][G],
      b * (groupRingHom ⟨r⟩ y).trace - ∑ x : ι η, a η x * (groupRingHom (ρ η x) y).trace ∈
        closedBall 0 ε := by sorry

lemma New.GaloisRep.matrix_eq_zero_of_relation_of_limit {ℓ : ℕ} [ThePrime ℓ] {G m I : Type}
    [Group G] [Fintype m] [DecidableEq m] {r : G →* GL m (PadicAlgCl ℓ)} {ι : I → Type}
    [∀ η : I, Fintype (ι η)] (F : Filter I) [NeBot F] (hr_nondeg : IsTraceNondeg r)
    (a : (η : I) → ι η → PadicAlgCl ℓ) (ρ : (η : I) → ι η → PadicRep G ℓ) (S : Finset ℕ)
    {b : ℕ → PadicAlgCl ℓ} {c : ℕ → (η : I) → ι η → PadicAlgCl ℓ}
    (h_conv : ∀ l : ℕ, TendstoUniformly
      (fun (η : I) (g : G) ↦ ∑ x : ι η, (a * c l) η x * ((ρ η x).rep g).val.trace)
      (fun g : G ↦ b l * (r g).val.trace) F)
    (y : I → ℕ → ℤ_[ℓ][G])
    (hy_rel : ∀ (θ : I) (x : ι θ), ∑ l ∈ S, c l θ x • groupRingHom (ρ θ x) (y θ l) = 0)
    {M : Matrix m m (PadicAlgCl ℓ)}
    (hM_eq : ∀ θ : I, (∑ l ∈ S, b l • groupRingHom ⟨r⟩ (y θ l) : Matrix m m (PadicAlgCl ℓ)) = M) :
    M = 0 := by sorry

lemma New.GaloisRep.exists_periodTensorMap_eq_linearFrob {ℓ : ℕ} [ThePrime ℓ] {Γ T κ : Type}
    [Group Γ] [OverGp Γ ℓ] [AddCommGroup T] [Module ℤ_[ℓ] T] {n : κ → Type} [∀ o : κ, Fintype (n o)]
    {lat : Representation ℤ_[ℓ] Γ T}
    {σ : (o : κ) → Representation (PadicAlgCl ℓ) Γ (n o → PadicAlgCl ℓ)}
    (hσ : ∀ o : κ, IsPotentiallyCrystalline (σ o))
    {u : (o : κ) → T →ₗ[ℤ_[ℓ]] Matrix (n o) (n o) (PadicAlgCl ℓ)}
    (h_equiv : ∀ (o : κ) (v : n o → PadicAlgCl ℓ) (g : Γ) (x : T),
      applyVec (u o) v (lat g x) = σ o g (applyVec (u o) v x))
    {s : Γ} {k : ℕ} (hs : IsWeilPair (toGp s) k) {y : Amax ⊗[ℤ_[ℓ]] T}
    (hy : y ∈ span Amax (fixedPeriods lat Amax ⊤)) :
    ∃ y' : Amax ⊗[ℤ_[ℓ]] T, ∀ (o : κ) (v : n o → PadicAlgCl ℓ),
      periodTensorMap Amax Bmax (applyVec (u o) v) y' =
        linearFrob (σ o) s k (periodTensorMap Amax Bmax (applyVec (u o) v) y) := by sorry

namespace New.GaloisRep

variable {ℓ : ℕ} [ThePrime ℓ] {E m I : Type} [Field E] [EmbeddedNumberField E] [Fintype m]
  [DecidableEq m] {ι : I → Type} [∀ η : I, Fintype (ι η)]

section Chart

noncomputable def tateTwistHom (A : ClosurePlace) [PadicPlaceEmbedding E A ℓ] (d : ℕ) :
    decompGroup Gal(Ω/E) A →* ℤ_[ℓ][Gal(Ω/E)] :=
  singleHom.comp (((Units.coeHom ℤ_[ℓ]).comp (χ⁻¹ ^ d)).prod (decompGroup Gal(Ω/E) A).subtype)

variable {A : ClosurePlace} [PadicPlaceEmbedding E A ℓ]

lemma viaGroupRing_tateTwistHom {d : ℕ} {σ : PadicRep Gal(Ω/E) ℓ} (g : decompGroup Gal(Ω/E) A)
    (x : σ.Index → PadicAlgCl ℓ) :
    viaGroupRing (tateTwistHom A d) σ g x = (χ g ^ (-d : ℤ)).val • decompRep σ.rep A g x := by sorry

lemma finite_setOf_jump_ne_zero {σ : PadicRep Gal(Ω/E) ℓ} (hσ : Continuous σ.rep) :
    {k : ℤ | ∃ γ : PadicAlgCl ℓ →ₐ[ℤ_[ℓ]] ℂ_[ℓ], jump (decompRep σ.rep A) γ k ≠ 0}.Finite := by sorry

lemma isCrystallineUpTo_tateTwistHom {d : ℕ} {σ : PadicRep Gal(Ω/E) ℓ}
    (h_twist : IsCrystalline (viaGroupRing (tateTwistHom A d) σ))
    (h_bound : ∀ (γ : PadicAlgCl ℓ →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) (k : ℤ),
      jump (decompRep σ.rep A) γ k ≠ 0 → k.natAbs ≤ d) :
    IsCrystallineUpTo (2 * d) (viaGroupRing (tateTwistHom A d) σ) := by sorry

end Chart

structure IsTraceLimit [PadicIso ℓ] (r : GalRep ℓ E m) (A : ClosurePlace) (F : Filter I)
    (a : (η : I) → ι η → PadicAlgCl ℓ) (ρ : (η : I) → ι η → PadicRep Gal(Ω/E) ℓ) : Prop where

  continuous_limit : Continuous r

  isTraceNondeg : IsTraceNondeg r

  continuous_approx (η : I) (i : ι η) : Continuous (ρ η i).rep

  isGoodAt_approx (η : I) (i : ι η) : IsGoodAt (ρ η i).rep A

  finite_or_hasJumpsAt : Finite I ∨
    ∃ J : (E →+* ℂ) → Multiset ℤ, ∀ (η : I) (i : ι η), HasJumpsAt (ρ η i).rep A J

  tendstoUniformly_trace :
    TendstoUniformly (fun (η : I) (g : Gal(Ω/E)) ↦ ∑ i : ι η, a η i * ((ρ η i).rep g).val.trace)
      (fun g : Gal(Ω/E) ↦ (r g).val.trace) F

namespace IsTraceLimit

variable [PadicIso ℓ] {r : GalRep ℓ E m} {A : ClosurePlace} {F : Filter I}
  {a : (η : I) → ι η → PadicAlgCl ℓ} {ρ : (η : I) → ι η → PadicRep Gal(Ω/E) ℓ}

lemma _root_.New.Period.nonempty_adicBasis_span_natCast (p : ℕ) [ThePrime p] :
    Nonempty (Lift.AdicBasis (Ideal.span {(p : ℤ_[p])}) Amax) := by sorry

lemma eventually_norm_trace_sub_le (h : IsTraceLimit r A F a ρ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ η : I in F, ∀ y : ℤ_[ℓ][Gal(Ω/E)],
      ‖(groupRingHom ⟨r⟩ y).trace - ∑ i : ι η, a η i * (groupRingHom (ρ η i) y).trace‖ ≤ ε := by sorry

lemma finite_setOf_jump_approx_ne_zero (h : IsTraceLimit r A F a ρ) [PadicPlaceEmbedding E A ℓ] :
    {k : ℤ | ∃ (η : I) (i : ι η) (γ : PadicAlgCl ℓ →ₐ[ℤ_[ℓ]] ℂ_[ℓ]),
      jump (decompRep (ρ η i).rep A) γ k ≠ 0}.Finite := by sorry

variable [NeBot F]

lemma exists_isCrystallineUpTo_tateTwistHom (h : IsTraceLimit r A F a ρ)
    [PadicPlaceEmbedding E A ℓ] :
    ∃ d : ℕ, IsCrystallineUpTo (2 * d) (viaGroupRing (tateTwistHom A d) ⟨r⟩) ∧
      ∀ (η : I) (i : ι η), IsCrystallineUpTo (2 * d) (viaGroupRing (tateTwistHom A d) (ρ η i)) := by sorry

lemma isCrystalline (h : IsTraceLimit r A F a ρ) [PadicPlaceEmbedding E A ℓ] :
    IsCrystalline (decompRep r A) := by sorry

theorem isGoodAt (h : IsTraceLimit r A F a ρ) : IsGoodAt r A := by sorry

theorem tendsto_jump (h : IsTraceLimit r A F a ρ) [PadicPlaceEmbedding E A ℓ]
    (γ : PadicAlgCl ℓ →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) (w : ℤ) :
    Tendsto (fun η : I ↦ ∑ i : ι η, a η i * jump (decompRep (ρ η i).rep A) γ w) F
      (nhds (jump (decompRep r A) γ w)) := by sorry

theorem jumpsRelAt (h : IsTraceLimit r A F a ρ) {R R' : ℕ → ℕ → Prop} {J : (E →+* ℂ) → Multiset ℤ}
    {J' : (η : I) → ι η → (E →+* ℂ) → Multiset ℤ}
    (h_jump : ∀ (η : I) (i : ι η), JumpsRelAt (ρ η i).rep A R' (J' η i))
    (h_rel : ∀ (τ : E →+* ℂ) (u : ℤ) (x : (η : I) → ι η → ℕ) (n : ℕ),
      (∀ (η : I) (i : ι η), R' ((J' η i τ).count u) (x η i)) →
      Tendsto (fun η : I ↦ ∑ i : ι η, a η i * x η i) F (nhds n) →
      R ((J τ).count u) n) :
    JumpsRelAt r A R J := by sorry

lemma eq_zero_of_relation (h : IsTraceLimit r A F a ρ) {n : ℕ} {P : (PadicAlgCl ℓ)[X]}
    {Q : (η : I) → ι η → (PadicAlgCl ℓ)[X]}
    (h_coeff : ∀ l : ℕ, TendstoUniformly
        (fun (η : I) (g : Gal(Ω/E)) ↦
          ∑ i : ι η, a η i * (Q η i).coeff l * ((ρ η i).rep g).val.trace)
        (fun g : Gal(Ω/E) ↦ P.coeff l * (r g).val.trace) F)
    (y : I → ℕ → ℤ_[ℓ][Gal(Ω/E)])
    (hy_rel : ∀ (θ : I) (x : ι θ),
      ∑ l ∈ range n, (Q θ x).coeff l • groupRingHom (ρ θ x) (y θ l) = 0)
    {M : Matrix m m (PadicAlgCl ℓ)}
    (hM_eq : ∀ θ : I,
      (∑ l ∈ range n, P.coeff l • groupRingHom ⟨r⟩ (y θ l) : Matrix m m (PadicAlgCl ℓ)) = M) :
    M = 0 := by sorry

omit [PadicIso ℓ] in

private lemma periodTensorMap_sum_lTensor_eq [L : PadicPlaceEmbedding E A ℓ] {s : Gal(Ω/E)}
    (hs : s ∈ decompGroup Gal(Ω/E) A) {k d n : ℕ} (hw : IsWeilPair (L.toGp ⟨s, hs⟩) k)
    {σ : PadicRep Gal(Ω/E) ℓ}
    (h_twist : IsCrystallineUpTo (2 * d) (viaGroupRing (tateTwistHom A d) σ))
    (h_crys : IsCrystalline (decompRep σ.rep A)) {T : Type} [Ring T] [Algebra ℤ_[ℓ] T]
    (u : T →ₐ[ℤ_[ℓ]] Matrix σ.Index σ.Index (PadicAlgCl ℓ)) (δ : Amax)
    (Y : ℕ → Amax ⊗[ℤ_[ℓ]] T) (v : σ.Index → PadicAlgCl ℓ)
    (hY : ∀ N : ℕ, periodTensorMap Amax Bmax (applyVec u.toLinearMap v) (Y N) =
      linearFrob (viaGroupRing (tateTwistHom A d) σ) (⟨s, hs⟩ ^ N) (N * k)
        (periodTensorMap Amax Bmax (applyVec u.toLinearMap v)
          ((ℓ ^ (k * d)) ^ (n - N) • δ ⊗ₜ[ℤ_[ℓ]] 1)))
    {Q : (PadicAlgCl ℓ)[X]} (hQ : Q.natDegree < n) :
    periodTensorMap Amax Bmax id (∑ N ∈ range n, lTensor Amax (Q.coeff N • applyVec u v) (Y N)) =
      (δ • (ℓ ^ (k * d) : Bmax) ^ n) • Q.eval₂ (coeffEnd (PadicAlgCl ℓ) (σ.Index → PadicAlgCl ℓ))
        (linearFrob (decompRep σ.rep A) ⟨s, hs⟩ k) (1 ⊗ₜ v) := by sorry

omit [PadicIso ℓ] in

private lemma exists_periodTensorMap_eq_and_lift_eq [L : PadicPlaceEmbedding E A ℓ] {s : Gal(Ω/E)}
    (hs : s ∈ decompGroup Gal(Ω/E) A) {k d n : ℕ} (hw : IsWeilPair (L.toGp ⟨s, hs⟩) k)
    {σ : PadicRep Gal(Ω/E) ℓ}
    (h_twist : IsCrystallineUpTo (2 * d) (viaGroupRing (tateTwistHom A d) σ))
    (h_crys : IsCrystalline (decompRep σ.rep A)) {T : Type} [Ring T] [Algebra ℤ_[ℓ] T]
    (q : ℤ_[ℓ][Gal(Ω/E)] →ₐ[ℤ_[ℓ]] T) (u : T →ₐ[ℤ_[ℓ]] Matrix σ.Index σ.Index (PadicAlgCl ℓ))
    (hu : ∀ z : ℤ_[ℓ][Gal(Ω/E)], u (q z) = groupRingHom σ z) (δ : Amax) (Y : ℕ → Amax ⊗[ℤ_[ℓ]] T)
    (hY : ∀ (N : ℕ) (v : σ.Index → PadicAlgCl ℓ),
      periodTensorMap Amax Bmax (applyVec u.toLinearMap v) (Y N) =
        linearFrob (viaGroupRing (tateTwistHom A d) σ) (⟨s, hs⟩ ^ N) (N * k)
          (periodTensorMap Amax Bmax (applyVec u.toLinearMap v)
            ((ℓ ^ (k * d)) ^ (n - N) • δ ⊗ₜ[ℤ_[ℓ]] 1)))
    (y : (Amax →ₗ[ℤ_[ℓ]] ℤ_[ℓ]) → ℕ → ℤ_[ℓ][Gal(Ω/E)])
    (hy : ∀ (f : Amax →ₗ[ℤ_[ℓ]] ℤ_[ℓ]) (N : ℕ), q (y f N) = lift (lsmul ℤ_[ℓ] T ∘ₗ f) (Y N))
    {Q : (PadicAlgCl ℓ)[X]} (hQ : Q.natDegree < n) (v : σ.Index → PadicAlgCl ℓ) :
    ∃ M : Amax ⊗[ℤ_[ℓ]] (σ.Index → PadicAlgCl ℓ),
      periodTensorMap Amax Bmax id M =
        (δ • (ℓ ^ (k * d) : Bmax) ^ n) • Q.eval₂ (coeffEnd (PadicAlgCl ℓ) (σ.Index → PadicAlgCl ℓ))
          (linearFrob (decompRep σ.rep A) ⟨s, hs⟩ k) (1 ⊗ₜ v) ∧
      ∀ f : Amax →ₗ[ℤ_[ℓ]] ℤ_[ℓ], lift (lsmul ℤ_[ℓ] (σ.Index → PadicAlgCl ℓ) ∘ₗ f) M =
        (∑ N ∈ range n, Q.coeff N • groupRingHom σ (y f N)) *ᵥ v := by sorry

theorem isKilledBy (h : IsTraceLimit r A F a ρ) [L : PadicPlaceEmbedding E A ℓ] {s : Gal(Ω/E)}
    (hs : s ∈ decompGroup Gal(Ω/E) A) {k n : ℕ} {P : (PadicAlgCl ℓ)[X]}
    {Q : (η : I) → ι η → (PadicAlgCl ℓ)[X]} (hP : P.natDegree < n)
    (hQ : ∀ (η : I) (i : ι η), (Q η i).natDegree < n)
    (h_kill : ∀ (η : I) (i : ι η), PolyKillsAt (ρ η i).rep A s (Q η i))
    (h_coeff : ∀ l : ℕ, TendstoUniformly
        (fun (η : I) (g : Gal(Ω/E)) ↦
          ∑ i : ι η, a η i * (Q η i).coeff l * ((ρ η i).rep g).val.trace)
        (fun g : Gal(Ω/E) ↦ P.coeff l * (r g).val.trace) F)
    (hw : IsWeilPair (L.toGp ⟨s, hs⟩) k) :
    IsKilledBy (decompRep r A) ⟨s, hs⟩ k P := by sorry

theorem polyKillsAt (h : IsTraceLimit r A F a ρ) {s : Gal(Ω/E)} {n : ℕ} {P : (PadicAlgCl ℓ)[X]}
    {Q : (η : I) → ι η → (PadicAlgCl ℓ)[X]} (hP : P.natDegree < n)
    (hQ : ∀ (η : I) (i : ι η), (Q η i).natDegree < n)
    (h_kill : ∀ (η : I) (i : ι η), PolyKillsAt (ρ η i).rep A s (Q η i))
    (h_coeff : ∀ l : ℕ, TendstoUniformly
        (fun (η : I) (g : Gal(Ω/E)) ↦
          ∑ i : ι η, a η i * (Q η i).coeff l * ((ρ η i).rep g).val.trace)
        (fun g : Gal(Ω/E) ↦ P.coeff l * (r g).val.trace) F) :
    PolyKillsAt r A s P := by sorry

end IsTraceLimit

lemma local_clauses_of_trace_limit [PadicIso ℓ] {r : GalRep ℓ E m} {A : ClosurePlace}
    {F : Filter I} [NeBot F] {a : (η : I) → ι η → PadicAlgCl ℓ}
    {ρ : (η : I) → ι η → PadicRep Gal(Ω/E) ℓ}
    (h : IsTraceLimit r A F a ρ) {R R' : ℕ → ℕ → Prop} {J : (E →+* ℂ) → Multiset ℤ}
    {J' : (η : I) → ι η → (E →+* ℂ) → Multiset ℤ}
    (h_jump : ∀ (η : I) (i : ι η), JumpsRelAt (ρ η i).rep A R' (J' η i))
    (h_rel : ∀ (τ : E →+* ℂ) (u : ℤ) (x : (η : I) → ι η → ℕ) (n : ℕ),
      (∀ (η : I) (i : ι η), R' ((J' η i τ).count u) (x η i)) →
      Tendsto (fun η : I ↦ ∑ i : ι η, a η i * x η i) F (nhds n) →
      R ((J τ).count u) n) :
    IsGoodAt r A ∧
    JumpsRelAt r A R J ∧
    ∀ ⦃s : Gal(Ω/E)⦄ ⦃n : ℕ⦄ ⦃P : (PadicAlgCl ℓ)[X]⦄ ⦃Q : (η : I) → ι η → (PadicAlgCl ℓ)[X]⦄,
      P.natDegree < n →
      (∀ (η : I) (i : ι η), (Q η i).natDegree < n ∧ PolyKillsAt (ρ η i).rep A s (Q η i)) →
      (∀ l : ℕ, TendstoUniformly
          (fun (η : I) (g : Gal(Ω/E)) ↦
            ∑ i : ι η, a η i * (Q η i).coeff l * ((ρ η i).rep g).val.trace)
          (fun g : Gal(Ω/E) ↦ P.coeff l * (r g).val.trace) F) →
      PolyKillsAt r A s P := by sorry

end New.GaloisRep

end LocalLimit
