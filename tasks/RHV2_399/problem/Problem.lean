import Lib.GaloisRep.Pseudocharacter.SemisimpleRepresentations
import Lib.General.NumberTheory.PadicLimitsValuation
import Lib.PadicHodge.Kisin.PeriodMatrixFrame
import Lib.PadicHodge.RadiusLemma

namespace New.Period

open TensorProduct Module

variable {p : ℕ} [ThePrime p]
  {Γ T R : Type} [Group Γ] [OverGp Γ p] [AddCommGroup T] [Module ℤ_[p] T] [CommRing R] [Module R T]
  [Algebra ℤ_[p] R] [IsScalarTower ℤ_[p] R T]

lemma periodTensorMap_injective [Flat ℤ_[p] T] :
    Function.Injective (periodTensorMap Amax Bmax (LinearMap.id : T →ₗ[ℤ_[p]] T)) := by sorry

def IsCrystallineUpTo (h : ℕ) (ρ : Representation R Γ T) : Prop :=
  IsCrystalline ρ ∧ ∀ (γ : R →ₐ[ℤ_[p]] ℂ_[p]) (k : ℤ), jump ρ γ k ≠ 0 → 0 ≤ k ∧ k ≤ h

structure PadicRep (Γ : Type*) [Group Γ] (p : ℕ) [ThePrime p] where

  {Index : Type}

  [fintypeIndex : Fintype Index]
  [decEqIndex : DecidableEq Index]

  rep : Γ →* GL Index (PadicAlgCl p)

attribute [instance] PadicRep.fintypeIndex PadicRep.decEqIndex

noncomputable abbrev applyVec {m : Type*} [Fintype m] (u : T →ₗ[ℤ_[p]] Matrix m m (PadicAlgCl p))
    (v : m → PadicAlgCl p) : T →ₗ[ℤ_[p]] m → PadicAlgCl p :=
  (Matrix.mulVecBilin ℤ_[p] ℤ_[p]).flip v ∘ₗ u

end New.Period

section UniformBound

open New.Period TensorProduct Matrix Module Submodule MulSemiringAction Function algebraMap

lemma New.Lift.uniform_period_bound {p : ℕ} [ThePrime p] (Γ : Type) [Group Γ] [OverGp Γ p] (h : ℕ) :
    ∃ a : Amax, IsUnit (a : Bmax) ∧
      ∀ {T ι : Type} [AddCommGroup T] [Module ℤ_[p] T] [Fintype ι] [DecidableEq ι]
        (e : Basis ι ℤ_[p] T) {ρ : Representation ℤ_[p] Γ T}, IsCrystallineUpTo h ρ →

        (∀ t : T, a ⊗ₜ t ∈ span Amax (fixedPeriods ρ Amax ⊤)) ∧

        ∃ U U' : Matrix ι ι Amax,
          U * U' = a • 1 ∧
          ∀ g : Γ,
            ((ρ g).toMatrix e e).map ((↑) : ℤ_[p] → Amax) * U.map (fun x : Amax ↦ toGp g • x) =
              U := by sorry

end UniformBound

section CrystallineLimit

namespace New.Period

open TensorProduct Matrix MonoidAlgebra Submodule Finset LinearMap Algebra Module Lift nsmulRange
  NeZero ContinuousMap Set Metric IsLocalRing PadicInt WittVector

variable {p : ℕ} [ThePrime p]
  {G Δ κ I : Type} [Group G] [Group Δ] [OverGp Δ p] [TopologicalSpace G] [CompactSpace G]
  {ι : I → Type} [∀ η, Finite (ι η)]
  (w : Δ →* ℤ_[p][G]) (σ : PadicRep G p) {R : PadicRep G p}

noncomputable abbrev groupRingHom : ℤ_[p][G] →ₐ[ℤ_[p]] Matrix σ.Index σ.Index (PadicAlgCl p) :=
  MonoidAlgebra.lift ℤ_[p] (Matrix σ.Index σ.Index (PadicAlgCl p)) G
    ((Units.coeHom (Matrix σ.Index σ.Index (PadicAlgCl p))).comp σ.rep)

noncomputable abbrev viaGroupRing : Representation (PadicAlgCl p) Δ (σ.Index → PadicAlgCl p) :=
  matrixRep ((groupRingHom σ).toMonoidHom.comp w).toHomUnits

variable (Δ) in

structure IsFiniteGroupRingQuotient (τ : κ → PadicRep G p) (T : AlgCat ℤ_[p])
    (q : ℤ_[p][G] →ₐ[ℤ_[p]] T)
    (u : ∀ s : κ, T →ₐ[ℤ_[p]] Matrix (τ s).Index (τ s).Index (PadicAlgCl p)) : Prop where

  free : Free ℤ_[p] T

  finite : Module.Finite ℤ_[p] T

  surjective : (⇑q).Surjective

  factors : ∀ (s : κ) (y : ℤ_[p][G]), u s (q y) = groupRingHom (τ s) y

  apply_eq_zero_iff : ∀ y : ℤ_[p][G], q y = 0 ↔ ∀ s : κ, groupRingHom (τ s) y = 0

  isCrystallineUpTo : ∀ {h : ℕ} {w : Δ →* ℤ_[p][G]},
    (∀ s : κ, IsCrystallineUpTo h (viaGroupRing w (τ s))) →
      IsCrystallineUpTo h (actionRep ℤ_[p] T (q.toMonoidHom.comp w))

variable (Δ) in

lemma exists_finite_groupRing_quotient [IsTopologicalGroup G] [Finite κ] {τ : κ → PadicRep G p}
    (hτ : ∀ s : κ, Continuous (τ s).rep) :
    ∃ (T : AlgCat ℤ_[p]) (q : ℤ_[p][G] →ₐ[ℤ_[p]] T)
        (u : ∀ s : κ, T →ₐ[ℤ_[p]] Matrix (τ s).Index (τ s).Index (PadicAlgCl p)),
      IsFiniteGroupRingQuotient Δ τ T q u := by sorry

lemma exists_pos_mem_pow_of_norm_trace_le (hR : Continuous R.rep) (hR_nondeg : IsTraceNondeg R.rep)
    {T : Type*} [Ring T] [Algebra ℤ_[p] T] [Free ℤ_[p] T] [Module.Finite ℤ_[p] T]
    {q : ℤ_[p][G] →ₐ[ℤ_[p]] T} {u : T →ₐ[ℤ_[p]] Matrix R.Index R.Index (PadicAlgCl p)}
    (hq : (⇑q).Surjective) (hu : ∀ y : ℤ_[p][G], u (q y) = groupRingHom R y)
    (hq_ker : ∀ y : ℤ_[p][G], groupRingHom R y = 0 → q y = 0) (k : ℕ) :
    ∃ ε > (0 : ℝ), ∀ t : T, (∀ g : G, ‖(u t * R.rep g).trace‖ ≤ ε) → t ∈ nsmulRange (p ^ k) T := by sorry

lemma linearIndependent_of_mem_fixedPeriods {c : Chart} (hc : c.IsChartOf (Γ := Δ) OverGp.toGp)
    [Algebra (WittFq c.f) Amax]
    (halg : ∀ a : WittFq c.f, algebraMap Amax Bmax (algebraMap (WittFq c.f) Amax a) =
      algebraMap Ainf Bmax (algebraMap (WittFq c.f) Ainf a))
    {T : Type} [AddCommGroup T] [Module ℤ_[p] T] [Flat ℤ_[p] T] {ρ : Representation ℤ_[p] Δ T}
    {n : Type} [Fintype n] {y : n → Amax ⊗[ℤ_[p]] T} (hy : ∀ i : n, y i ∈ fixedPeriods ρ Amax ⊤)
    (hy_indep : LinearIndependent (WittFq c.f) y) :
    LinearIndependent Amax y := by sorry

seal Finset.sum in

lemma finite_free_of_fixed_periods {c : Chart} (hc : c.IsChartOf (Γ := Δ) OverGp.toGp)
    [Algebra (WittFq c.f) Amax]
    (halg : ∀ a : WittFq c.f, algebraMap Amax Bmax (algebraMap (WittFq c.f) Amax a) =
      algebraMap Ainf Bmax (algebraMap (WittFq c.f) Ainf a)) {T : Type} [AddCommGroup T]
    [Module ℤ_[p] T] [Free ℤ_[p] T] [Module.Finite ℤ_[p] T] {ρ : Representation ℤ_[p] Δ T}
    {D : Submodule (WittFq c.f) (Amax ⊗[ℤ_[p]] T)} (hD : ∀ y ∈ D, y ∈ fixedPeriods ρ Amax ⊤) :
    (⇑(D.subtype.liftBaseChange Amax)).Injective ∧
      Free (WittFq c.f) D ∧ Module.Finite (WittFq c.f) D := by sorry

lemma separated_and_complete_of_free (M : Type) [AddCommGroup M] [Module Amax M] [Free Amax M]
    [Module.Finite Amax M] :
    (∀ x : M, (∀ k : ℕ, x ∈ nsmulRange (p ^ k) M) → x = 0) ∧
    ∀ s : ℕ → M, (∀ {k m : ℕ}, k ≤ m → s k - s m ∈ nsmulRange (p ^ k) M) →
      ∃ x : M, ∀ k : ℕ, s k - x ∈ nsmulRange (p ^ k) M := by sorry

lemma eq_zero_of_forall_mem_nsmulRange {M : Type} [AddCommGroup M] [Module Amax M] [Free Amax M]
    [Module.Finite Amax M] {x : M} (hx : ∀ k : ℕ, x ∈ nsmulRange (p ^ k) M) : x = 0 := by sorry

lemma exists_forall_sub_mem_nsmulRange_of_sub_mem {M : Type} [AddCommGroup M] [Module Amax M]
    [Free Amax M] [Module.Finite Amax M] {s : ℕ → M}
    (hs : ∀ {k m : ℕ}, k ≤ m → s k - s m ∈ nsmulRange (p ^ k) M) :
    ∃ x : M, ∀ k : ℕ, s k - x ∈ nsmulRange (p ^ k) M := by sorry

lemma exists_monotone_coord_support {Λ A : Type} [CommRing Λ] [AddCommGroup A] [Module Λ A]
    {I : Ideal Λ} (c : AdicBasis I A) {n : ℕ → ℕ} (b : ∀ k : ℕ, Fin (n k) → A) :
    ∃ S : ℕ → Finset c.Index, Monotone S ∧
      (∀ (k : ℕ) (i : Fin (n k)),
        b k i - ∑ s ∈ S k, c.coord s (b k i) • c.b s ∈ I ^ k • (⊤ : Submodule Λ A)) ∧
      ∀ (k : ℕ) (i : Fin (n k)) (s : c.Index), s ∉ S k → c.coord s (b k i) ∈ I ^ k := by sorry

lemma mem_span_of_forall_mem_span_preimage {Λ : Type} [CommRing Λ] [Algebra Λ Amax]
    [(Ideal.span {(p : Λ)}).IsMaximal] [IsAdicComplete (Ideal.span {(p : Λ)}) Λ] {M N : Type}
    {N' : ℕ → Type} [AddCommGroup M] [Module Amax M] [Module Λ M] [IsScalarTower Λ Amax M]
    [AddCommGroup N] [Module Amax N] [Module Λ N] [IsScalarTower Λ Amax N] [Free Amax N]
    [Module.Finite Amax N] [∀ k : ℕ, AddCommGroup (N' k)] [∀ k : ℕ, Module Amax (N' k)]
    [∀ k : ℕ, Module Λ (N' k)] [∀ k : ℕ, IsScalarTower Λ Amax (N' k)] {Q : M →ₗ[Amax] N}
    {Q' : ∀ k : ℕ, M →ₗ[Amax] N' k} {D : Submodule Λ N} [Free Λ D] [Module.Finite Λ D]
    {D' : ∀ k : ℕ, Submodule Λ (N' k)}
    (hker : ∀ (k : ℕ) (v : M), Q' k v = 0 → Q v ∈ nsmulRange (p ^ k) N)
    (hinj : ∀ k : ℕ, (⇑((D' k).subtype.liftBaseChange Amax)).Injective)
    (hanti : ∀ (k m : ℕ) (v : M), k ≤ m → Q' m v ∈ D' m → Q' k v ∈ D' k)
    (hclosed : ∀ z : N, (∀ k : ℕ, ∃ v : M, Q' k v ∈ D' k ∧ Q v - z ∈ nsmulRange (p ^ k) N) → z ∈ D)
    (hsat : ∀ (k : ℕ) (v : N), p ^ k • v ∈ D → v ∈ D) {x : M}
    (hx : ∀ k : ℕ, x ∈ span Amax (Q' k ⁻¹' D' k)) : Q x ∈ span Amax (D : Set N) := by sorry

omit [TopologicalSpace G] [CompactSpace G] [∀ η : I, Finite (ι η)] in

private lemma baseChange_mem_nsmulRange_and_eq_zero_of_eq_zero {T : AlgCat ℤ_[p]}
    {q : ℤ_[p][G] →ₐ[ℤ_[p]] T} {u : T →ₐ[ℤ_[p]] Matrix R.Index R.Index (PadicAlgCl p)}
    (hu : ∀ y : ℤ_[p][G], u (q y) = groupRingHom R y) {ε : ℕ → ℝ}
    (htrace : ∀ (k : ℕ) (t : T),
      (∀ g : G, ‖(u t * R.rep g).trace‖ ≤ ε k) → t ∈ nsmulRange (p ^ k) T)
    {X : ∀ η : I, ι η → PadicRep G p} {η : ℕ → I}
    (hη : ∀ (k : ℕ) (y : ℤ_[p][G]),
      (∀ x : ι (η k), groupRingHom (X (η k) x) y = 0) → ‖(groupRingHom R y).trace‖ ≤ ε k)
    {T' : ℕ → AlgCat ℤ_[p]} {π : ∀ k : ℕ, ℤ_[p][G] →ₐ[ℤ_[p]] T' k}
    (hπ : ∀ k : ℕ, Function.Surjective (π k))
    (hπ_ker : ∀ (k : ℕ) (y : ℤ_[p][G]), π k y = 0 ↔
      ∀ s : Σ l : Set.Iic k, ι (η l.val), groupRingHom (X (η s.fst.val) s.snd) y = 0)
    {k : ℕ} {v : Amax ⊗[ℤ_[p]] ℤ_[p][G]} (hv : (π k).toLinearMap.baseChange Amax v = 0) :
    q.toLinearMap.baseChange Amax v ∈ nsmulRange (p ^ k) (Amax ⊗[ℤ_[p]] T) ∧
      ∀ l ≤ k, (π l).toLinearMap.baseChange Amax v = 0 := by sorry

lemma isCrystalline_of_trace_limit [IsTopologicalGroup G]
    {h : ℕ} (hR : Continuous R.rep) (hR_nondeg : IsTraceNondeg R.rep)
    {X : ∀ η : I, ι η → PadicRep G p}
    (hX_crys : ∀ (η : I) (x : ι η), IsCrystallineUpTo h (viaGroupRing w (X η x)))
    (hX : ∀ (η : I) (x : ι η), Continuous (X η x).rep)
    (happrox : ∀ ε > (0 : ℝ), ∃ η : I, ∀ y : ℤ_[p][G],
      (∀ x : ι η, groupRingHom (X η x) y = 0) → ‖(groupRingHom R y).trace‖ ≤ ε) :
    IsCrystalline (viaGroupRing w R) := by sorry

end New.Period

end CrystallineLimit
