import Lib.ClassField.HeckeL.EulerProduct
import Lib.ClassField.Local.ArtinMap
import Lib.Cohomology.Etale.Basic
import Lib.Weil.Construction.FiniteMultiplier

noncomputable section

namespace New

namespace AlgHeckeChar

open NumberField Finset

variable {K : Type} [Field K] [NumberField K] (θ : AlgHeckeChar K) (y : (𝔸f K)ˣ)

theorem exists_pow_eq_prod :
    ∃ N > (0 : ℕ), ∃ γ : Kˣ,
      y ^ N / principalIdele γ ∈ idelesUnitOff ∅ ∧
      (θ.val.fst y : ℂ) ^ N = ∏ τ : K →+* ℂ, τ γ ^ (-θ.val.snd.toAdd τ) := by sorry

theorem prod_norm_map_embeddings_eq_inv_finIdeleAbs_pow {N : ℕ} {γ : Kˣ}
    (h_unit : y ^ N / principalIdele γ ∈ idelesUnitOff ∅) (σ : ℂ →+* ℂ) :
    ∏ τ : K →+* ℂ, ‖σ (τ γ)‖ = (finIdeleAbs y ^ N)⁻¹ := by sorry

theorem norm_map_eq_sqrt_finIdeleAbs_zpow [IsCMField K] {j : ℤ}
    (hj : ∀ τ : K →+* ℂ, θ.val.snd.toAdd τ + θ.val.snd.toAdd (star τ) = j) (σ : ℂ →+* ℂ) :
    ‖σ (θ.val.fst y)‖ = √(finIdeleAbs y) ^ j := by sorry

theorem norm_padic_eq_prod {p : ℕ} [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) :
    ‖ι (θ.val.fst y)‖ =
      ∏ τ : K →+* ℂ, ‖adeleExtension (ι.comp τ) y.val‖ ^ (-θ.val.snd.toAdd τ) := by sorry

theorem norm_padic_eq_one {p : ℕ} [Fact p.Prime] (ι : ℂ →+* ℂ_[p])
    (hy : ∀ w : FinPlace K, (p : 𝓞 K) ∈ w.asIdeal → Valued.v (y.val w) = 1) :
    ‖ι (θ.val.fst y)‖ = 1 := by sorry

def conjugateBy (σ : ℂ ≃+* ℂ) : AlgHeckeChar K where
  val :=
    ((Units.map σ.toMonoidHom).comp θ.val.fst,
      Multiplicative.ofAdd fun τ ↦ θ.val.snd.toAdd (σ.symm.toRingHom.comp τ))
  property := by
    obtain ⟨h_open, h_principal⟩ := θ.property
    have h_ker : θ.val.fst.ker ≤ ((Units.map σ.toMonoidHom).comp θ.val.fst).ker :=
      fun y (hy : θ.val.fst y = 1) ↦ by simp [hy]
    refine ⟨Subgroup.isOpen_mono h_ker h_open, fun x ↦ ?_⟩

    let e : (K →+* ℂ) ≃ (K →+* ℂ) :=
      { toFun τ := σ.toRingHom.comp τ
        invFun τ := σ.symm.toRingHom.comp τ
        left_inv τ := by simp [← RingHom.comp_assoc]
        right_inv τ := by simp [← RingHom.comp_assoc] }
    rw [← e.prod_comp]
    simp [e, h_principal, ← RingHom.comp_assoc]

lemma conjugateBy_apply (σ : ℂ ≃+* ℂ) : ((θ.conjugateBy σ).val.fst y : ℂ) = σ (θ.val.fst y) := by sorry

lemma conjugateBy_exponent (σ : ℂ ≃+* ℂ) (τ : K →+* ℂ) :
    (θ.conjugateBy σ).val.snd.toAdd (σ.toRingHom.comp τ) = θ.val.snd.toAdd τ := by sorry

end AlgHeckeChar

section ToAlgebraic

open Finset Complex Real Variety

variable {E : Type _} [Field E] [CMType E] {ψ : (𝔸f E)ˣ →* ℂˣ} {m : (E →+* ℂ) → ℤ} {k : ℤ}

def IsHeckeOfType.toAlgebraic
    (hk : ∀ w : NumberField.InfinitePlace E, m (Φ w) + m (star (Φ w)) = k)
    (H : IsHeckeOfType ψ fun w : NumberField.InfinitePlace E ↦ m (Φ w) - m (star (Φ w))) :
    AlgHeckeChar E where
  val :=
    (ψ *
        MonoidHom.toHomUnits (G := (𝔸f E)ˣ) (M := ℂ)
          { toFun a := √(finIdeleAbs a)
            map_one' := by simp

            map_mul' := id (by simp [finIdeleAbs]) } ^ k,
      Multiplicative.ofAdd m)
  property := by
    obtain ⟨h_open, h_principal⟩ := H
    refine ⟨?_, fun x ↦ ?_⟩
    ·

      refine (ψ.ker ⊓ idelesUnitOff ∅).isOpen_mono (fun y hy ↦ ?_)
        (h_open.and (isOpen_idelesUnitOff _))
      obtain ⟨hy_ker, hy_unit⟩ := hy
      ext
      simp [show ψ y = 1 from hy_ker,
        show finIdeleAbs y = 1 from ideleAbs_finIdeleIncl_eq_one hy_unit]
    ·

      have h_place (w : NumberField.InfinitePlace E) :
          (Φ w x / ‖Φ w x‖) ^ (m (Φ w) - m (star (Φ w))) * ‖Φ w x‖ ^ k =
            Φ w x ^ m (Φ w) * starRingEnd ℂ (Φ w x) ^ m (star (Φ w)) := by
        simp [← hk w, div_zpow, zpow_add₀, zpow_sub₀, field, ← mul_zpow, mul_conj', sq]

      have h_psi := eq_inv_of_mul_eq_one_left (h_principal x)
      have h_sqrt : √|(Algebra.norm ℚ (x : E) : ℝ)| =
          ∏ w : NumberField.InfinitePlace E, ‖Φ w x‖ := by
        simp [abs_norm_eq_prod_norm_sq, sqrt_prod]

      simp [h_psi, h_sqrt, prod_embeddings_eq_prod_pairs, ← prod_zpow, ← mul_inv,
        ← prod_mul_distrib, h_place]

@[simp]
lemma IsHeckeOfType.toAlgebraic_locIdele
    (hk : ∀ w : NumberField.InfinitePlace E, m (Φ w) + m (star (Φ w)) = k)
    (H : IsHeckeOfType ψ fun w : NumberField.InfinitePlace E ↦ m (Φ w) - m (star (Φ w)))
    (w : FinPlace E) (x : (LocField w)ˣ) :
    ((H.toAlgebraic hk).val.fst (locIdele w x)).val =
      ψ (locIdele w x) * √w.q ^ (k * (Valued.v x.val).log) := by sorry

lemma HeckeChar.isHeckeOfType_finPart {n : NumberField.InfinitePlace E → ℤ} (χ : HeckeChar E)
    (h_inf : ∀ z : (NumberField.InfinitePlace E → ℂ)ˣ,
      χ.val (Units.map (MonoidHom.inl (NumberField.InfinitePlace E → ℂ) (𝔸f E)) z) =
        ∏ w : NumberField.InfinitePlace E, (z.val w / ‖z.val w‖) ^ n w) :
    IsHeckeOfType χ.finPart n := by sorry

end ToAlgebraic

namespace AutChar.HasWeight

open NumberField Finset Complex Variety

section BaseChangeType

variable {E : Type*} [Field E] [CMType E] {e : InfinitePlace E → ℤ} {ν : AutChar E}
  {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ}

lemma baseChange_apply_inf [h : ν.HasWeight e ψ] (z : (NumberField.InfinitePlace E → ℂ)ˣ) :
    ν.baseChange.val (Units.map (MonoidHom.inl (NumberField.InfinitePlace E → ℂ) (𝔸f E)) z) =
      ∏ w : NumberField.InfinitePlace E, (z.val w / ‖z.val w‖) ^ (2 • e) w := by sorry

lemma isHeckeOfType [h : ν.HasWeight e ψ] : IsHeckeOfType ν.baseChange.finPart (2 • e) := by sorry

end BaseChangeType

variable {E : Type} [Field E] [CMType E] {μ : AutChar E} {e : InfinitePlace E → ℤ}
  {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ}

open scoped Classical in

def baseChangeAlgebraic (h : μ.HasWeight e ψ) : AlgHeckeChar E :=
  IsHeckeOfType.toAlgebraic (k := 0)
    (m := fun σ : E →+* ℂ ↦
      if σ = Φ (InfinitePlace.mk σ) then e (InfinitePlace.mk σ) else -e (InfinitePlace.mk σ))
    (by simp)
    (μ.baseChange.isHeckeOfType_finPart fun z ↦ by simp [h.baseChange_apply_inf z, two_mul])

lemma baseChangeAlgebraic_exponent (h : μ.HasWeight e ψ) (w : InfinitePlace E) :
    h.baseChangeAlgebraic.val.snd.toAdd (Φ w) = e w ∧
    h.baseChangeAlgebraic.val.snd.toAdd (star (Φ w)) = -e w := by sorry

lemma exists_baseChangeAlgebraic_apply_eq (h : μ.HasWeight e ψ) (u : unitary (𝔸 E))
    (hu : (u : 𝔸 E).fst = 1) :
    ∃ y : (𝔸f E)ˣ,
      (u : 𝔸 E).snd = y.val * star (y⁻¹).val ∧
      (h.baseChangeAlgebraic.val.fst y : ℂ) = μ.val u := by sorry

lemma norm_map_eq_one [h : μ.HasWeight e ψ] (u : unitary (𝔸 E)) (hu : (u : 𝔸 E).fst = 1)
    {F : Type*} [FunLike F ℂ ℂ] [RingHomClass F ℂ ℂ] (σ : F) :
    ‖σ (μ.val u)‖ = 1 := by sorry

lemma norm_padic_eq_prod {p : ℕ} [Fact p.Prime] (h : μ.HasWeight e ψ) (ι : ℂ →+* ℂ_[p])
    (u : unitary (𝔸 E)) (hu : (u : 𝔸 E).fst = 1) :
    ‖ι (μ.val u)‖ =
      ∏ τ : InfinitePlace E, ‖adeleExtension (ι.comp (Φ τ)) (u : 𝔸 E).snd‖ ^ (-e τ) := by sorry

end AutChar.HasWeight

namespace WeilData

open NumberField Finset Variety

variable {E : Type} [Field E] [CMType E] [WeilData E]

open scoped Classical in

def chiFinAlgebraic : AlgHeckeChar E :=
  IsHeckeOfType.toAlgebraic (k := -1)
    (m := fun σ : E →+* ℂ ↦ if σ = Φ (InfinitePlace.mk σ) then 0 else -1)
    (by simp)
    ((υ : HeckeChar E).isHeckeOfType_finPart fun z ↦ by
      simpa using υ_unit (z.map (MonoidHom.inl (InfinitePlace E → ℂ) (𝔸f E)))
        ⟨one_mem _, one_mem _⟩)

lemma chiFinAlgebraic_apply (x : (𝔸f E)ˣ) :
    (chiFinAlgebraic.val.fst x : ℂ) = chiFin x := by sorry

lemma chiFinAlgebraic_exponent (w : InfinitePlace E) :
    chiFinAlgebraic.val.snd.toAdd (Φ w) = 0 ∧
    chiFinAlgebraic.val.snd.toAdd (star (Φ w)) = -1 := by sorry

lemma exists_chiFin_pow_eq_prod (x : (𝔸f E)ˣ) :
    ∃ n > (0 : ℕ), ∃ y : Eˣ,
      (∀ w : FinPlace E, Valued.v ((x ^ n).val w) = Valued.v ((principalIdele y).val w)) ∧
      chiFin x ^ n = ∏ v : InfinitePlace E, Φ v (starRingEnd E y) := by sorry

lemma norm_map_chiFin {p : ℕ} [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) (x : (𝔸f E)ˣ) :
    ‖ι (chiFin x)‖ = ∏ v : InfinitePlace E, ‖adeleExtension (weightEmbedding ι v) x.val‖ := by sorry

end WeilData

end New

end
