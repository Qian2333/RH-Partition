import Lib.General.NumberTheory.FrobeniusOrbits
import Lib.Weil.Construction.FiniteMultiplier
import Lib.Weil.Construction.WeilOperators

noncomputable section

namespace New.stdLattice

section FiniteCocycle

open MeasureTheory Matrix NumberField Submodule Set Function

universe u_1 u_2

variable {E : Type u_1} {ι : Type u_2} [Field E] [CMType E]
  [WeilData E] [Fintype ι] [DecidableEq ι]

noncomputable def finProjAction :
    Σ c : Gf E ι → Gf E ι → ℂ,
      (finHeisenberg E ι).MultiplierAction (latticeMeasure E ι) finVac (Gf E ι) c where
  fst g h :=
    finMultiplier g * finMultiplier h * finMultiplier (g * h)⁻¹ *
      ∫ x : ι → 𝔸f E, ∫ y : ι → 𝔸f E, finVac (h • x) * finVac ((g * h) • y) * (finHeisenberg E ι).β
        x y *
        finVac (x + y) ∂latticeMeasure E ι ∂latticeMeasure E ι
  snd :=
    { beta_smul := by simp [finHeisenberg, HSMul.hSMul, SMul.smul]

      measurePreserving g :=
        ⟨by fun_prop, (map_mulVec_haar_finAdele ..).trans (by simp [g.finIdeleAbs_det])⟩
      Δ := finMultiplier
      continuous_delta := by

        refine (isLocallyConstant_of_eventually_mul
          ((isOpen_stdLevel.eventually_mem (one_mem _)).mono fun k hk g ↦ ?_)).continuous
        simpa using! glMultiplier_mul_of_mem g (one_mem _) hk
      Δ_one := finMultiplier_eq_one_of_mem (one_mem (stdLevel E ι))
      Δ_inv := finMultiplier_inv
      cocycle _ _ := rfl }

open scoped Classical in

lemma cocycleIntegrand_eq (g s : Gf E ι) (x y : ι → 𝔸f E) :
    finVac (s • x) * finVac ((g * s) • y) * (finHeisenberg E ι).β x y * finVac (x + y) =
      if x + y ∈ stdLattice E ι ∧ s • x ∈ stdLattice E ι ∧ (g * s) • y ∈ stdLattice E ι then
        selfDualAddChar E (star traceOneAdele * star y ⬝ᵥ x) else 0 := by sorry

lemma selfDualAddChar_traceOne_dot_congr (g s : Gf E ι) {x₁ x₂ y₁ y₂ : ι → 𝔸f E}
    (hx : x₁ + x₂ ∈ stdLattice E ι) (hy : y₁ + y₂ ∈ stdLattice E ι)
    (hsx : s • x₁ ∈ stdLattice E ι) (hsy : s • y₁ ∈ stdLattice E ι)
    (hgsx : (g * s) • x₂ ∈ stdLattice E ι) (hgsy : (g * s) • y₂ ∈ stdLattice E ι)
    (hd₁ : -x₁ + y₁ ∈ stdLattice E ι) (hd₂ : -x₂ + y₂ ∈ stdLattice E ι) :
    selfDualAddChar E (star traceOneAdele * star y₂ ⬝ᵥ y₁) = selfDualAddChar E
      (star traceOneAdele * star x₂ ⬝ᵥ x₁) := by sorry

def cocycleSubmodule {E : Type u_1} [Field E] [NumberField E] [IsCMField E]
    (g s : Gf E ι) : Submodule (Ô E) ((ι → 𝔸f E) × (ι → 𝔸f E)) :=
  (intVectors (Ô E) ι).comap (.coprod 1 1) ⊓
    ((intVectors (Ô E) ι).comap (s.1.1 • .id)).prod ((intVectors (Ô E) ι).comap ((g * s).1 • .id))

lemma measureReal_prod_inter_cocycleSubmodule (g s : Gf E ι) :
    ((latticeMeasure E ι).prod (latticeMeasure E ι)).real
        (((intVectors (Ô E) ι).prod (intVectors (Ô E) ι)).toAddSubgroup ∩
          (cocycleSubmodule g s).toAddSubgroup) =
      (‖finMultiplier s‖ ^ 2)⁻¹ * (‖finMultiplier (g * s)‖ ^ 2)⁻¹ := by sorry

lemma finMultiplier_mul_smul_mul_eq (g s : Gf E ι) (z : ℂ) :
    finMultiplier g * finMultiplier s * finMultiplier (g * s)⁻¹ *
        (((‖finMultiplier s‖ ^ 2)⁻¹ * (‖finMultiplier (g * s)‖ ^ 2)⁻¹ : ℝ) • z) *
          finMultiplier s⁻¹ * finMultiplier (g * s) = z * finMultiplier g := by sorry

lemma exists_gauss_sum_finProjAction (g s : Gf E ι) :
    ∃ (Q : ModuleCat.{max u_1 u_2} (Ô E)) (_ : Fintype Q) (γ : Q → 𝔸f E),

      finProjAction.1 g s * finMultiplier s⁻¹ * finMultiplier (g * s) =
        (∑ q : Q, selfDualAddChar E (γ q)) * finMultiplier g ∧
      ∀ (t : Ô E) (q : Q),

        selfDualAddChar E (γ (t • q)) = selfDualAddChar E (star (t : 𝔸f E) * t * γ q) ∧

        ((t : 𝔸f E) • ((s⁻¹ : Gf E ι) : Matrix ι ι (𝔸f E)) ∈ (Ô E).matrix → t • q = 0) := by sorry

end FiniteCocycle

section FiniteCocycleTrivial

open Complex NumberField Gf ComplexOrder WeilData AddChar Weil Heisenberg IsVacuum

variable {E ι : Type*} [Field E] [CMType E] [Fintype ι] [DecidableEq ι] [WeilData E]

lemma finProjAction_cocycle_eq_one_of_mem ⦃s : Gf E ι⦄ (hs : s ∈ stdLevel E ι) (g : Gf E ι) :
    finProjAction.1 g s = 1 := by sorry

lemma norm_cocycle_eq_one (g s : Gf E ι) : ‖finProjAction.1 g s‖ = 1 := by sorry

lemma finMultiplier_div_nonneg_of_isSplit {w : FinPlace E} (hw : w.IsSplit) {a s : Gf E ι}
    (ha : a ∈ supportedOn ι {w}) (hs : s ∈ supportedOn ι {w}) :
    0 ≤ finMultiplier a / finMultiplier (a * s) / finMultiplier s⁻¹ := by sorry

lemma exists_finMultiplier_eq_neg_pow {w : FinPlace E} (hw : star w = w) {r : ℕ}
    (hr : r ^ 2 = w.q) {x : Gf E ι} (hx : x ∈ supportedOn ι {w}) :
    ∃ n : ℕ, finMultiplier x = (-(r : ℂ)) ^ n := by sorry

lemma eq_one_of_gauss_sum_of_inert {w : FinPlace E} (hw : star w = w) {Q : Type*}
    [AddCommGroup Q] [Module (Ô E) Q] [Fintype Q] {γ : Q → 𝔸f E}
    (h_smul : ∀ (t : Ô E) (q : Q),
      selfDualAddChar E (γ (t • q)) = selfDualAddChar E (star (t : 𝔸f E) * t * γ q))
    (h_kill : ∀ q : Q, (⟨idem (star {w})ᶜ, idem_mem_Ô (star {w})ᶜ⟩ : Ô E) • q = 0)
    {r : ℕ} (hr_sq : r ^ 2 = w.q) (hr_mod : r % 4 = 3) {k m : ℕ} {c : ℂ} (hc : ‖c‖ = 1)
    (h_eq : c * (-(r : ℂ)) ^ k = (∑ q : Q, selfDualAddChar E (γ q)) * (-(r : ℂ)) ^ m) :
    c = 1 := by sorry

lemma mem_cocycleRadical ⦃s : Gf E ι⦄ :
    s ∈ cocycleRadical finProjAction.2 (finProjAction_cocycle_eq_one_of_mem (by simp)) := by sorry

def _root_.New.finAction : (finHeisenberg E ι).MultiplierAction (latticeMeasure E ι) finVac
  (Gf E ι) :=
  { finProjAction.2 with cocycle g _ := mem_cocycleRadical g }

end FiniteCocycleTrivial

end New.stdLattice

end
