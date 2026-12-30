import Lib.Adelic.Reduction.DefiniteClassSums

noncomputable section

section Defs

open MeasureTheory Submodule

namespace New

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  (V : Space E n s) (e : GInf E s → ℂ) (F F' : G E s → ℂ)

abbrev typeKernel (l : NumberField.InfinitePlace E → n → ℤ) (s : n → ℤˣ) (x : GInf E s) : ℂ :=
  ∏ w : NumberField.InfinitePlace E, dsKernel (l w) (x w)

def realConv (k : GInf E s → ℂ) (F : G E s → ℂ) (g : G E s) : ℂ :=
  ∫ x : GInf E s, k x * F (g * (x, 1))

variable (E s) in

abbrev finRightRep : Representation ℂ (Gf E n) (G E s → ℂ) :=
  (rightRegular ℂ (G E s) ℂ).comp (MonoidHom.inr (GInf E s) (Gf E n))

structure ThetaKernel {n' : Type} [Fintype n'] [DecidableEq n'] {t : n' → ℤˣ}
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    (S : Space E n s) (T : Space E n' t) where

  ω : G E s × G E t →* X →L[ℂ] X

  θ : X →L[ℂ] ℂ

  continuous : Continuous ↿(ω · ·)

  rat_mul {γ : G E s} {γ' : G E t} :
      γ ∈ S.Γ → γ' ∈ T.Γ →
      ∀ (g : G E s) (k : G E t) (φ : X), θ (ω (γ * g, γ' * k) φ) = θ (ω (g, k) φ)

attribute [fun_prop] ThetaKernel.continuous

namespace Space

structure IsAutomorphic where

  continuous : Continuous F

  rat_mul : V.Γ.FixesLeft F

  exists_level : ∃ K : OpenSubgroup (Gf E n), HasLevel F K

lemma isAutomorphic_const (c : ℂ) : V.IsAutomorphic fun _ : G E s ↦ c := by sorry

def petersson : ℂ := ∫ g : G E s, starRingEnd ℂ (F g) * F' g ∂V.quotMeasure

structure IsForm extends V.IsAutomorphic F where

  bounded : ∃ C : ℝ, ∀ g : G E s, ‖F g‖ ≤ C

  realConv_eq : Integrable e → realConv e F = F

variable {V e F F'}

lemma IsAutomorphic.map₂ (hF : V.IsAutomorphic F) (hF' : V.IsAutomorphic F') (f : ℂ → ℂ → ℂ)
    (hf : Continuous ↿f := by fun_prop) :
    V.IsAutomorphic fun g : G E s ↦ f (F g) (F' g) := by sorry

lemma IsAutomorphic.conj (hF : V.IsAutomorphic F) : V.IsAutomorphic (star F) := by sorry

lemma IsAutomorphic.comp_mul_right (hF : V.IsAutomorphic F) (a : G E s) :
    V.IsAutomorphic fun g : G E s ↦ F (g * a) := by sorry

lemma IsAutomorphic.eq_zero_of_petersson_self (h : V.IsAutomorphic F)
    (hF : MemLp F 2 V.quotMeasure) (h_pet : V.petersson F F = 0) :
    F = 0 := by sorry

lemma IsForm.isBoundedMeasurable (hF : V.IsForm e F) : IsBoundedMeasurable F := by sorry

lemma IsForm.memLp (hF : V.IsForm e F) : MemLp F 2 V.quotMeasure := by sorry

lemma IsForm.comp_mul_right (hF : V.IsForm e F) (a : Gf E n) :
    V.IsForm e fun g : G E s ↦ F (g * (1, a)) := by sorry

variable (V e)

lemma isForm_zero : V.IsForm e 0 := by sorry

lemma IsForm.smul_add_smul (hF : V.IsForm e F) (hF' : V.IsForm e F') (a b : ℂ) :
    V.IsForm e (a • F + b • F') := by sorry

def formSubmodule : Submodule ℂ (G E s → ℂ) :=
  ofLinearComb {F : G E s → ℂ | V.IsForm e F} ⟨0, isForm_zero V e⟩ fun F hF F' hF' a b ↦
    show V.IsForm e (a • F + b • F') from hF.smul_add_smul V e hF' a b

def Form : Type :=
  V.formSubmodule e
  deriving AddCommGroup, Module ℂ

instance : CoeFun (V.Form e) fun _ : V.Form e ↦ G E s → ℂ := ⟨(·.val)⟩

variable {V e} in
lemma Form.isForm (F : V.Form e) : V.IsForm e F := by sorry

def Form.toL2 : V.Form e →ₗ[ℂ] Lp ℂ 2 V.quotMeasure where
  toFun F := F.isForm.memLp.toLp F
  map_add' F F' := F.isForm.memLp.toLp_add F'.isForm.memLp
  map_smul' c F := F.isForm.memLp.toLp_const_smul c

variable {V e} in

lemma Form.petersson_eq_inner_toL2 (F F' : V.Form e) :
    V.petersson F F' = inner ℂ (toL2 V e F) (toL2 V e F') := by sorry

instance peterssonCore : InnerProductSpace.Core ℂ (V.Form e) where
  inner F F' := V.petersson F F'
  conj_inner_symm F F' := by simp only [Form.petersson_eq_inner_toL2, inner_conj_symm]
  re_inner_nonneg F := by simp only [Form.petersson_eq_inner_toL2, inner_self_nonneg]
  add_left F F' F'' := by simp only [Form.petersson_eq_inner_toL2, map_add, inner_add_left]
  smul_left F F' c := by simp only [Form.petersson_eq_inner_toL2, map_smul, inner_smul_left]
  definite F hF := Subtype.ext (F.isForm.eq_zero_of_petersson_self F.isForm.memLp hF)

instance : NormedAddCommGroup (V.Form e) := (peterssonCore V e).toNormedAddCommGroup

instance : InnerProductSpace ℂ (V.Form e) := .ofCore (peterssonCore V e).toCore

def formRep : Representation ℂ (Gf E n) (V.Form e) :=
  (finRightRep E s).subrepresentation (V.formSubmodule e)
    fun a _ hF ↦ IsForm.comp_mul_right hF a

end Space

end New

end Defs

section Growth

open Matrix.Norms.L2Operator

namespace New.Space

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} {V : Space E n s} {F M : G E s → ℂ} {B : ℕ} {K : Set (G E s)}

theorem one_le_height (g : G E s) : 1 ≤ V.height g := by sorry

@[simp]
theorem height_pos (g : G E s) : 0 < V.height g := by sorry

theorem exists_height_le_mul (hK : IsCompact K) :
    ∃ C ≥ (1 : ℝ), ∀ (γ : U V.J) (g k : G E s),
      g⁻¹ * V.ratEmbed γ * k ∈ K → V.height k ≤ C * V.height g := by sorry

theorem exists_mul_height_pow_le (hK : IsCompact K) (C : ℝ) :
    ∃ D : ℝ, ∀ᵉ (g : G E s) (γ ∈ V.Γ), γ * g ∈ K → C * V.height g ^ B ≤ D := by sorry

theorem IsRapid.bounded (hF : V.IsRapid F) : ∃ C : ℝ, ∀ g : G E s, ‖F g‖ ≤ C := by sorry

lemma IsRapid.mul (hF : V.IsRapid F) (hM : V.IsModerate M) : V.IsRapid (M * F) := by sorry

theorem IsRapid.comp_mul_right (hF : V.IsRapid F) {x : G E s} :
    V.IsRapid fun g : G E s ↦ F (g * x) := by sorry

theorem IsRapid.integrable (hF : V.IsRapid F) (h_cont : Continuous F) :
    MeasureTheory.Integrable F V.quotMeasure := by sorry

theorem IsRapid.smul_add_smul {F' : G E s → ℂ} (hF : V.IsRapid F) (hF' : V.IsRapid F')
    (a b : ℂ) : V.IsRapid (a • F + b • F') := by sorry

noncomputable def rapidFunctions : Subrepresentation (finRightRep E s) where
  toSubmodule :=
    Submodule.ofLinearComb {F : G E s → ℂ | V.IsAutomorphic F ∧ V.IsRapid F}
      ⟨0, V.isAutomorphic_const 0, fun B ↦ ⟨0, by simp⟩⟩
      fun F ⟨hF_aut, hF_rapid⟩ F' ⟨hF'_aut, hF'_rapid⟩ a b ↦
        ⟨hF_aut.map₂ hF'_aut fun z w ↦ a * z + b * w, hF_rapid.smul_add_smul hF'_rapid a b⟩
  apply_mem_toSubmodule a _ := fun ⟨hF_aut, hF_rapid⟩ ↦
    ⟨hF_aut.comp_mul_right (1, a), hF_rapid.comp_mul_right⟩

theorem star_mem_rapidFunctions (hF : F ∈ V.rapidFunctions) : star F ∈ V.rapidFunctions := by sorry

end New.Space

end Growth

namespace New.Space

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} {V : Space E n s} {F : G E s → ℂ}

lemma isRapid_of_isCocompact (hF : Continuous F) (h_inv : V.Γ.FixesLeft F)
    (h_cocompact : V.Γ.IsCocompact) : V.IsRapid F := by sorry

lemma IsAutomorphic.mem_rapidFunctions (hF : V.IsAutomorphic F)
    (h_definite : ∀ i j : n, s i = s j) : F ∈ V.rapidFunctions := by sorry

end New.Space

end
