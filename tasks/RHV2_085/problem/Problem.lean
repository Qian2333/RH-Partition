import Lib.DiscreteSeries.FlenstedJensen.Defs

noncomputable section

section RepresentationDefs

open Matrix Module Norms.L2Operator

namespace New

structure GlModule (n M : Type*) [Fintype n] [AddCommGroup M] [Module ℂ M] where

  ρ : Matrix n n ℂ →ₗ[ℂ] End ℂ M

  map_bracket (X Y : Matrix n n ℂ) : ρ (X * Y - Y * X) = ρ X * ρ Y - ρ Y * ρ X

variable {n : Type} [Fintype.{0} n] [DecidableEq n]
  {X M : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [AddCommGroup M] [Module ℂ M]
variable {J : Matrix n n ℂ} (A : ℕ) (π : U J →* X →L[ℂ] X)
variable {ε : n → ℤˣ} (l : HCParam ε) (ι : M →ₗ[ℂ] X) (ρ : GlModule n M)

structure IsUnitaryRep (B : X →L⋆[ℂ] X →L[ℂ] ℂ) where

  continuous (x : X) : Continuous (π · x)

  invariant (g : U J) (x y : X) : B (π g x) (π g y) = B x y

  conj_symm (x y : X) : starRingEnd ℂ (B x y) = B y x

  pos : ∀ x ≠ (0 : X), 0 < (B x x).re

  growth : ∃ c : ℝ, ∀ g : U J, ‖π g‖ ≤ c * ‖g.1.1‖ ^ A

instance : CoeFun (GlModule n M) fun _ : GlModule n M ↦ Matrix n n ℂ → End ℂ M := ⟨(·.ρ)⟩

abbrev GlModule.E (a b : n) : End ℂ M := ρ (single a b 1)

def GlModule.restrictTo (p : Submodule ℂ M) (h : ∀ X : Matrix n n ℂ, p ∈ (ρ X).invtSubmodule) :
    GlModule n p where
  ρ :=
    { toFun X := (ρ X).restrict (h X)
      map_add' := by aesop
      map_smul' := by aesop }
  map_bracket := by aesop (add simp map_bracket)

def IsDerivedAction : Prop :=
  ∀ (Y : unitaryLie J) (v : M), HasDerivAt (fun t : ℝ ↦ π (expU (t • Y)) (ι v)) (ι (ρ Y v)) 0

@[simp]
abbrev GlModule.IsCompactPrimitive (x : M) : Prop :=
  ∀ a b : n, ε a = ε b → l b < l a → ρ.E a b x = 0

def HCParam.IsKHighest (ν : n → ℤ) (x : M) : Prop :=
  (∀ a : n, ρ.E a a x = (ν a : ℂ) • x) ∧ ρ.IsCompactPrimitive l x

def HCParam.rootCone : Set (n → ℤ) :=
  {β : n → ℤ | ∀ o : n → ℤ, (∀ i j : n, l j < l i → o i < o j) → o ⬝ᵥ β ≤ 0}

def GlModule.IsCoeffMap (c : U J → M →ₗ[ℂ] X) : Prop :=
  ∀ (g : U J) (Y : unitaryLie J) (v : M) (t : ℝ),
    HasDerivAt (fun s : ℝ ↦ c (g * expU (s • Y)) v) (c (g * expU (t • Y)) (ρ Y v)) t

def GlModule.casimir (r : n → n → Prop) [DecidableRel r] : End ℂ M :=
  ∑ a : n, ∑ b : n with r a b, ρ.E a b * ρ.E b a

variable (ε) in

abbrev GlModule.casimirK : End ℂ M := ρ.casimir fun a b ↦ ε a = ε b

end New

end RepresentationDefs

namespace New

variable {n : Type _} [Fintype n] [DecidableEq n]
  {M H : Type*} [AddCommGroup M] [Module ℂ M] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (ρ : GlModule n M) {ε : n → ℤˣ} (l ν : HCParam (n := n) ε) (x : M)

structure IsUnitaryCasimirGe (ρ : GlModule n H) : Prop where

  inner_E_left (a b : n) (v w : H) :
    inner ℂ (ρ.E a b v) w = (ε a * ε b).val * inner ℂ v (ρ.E b a w)

  casimirValue_mul_le (y : H) : l.casimirValue * ‖y‖ ^ 2 ≤ (inner ℂ y (ρ.casimirK 1 y)).re

def HCParam.casimirKValue : ℤ := ∑ a : n, ν a * (ν a + twoRho l (ε · = ε ·) a)

namespace GlModule

def adTwist (g : GL n ℂ) : GlModule n M :=
  mk (ρ.ρ ∘ₗ LinearMap.mulLeftRight ℂ (g, ↑g⁻¹)) (by simp [← map_bracket, mul_assoc, map_sub])

def word (w : List (n × n)) : Module.End ℂ M := (List.map ρ.E.uncurry w).prod

variable (ε)

def filtration : ℕ → Submodule ℂ M
  | 0 => sInf {W : Submodule ℂ M | x ∈ W ∧ ∀ a b : n, ε a = ε b → W ∈ (ρ.E a b).invtSubmodule}
  | s + 1 => filtration s ⊔ ⨆ (a : n) (b : n), (filtration s).map (ρ.E a b)

end GlModule

end New

namespace New.GlModule

open Matrix Finset Submodule SetLike Module

variable {n : Type} [Fintype n] [DecidableEq n]
  {M : Type*} [AddCommGroup M] [Module ℂ M]
  {ε : n → ℤˣ} {ρ : GlModule n M} {x y : M} {s : ℕ} {a b : n} {c : ℂ}

theorem map_single_mul_single (c d : n) :
    ρ (single a b 1 * single c d 1) = if b = c then ρ.E a d else 0 := by sorry

theorem apply_eq_sum (X : Matrix n n ℂ) : ρ X = ∑ a : n, ∑ b : n, X a b • ρ.E a b := by sorry

omit [DecidableEq n] in
theorem apply_apply_eq_swap_add_bracket (X Y : Matrix n n ℂ) :
    ρ X (ρ Y x) = ρ Y (ρ X x) + ρ (X * Y - Y * X) x := by sorry

theorem E_apply_E_apply (a b c d : n) (v : M) :
    ρ.E a b (ρ.E c d v) = ρ.E c d (ρ.E a b v) +
      ((if b = c then ρ.E a d else 0) v - (if d = a then ρ.E c b else 0) v) := by sorry

theorem commute_E_sum_E_mul_mul_E (f : ℤˣ → ℤˣ → ℂ) {D : End ℂ M} (hab : ε a = ε b)
    (hD : Commute (ρ.E a b) D) :
    Commute (ρ.E a b) (∑ c : n, ∑ d : n, f (ε c) (ε d) • (ρ.E c d * D * ρ.E d c)) := by sorry

theorem commute_E_casimirK (hab : ε a = ε b) : Commute (ρ.E a b) (ρ.casimirK ε) := by sorry

theorem casimirK_one_adTwist (g : GL n ℂ) : (ρ.adTwist g).casimirK 1 = ρ.casimirK 1 := by sorry

theorem filtration_mono : Monotone (ρ.filtration ε x) := by sorry

theorem self_mem_filtration : x ∈ ρ.filtration ε x s := by sorry

@[local simp]
theorem E_mem_filtration_succ (hy : y ∈ ρ.filtration ε x s) :
    ρ.E a b y ∈ ρ.filtration ε x (s + 1) := by sorry

theorem E_mem_filtration (hy : y ∈ ρ.filtration ε x s) (h_sign : ε a = ε b) :
    ρ.E a b y ∈ ρ.filtration ε x s := by sorry

theorem casimirK_eq_smul_of_mem_filtration (hy : y ∈ ρ.filtration ε x 0)
    (hx : ρ.casimirK ε x = c • x) : ρ.casimirK ε y = c • y := by sorry

noncomputable def generatedModule (x : M) : GlModule n ↥(ρ.filtration 1 x 0) :=
  ρ.restrictTo (ρ.filtration 1 x 0) fun X ↦
    (End.mem_invtSubmodule_iff_forall_mem_of_mem _).2 fun y hy ↦ by
      simp only [ρ.apply_eq_sum X, LinearMap.sum_apply, LinearMap.smul_apply]
      exact sum_mem fun a _ ↦ sum_mem fun b _ ↦ smul_mem _ _ (E_mem_filtration hy rfl)

theorem casimirK_generatedModule (hx : ρ.casimirK 1 x = c • x) (y : ↥(ρ.filtration 1 x 0)) :
    (ρ.generatedModule x).casimirK 1 y = c • y := by sorry

end New.GlModule

namespace New

open Finset Complex InnerProductSpace GlModule

variable {n : Type} [Fintype n] [DecidableEq n]
  {H M : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [AddCommGroup M] [Module ℂ M]
  {ε : n → ℤˣ} {ν : n → ℤ} {g : ℕ} {l : HCParam ε} {ρ : GlModule n H} {σ : GlModule n M}

theorem HCParam.IsKHighest.of_E_eq_smul {x : M}
    (h_act : ∀ a b : n, ε a = ε b → l b ≤ l a → σ.E a b x = (if a = b then (ν a : ℂ) else 0) • x) :
    l.IsKHighest σ ν x := by sorry

theorem GlModule.casimir_eq_diag_add_twoRho_add (σ : GlModule n M) {l : n → ℤ} (hl : l.Injective)
    (r : n → n → Prop) [DecidableRel r] (hr : Std.Symm r) :
    σ.casimir r =
      ∑ a : n with r a a, σ.E a a * σ.E a a + ∑ a : n, (twoRho l r a : ℂ) • σ.E a a +
        2 * σ.casimir fun a b : n ↦ r a b ∧ l a < l b := by sorry

theorem HCParam.IsKHighest.casimirK_eq_smul {x : M} [hg : l.HasGap g] (hx : l.IsKHighest σ ν x) :
    σ.casimirK ε x = (l.casimirKValue ν : ℂ) • x := by sorry

theorem IsUnitaryCasimirGe.inner_casimir {x : H} (h_unitary : IsUnitaryCasimirGe l ρ)
    (r : n → n → Prop) [DecidableRel r] : ⟪x, ρ.casimir r x⟫_ℂ =
      ∑ a : n, ∑ b : n with r a b, ((ε a * ε b).val * ‖ρ.E b a x‖ ^ 2 : ℝ) := by sorry

theorem HCParam.IsKHighest.sum_card_sq_add_mul_nonneg {x : H} (h_unitary : IsUnitaryCasimirGe l ρ)
    [hg : l.HasGap g] (hx_high : l.IsKHighest ρ (l.lowestKType + ν) x) (hx_ne : x ≠ 0) :
    0 ≤ ∑ a : n, (Fintype.card n ^ 2 + ν a * (ν a + l a)) := by sorry

end New

end
