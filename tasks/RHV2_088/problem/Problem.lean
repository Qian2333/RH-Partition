import Lib.Adelic.Unitary.Defs

noncomputable section

namespace New

variable {G : Type*} [Group G] [Finite G] (f h : G → ℂ)

def finMean : ℂ := finsum f / Nat.card G

def classInner : ℂ := finMean fun g ↦ starRingEnd ℂ (f g) * h g

@[simps]
def groupAlgElem : MonoidAlgebra ℂ G := ⟨Finsupp.equivFunOnFinite.symm f⟩

def IsChar : Prop := ∃ V : FDRep ℂ G, V.character = f

@[simp]
abbrev IsClassFunction : Prop := ∀ g x : G, f (x * g * x⁻¹) = f g

def IsIrreducibleChar : Prop :=
  IsChar f ∧ classInner f f = 1 ∧
  ∀ h : G → ℂ, IsClassFunction h → ∀ y : G,
    f 1 * finMean (fun t ↦ starRingEnd ℂ (f t) * h (t * y)) = classInner f h * f y

variable {f h}

section

omit [Finite G]

lemma IsIrreducibleChar.isChar (hf : IsIrreducibleChar f) : IsChar f := by sorry

lemma IsIrreducibleChar.classInner_self (hf : IsIrreducibleChar f) : classInner f f = 1 := by sorry

lemma IsIrreducibleChar.mul_classInner_translate (hf : IsIrreducibleChar f) (hh : IsClassFunction h)
    (y : G) :
    f 1 * classInner f (fun t : G ↦ h (t * y)) = classInner f h * f y := by sorry

end

end New

namespace New

section Average

open ComplexConjugate Finset Fintype

attribute [local instance low] Fintype.ofFinite

variable {α β : Type*} {ι : Type*} [Finite α] [Finite β] {f : α → ℂ} {g : β → ℂ}

omit [Finite α] in
lemma finMean_eq [Fintype α] : finMean f = (∑ x : α, f x) / Fintype.card α := by sorry

@[simp]
lemma finMean_const_mul (c : ℂ) : finMean (fun x : α ↦ c * f x) = c * finMean f := by sorry

lemma finMean_sum (s : Finset ι) (f : ι → α → ℂ) :
    finMean (fun x : α ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, finMean (f i) := by sorry

@[simp]
lemma finMean_const [Nonempty α] (c : ℂ) : finMean (fun _ : α ↦ c) = c := by sorry

lemma finMean_conj : finMean (fun x : α ↦ conj (f x)) = conj (finMean f) := by sorry

lemma finMean_equiv (e : β ≃ α) (hfg : ∀ x : β, f (e x) = g x) : finMean f = finMean g := by sorry

lemma finMean_prod (f : α × β → ℂ) :
    finMean f = finMean fun x : α ↦ finMean fun y : β ↦ f (x, y) := by sorry

lemma finMean_comp_surjective [AddGroup α] [AddGroup β] (p : α →+ β) (hp : Function.Surjective p)
    (f : β → ℂ) : finMean (fun x : α ↦ f (p x)) = finMean f := by sorry

end Average

section VirtualCharacters

open ComplexConjugate Submodule AddChar LinearMap IsMulCommutative Finset Subgroup

attribute [local instance low] Fintype.ofFinite

variable {S : Type*} [CommSemiring S] [Algebra S ℂ]
  {G : Type*} [Group G] {χ ψ f : G → ℂ}

lemma IsChar.mul (hχ : IsChar χ) (hψ : IsChar ψ) : IsChar (χ * ψ) := by sorry

lemma isChar_monoidHom (l : G →* ℂ) : IsChar l := by sorry

variable (S G) in

def virtualChars : Subalgebra S (G → ℂ) :=
  (span S {f : G → ℂ | IsChar f}).toSubalgebra

    (subset_span (isChar_monoidHom 1))

    (BilinMap.apply_apply_mem_of_mem_span (span S {f : G → ℂ | IsChar f}) {f : G → ℂ | IsChar f}
      {f : G → ℂ | IsChar f} (LinearMap.mul S (G → ℂ)) fun _ hχ _ hψ ↦ subset_span (hχ.mul hψ))

lemma isChar_zero : IsChar (0 : G → ℂ) := by sorry

lemma IsChar.add (hχ : IsChar χ) (hψ : IsChar ψ) : IsChar (χ + ψ) := by sorry

lemma isChar_of_mem_virtualChars (hf : f ∈ virtualChars ℕ G) : IsChar f := by sorry

lemma IsChar.comp (hχ : IsChar χ) {H : Type*} [Group H] (p : H →* G) : IsChar (χ ∘ p) := by sorry

lemma IsChar.mem_virtualChars (hχ : IsChar χ) : χ ∈ virtualChars S G := by sorry

lemma IsChar.isClassFunction (hχ : IsChar χ) : IsClassFunction χ := by sorry

variable [Finite G]

lemma IsChar.exists_finMean_eq_natCast (hχ : IsChar χ) : ∃ m : ℕ, finMean χ = m := by sorry

lemma sum_finMean_mul_addChar {A : Type*} [AddCommGroup A] [Finite A] (φ : A → ℂ) (a : A) :
    ∑ l : AddChar A ℂ, finMean (fun x : A ↦ φ x * l (-x)) * l a = φ a := by sorry

lemma IsChar.exists_sum_addChar_zpowers (hχ : IsChar χ) (g : G) :
    ∃ m : AddChar (Additive (zpowers g)) ℂ → ℕ, ∀ (u : G) (hu : u ∈ zpowers g),
      ∑ l : AddChar (Additive (zpowers g)) ℂ, m l • l (Additive.ofMul ⟨u, hu⟩) = χ u := by sorry

lemma IsChar.apply_inv (hχ : IsChar χ) (g : G) : χ g⁻¹ = conj (χ g) := by sorry

lemma IsChar.isIntegral (hχ : IsChar χ) (g : G) : IsIntegral ℤ (χ g) := by sorry

lemma IsChar.norm_apply_le (hχ : IsChar χ) (g : G) : ‖χ g‖ ≤ ‖χ 1‖ := by sorry

lemma IsChar.star (hχ : IsChar χ) : IsChar fun g : G ↦ conj (χ g) := by sorry

lemma IsChar.exists_classInner_eq (hχ : IsChar χ) (hf : f ∈ virtualChars S G) :
    ∃ m : S, classInner χ f = algebraMap S ℂ m := by sorry

omit [Finite G] in

lemma comp_mem_virtualChars (hf : f ∈ virtualChars S G) {H : Type*} [Group H] [Finite H]
    (p : H →* G) : f ∘ p ∈ virtualChars S H := by sorry

omit [Finite G] in
lemma isClassFunction_of_mem_virtualChars (hf : f ∈ virtualChars S G) : IsClassFunction f := by sorry

end VirtualCharacters

section CentralProjections

open MonoidAlgebra Finset Finsupp Representation Function

attribute [local instance low] Fintype.ofFinite

variable {ι : Type _} [Fintype ι] [DecidableEq ι]
  {G : ι → Type _} [∀ i : ι, Group (G i)] [∀ i : ι, Finite (G i)] {H : Type*} [Group H]
  {x : ∀ i : ι, ℂ[G i]} {V : Type*} [AddCommGroup V] [Module ℂ V]
  (σ : Representation ℂ H V) {e : ℂ[H]} {ρ : Representation ℂ (∀ i : ι, G i) V}

lemma IsClassFunction.commute (he : IsClassFunction e.coeff) (x : ℂ[H]) : Commute x e := by sorry

lemma asAlgebraHom_eq_sum [Fintype H] : σ.asAlgebraHom e = ∑ s : H, e.coeff s • σ s := by sorry

def IsCentralProj (e : ℂ[H]) : Prop := IsIdempotentElem e ∧ IsClassFunction e.coeff

lemma IsCentralProj.isIdempotentElem (h : IsCentralProj e) : IsIdempotentElem e := by sorry

lemma IsCentralProj.isClassFunction (h : IsCentralProj e) : IsClassFunction e.coeff := by sorry

open scoped Classical in

@[simps!]
noncomputable def piTensorElem : (∀ i : ι, ℂ[G i]) →* ℂ[∀ i : ι, G i] where
  toFun x := groupAlgElem fun s : ∀ i : ι, G i ↦ ∏ i : ι, (x i).coeff (s i)
  map_one' := by aesop (add simp [one_def, single_apply, prod_boole])
  map_mul' := by

    aesop (add simp [coeff_mul_apply_left, sum_fintype, prod_univ_sum, prod_mul_distrib])

lemma asAlgebraHom_piTensorElem_mulSingle (i : ι) (x : ℂ[G i]) :
    ρ.asAlgebraHom (piTensorElem (Pi.mulSingle i x)) =
      asAlgebraHom (ρ.comp (MonoidHom.mulSingle G i)) x := by sorry

lemma piTensorElem_apply_eq_zero {v : V} (i : ι)
    (hv : asAlgebraHom (ρ.comp (MonoidHom.mulSingle G i)) (x i) v = 0) :
    ρ.asAlgebraHom (piTensorElem x) v = 0 := by sorry

lemma piTensorElem_mul_eq_zero {y : (i : ι) → ℂ[G i]} (i : ι) (h_mul : x i * y i = 0) :
    piTensorElem x * piTensorElem y = 0 := by sorry

namespace IsCentralProj

open scoped Classical in
lemma one_sub (h : IsCentralProj e) : IsCentralProj (1 - e) := by sorry

lemma map (h : IsCentralProj e) (σ : ℂ →+* ℂ) : IsCentralProj (mapRingHom H σ e) := by sorry

lemma piTensorElem (h : ∀ i : ι, IsCentralProj (x i)) : IsCentralProj (New.piTensorElem x) := by sorry

end IsCentralProj

end CentralProjections

section IrreducibleCharacters

open MonoidAlgebra Finset LinearMap ComplexConjugate Matrix Algebra Representation

attribute [local instance low] Fintype.ofFinite

variable {G H V : Type*} [Group G] [Finite G] [Group H] {χ f : G → ℂ}
  [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] {ρ : Representation ℂ G V}
  (Z : Type*) [CommSemiring Z] [Algebra Z ℂ]

section Blocks

variable {n : ℕ} {d : Fin n → ℕ} (e : ℂ[G] ≃ₐ[ℂ] ∀ i : Fin n, Matrix (Fin (d i)) (Fin (d i)) ℂ)

def blockRepresentation (i : Fin n) : Representation ℂ G (Fin (d i) → ℂ) :=
  (lift ℂ _ G).symm (toLinAlgEquiv'.toAlgHom.comp ((Pi.evalAlgHom ℂ _ i).comp e.toAlgHom))

omit [Finite G] in

lemma exists_isChar_trace_block (i : Fin n) :
    ∃ χ : G → ℂ, IsChar χ ∧ χ 1 = d i ∧ ∀ y : G, (e (single y 1) i).trace = χ y⁻¹ := by sorry

lemma IsClassFunction.exists_block_eq_algebraMap {φ : G → ℂ} (hφ : IsClassFunction φ) (i : Fin n) :
    ∃ c : ℂ, e (groupAlgElem φ) i = algebraMap ℂ (Matrix (Fin (d i)) (Fin (d i)) ℂ) c := by sorry

lemma IsChar.sum_conj_mul_eq_of_block {φ : G → ℂ} {i : Fin n} {c : ℂ} (hχ : IsChar χ)
    (h_trace : ∀ y : G, (e (single y 1) i).trace = χ y⁻¹)
    (hc : e (groupAlgElem φ) i = algebraMap ℂ (Matrix (Fin (d i)) (Fin (d i)) ℂ) c) (y : G) :
    ∑ x : G, conj (χ x) * φ (x * y) = c * χ y := by sorry

lemma sum_mul_trace_block_eq_card_mul {φ : G → ℂ} {c : Fin n → ℂ}
    (hc : ∀ i : Fin n,
      e (groupAlgElem φ) i = algebraMap ℂ (Matrix (Fin (d i)) (Fin (d i)) ℂ) (c i)) (g : G) :
    ∑ i : Fin n, c i * (d i * (e (single g⁻¹ 1) i).trace) = Nat.card G * φ g := by sorry

end Blocks

omit [Group G] in

lemma classInner_eq_sum_of_eq_sum {ι : Type*} [Fintype ι] {χ : ι → G → ℂ} {φ : G → ℂ}
    (hφ : φ = ∑ i : ι, classInner (χ i) φ • χ i) (f : G → ℂ) :
    classInner φ f = ∑ i : ι, conj (classInner (χ i) φ) * classInner (χ i) f := by sorry

lemma eq_of_eq_sum_of_classInner_eq_intCast {ι : Type*} [Fintype ι] {χ : ι → G → ℂ} {i : ι}
    {m : ℤ} (hf : f = ∑ j : ι, classInner (χ j) f • χ j) (h_norm : classInner f f = 1)
    (hf_one : 0 ≤ (f 1).re) (hχ_one : 0 < (χ i 1).re) (hm : classInner (χ i) f = m)
    (hm_ne : m ≠ 0) : f = χ i := by sorry

structure IsExpansionFamily {ι : Type*} [Fintype ι] (χ : ι → G → ℂ) : Prop where

  isChar (i : ι) : IsChar (χ i)

  re_apply_one_pos (i : ι) : 0 < (χ i 1).re

  mul_classInner_translate {φ : G → ℂ} (hφ : IsClassFunction φ) (i : ι) (y : G) :
    χ i 1 * classInner (χ i) (fun x : G ↦ φ (x * y)) = classInner (χ i) φ * χ i y

  eq_sum {φ : G → ℂ} (hφ : IsClassFunction φ) : φ = ∑ i : ι, classInner (χ i) φ • χ i

variable (G) in

lemma exists_isExpansionFamily : ∃ (n : ℕ) (χ : Fin n → G → ℂ), IsExpansionFamily χ := by sorry

lemma IsClassFunction.isIrreducibleChar_of_classInner_eq_intCast {I : G → ℂ}
    (hf : IsClassFunction f) (hI : IsClassFunction I) (h_inner_ne : classInner I f ≠ 0)
    (h_norm : classInner f f = 1) (h_re : 0 ≤ (f 1).re)
    (h_int : ∀ χ : G → ℂ, IsChar χ → classInner χ I ≠ 0 →
      (∀ y : G, χ 1 * classInner χ (fun x : G ↦ I (x * y)) = classInner χ I * χ y) →
      ∃ m : ℤ, classInner χ f = m) :
    IsIrreducibleChar f := by sorry

variable {Z} in

lemma IsClassFunction.mem_virtualChars (hf : IsClassFunction f)
    (h_coeff : ∀ χ : G → ℂ, IsChar χ → ∃ m : Z, classInner χ f = algebraMap Z ℂ m) :
    f ∈ virtualChars Z G := by sorry

lemma IsClassFunction.exists_eq_mul_groupAlgElem_mul (hf : IsClassFunction f) (a : ℂ[G])
    (ha : ∀ V : FDRep ℂ G, asAlgebraHom V.ρ (groupAlgElem f) = 0 → asAlgebraHom V.ρ a = 0) :
    ∃ u : ℂ[G], a = u * groupAlgElem f * a := by sorry

lemma isIrreducibleChar_and_mem_virtualChars_and_exists_mul (hf_class : IsClassFunction f) :
    (∀ I : G → ℂ, IsClassFunction I → classInner I f ≠ 0 → classInner f f = 1 → 0 ≤ (f 1).re →
      (∀ χ : G → ℂ, IsChar χ → classInner χ I ≠ 0 →
        (∀ y : G, χ 1 * classInner χ (fun x : G ↦ I (x * y)) = classInner χ I * χ y) →
        ∃ m : ℤ, classInner χ f = m) →
      IsIrreducibleChar f) ∧
    ((∀ χ : G → ℂ, IsChar χ → ∃ m : Z, classInner χ f = algebraMap Z ℂ m) → f ∈ virtualChars Z G) ∧
    ∀ a : ℂ[G],
      (∀ V : FDRep ℂ G, asAlgebraHom V.ρ (groupAlgElem f) = 0 → asAlgebraHom V.ρ a = 0) →
      ∃ u : ℂ[G], a = u * groupAlgElem f * a := by sorry

lemma IsChar.asAlgebraHom_groupAlgElem_eq_zero {χ : H → ℂ} (hχ : IsChar χ) (i : G →* H) (s : H)
    (h_mean : finMean (χ ∘ i * ρ.character) = 0) :
    ρ.asAlgebraHom (groupAlgElem fun x : G ↦ χ (i x * s)) = 0 := by sorry

lemma IsChar.asAlgebraHom_groupAlgElem_eq_zero_iff (h : IsChar χ) :
    ρ.asAlgebraHom (groupAlgElem (conj ∘ χ)) = 0 ↔ classInner χ ρ.character = 0 := by sorry

end IrreducibleCharacters

end New

section ProjectionCharacter

open MonoidAlgebra LinearMap Representation Finset

attribute [local instance low] Fintype.ofFinite

variable {G : Type*} [Group G] [Finite G] {e : ℂ[G]}

lemma New.IsCentralProj.isChar_card_mul_coeff (h : IsCentralProj e) :
    IsChar fun g : G ↦ Nat.card G * e.coeff g := by sorry

lemma New.IsCentralProj.exists_character_eq_and_finrank_le_card (h : IsCentralProj e) :
    ∃ V : FDRep ℂ G,
      V.character = (fun g : G ↦ Nat.card G * e.coeff g) ∧
      Module.finrank ℂ V ≤ Nat.card G := by sorry

lemma New.IsCentralProj.norm_coeff_le_one (h : IsCentralProj e) (g : G) : ‖e.coeff g‖ ≤ 1 := by sorry

end ProjectionCharacter

section CentralConvolution

open LinearMap LinearIsometryEquiv

namespace New.IsCentralProj

variable {G : Type*} [Group G] [Fintype G] {e : MonoidAlgebra ℂ G}

lemma self_adjoint {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
    (he : IsCentralProj e) (σ : ℂ ≃+* ℂ)
    (B : V →ₛₗ[(↑σ⁻¹ : ℂ →+* ℂ).comp ((starRingEnd ℂ).comp (σ : ℂ →+* ℂ))] V →ₗ[ℂ] ℂ)
    (hB : ∀ (s : G) (x y : V), B (ρ s x) (ρ s y) = B x y) (x y : V) :
    B (ρ.asAlgebraHom e x) y = B x (ρ.asAlgebraHom e y) := by sorry

lemma sum_norm_sq_conv_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (he : IsCentralProj e) {H : Type*} [Group H] [Fintype H] (φ : G →* H) (f : H → V) :
    ∑ s : H, ‖∑ t : G, e.coeff t • f ((φ t)⁻¹ * s)‖ ^ 2 ≤ ∑ s : H, ‖f s‖ ^ 2 := by sorry

end New.IsCentralProj

end CentralConvolution

end
