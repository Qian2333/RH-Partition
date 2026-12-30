import Lib.Adelic.Reduction.DefiniteClassSums
import Lib.GLn.SchurModule.SchurOrthogonality
import Lib.GaloisRep.Main.Defs
import Lib.Weil.Construction.ThetaJets

noncomputable section

namespace New

section SmoothForms

variable {G Γ V : Type*} [Group G] [Group Γ] [AddCommGroup V] [Module ℂ V] [TopologicalSpace G]
  [IsTopologicalGroup G] (e : Γ →* G) (ρ : Representation ℂ Γ V)

def SmoothForm : Submodule ℂ (G → V) := (smoothFunctions ℂ).toSubmodule ⊓ ρ.coindV e

@[simps! -fullyApplied apply_apply_coe]
def smoothFormRep : Representation ℂ G (SmoothForm e ρ) :=
  (rightRegular ℂ G V).subrepresentation (SmoothForm e ρ) fun a φ ⟨h_smooth, h_equivariant⟩ ↦ by
    refine ⟨(smoothFunctions ℂ).apply_mem_toSubmodule a h_smooth, fun γ g ↦ ?_⟩
    simp [mul_assoc, h_equivariant γ]

end SmoothForms

section AlgFormDefs

open NumberField Matrix Space

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  (κ : InfinitePlace E → ℕ → ℕ) (e : InfinitePlace E → ℤ) {s : n → ℤˣ}
  {p : ℕ} [Fact p.Prime] [ι : PadicPlace p]

@[simps! -isSimp apply]
def Space.weightRep (V : Space E n s) : Representation ℂ (U V.J) (WeylIndex n κ → ℂ) :=
  (conjWeylRep κ e).comp ((MonoidHom.fst (InfinitePlace E → USign s) (Gf E n)).comp V.ratEmbed)

variable (n) in

abbrev AlgForm : Submodule ℂ (Gf E n → WeylIndex n κ → ℂ) :=
  SmoothForm (stdSpace E n).embFin (weightRep κ e (stdSpace E n))

abbrev algFormRep :
    Representation ℂ (Gf E n) (SmoothForm (stdSpace E n).embFin (weightRep κ e (stdSpace E n))) :=
  smoothFormRep (stdSpace E n).embFin (weightRep κ e (stdSpace E n))

def weylGauge (g : Gf E n) (ξ : WeylIndexFamily (fun _ : InfinitePlace E ↦ n) κ → ℂ) : ℝ :=
  ‖weylRep κ e (fun τ ↦
    GeneralLinearGroup.map (adeleExtension (weightEmbedding ιₚ τ)) g⁻¹.val) *ᵥ ιₚ ∘ ξ‖

variable (n p)

abbrev integralAbove {E : Type} (n : Type) [Field E] [NumberField E] [IsCMField E] [Fintype n]
    [DecidableEq n] (p : ℕ) : Subgroup (Gf E n) := localLevel n {w : FinPlace E | ↑p ∈ w.asIdeal}

end AlgFormDefs

section AlgebraicFormDefs

open NumberField

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  (l : InfinitePlace E → n → ℤ) {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}

@[simps! -isSimp apply]
noncomputable def algFormCoeff (s : n → ℤˣ) (L : (WeylIndex n κ → ℂ) →ₗ[ℂ] ℂ) :
    AlgForm (E := E) n κ e →ₗ[ℂ] G E s → ℂ :=
  LinearMap.pi fun g ↦ L ∘ₗ conjWeylRep κ e g.1⁻¹ ∘ₗ
    LinearMap.domRestrict (LinearMap.proj g.2) (AlgForm n κ e)

noncomputable abbrev ofAlgForm (s : n → ℤˣ) : ↥(AlgForm n κ e) →ₗ[ℂ] G E s → ℂ :=
  algFormCoeff (E := E) (e := e) s (gramForm (n := n) (highestVector κ l))

lemma Space.IsStd.eq_stdSpace (V : Space E n 1) [IsStd V] : V = stdSpace E n := by sorry

@[elab_as_elim, induction_eliminator]
lemma Space.IsStd.std_induction {motive : ∀ (s : n → ℤˣ) (V : Space E n s), V.IsStd → Prop}
    (h : motive 1 (stdSpace E n) ⟨rfl, rfl⟩) {s : n → ℤˣ} {V : Space E n s} (hV : V.IsStd) :
    motive s V hV := by sorry

end AlgebraicFormDefs

section SmoothFormPairing

variable {E : Type} {n : Type} [Field E] [CMType E] [Fintype n]
  [DecidableEq n] (V : Space E n 1) (κ : Weight E)

def Space.forms : Submodule ℂ (Gf E n → WeylIndex n κ.1 → ℂ) :=
  SmoothForm V.embFin (V.weightRep κ.1 κ.2)

@[simps! -fullyApplied apply_apply_coe]
def Space.formTranslation : Representation ℂ (Gf E n) (V.forms κ) :=
  (rightRegular ℂ (Gf E n) (WeylIndex n κ.1 → ℂ)).subrepresentation (V.forms κ) fun a φ hφ ↦
    (smoothFormRep V.embFin (weightRep κ.1 κ.2 V) a ⟨φ, hφ⟩).property

variable {V κ} {σ : ℂ →+* ℂ} {B : (WeylIndex n κ.1 → ℂ) →ₛₗ[σ] (WeylIndex n κ.1 → ℂ) →ₗ[ℂ] ℂ}

@[local simp]
lemma pairing_mem_smoothInvariants
    (hB : ∀ (γ : U V.J) (v v' : WeylIndex n κ.1 → ℂ),
      B (V.weightRep κ.1 κ.2 γ v) (V.weightRep κ.1 κ.2 γ v') = B v v')
    (φ ψ : V.forms κ) :
    (fun g : Gf E n ↦ B (φ.val g) (ψ.val g)) ∈ smoothInvariants V.Γf := by sorry

variable (B) in

def smoothPairing
    (hB : ∀ (γ : U V.J) (v v' : WeylIndex n κ.1 → ℂ),
      B (V.weightRep κ.1 κ.2 γ v) (V.weightRep κ.1 κ.2 γ v') = B v v') :
    V.forms κ →ₛₗ[σ] V.forms κ →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ σ (RingHom.id ℂ)
    (fun φ φ' ↦ classIntegral V.Γf (stdLevel E n) fun g ↦ B (φ.val g) (φ'.val g))

    (fun φ₁ φ₂ ψ ↦ by simp [classIntegral_add, ← Pi.add_def, hB])
    (fun c φ ψ ↦ by simp)
    (fun φ ψ₁ ψ₂ ↦ by simp [classIntegral_add, ← Pi.add_def, hB])
    (fun c φ ψ ↦ by simp)

lemma smoothPairing_apply
    (hB : ∀ (γ : U V.J) (v v' : WeylIndex n κ.1 → ℂ),
      B (V.weightRep κ.1 κ.2 γ v) (V.weightRep κ.1 κ.2 γ v') = B v v')
    (φ φ' : V.forms κ) :
    smoothPairing B hB φ φ' =
      classIntegral V.Γf (stdLevel E n) fun g : Gf E n ↦ B (φ.val g) (φ'.val g) := by sorry

lemma smoothPairing_formTranslation
    (hB : ∀ (γ : U V.J) (v v' : WeylIndex n κ.1 → ℂ),
      B (V.weightRep κ.1 κ.2 γ v) (V.weightRep κ.1 κ.2 γ v') = B v v')
    (a : Gf E n) (φ φ' : V.forms κ) :
    smoothPairing B hB (V.formTranslation κ a φ) (V.formTranslation κ a φ') =
      smoothPairing B hB φ φ' := by sorry

end SmoothFormPairing

end New

section WeightParameter

open MeasureTheory Complex ComplexConjugate Finset Fintype

namespace New

variable {Φ n : Type} [Fintype Φ] [Fintype n]
  {κ : Φ → ℕ → ℕ} {e : Φ → ℤ} {N : ℕ} {l : Φ → HCParam (n := n) 1}

lemma hcParameter_strictAnti {w : Φ} : StrictAnti (hcParameter κ e N w) := by sorry

lemma isHCParam_hcParameter [DecidableEq Φ] (n : Type) [Fintype n] (κ : Φ → ℕ → ℕ) (e : Φ → ℤ) :
    IsHCParam κ e fun (w : Φ) (i : n) ↦
      hcParameter κ e (Fintype.card n) w (Fintype.equivFin n i) := by sorry

lemma hcParameter_eq_of_steps (w : Φ) (L : ℕ → ℤ)
    (h_step : ∀ p : ℕ, p + 1 < N → L p = L (p + 1) + 2 * κ w (p + 1) + 2) {q : ℕ} (hq : q < N)
    (h_agree : L q = hcParameter κ e N w q) :
    ∀ p : ℕ, p < N → hcParameter κ e N w p = L p := by sorry

variable [DecidableEq Φ]

lemma apply_eq_zero_of_mul_gramForm_highestVector [DecidableEq n]
    (hl : ∀ w : Φ, (l w).Injective) (e : Φ → ℤ)
    (f : (WeylIndex n κ → ℂ) →ₗ[ℂ] ℂ) (u : WeylIndex n κ → ℂ)
    (h_zero : ∀ x : Φ → USign 1, f (conjWeylRep κ e (s := 1) x (highestVector κ l)) *
      gramForm (highestVector κ l) (conjWeylRep κ e (s := 1) x⁻¹ u) = 0) :
    f u = 0 := by sorry

lemma eq_zero_of_forall_gramForm_translate_eq_zero [DecidableEq n]
    (hl : ∀ w : Φ, (l w).Injective) (e : Φ → ℤ) (u : WeylIndex n κ → ℂ)
    (h_orth : ∀ x : Φ → USign 1, gramForm (highestVector κ l) (conjWeylRep κ e (s := 1) x u) = 0) :
    u = 0 := by sorry

lemma eq_zero_of_forall_map_translate_highestVector_eq_zero [DecidableEq n]
    (hl : ∀ w : Φ, (l w).Injective) (e : Φ → ℤ) (f : (WeylIndex n κ → ℂ) →ₗ[ℂ] ℂ)
    (hf : ∀ x : Φ → USign 1, f (conjWeylRep κ e (s := 1) x (highestVector κ l)) = 0) :
    f = 0 := by sorry

lemma span_translate_highestVector_eq_top [DecidableEq n]
    (hl : ∀ w : Φ, (l w).Injective) (e : Φ → ℤ) :
    Submodule.span ℂ (Set.range fun x : Φ → USign (1 : n → ℤˣ) ↦
      conjWeylRep κ e x (highestVector κ l)) = ⊤ := by sorry

lemma span_gramForm_highestVector_comp_eq_top [DecidableEq n]
    (hl : ∀ w : Φ, (l w).Injective) (e : Φ → ℤ) :
    Submodule.span ℂ (Set.range fun x : Φ → USign (1 : n → ℤˣ) ↦
      gramForm (highestVector κ l) ∘ₗ conjWeylRep κ e x) = ⊤ := by sorry

lemma highestVector_cyclic [DecidableEq n] (hl : ∀ w : Φ, (l w).Injective) (e : Φ → ℤ) :
    Submodule.span ℂ (Set.range fun x : Φ → USign (1 : n → ℤˣ) ↦
      conjWeylRep κ e x (highestVector κ l)) = ⊤ ∧
    Submodule.span ℂ (Set.range fun x : Φ → USign (1 : n → ℤˣ) ↦
      gramForm (highestVector κ l) ∘ₗ conjWeylRep κ e x) = ⊤ := by sorry

lemma exists_decreasingPosition_eq_of_injective {a : n → ℤ} (ha : a.Injective) {q : ℕ}
    (hq : q < Fintype.card n) : ∃ i : n, decreasingPosition a i = q := by sorry

lemma decreasingPosition_lt_card_of_lt {a : n → ℤ} {i : n} {x : ℤ} (hx : x < a i) :
    decreasingPosition a i < #{k : n | x < a k} := by sorry

section

omit [DecidableEq Φ]

lemma IsHCParam.injective (h : IsHCParam κ e l) (w : Φ) : (l w).Injective := by sorry

lemma IsHCParam.eq_hcParameter (h : IsHCParam κ e l) (w : Φ) (i : n) :
    l w i = hcParameter κ e (Fintype.card n) w (decreasingPosition (l w) i) := by sorry

lemma IsHCParam.exists_decreasingPosition_eq (h : IsHCParam κ e l) (w : Φ) {q : ℕ}
    (hq : q < Fintype.card n) :
    ∃ i : n,
      decreasingPosition (l w) i = q ∧
      l w i = hcParameter κ e (Fintype.card n) w q ∧
      ∀ x : ℤ, x < l w i → q < #{k : n | x < l w k} := by sorry

lemma IsHCParam.image_eq (h : IsHCParam κ e l) (w : Φ) :
    univ.image (l w) = (range (Fintype.card n)).image (hcParameter κ e (Fintype.card n) w) := by sorry

lemma IsHCParam.hasGap (h : IsHCParam κ e l) (w : Φ) (c : ℕ) : (l w).HasGap c := by sorry

lemma IsHCParam.lowestKType_eq (h : IsHCParam κ e l) (w : Φ) (i : n) :
    (l w).lowestKType i =
      e w + diagramWeight (rankAt fun _ : Φ ↦ n) κ (w, decreasingPosition (l w) i) := by sorry

end

variable [DecidableEq n]

lemma IsHCParam.gramForm_conjWeylRep_eq_dsCoeff (h : IsHCParam κ e l) (x : Φ → USign 1) :
    gramForm (highestVector κ l) (conjWeylRep κ e (s := 1) x (highestVector κ l)) =
      ∏ w : Φ, conj ((l w).dsCoeff (x w)) := by sorry

lemma IsHCParam.prod_formalDegree (h : IsHCParam κ e l) :
    ∏ w : Φ, (l w).formalDegree = Fintype.card (WeylIndex n κ) := by sorry

end New

end WeightParameter

end
