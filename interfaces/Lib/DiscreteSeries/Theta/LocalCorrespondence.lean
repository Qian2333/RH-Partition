import Lib.DiscreteSeries.Rigidity.KernelFixes
import Lib.DiscreteSeries.Theta.CasimirComparison
import Lib.DiscreteSeries.Theta.FockJointHarmonics
import Lib.Weil.Fock.OscillatorPair

section JointHarmonicExists

namespace New

open Matrix MvPolynomial Finset Units DiscreteSeries Function Fischer

variable {L : Type*} [Fintype L] {I : L → Type} [∀ t : L, Fintype (I t)]
  [∀ t : L, DecidableEq (I t)] {R C : Type} [Fintype C] [DecidableEq C]
  {ε : R → ℤˣ} {ε' : C → ℤˣ} {ι : Type} [Fintype ι] {T : FockDualPair ε ε' ι} {l ν : HCParam ε}
  {l' ν' : HCParam ε'} {ρ : (t : L) → I t → R} {κ : (t : L) → I t → C}

theorem derivation_apply_prod {α : Type*} [DecidableEq α]
    (D : Derivation ℂ (MvPolynomial R ℂ) (MvPolynomial R ℂ)) (s : Finset α)
    (f : α → MvPolynomial R ℂ) :
    D (s.prod f) = ∑ i ∈ s, s.prod (update f i (D (f i))) := by sorry

theorem derivation_prod_det (D : Derivation ℂ (MvPolynomial R ℂ) (MvPolynomial R ℂ))
    (N M : (t : L) → Matrix (I t) (I t) (MvPolynomial R ℂ))
    (h_col : ∀ (t : L) (i k : I t), D (M t k i) = ∑ j : I t, N t i j • M t k j) :
    D (∏ t : L, det (M t)) = (∑ t : L, ∑ i : I t, N t i i) * ∏ t : L, det (M t) := by sorry

variable [DecidableEq R]

structure IsLayering (T : FockDualPair ε ε' ι) (l ν : HCParam ε) (ρ : (t : L) → I t → R)
    (κ : (t : L) → I t → C) : Prop where

  injective (t : L) : Injective (ρ t)

  sign_eq (t u : L) (i : I t) (j : I u) (k : I t) (m : I u) :
      ρ t i = ρ u j → ε' (κ t k) = ε' (κ u m)

  closed (t : L) (i : I t) (r : R) :
      ε r = ε (ρ t i) → 0 < T.varSign (ρ t i, κ t i) * (l r - l (ρ t i)) → ∃ j : I t, ρ t j = r

  weight_eq (r : R) :
      ν r = T.vacuumWeight (ε r) + ∑ t : L, ∑ i : I t with ρ t i = r, (T.varSign (r, κ t i)).1

omit [Fintype ι] in

theorem IsLayering.polarisation_prod_det (H : IsLayering T l ν ρ κ) {P : MvPolynomial ι ℂ}
    (hP : P = ∏ t : L, det (of fun i j : I t ↦ X (T.varEquiv (ρ t i, κ t j)))ᵀ)
    (a b : R) (s : ℤˣ) (hε : ε a = ε b) (hab : a = b ∨ s * l b < s * l a) :
    T.polarisation P a b s =
      (∑ t : L, ∑ i : I t,
        if ρ t i = b ∧ ρ t i = a ∧ T.varSign (b, κ t i) = s then 1 else 0) * P := by sorry

variable [Fintype R]

omit [Fintype ι] in

theorem IsLayering.isKHighest_and_isTermwiseHarmonic (H : IsLayering T l ν ρ κ)
    {P : MvPolynomial ι ℂ}
    (hP : P = ∏ t : L, det (of fun i j : I t ↦ X (T.varEquiv (ρ t i, κ t j)))ᵀ) :
    l.IsKHighest T.oscRows ν P ∧ T.swap.IsTermwiseHarmonic P := by sorry

omit [Fintype ι] in

theorem IsLayering.isJointHighest_prod_det (H : IsLayering T l ν ρ κ)
    (h_swap : IsLayering T.swap l' ν' κ ρ) :
    T.IsJointHighest l l' (∏ t : L, det (of fun i j : I t ↦ X (T.varEquiv (ρ t i, κ t j))))
      ν ν' := by sorry

omit [Fintype ι] in

theorem IsLayering.isJointHighest_of_eq_prod_det (H : IsLayering T l ν ρ κ)
    (h_swap : IsLayering T.swap l' ν' κ ρ) {P : MvPolynomial ι ℂ}
    (hP : P = ∏ t : L, det (of fun i j : I t ↦ X (T.varEquiv (ρ t i, κ t j)))) :
    T.IsJointHighest l l' P ν ν' := by sorry

omit [DecidableEq R] [DecidableEq C] [Fintype ι] in

theorem IsMatch.exists_isMatchedPair_of_relWeight_ne_zero (hm : IsMatch T l l') {r : R}
    (h_ne : T.relWeight l r ≠ 0) :
    ∃ c : C, T.IsMatchedPair l l' r c ∧ T.varSign (r, c) = (T.relWeight l r).sign := by sorry

omit [DecidableEq R] [DecidableEq C] [Fintype ι] in

theorem IsMatch.exists_isMatchedPair_of_outer (hm : IsMatch T l l') {r r' : R} {c : C}
    (h_pair : T.IsMatchedPair l l' r c) (h_ne : T.relWeight l r ≠ 0) (h_row : ε r' = ε r)
    (h_out : 0 < T.varSign (r, c) * (l r' - l r)) :
    ∃ c' : C, T.IsMatchedPair l l' r' c' ∧ ε' c' = ε' c ∧
      (T.relWeight l r).natAbs ≤ (T.relWeight l r').natAbs := by sorry

namespace FockDualPair

variable (T) (s : Equiv.Perm (ℤˣ × ℤˣ)) (w : ι → ℕ) (t : Fin (univ.sup w) × ℤˣ × ℤˣ)

abbrev Layer : Type :=
  {x : ι // t.1 < w x ∧ s ((T.varEquiv.symm x).map ε ε') = t.2}

def layerRow (x : T.Layer s w t) : R := (T.varEquiv.symm x).1

def layerCol (x : T.Layer s w t) : C := (T.varEquiv.symm x).2

variable {T s w t}

omit [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C] in
theorem varEquiv_layerRow_layerCol (x : T.Layer s w t) :
    T.varEquiv (T.layerRow s w t x, T.layerCol s w t x) = x := by sorry

omit [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C] in
theorem sign_layerCol_eq (x y : T.Layer s w t) :
    ε' (T.layerCol s w t x) = ε' (T.layerCol s w t y) := by sorry

end FockDualPair

omit [DecidableEq C] in

theorem IsMatch.isLayering (hm : IsMatch T l l') (s : Equiv.Perm (ℤˣ × ℤˣ)) (w : ι → ℕ)
    (hw : ∀ (r : R) (c : C),
      w (T.varEquiv (r, c)) = if T.IsMatchedPair l l' r c then (T.relWeight l r).natAbs else 0) :
    IsLayering T l l.lowestKType (T.layerRow s w) (T.layerCol s w) := by sorry

theorem IsMatch.exists_isJointHarmonic (hm : IsMatch T l l') :
    ∃ Φ : MvPolynomial ι ℂ, IsJointHarmonic T l l' Φ := by sorry

end New

end JointHarmonicExists

section HoweArgument

open New MvPolynomial Submodule Int Fischer DiscreteSeries Fock

variable {R C ι : Type} [Fintype R] [Fintype C] {ε : R → ℤˣ} {ε' : C → ℤˣ}
  {T : FockDualPair ε ε' ι} {l : HCParam ε} {l' : HCParam ε'}

omit [Fintype R] in

theorem New.Fischer.fockLaplacian_eq_zero_of_pderiv_eq_zero {Q : MvPolynomial ι ℂ} {a b : R}
    (hab : ε a ≠ ε b)
    (h_pure : (∀ c : C, T.varSign (b, c) = 1 → pderiv (T.varEquiv (b, c)) Q = 0) ∨
      ∀ c : C, T.varSign (a, c) = -1 → pderiv (T.varEquiv (a, c)) Q = 0) :
    T.fockLaplacian a b Q = 0 := by sorry

theorem New.IsMatch.centredParam_lt_or_lt (hm : IsMatch T l l') {a b : R} (h_le : l b ≤ l a) :
    (Fintype.card C - Fintype.card R : ℤ) < -T.centredParam l b ∨
      (Fintype.card C - Fintype.card R : ℤ) < T.centredParam l a := by sorry

variable [Fintype ι]

theorem New.Fischer.perpInDegree_ne_bot {j : ℤ} {G : Submodule ℂ (MvPolynomial ι ℂ)}
    (hj : ¬ polyDegreeLE j ≤ G) : perpInDegree j G ≠ ⊥ := by sorry

theorem New.IsMatch.pderiv_eq_zero_of_lt_centredParam [DecidableEq C] [DecidableEq R]
    (hm : IsMatch T l l') {Q : MvPolynomial ι ℂ}
    (h_highest : l.IsKHighest T.oscRows l.lowestKType Q) (h_harm : T.swap.IsLaplaceHarmonic Q)
    (r : R) (s : ℤˣ) (hr : Fintype.card C - Fintype.card R < (s : ℤ) * T.centredParam l r)
    (c : C) (hc : T.varSign (r, c) = -s) : pderiv (T.varEquiv (r, c)) Q = 0 := by sorry

theorem New.IsJointHarmonic.howe_argument [DecidableEq C] [DecidableEq R] {Φ : MvPolynomial ι ℂ}
    (hΦ : IsJointHarmonic T l l' Φ) (G : Submodule ℂ (MvPolynomial ι ℂ))
    (hG_cols : ∀ Y : Matrix C C ℂ, G ∈ (T.swap.oscRows Y).invtSubmodule) (hΦ_mem : Φ ∈ G)
    (h_off_cone : ∀ (ν : R → ℤ) (P : MvPolynomial ι ℂ), l.IsKHighest T.oscRows ν P →
      ν - l.lowestKType ∉ l.rootCone → ∀ X : Matrix R R ℂ, T.oscRows X P ∈ G)
    (h_lower : ∀ a b : R, ε a = ε b → l b < l a →
      ∀ P : MvPolynomial ι ℂ, T.oscRows.E b a P ∈ G)
    (h_diag : ∀ (a : R) (P : MvPolynomial ι ℂ),
      T.oscRows.E a a P - (l.lowestKType a : ℂ) • P ∈ G) :
    G = ⊤ := by sorry

end HoweArgument

namespace New.OscillatorPair

variable {R C I : Type} [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C] [Fintype I]
  [DecidableEq I] {η : I → ℤˣ} {ε : R → ℤˣ} {ε' : C → ℤˣ} {l : HCParam ε} {l' : HCParam ε'}
  {Φ : MvPolynomial I ℂ} {T : FockDualPair (R := R) (C := C) ε ε' I}
  {π : USign ε →* Fock.fockSpace η →L[ℂ] Fock.fockSpace η}
  {π' : USign ε' →* Fock.fockSpace η →L[ℂ] Fock.fockSpace η}

open DiscreteSeries Fock Finset MeasureTheory Fintype GlModule Matrix.Norms.L2Operator

theorem swap (hp : OscillatorPair T π π') [Nonempty R] [Nonempty C] :
    OscillatorPair T.swap π' π := by sorry

theorem map_integratedRep_dsKernel (hp : OscillatorPair T π π') [Nonempty R] [Nonempty C]
    (hΦ : IsJointHarmonic T l l' Φ) (g' : USign ε') (x : fockSpace η) :
    π' g' (integratedRep π l.dsKernel x) = integratedRep π l.dsKernel (π' g' x) := by sorry

theorem isDerivedAction_integratedRep (hp : OscillatorPair T π π') [Nonempty R] [Nonempty C]
    (hΦ : IsJointHarmonic T l l' Φ) :
    IsDerivedAction π' ((integratedRep π l.dsKernel).toLinearMap ∘ₗ polyVector η)
      T.swap.oscRows := by sorry

theorem re_inner_integratedRep_pos (hp : OscillatorPair T π π') [Nonempty R] [Nonempty C]
    (hΦ : IsJointHarmonic T l l' Φ) :
    0 < (fockInner Φ (integratedRep π l.dsKernel Φ)).re := by sorry

theorem integratedRep_integratedRep_eq_self (hp : OscillatorPair T π π') [Nonempty R] [Nonempty C]
    (hΦ : IsJointHarmonic T l l' Φ) {f : USign ε' → ℂ}
    (hf : Integrable fun g : USign ε' ↦ f g * ‖g.val.val‖ ^ Fintype.card I)
    (h_repro : ∀ g : USign ε', ∫ y : USign ε', f y * l'.dsKernel (y⁻¹ * g) = l'.dsKernel g) :
    integratedRep π' f (integratedRep π l.dsKernel Φ) = integratedRep π l.dsKernel Φ := by sorry

theorem integratedRep_oscRows_eq_zero (hp : OscillatorPair T π π') [Nonempty R] [Nonempty C]
    (hΦ : IsJointHarmonic T l l' Φ) {ν : R → ℤ} {Q : MvPolynomial I ℂ}
    (hQ : l.IsKHighest T.oscRows ν Q) (hν : ν - l.lowestKType ∉ l.rootCone) (Y : Matrix R R ℂ) :
    integratedRep π l.dsKernel (polyVector η (T.oscRows Y Q)) = 0 := by sorry

theorem exists_bump_integratedRep_eq (hp : OscillatorPair T π π') [Nonempty R] [Nonempty C]
    (hΦ : IsJointHarmonic T l l' Φ) (P : MvPolynomial I ℂ) : ∃ α : Bumps ε',
    integratedRep π l.dsKernel (polyVector η P) = integratedRep π'
      (fun g : USign ε' ↦ α.val.val g⁻¹) (integratedRep π l.dsKernel Φ) := by sorry

end New.OscillatorPair
