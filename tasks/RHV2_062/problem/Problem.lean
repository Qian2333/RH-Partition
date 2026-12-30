import Lib.General.Groups.ProfiniteCharacters

noncomputable section

section Corestriction

open QuotientGroup MulAction Function AddMonoidHom Fintype

variable {R Γ : Type} {H : Type*} [CommRing R] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [Group H] {M : New.DiscreteModule R Γ} [CompactSpace Γ] (U : OpenSubgroup Γ) [TopologicalSpace H]
  (φ : H →ₜ* Γ)

def New.QZChar.comap : QZChar Γ →+ QZChar H := pairMapZ1 φ LinearMap.id

omit [IsTopologicalGroup Γ] [CompactSpace Γ] in
lemma New.QZChar.comap_val_apply (χ : ↥(QZChar Γ)) (h : H) :
    (QZChar.comap φ χ).val h = χ.val (φ h) := by sorry

omit [IsTopologicalGroup Γ] [CompactSpace Γ] in

lemma New.QZChar.comap_apply [IsTopologicalGroup H] (χ : ↥(QZChar Γ)) (h : H) :
    QZChar.toHom (QZChar.comap φ χ) h = QZChar.toHom χ (φ h) := by sorry

lemma New.QZChar.exists_ker_eq_of_isCyclic [U.Normal] (h_cyclic : IsCyclic (Γ ⧸ U.toSubgroup)) :
    ∃ χ : ↥(QZChar Γ), ker χ = U.toSubgroup := by sorry

namespace New.DiscreteModule

lemma funModule_apply_one (u : U.toSubgroup) (F : (M.funModule U).V) :
    (M.funModule U).ρ u F ⟦1⟧ = (M.restrictTo U).ρ u (F ⟦1⟧) := by sorry

abbrev shapiroZ1 : ↥(Z1 (M.funModule U).ρ) →+ ↥(Z1 (M.restrictTo U).ρ) :=
  pairMapZ1 (ρ := (M.funModule U).ρ) (subgroupIncl U.1) (LinearMap.proj ⟦1⟧)
    (M.funModule_apply_one U)

abbrev shapiroH2 : New.H2 (M.funModule U).ρ →ₗ[R] New.H2 (M.restrictTo U).ρ :=
  pairMapH2 (ρ := (M.funModule U).ρ) (subgroupIncl U.1) (LinearMap.proj ⟦1⟧)
    (M.funModule_apply_one U)

abbrev corestrictH0 (y : (M.restrictTo U).H0) : M.V := M.sum U fun x ↦ M.ρ x.out y

omit [IsTopologicalGroup Γ] [CompactSpace Γ] in

lemma exists_coset_section :
    ∃ s : Γ ⧸ U.toSubgroup → Γ,
      (∀ g ∈ U.toSubgroup, s g = 1) ∧
      (∀ x : Γ ⧸ (U : Subgroup Γ), (s x)⁻¹ • x = ⟦1⟧) ∧
      ∀ (x : Γ ⧸ (U : Subgroup Γ)) (g : Γ), (s x)⁻¹ * g * s (g⁻¹ • x) ∈ U.toSubgroup := by sorry

lemma shapiro_H0 (F : (M.funModule U).H0) :
    ∃ y : (M.restrictTo U).H0, (fun x : Γ ⧸ U.toSubgroup ↦ M.ρ x.out y) = F.val := by sorry

lemma shapiro_H1 (F : Z1 (M.funModule U).ρ) (m : M.V)
    (h_cob : ∀ u : U.toSubgroup, F.val u ⟦1⟧ = M.ρ u m - m) :
    ∃ n : (M.funModule U).V, ∀ g : Γ, F.val g = ρ (M.funModule U) g n - n := by sorry

lemma shapiroH2_injective : Injective (M.shapiroH2 U) := by sorry

lemma index_smul_eq_sum_const (m : M.V) : U.index • m = M.sum U fun _ : Γ ⧸ U.toSubgroup ↦ m := by sorry

lemma mapH2_sum_eq_index_smul (β : New.H2 (M.funModule U).ρ) (α : M.H2) :
    M.resH2 U α = M.shapiroH2 U β → (M.sum U).mapH2 β = U.index • α := by sorry

lemma cyclicClass_corestrictH0 (χ : ↥(QZChar Γ))
    (w : ↥(M.restrictTo U).H0) {v : M.H0} (h_norm : M.corestrictH0 U w = v) (α : M.H2)
    (h_res : M.resH2 U α = cyclicClass (M.restrictTo U).ρ (QZChar.comap (subgroupIncl U) χ) w) :
    cyclicClass M.ρ χ v = U.index • α := by sorry

lemma index_smul_eq_zero_of_resH2 {x : M.H2} : M.resH2 U x = 0 → U.index • x = 0 := by sorry

omit [IsTopologicalGroup Γ] [CompactSpace Γ] in

lemma resH2_cyclicClass_eq_zero_of_nsmul_eq {χ : ↥(QZChar Γ)} {k : ℕ} {r : M.V}
    {U : Subgroup Γ} {w : M.H0} (h_w : k • r = ↑w) (h_fix : ∀ g : U, M.ρ g r = r)
    (h_kχ : ∀ g : U, k • χ.val g = 0) : M.resH2 U (cyclicClass M.ρ χ w) = 0 := by sorry

omit [IsTopologicalGroup Γ] [CompactSpace Γ] in

lemma resH2_cyclicClass_eq_zero {χ : ↥(QZChar Γ)} {k : ℕ} {r : M.V} {U : Subgroup Γ} :
    ∀ {w : M.H0}, (k : ℕ) • r = ↑w →
      (∀ g : U, M.ρ g r = r ∧ k • χ.val g = 0) → M.resH2 U (cyclicClass M.ρ χ w) = 0 := by sorry

end New.DiscreteModule

end Corestriction

section SylowReduction

open QuotientGroup QuotientAddGroup Subgroup

namespace New.DiscreteModule

variable {R Γ : Type} [CommRing R] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {M : DiscreteModule R Γ} [CompactSpace Γ]

structure HoldsCorestrictions (U : OpenSubgroup Γ) (Y' : AddSubgroup (Z1 (M.restrictTo U).ρ))
    (Y : AddSubgroup (Z1 M.ρ)) : Prop where

  coboundary_mem : ∀ m : M.V, M.coboundary m ∈ Y

  exists_corestriction :
    ∀ y ∈ Y', ∃ F : ↥(Z1 (M.funModule U).ρ), M.shapiroZ1 U F = y ∧ (M.sum U).mapZ1 F ∈ Y

omit [IsTopologicalGroup Γ] [CompactSpace Γ] in

lemma resH2_subgroupOf_eq_zero_symm {U V : Subgroup Γ} {α : M.H2} :
    (M.restrictTo V).resH2 (U.subgroupOf V) (M.resH2 V α) = 0 →
    (M.restrictTo U).resH2 (V.subgroupOf U) (M.resH2 U α) = 0 := by sorry

lemma mem_of_prime_step (S : AddSubgroup M.H2) {α : M.H2} {W : OpenSubgroup Γ} [W.Normal]
    (hW : M.resH2 W α = 0)
    (h_step : ∀ (U : OpenSubgroup Γ) (V : OpenSubgroup U.toSubgroup) [V.Normal], W ≤ U →
      W.toSubgroup.subgroupOf U ≤ V →
      V.index.Prime →
      ∀ s ∈ S,
        (M.restrictTo U).resH2 V (M.resH2 U (α - s)) = 0 → ∃ s' ∈ S, M.resH2 U (α - s') = 0) :
    α ∈ S := by sorry

end New.DiscreteModule

end SylowReduction

end
