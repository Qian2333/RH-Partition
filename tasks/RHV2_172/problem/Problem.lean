import Lib.CM.Sigma.ThetaSections

noncomputable section

namespace New

open Complex Set PeriodPair NumberField Module FractionalIdeal nonZeroDivisors Submodule CMLattice
  QuadField RingOfIntegers NeZero Basis

variable {d : ℕ}

def CMLattice.latticeModule [PrimeSevenModEight d]
    (C : CMLattice d) : Submodule (𝓞 (QuadField d)) ℂ where
  toAddSubmonoid := C.Λ.1
  smul_mem' y _ hx := C.mul_mem_of_quadInt ⟨y, rfl⟩ hx

def QuadField.scaledIdeal (d : ℕ) :
    ℂˣ × (FractionalIdeal (𝓞 (QuadField d))⁰ (QuadField d))ˣ →* Submodule (𝓞 (QuadField d)) ℂ :=
  MonoidHom.coprod

    ((Submodule.spanSingleton (𝓞 (QuadField d))).toMonoidHom.comp (Units.coeHom ℂ))

    (MonoidHom.comp
      ((mapHom (IsScalarTower.toAlgHom (𝓞 (QuadField d)) (QuadField d) ℂ)).comp
        (coeSubmoduleHom (𝓞 (QuadField d))⁰ (QuadField d))).toMonoidHom
      (Units.coeHom _))

variable {C : CMLattice d}
  {x : ℂˣ × (FractionalIdeal (𝓞 (QuadField d))⁰ (QuadField d))ˣ}

lemma QuadField.mem_scaledIdeal {x : ℂˣ × (FractionalIdeal (𝓞 (QuadField d))⁰ (QuadField d))ˣ}
    {z : ℂ} : z ∈ scaledIdeal d x ↔ ∃ y ∈ x.2.val, (x.1 : ℂ) * (y : QuadField d) = z := by sorry

lemma QuadField.linearIndependent_mul_basis [PrimeSevenModEight d]
    {𝔠 : (FractionalIdeal (𝓞 (QuadField d))⁰ (QuadField d))ˣ} (b : Basis (Fin 2) ℤ 𝔠.1) (c : ℂˣ) :
    LinearIndependent ℝ ![(c * b 0 : ℂ), c * b 1] := by sorry

lemma QuadField.not_lattice_le_comap_half (L : PeriodPair) {a : ℂ} (ha : a.re = (quadGen d).re) :
    ¬L.lattice ≤ L.lattice.comap (.mulLeft ℤ (a / 2)) := by sorry

lemma weierstrassP_mul_eq_of_mul_mem_iff {L L' : PeriodPair} {c : ℂ} (hc : c ≠ 0)
    (hL' : ∀ x : ℂ, c * x ∈ L'.lattice ↔ x ∈ L.lattice) (z : ℂ) :
    ℘[L'] (c * z) = ℘[L] z * (c ^ 2)⁻¹ := by sorry

lemma g₂_eq_of_mul_mem_iff {L L' : PeriodPair} {c : ℂ} (hc : c ≠ 0)
    (hL' : ∀ x : ℂ, c * x ∈ L'.lattice ↔ x ∈ L.lattice) : L'.g₂ = L.g₂ * (c ^ 4)⁻¹ := by sorry

lemma exists_mem_lattice_quadGen_mul_half_notMem (L : PeriodPair) :
    ∃ l ∈ L.lattice,
      quadGen d * (l / 2) ∉ L.lattice ∧ starRingEnd ℂ (quadGen d) * (l / 2) ∉ L.lattice := by sorry

lemma QuadField.exists_cmLattice_latticeModule_eq_scaledIdeal [PrimeSevenModEight d]
    (𝔠 : (FractionalIdeal (𝓞 (QuadField d))⁰ (QuadField d))ˣ) :
    ∃ (C : CMLattice d) (u : ℂˣ), latticeModule C = scaledIdeal d (u, 𝔠) := by sorry

lemma QuadField.exists_eq_scaledIdeal_mul_of_mk_eq_one
    {𝔠 : (FractionalIdeal (𝓞 (QuadField d))⁰ (QuadField d))ˣ}
    (h𝔠 : ClassGroup.mk (QuadField d) 𝔠 = 1) (N : Submodule (𝓞 (QuadField d)) ℂ) :
    ∃ u : ℂˣ, N = scaledIdeal d (u, 𝔠) * N := by sorry

variable [PrimeSevenModEight d]

lemma CMLattice.exists_latticeModule_eq_scaledIdeal (C : CMLattice d) :
    ∃ x : ℂˣ × (FractionalIdeal (𝓞 (QuadField d))⁰ (QuadField d))ˣ,
      latticeModule C = scaledIdeal d x := by sorry

lemma CMLattice.exists_latticeModule_eq_scaledIdeal_mul
    (𝔠 : (FractionalIdeal (𝓞 (QuadField d))⁰ (QuadField d))ˣ) (C : CMLattice d) :
    ∃ (D : CMLattice d) (u : ℂˣ), latticeModule D = scaledIdeal d (u, 𝔠) * latticeModule C := by sorry

def QuadField.latticeEquiv (h : latticeModule C = scaledIdeal d x) : x.2 ≃+ C.Λ :=
  AddEquiv.ofBijective
    (AddHom.mk (fun y ↦ ⟨x.1 * y, h.ge (mem_scaledIdeal.2 ⟨y, y.2, rfl⟩)⟩)
      (fun y z ↦ Subtype.ext (by simp [mul_add])))
    ⟨fun y z hyz ↦ Subtype.ext (by simpa using congrArg Subtype.val hyz),
      fun z ↦ by simpa [mem_scaledIdeal, Subtype.ext_iff] using h.le z.2⟩

lemma QuadField.area_eq_of_eq_scaledIdeal {C : CMLattice d}
    {x : ℂˣ × (FractionalIdeal (𝓞 (QuadField d))⁰ (QuadField d))ˣ}
    (hC : latticeModule C = scaledIdeal d x) :
    C.area = ‖x.1.val‖ ^ 2 * absNorm x.2.val * √d / 2 := by sorry

end New

section GoodReduction

open NumberField Finset ComplexConjugate nonZeroDivisors

namespace PeriodPair
open New
variable {L L' : PeriodPair} {u u₁ u₂ u₃ : ℂ}

structure IsOrderTwo (L : PeriodPair) (u : ℂ) : Prop where

  notMem : u ∉ L.lattice

  add_self_mem : u + u ∈ L.lattice

noncomputable def scaledDisc (L : PeriodPair) (u : ℂ) : ℂ := 288 * ℘[L] u ^ 2 / deriv ℘'[L] u - 64

lemma deriv_derivWeierstrassP_eq_sumInvPow (hu : u ∉ L.lattice) :
    deriv ℘'[L] u = 6 * L.sumInvPow u 4 := by sorry

lemma weierstrassP_congr (h_sub : u₁ - u₂ ∈ L.lattice) : ℘[L] u₁ = ℘[L] u₂ := by sorry

lemma scaledDisc_congr (hu₁ : u₁ ∉ L.lattice) (h_sub : u₁ - u₂ ∈ L.lattice) :
    L.scaledDisc u₁ = L.scaledDisc u₂ := by sorry

lemma IsOrderTwo.weierstrassP_cubic_eq_zero (hu : L.IsOrderTwo u) :
    4 * ℘[L] u ^ 3 - L.g₂ * ℘[L] u - L.g₃ = 0 := by sorry

lemma IsOrderTwo.weierstrassP_ne (h₁ : L.IsOrderTwo u₁) (h₂ : L.IsOrderTwo u₂)
    (h₃ : L.IsOrderTwo u₃) (h_sum : u₁ + u₂ + u₃ ∈ L.lattice) : ℘[L] u₁ ≠ ℘[L] u₂ := by sorry

lemma IsOrderTwo.sum_eq_zero_and_deriv_derivWeierstrassP_eq (h₁ : L.IsOrderTwo u₁)
    (h₂ : L.IsOrderTwo u₂) (h₃ : L.IsOrderTwo u₃) (h_sum : u₁ + u₂ + u₃ ∈ L.lattice) :
    ℘[L] u₁ + ℘[L] u₂ + ℘[L] u₃ = 0 ∧
    deriv ℘'[L] u₁ = 2 * (℘[L] u₁ - ℘[L] u₂) * (℘[L] u₁ - ℘[L] u₃) := by sorry

lemma IsOrderTwo.scaledDisc_eq (h₁ : L.IsOrderTwo u₁) (h₂ : L.IsOrderTwo u₂)
    (h₃ : L.IsOrderTwo u₃) (h_sum : u₁ + u₂ + u₃ ∈ L.lattice) :
    L.scaledDisc u₁ =
      -16 * (℘[L] u₂ - ℘[L] u₃) ^ 2 / ((℘[L] u₃ - ℘[L] u₁) * (℘[L] u₁ - ℘[L] u₂)) := by sorry

lemma IsOrderTwo.scaledDisc_sum_prod (h₁ : L.IsOrderTwo u₁) (h₂ : L.IsOrderTwo u₂)
    (h₃ : L.IsOrderTwo u₃) (h_sum : u₁ + u₂ + u₃ ∈ L.lattice) :
    L.scaledDisc u₁ + L.scaledDisc u₂ + L.scaledDisc u₃ = -48 ∧
    L.scaledDisc u₁ * L.scaledDisc u₂ * L.scaledDisc u₃ = -2 ^ 12 := by sorry

lemma sumInvPow_four_of_two_cosets {c : ℂ} (hc : c ≠ 0) (hu : u ∉ L.lattice)
    (hL' : ∀ x : ℂ, c * x ∈ L'.lattice ↔ x + u ∈ L.lattice ∨ x ∈ L.lattice) (y : ℂ) :
    L'.sumInvPow (c * y) 4 = (L.sumInvPow (u + y) 4 + L.sumInvPow y 4) / c ^ 4 := by sorry

lemma deriv_derivWeierstrassP_of_two_cosets {c : ℂ} (hc : c ≠ 0) (hu : u ∉ L.lattice)
    (hL' : ∀ x : ℂ, c * x ∈ L'.lattice ↔ x + u ∈ L.lattice ∨ x ∈ L.lattice) {y : ℂ}
    (hcy : c * y ∉ L'.lattice) (huy : u + y ∉ L.lattice) (hy : y ∉ L.lattice) :
    deriv ℘'[L'] (c * y) = (deriv ℘'[L] (u + y) + deriv ℘'[L] y) / c ^ 4 := by sorry

lemma g₂_eq_of_two_cosets {c : ℂ} (hc : c ≠ 0) (hu : u ∉ L.lattice)
    (hL' : ∀ x : ℂ, c * x ∈ L'.lattice ↔ x + u ∈ L.lattice ∨ x ∈ L.lattice) :
    L'.g₂ = (L.g₂ + 10 * deriv ℘'[L] u) / c ^ 4 := by sorry

lemma IsOrderTwo.scaledDisc_mul_of_isogeny {L L' : PeriodPair} {u₁ u₂ u₃ : ℂ}
    (h₁ : L.IsOrderTwo u₁) (h₂ : L.IsOrderTwo u₂)
    (h₃ : L.IsOrderTwo u₃) (h_sum : u₁ + u₂ + u₃ ∈ L.lattice) {c : ℂ} (hc : c ≠ 0)
    (hL' : ∀ x : ℂ, c * x ∈ L'.lattice ↔ x + u₁ ∈ L.lattice ∨ x ∈ L.lattice) :
    L.scaledDisc u₁ * L'.scaledDisc (c * u₂) = 2 ^ 12 := by sorry

end PeriodPair

namespace New

open PeriodPair QuadField Submodule
variable {p : ℕ} [Fact p.Prime] {x y : ℂ_[p]}

lemma norm_sub_le_one (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x - y‖ ≤ 1 := by sorry

lemma norm_sq_eq_of_norm_add_le_one (h_add : ‖x + y‖ ≤ 1) (h_mul : 1 < ‖x * y‖) :
    ‖x‖ ^ 2 = ‖x * y‖ := by sorry

lemma norm_le_one_of_cycle {G : Type*} [Group G] [Finite G] (g : G) {s s' s₀ : G → ℂ_[p]}
    (h_sum : ∀ c : G, ‖s c + s' c + s₀ c‖ ≤ 1) (h_dual : ∀ c : G, ‖s c * s' (g * c)‖ ≤ 1)
    (h_step : ∀ c : G, s (g * c) * s₀ (g * c) = -s c) (c : G) : ‖s c‖ ≤ 1 := by sorry

namespace CMLattice
variable {d : ℕ} (C : CMLattice d) {D : CMLattice d} {b : ℂ}

lemma isOrderTwo_t : C.IsOrderTwo C.t := by sorry

lemma scaledDisc_t : C.scaledDisc C.t = C.a₁ ^ 4 - 64 := by sorry

lemma one_sub_eq_quadGen_or_conj (hb : b = quadGen d ∨ b = conj (quadGen d)) :
    1 - b = quadGen d ∨ 1 - b = conj (quadGen d) := by sorry

variable [PrimeSevenModEight d]

lemma mem_quadInt_of_eq_quadGen_or_conj (hb : b = quadGen d ∨ b = conj (quadGen d)) :
    b ∈ quadInt d := by sorry

lemma isOrderTwo_mul_t (hb : b = quadGen d ∨ b = conj (quadGen d)) : C.IsOrderTwo (b * C.t) := by sorry

lemma scaledDisc_sum_prod (hb : b = quadGen d ∨ b = conj (quadGen d)) :
    C.scaledDisc (b * C.t) + C.scaledDisc ((1 - b) * C.t) + C.scaledDisc C.t = -48 ∧
    C.scaledDisc (b * C.t) * C.scaledDisc ((1 - b) * C.t) * C.scaledDisc C.t = -2 ^ 12 := by sorry

noncomputable def halfIdeal (e : 𝓞 (QuadField d)) :
    (FractionalIdeal (𝓞 (QuadField d))⁰ (QuadField d))ˣ :=
  .mk0 (1 + .spanSingleton (𝓞 (QuadField d))⁰ ((e : QuadField d) / 2))
    (zero_lt_one.trans_le le_self_add).ne'

lemma mul_mem_iff_of_halfIdeal (hb : b = quadGen d ∨ b = conj (quadGen d)) {e : 𝓞 (QuadField d)}
    (he : ((e : QuadField d) : ℂ) = b) {c : ℂˣ}
    (hD : D.latticeModule = scaledIdeal d (c, halfIdeal e) * C.latticeModule) (z : ℂ) :
    c * z ∈ D.Λ ↔ z + b * C.t ∈ C.Λ ∨ z ∈ C.Λ := by sorry

lemma scaledDisc_two_isogeny (hb : b = quadGen d ∨ b = conj (quadGen d)) {c : ℂ} (hc : c ≠ 0)
    (hD : ∀ z : ℂ, c * z ∈ D.Λ ↔ z + b * C.t ∈ C.Λ ∨ z ∈ C.Λ) :
    C.scaledDisc (b * C.t) * D.scaledDisc ((1 - b) * D.t) = 2 ^ 12 ∧
    D.scaledDisc (b * D.t) * D.scaledDisc D.t = -C.scaledDisc (b * C.t) := by sorry

def IsInClass (𝒞 : ClassGroup (𝓞 (QuadField d))) : Prop :=
  ∃ (c : ℂˣ) (𝔞 : (FractionalIdeal (𝓞 (QuadField d))⁰ (QuadField d))ˣ),
    ClassGroup.mk (QuadField d) 𝔞 = 𝒞 ∧ C.latticeModule = scaledIdeal d (c, 𝔞)

lemma exists_forall_isInClass : ∃ D : ClassGroup (𝓞 (QuadField d)) → CMLattice d,
    (∀ 𝒞 : ClassGroup (𝓞 (QuadField d)), (D 𝒞).IsInClass 𝒞) ∧
    ∃ 𝒞 : ClassGroup (𝓞 (QuadField d)), D 𝒞 = C := by sorry

variable {C} in

lemma IsInClass.exists_eq_scaledIdeal_mul {𝒞 : ClassGroup (𝓞 (QuadField d))}
    {𝔟 : (FractionalIdeal (𝓞 (QuadField d))⁰ (QuadField d))ˣ} (hC : C.IsInClass 𝒞)
    (hD : D.IsInClass (ClassGroup.mk (QuadField d) 𝔟 * 𝒞)) :
    ∃ c : ℂˣ, D.latticeModule = scaledIdeal d (c, 𝔟) * C.latticeModule := by sorry

lemma exists_class_scaledDisc_mul (hb : b = quadGen d ∨ b = conj (quadGen d)) :
    ∃ 𝔤 : ClassGroup (𝓞 (QuadField d)), ∀ {C D : CMLattice d} {𝒞 : ClassGroup (𝓞 (QuadField d))},
      C.IsInClass 𝒞 → D.IsInClass (𝔤 * 𝒞) →
      C.scaledDisc (b * C.t) * D.scaledDisc ((1 - b) * D.t) = 2 ^ 12 ∧
      D.scaledDisc (b * D.t) * D.scaledDisc D.t = -C.scaledDisc (b * C.t) := by sorry

section Family

variable {D : ClassGroup (𝓞 (QuadField d)) → CMLattice d}

lemma norm_scaledDisc_le_one {p : ℕ} [Fact p.Prime] {d : ℕ} [PrimeSevenModEight d]
    {D : ClassGroup (𝓞 (QuadField d)) → CMLattice d}
    (hD : ∀ 𝒞 : ClassGroup (𝓞 (QuadField d)), (D 𝒞).IsInClass 𝒞)
    (ι : ℂ →+* ℂ_[p]) (𝒞 : ClassGroup (𝓞 (QuadField d))) :
    (∀ b : ℂ, b = quadGen d ∨ b = conj (quadGen d) →
      ‖ι ((D 𝒞).scaledDisc (b * (D 𝒞).t))‖ ≤ 1) ∧
    ‖ι ((D 𝒞).scaledDisc (D 𝒞).t)‖ ≤ 1 := by sorry

lemma prod_scaledDisc_t (hD : ∀ 𝒞 : ClassGroup (𝓞 (QuadField d)), (D 𝒞).IsInClass 𝒞) :
    ∏ 𝒞 : ClassGroup (𝓞 (QuadField d)), (D 𝒞).scaledDisc (D 𝒞).t =
      (-1) ^ Fintype.card (ClassGroup (𝓞 (QuadField d))) := by sorry

end Family

lemma norm_disc_eq_one {p : ℕ} [Fact p.Prime] {d : ℕ} (C : CMLattice d) [PrimeSevenModEight d]
    (ι : ℂ →+* ℂ_[p]) : ‖ι C.a₁ ^ 4 - 64‖ = 1 := by sorry

end CMLattice

lemma norm_lt_one_of_eq_mul_add_mul {p : ℕ} [Fact p.Prime] {x y : ℂ_[p]} (hx : ‖x‖ ≤ 1)
    (hy : ‖y‖ ≤ 1) {u v z : ℂ_[p]} (hz : z = x * u + y * v) (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) :
    ‖z‖ < 1 := by sorry

end New

end GoodReduction

end
