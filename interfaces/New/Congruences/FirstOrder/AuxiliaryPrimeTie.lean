import New.Congruences.FirstOrder.FittingBlock
import New.Congruences.FirstOrder.TiedTraces

open Pi Fintype Polynomial Nat Group Submodule ComplexOrder

attribute [local instance low] Fintype.ofFinite

attribute [local instance 1100] RingHomClass.toAddMonoidHomClass MonoidHomClass.toMulHomClass

namespace New.Patching.BaseLevel

variable {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {E : Type} [Field E] [CMType E]
  [Algebra E Ω] {n : Type} [Fintype n] [DecidableEq n]
  [Nonempty n] {V : Space E n 1} {κ : Weight E} {J : Type} [Fintype J] [DecidableEq J] {ν c : ℕ}
  {D : BaseLevel V κ c} (Q : TaylorWilesPlaces E J (ℓ ^ ν)) {N : Isotypic V κ → GalRep ℓ E n}
  [V.IsStd] [WeilData E] {a : Gal(Ω/E) →* EllAdicIntegers}

set_option synthInstance.maxHeartbeats 200000

omit [Nonempty n] [Fintype J] [DecidableEq J] [V.IsStd] [WeilData E] in
lemma integralEnd_mul_apply (s s' : D.integralEnd Q.place) (y : D.formsOfLevel Q.place) :
    (s * s').val y = s.val (s'.val y) := by sorry

omit [Nonempty n] [Fintype J] [DecidableEq J] [V.IsStd] [WeilData E] in
lemma isSMulRegular_integralEnd {k : ℕ} (hk : k ≠ 0) :
    IsSMulRegular (D.integralEnd Q.place) k := by sorry

omit [DecidableEq J] in

lemma map_traceElement_sub_pow_mul (hN : IsGalRepTwist N a) {R : Type*} [Ring R]
    (σ : D.integralEnd Q.place →+* R) {j : J} (q_one : ((Q.place j).q : R) = 1)
    (H : EllAdicIntegers[X]) (t : ℕ) (g : Gal(Ω/E)) :
    σ (heckeAction
      (traceElement hN ((X - C ((Q.place j).q ^ t : EllAdicIntegers)) * H) (Q.frobData j).frob g)) =
      σ (heckeAction (traceElement hN ((X - 1) * H) (Q.frobData j).frob g)) := by sorry

theorem exists_mul_traceElement_tameGenerator_eq_frob (hQ : ∀ j : J, D.IsOffLevel ![] (Q.place j))
    (hN : IsGalRepTwist N a) (ha : ∀ j : J, a (Q.frobData j).isPlaceOver.tameGenerator = 1)
    (j : J) {H : EllAdicIntegers[X]} {t : ℕ} (ht : t ≠ 0) (δ : D.heckeAlgebra Q.place)
    (h_chain : ∀ x : D.Eigensystem Q.place, x.val ∈ D.Eigensystem ![] → δ.val x ≠ 0 →
      HasRootChain (x.val.heckePolyAt (Q.place j)) (H.map (algebraMap EllAdicIntegers ℂ))
        (Q.place j).q (algebraMap EllAdicIntegers ℂ (a (Q.frobData j).frob))⁻¹ t)
    {R : Type*} [Ring R] {σ : D.integralEnd Q.place →+* R}
    (hσ : IsReductionMod σ (ℓ ^ ν) (2 * (card n)!)) :
    ∃ der ∈ D.localOperators Q j,
      (∀ g : Gal(Ω/E),
        (∑ k : GL (Fin (card n)) (ResField (Q.place j)), D.residueRep Q (mulSingle j k)) *
          heckeAction (traceElement hN (X - 1) (Q.frobData j).isPlaceOver.tameGenerator g) = 0) ∧
      (∀ g : Gal(Ω/E), σ (der * heckeAction
          (traceElement hN (X - 1) (Q.frobData j).isPlaceOver.tameGenerator g)) =
        σ ((∑ k : GL (Fin (card n)) (ResField (Q.place j)), D.residueRep Q (mulSingle j k)) *
          heckeAction (traceElement hN ((X - 1) * H) (Q.frobData j).frob g))) ∧
      ∀ g : GL (Fin (card n)) (ResField (Q.place j)),
        ∃ Z : D.integralEnd Q.place, σ (c • (der * (D.residueRep Q (mulSingle j g) - 1))) =
          σ ((∑ k : GL (Fin (card n)) (ResField (Q.place j)), D.residueRep Q (mulSingle j k)) * Z) ∧
        heckeAction δ *
          (∑ k : (j : J) → GL (Fin (card n)) (ResField (Q.place j)), D.residueRep Q k) * Z = 0 := by sorry

open Algebra in
omit [Nonempty n] [Fintype J] [DecidableEq J] [V.IsStd] [WeilData E] in

lemma commute_of_mem_localOperators_of_ne (i j : J) (hij : i ≠ j) (s : D.integralEnd Q.place)
    (hs : s ∈ D.localOperators Q i)
    (s' : D.integralEnd Q.place) (hs' : s' ∈ D.localOperators Q j) : Commute s s' := by sorry

open Finset in

theorem exists_deformed_norm_family (hQ : ∀ j : J, D.IsOffLevel ![] (Q.place j))
    (hN : IsGalRepTwist N a) (ha : ∀ j : J, a (Q.frobData j).isPlaceOver.tameGenerator = 1)
    {H : J → EllAdicIntegers[X]} {t : ℕ} (ht : t ≠ 0) (δ' : D.heckeAlgebra Q.place)
    (h_chain : ∀ (j : J) (x : D.Eigensystem Q.place), x.val ∈ D.Eigensystem ![] → δ'.val x ≠ 0 →
      HasRootChain (x.val.heckePolyAt (Q.place j)) ((H j).map (algebraMap EllAdicIntegers ℂ))
        (Q.place j).q (algebraMap EllAdicIntegers ℂ (a (Q.frobData j).frob))⁻¹ t)
    {R : Type*} [Ring R] {σ : D.integralEnd Q.place →+* R}
    (hσ : IsReductionMod σ (ℓ ^ ν) (2 * (Fintype.card n)!)) :
    ∃ 𝒩 Y : Finset J → D.integralEnd Q.place,
      (∀ (s : D.heckeAlgebra Q.place) (S : Finset J), Commute (heckeAction s) (𝒩 S)) ∧
      𝒩 ∅ = ∑ g : (j : J) → GL (Fin (Fintype.card n)) (ResField (Q.place j)), D.residueRep Q g ∧
      (∀ G ∈ tiedIdeal Q hN H,
        σ (∑ S : Finset J, 𝒩 Sᶜ * heckeAction (G.coeff (∑ j ∈ S, .single j 1))) = 0) ∧
      (∀ S : Finset J, σ ((c ^ 2 • heckeAction δ') ^ card J * 𝒩 S) =
        σ (Y S * ∑ g : (j : J) → GL (Fin (card n)) (ResField (Q.place j)), D.residueRep Q g)) ∧
      Y ∅ = (c ^ 2 • heckeAction δ') ^ card J := by sorry

section

omit [Nonempty n] [V.IsStd] [WeilData E]

lemma exists_norm_apply_eq_smul (hQ : ∀ j : J, D.IsOffLevel ![] (Q.place j)) :
    ∃ Ψ : D.integralEnd Q.place, ∀ y : D.formsOfLevel Q.place, y.val ∈ D.formsOfLevel ![] →
      ((∑ g : (j : J) → GL (Fin (card n)) (ResField (Q.place j)), D.residueRep Q g) * Ψ).val y =
        c • y := by sorry

omit [DecidableEq J] in

lemma sub_dvd_pow_sub_smul_pow (A δ₀ : D.heckeAlgebra Q.place) (n₀ : EllAdicIntegers) (k : ℕ) :
    δ₀ - algebraMap EllAdicIntegers (D.heckeAlgebra Q.place) n₀ ∣
      (c ^ 2 • (A * δ₀)) ^ k - (n₀ * c ^ 2) ^ k • A ^ k := by sorry

omit [DecidableEq J] in

lemma heckeAction_pow_apply {A δ₀ : D.heckeAlgebra Q.place} {n₀ : EllAdicIntegers}
    {y : D.formsOfLevel Q.place} (hy : (heckeAction δ₀).val y = n₀ • y) (i : ℕ)
    (s : D.heckeAlgebra Q.place) :
    (heckeAction ((c ^ 2 • (A * δ₀)) ^ i * s)).val y =
      (n₀ * c ^ 2) ^ i • (heckeAction (A ^ i * s)).val y := by sorry

end

omit [Nonempty n] in

lemma norm_mul_heckeAction_apply (hQ : ∀ j : J, D.IsOffLevel ![] (Q.place j))
    {A δ₀ : D.heckeAlgebra Q.place} {n₀ : EllAdicIntegers} {u l y : D.formsOfLevel Q.place} {d : ℕ}
    (hu : (∑ g : (j : J) → GL (Fin (card n)) (ResField (Q.place j)), D.residueRep Q g).val u =
      d • c • l)
    (h_proj : (heckeAction (A * δ₀)).val l = n₀ • (heckeAction A).val y)
    (s : D.heckeAlgebra Q.place) :
    ((∑ g : (j : J) → GL (Fin (card n)) (ResField (Q.place j)), D.residueRep Q g) *
        heckeAction (c ^ 2 • (A * δ₀) * s)).val u =
      (n₀ * c ^ 2) • d • c • (heckeAction (A * s)).val y := by sorry

omit [Nonempty n] in
open Finset in

lemma sum_mul_residueRep_apply_eq_smul (h_offLevel : ∀ j : J, D.IsOffLevel ![] (Q.place j))
    {A δ₀ : D.heckeAlgebra Q.place} {n₀ : EllAdicIntegers} {u l y : D.formsOfLevel Q.place}
    {d i : ℕ}
    (hu : (∑ g : (j : J) → GL (Fin (Fintype.card n)) (ResField (Q.place j)),
      D.residueRep Q g).val u = d • c • l)
    (h_proj : (heckeAction (A * δ₀)).val l = n₀ • (heckeAction A).val y)
    (h_lift : (heckeAction δ₀).val y = n₀ • y) {Y : Finset J → D.integralEnd Q.place}
    (Y_empty : Y ∅ = heckeAction (c ^ 2 • (A * δ₀)) ^ i) {coef : Finset J → D.heckeAlgebra Q.place}
    (h_low : ∀ S : Finset J, S ≠ univ → (heckeAction (coef S)).val y = 0) :
    (∑ S : Finset J, Y Sᶜ *
        ((∑ g : (j : J) → GL (Fin (Fintype.card n)) (ResField (Q.place j)), D.residueRep Q g) *
          heckeAction (c ^ 2 • (A * δ₀) * coef S))).val u =
      (n₀ * c ^ 2) ^ (i + 1) • d • c • (heckeAction (A ^ (i + 1) * coef univ)).val y := by sorry

open Finset in

theorem smul_top_coeff_mem_ellIntegralForms (hQ : ∀ j : J, D.IsOffLevel ![] (Q.place j))
    (hN : IsGalRepTwist N a) (ha : ∀ j : J, a (Q.frobData j).isPlaceOver.tameGenerator = 1)
    {H : J → EllAdicIntegers[X]} {t : ℕ} (ht : t ≠ 0) (A δ₀ : D.heckeAlgebra Q.place)
    (n₀ : EllAdicIntegers)
    (h_chain : ∀ (j : J) (x : D.Eigensystem Q.place), x.val ∈ D.Eigensystem ![] →
      (A * δ₀).val x ≠ 0 →
      HasRootChain (x.val.heckePolyAt (Q.place j)) ((H j).map (algebraMap EllAdicIntegers ℂ))
        (Q.place j).q (algebraMap EllAdicIntegers ℂ (a (Q.frobData j).frob))⁻¹ t)
    (h_dvd : (2 * (Fintype.card n)! : ℕ) * (n₀ * c ^ 2) ^ (Fintype.card J + 1) ∣ ℓ ^ ν)
    {𝒟 : MvPolynomial J (D.heckeAlgebra Q.place)}
    (h𝒟 : .C (δ₀ - algebraMap EllAdicIntegers (D.heckeAlgebra Q.place) n₀) * 𝒟 ∈ tiedIdeal Q hN H)
    {l y : D.formsOfLevel Q.place} (hl : l.val ∈ D.formsOfLevel ![]) {d : ℕ}
    (hd : d • l.val ∈ ellIntegralForms)
    (h_proj : (heckeAction (A * δ₀)).val l = n₀ • (heckeAction A).val y)
    (h_lift : (heckeAction δ₀).val y = n₀ • y)
    (h_low : ∀ S : Finset J, S ≠ univ →
      (heckeAction (𝒟.coeff (∑ j ∈ S, .single j 1))).val y = 0) :
    d • c • ((heckeAction (A ^ (Fintype.card J + 1) * 𝒟.coeff (∑ j : J, .single j 1))).val y :
      V.forms κ) ∈ ellIntegralForms := by sorry

omit [Fintype J] [DecidableEq J] in

lemma C_prod_sub_prod_mul_mem {R : Type*} [CommRing R] {ι K : Type*} [Fintype K]
    {I : Ideal (MvPolynomial J R)} {f : MvPolynomial J R} {β : ι → R}
    (hI : ∀ i : ι, .C (β i) * f ∈ I) (g : K → ι) (value : K → R) :
    .C (∏ k, (value k - β (g k)) - ∏ k, value k) * f ∈ I := by sorry

omit [DecidableEq J] in
open Function Finset Selmer in

lemma exists_heckeAlgebra_ribetElement (hN : IsGalRepTwist N a) {ι : Type}
    (δ : ι → D.Eigensystem Q.place → PadicAlgCl ℓ)
    (𝓧 : Set (D.Eigensystem Q.place)) (π : 𝓧) (H : J → EllAdicIntegers[X]) {m : PadicAlgCl ℓ}
    {bound : ENNReal}
    (h_ribet :
      ∀ (S : Subalgebra EllAdicIntegers (D.Eigensystem Q.place → MvPolynomial J (PadicAlgCl ℓ)))
      (𝒥 : Submodule S (D.Eigensystem Q.place → MvPolynomial J (PadicAlgCl ℓ))),
      IsTraceIdeal (S := S) (Y := D.Eigensystem Q.place) 𝒥
        (fun (x : D.Eigensystem Q.place) (σ : Gal(Ω/E)) ↦ (N x σ).val)
        (ℓ ^ ν : EllAdicIntegers) (fun (j : J) ↦ (Q.frobData j).isPlaceOver.tameGenerator)
        (fun (j : J) ↦ (Q.frobData j).frob) (fun (j : J) ↦ j) H →
      ∃ r : PadicAlgCl ℓ, IsCommonRibetElement 𝒥 δ π r ∧ ellVal (m * r) ≤ bound) :
    ∃ (β : ι → D.heckeAlgebra Q.place) (f : MvPolynomial J (D.heckeAlgebra Q.place)),
      (∀ i : ι, (β i).val = δ i) ∧
      (∀ i : ι, .C (β i) * f ∈ tiedIdeal Q hN H) ∧
      (∀ (i : ι) (x : D.Eigensystem Q.place), x ∈ 𝓧 → δ i x = 0) ∧
      (∀ x ∈ 𝓧, ∀ d < ∑ j : J, Finsupp.single j 1, (f.coeff d).val x = 0) ∧
      ellVal (m * (f.coeff (∑ j : J, Finsupp.single j 1)).val π) ≤ bound := by sorry

open Finset Selmer in

lemma exists_diagOp_mem_ellIntegralForms (hQ : ∀ j : J, D.IsOffLevel ![] (Q.place j))
    (hN : IsGalRepTwist N a) (ha : ∀ j : J, a (Q.frobData j).isPlaceOver.tameGenerator = 1)
    {ι : Type} (δ : ι → D.Eigensystem Q.place → PadicAlgCl ℓ)
    {K : Type} [Fintype K] (sel : K → ι) (liftValue : K → EllAdicIntegers)
    (𝓧 : Set (D.Eigensystem Q.place)) (π : 𝓧) (H : J → EllAdicIntegers[X]) {t : ℕ} (ht : t ≠ 0)
    (h_int : ∀ (x : D.Eigensystem Q.place) (σ : Gal(Ω/E)) (i : ℕ),
      ‖(N x σ).val.charpoly.coeff i‖ ≤ 1)
    (h_chain : ∀ (j : J) (x : D.Eigensystem Q.place), x.val ∈ D.Eigensystem ![] →
      ∏ k, (algebraMap EllAdicIntegers (PadicAlgCl ℓ) (liftValue k) - δ (sel k) x) ≠ 0 →
      IsCongruent N x ((π : D.Eigensystem Q.place) : Isotypic V κ) →
      HasRootChain (x.val.heckePolyAt (Q.place j)) ((H j).map (algebraMap EllAdicIntegers ℂ))
        (Q.place j).q (algebraMap EllAdicIntegers ℂ (a (Q.frobData j).frob))⁻¹ t)
    (h_dvd : (2 * (card n)! : ℕ) * ((∏ k, liftValue k) * c ^ 2) ^ (card J + 1) ∣ ℓ ^ ν)
    {m : PadicAlgCl ℓ} {bound : ENNReal}
    (h_ribet :
      ∀ (S : Subalgebra EllAdicIntegers (D.Eigensystem Q.place → MvPolynomial J (PadicAlgCl ℓ)))
      (𝒥 : Submodule S (D.Eigensystem Q.place → MvPolynomial J (PadicAlgCl ℓ))),
      IsTraceIdeal (S := S) (Y := D.Eigensystem Q.place) 𝒥
        (fun (x : D.Eigensystem Q.place) (σ : Gal(Ω/E)) ↦ (N x σ).val)
        (ℓ ^ ν : EllAdicIntegers) (fun (j : J) ↦ (Q.frobData j).isPlaceOver.tameGenerator)
        (fun (j : J) ↦ (Q.frobData j).frob) (fun (j : J) ↦ j) H →
      ∃ r : PadicAlgCl ℓ, IsCommonRibetElement 𝒥 δ π r ∧ ellVal (m * r) ≤ bound) :
    ∃ s : D.Eigensystem Q.place → PadicAlgCl ℓ, ellVal (m * s π) ≤ bound ∧
      ∀ l ∈ D.formsOfLevel ![], ∀ d : ℕ, d • l ∈ ellIntegralForms → ∀ y ∈ D.formsOfLevel ![],

        (∀ u : D.Eigensystem Q.place → PadicAlgCl ℓ, (∀ x ∈ 𝓧, u x = 0) → diagOp u y = 0) →

        (∀ u : D.Eigensystem Q.place → PadicAlgCl ℓ, (∀ x : D.Eigensystem Q.place,
          ∏ k, (algebraMap EllAdicIntegers (PadicAlgCl ℓ) (liftValue k) - δ (sel k) x) = 0 →
          u x = 0) →
          diagOp u l = diagOp u y) →
        d • c • diagOp s y ∈ ellIntegralForms := by sorry

end New.Patching.BaseLevel
