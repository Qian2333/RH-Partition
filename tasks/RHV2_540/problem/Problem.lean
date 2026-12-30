import Lib.GLn.SchurModule.SchurNorm
import Lib.PadicHodge.Characters
import Lib.Weil.DualPair.FiniteAction

namespace New.GaloisRep

variable {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {E n : Type} [Field E] [NumberField E] [Algebra E Ω]
  [Fintype n] [DecidableEq n]

structure Attached (P : FinPlace E → Polynomial ℂ) {H : Type} [Group H] [TopologicalSpace H]
    (ρ : H →* GL n (PadicAlgCl ℓ)) (j : H → Gal(Ω/E) := by exact id) : Prop where

  continuous : Continuous ρ

  isTraceNondeg : IsTraceNondeg ρ

  isOpenMap : IsOpenMap j

  eventually_norm_coeff_le ⦃η : ℝ⦄ (hη : 0 < η) :
    ∀ᶠ y : FrobeniusDatum E in mostFrobenii E, ∀ x : H, j x = y.frob →
      ∀ i : ℕ, ‖((ρ x).val.charpoly - (P y.place).map ιℓ.toRingHom).coeff i‖ ≤ η

variable {E : Type} [Field E] [CMType E] [Algebra E Ω] in

def IsCompatibleAt {κ : Weight E} (f : Gf E n → WeylIndex n κ.1 → ℂ) (N : ℕ)
    (w : FinPlace E) (r : GalRep ℓ E n) (A : ValuationSubring Ω) : Prop :=
  IsGoodAt r A ∧ HasJumpsAt r A (jumps κ N) ∧
  ∀ (hw : star w ≠ w) (Q : Polynomial ℂ), HasHeckePolyAt f w hw Q →
    ∀ s : Gal(Ω/E), IsFrob A w.q s⁻¹ → PolyKillsAt r A s (Q.map ιℓ.toRingHom)

variable (E n : Type) [Field E] [CMType E] [Algebra E Ω] [Fintype n] [DecidableEq n] in

def SphericalCompat (N : ℕ) (w : FinPlace E) : Prop :=
  ∀ ⦃P : FinPlace E → Polynomial ℂ⦄ ⦃κ : Weight E⦄ ⦃f : Gf E n → WeylIndex n κ.1 → ℂ⦄,
    f ∈ (stdSpace E n).forms κ → IsEigenform f P →
      (∃ r : GalRep ℓ E n, Attached P r) ∧
      ∀ ⦃r : GalRep ℓ E n⦄, Attached P r →
        f ∈ sphericalAt (rightRegular ℂ (Gf E n) (WeylIndex n κ.1 → ℂ)) w →
        ∀ A : ValuationSubring Ω, IsPlaceOver A w → IsCompatibleAt f N w r A

section
variable {E : Type} [Field E] [CMType E] [Algebra E Ω]

lemma IsCompatibleAt.isGoodAt {κ : Weight E} {f : Gf E n → WeylIndex n κ.1 → ℂ} {N : ℕ}
    {w : FinPlace E} {r : GalRep ℓ E n} {A : ValuationSubring Ω}
    (h_compat : IsCompatibleAt f N w r A) : IsGoodAt r A := by sorry

lemma IsCompatibleAt.hasJumpsAt {κ : Weight E} {f : Gf E n → WeylIndex n κ.1 → ℂ} {N : ℕ}
    {w : FinPlace E} {r : GalRep ℓ E n} {A : ValuationSubring Ω}
    (h_compat : IsCompatibleAt f N w r A) : HasJumpsAt r A (jumps κ N) := by sorry

lemma IsCompatibleAt.polyKillsAt {κ : Weight E} {f : Gf E n → WeylIndex n κ.1 → ℂ} {N : ℕ}
    {w : FinPlace E} {r : GalRep ℓ E n} {A : ValuationSubring Ω}
    (h_compat : IsCompatibleAt f N w r A) {hw : star w ≠ w} {Q : Polynomial ℂ}
    (hQ : HasHeckePolyAt f w hw Q) {s : Gal(Ω/E)} (hs : IsFrob A w.q s⁻¹) :
    PolyKillsAt r A s (Q.map ιℓ.toRingHom) := by sorry

lemma SphericalCompat.exists_attached {P : FinPlace E → Polynomial ℂ} {κ : Weight E}
    {f : Gf E n → WeylIndex n κ.1 → ℂ} {N : ℕ} {w : FinPlace E}
    (h : SphericalCompat (ℓ := ℓ) E n N w) (hf : f ∈ (stdSpace E n).forms κ)
    (h_eig : IsEigenform f P) : ∃ r : GalRep ℓ E n, Attached P r := by sorry

lemma SphericalCompat.isCompatibleAt {P : FinPlace E → Polynomial ℂ} {κ : Weight E}
    {f : Gf E n → WeylIndex n κ.1 → ℂ} {N : ℕ} {w : FinPlace E} {r : GalRep ℓ E n}
    {A : ValuationSubring Ω} (h : SphericalCompat (ℓ := ℓ) E n N w)
    (hf : f ∈ (stdSpace E n).forms κ) (h_eig : IsEigenform f P) (hr : Attached P r)
    (h_sph : f ∈ sphericalAt (rightRegular ℂ (Gf E n) (WeylIndex n κ.1 → ℂ)) w)
    (hA : IsPlaceOver A w) : IsCompatibleAt f N w r A := by sorry

end

lemma isRoot_of_isRoot_charpoly {m K : Type*} [Fintype m] [DecidableEq m] [Field K]
    {M : Matrix m m K} {P : Polynomial K} {x : K} (hP : Polynomial.aeval M P = 0)
    (hx : M.charpoly.IsRoot x) : P.IsRoot x := by sorry

end New.GaloisRep

namespace New

open Matrix Polynomial Filter Topology Metric IsUltrametricDist Units
variable {ℓ : ℕ} [ThePrime ℓ] {E n H : Type} [Field E] [EmbeddedNumberField E] [Fintype n]
  [DecidableEq n] [Group H] [TopologicalSpace H] {P : FinPlace E → ℂ[X]} {j : H → Gal(Ω/E)}
  {ρ : H →* GL n (PadicAlgCl ℓ)}

lemma norm_eq_one_of_continuous {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {ψ : G →* (PadicAlgCl ℓ)ˣ} (hψ : Continuous ψ) (g : G) : ‖(ψ g).val‖ = 1 := by sorry

lemma norm_coeff_le_of_mul_monic {D R : (PadicAlgCl ℓ)[X]} {η : ℝ} (hR : R.Monic)
    (h_le : ∀ i : ℕ, ‖(D * R).coeff i‖ ≤ η) (i : ℕ) : ‖D.coeff i‖ ≤ η := by sorry

lemma continuous_coeff_charpoly (i : ℕ) :
    Continuous fun M : Matrix n n (PadicAlgCl ℓ) ↦ M.charpoly.coeff i := by sorry

lemma GaloisRep.Attached.tendsto_charpoly_coeff [PadicIso ℓ] (hρ : Attached P ρ j) (x : H) (i : ℕ) :
    Tendsto (fun y : FrobeniusDatum E ↦ ιℓ ((P y.place).coeff i)) (mostFrobeniiAt E (j x))
      (𝓝 ((ρ x).val.charpoly.coeff i)) := by sorry

lemma GaloisRep.Attached.trace_eq [PadicIso ℓ] {G : Type} [Group G] [TopologicalSpace G]
    {j' : G → Gal(Ω/E)} {σ : G →* GL n (PadicAlgCl ℓ)} (hρ : Attached P ρ j) (hσ : Attached P σ j')
    (x : H) {y : G} (hxy : j x = j' y) : (ρ x).val.trace = (σ y).val.trace := by sorry

end New

open Finset Matrix Fintype Filter Representation New
open NumberField (InfinitePlace)

lemma New.exists_character_of_eigenvalues {A V : Type*} [CommGroup A] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ A V) {f : V} (hf : f ≠ 0) :
    ∃ χ : A →* ℂˣ, ∀ (x : A) (c : ℂ), ρ x f = c • f → χ x = c := by sorry

variable {E : Type} [Field E] [CMType E]

lemma New.continuous_scalarFin_divStar :
    Continuous fun x : (𝔸f E)ˣ ↦ scalarFin (Fin 1) (divStar x) := by sorry

lemma New.scalarFin_divStar_locIdele {w : FinPlace E} (hw : w.IsSplit) (x : (LocField w)ˣ) :
    scalarFin (Fin 1) (divStar (locIdele w x)) = ofSplitPlace hw (.scalar (Fin 1) x) := by sorry

lemma New.apply_mul_scalarFin_divStar_principalIdele {κ : InfinitePlace E → ℤ}
    {f : Gf E (Fin 1) → WeylIndex (Fin 1) (0 : InfinitePlace E → ℕ → ℕ) → ℂ}
    (hf : f ∈ (stdSpace E (Fin 1)).forms (0, κ)) (x : Eˣ) :
    (fun g : Gf E (Fin 1) ↦ f (g * scalarFin (Fin 1) (divStar (principalIdele x)))) =
      (∏ v : InfinitePlace E, (star (Φ v x.val) / Φ v x.val) ^ κ v) • f := by sorry

lemma New.HasHeckePolyAt.rightRegular_ofSplitPlace_scalar {M : Type} {f : Gf E (Fin 1) → M → ℂ}
    {w : FinPlace E} {hw : w.IsSplit} {Q : Polynomial ℂ} (hQ : HasHeckePolyAt f w hw Q)
    {ϖ : (LocField w)ˣ} (hϖ : Valued.v ϖ.val = WithZero.exp (-1)) :
    rightRegular ℂ (Gf E (Fin 1)) (M → ℂ) (ofSplitPlace hw (.scalar (Fin 1) ϖ)) f = -Q.coeff 0 •
      f := by sorry

open scoped Classical in

structure New.IsRankOneCharacter (κ : InfinitePlace E → ℤ)
    (f : Gf E (Fin 1) → WeylIndex (Fin 1) (0 : InfinitePlace E → ℕ → ℕ) → ℂ)
    (θ : AlgHeckeChar E) : Prop where

  type_eq (σ : E →+* ℂ) : θ.val.2.toAdd σ = (if σ = Φ (.mk σ) then 1 else -1) * κ (.mk σ)

  apply_locIdele {w : FinPlace E} (hw : w.IsSplit) (x : (LocField w)ˣ) {c : ℂ}
    (hc : (fun g : Gf E (Fin 1) ↦ f (g * ofSplitPlace hw (.scalar (Fin 1) x))) = c • f) :
    θ.val.1 (locIdele w x) = c

  apply_uniformizer {w : FinPlace E} (hw : w.IsSplit) (x : (LocField w)ˣ)
    (hx : Valued.v x.val = WithZero.exp (-1)) {Q : Polynomial ℂ} (hQ : HasHeckePolyAt f w hw Q) :
    θ.val.1 (locIdele w x) = -Q.coeff 0

lemma New.GaloisRep.Attached.exists_det_eq_avatar {E : Type} [Field E] [CMType E]
    {κ : InfinitePlace E → ℤ} {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] [Algebra E Ω]
    {f : Gf E (Fin 1) → WeylIndex (Fin 1) (0 : InfinitePlace E → ℕ → ℕ) → ℂ}
    {P : FinPlace E → Polynomial ℂ} {r : GalRep ℓ E (Fin 1)} (hr : Attached P r)
    (hf : f ∈ (stdSpace E (Fin 1)).forms (0, κ)) (hf_eig : IsEigenform f P) :
    ∃ θ : AlgHeckeChar E, IsRankOneCharacter κ f θ ∧
      ∀ g : Gal(Ω/E), (r g).val.det = θ.avatar g := by sorry

