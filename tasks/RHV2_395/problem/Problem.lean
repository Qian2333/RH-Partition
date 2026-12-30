import Lib.GaloisRep.Main.Defs
import Lib.PadicHodge.Crystalline.HodgeTateJumps
import Lib.PadicHodge.Crystalline.Regularity

namespace New.GaloisRep

open Period

variable (ℓ : ℕ) [ThePrime ℓ] (E m : Type) [Fintype m] [DecidableEq m] [Field E] [Algebra E Ω]

abbrev _root_.New.GalRep : Type := Gal(Ω/E) →* GL m (PadicAlgCl ℓ)

class PadicPlaceEmbedding (A : ClosurePlace) (ℓ : outParam ℕ) [ThePrime ℓ] extends OverGp
  (decompGroup Gal(Ω/E) A) ℓ where

  e : Ω →+* PadicAlgCl ℓ

  inducesPlace : InducesPlace E A e toGp

variable {ℓ E m} (r : GalRep ℓ E m)
  (A : ClosurePlace) [NumberField E] [PadicIso ℓ]
  (R : ℕ → ℕ → Prop) (J : (E →+* ℂ) → Multiset ℤ) (w : FinPlace E)

noncomputable abbrev decompRep :
    Representation (PadicAlgCl ℓ) (decompGroup Gal(Ω/E) A) (m → PadicAlgCl ℓ) :=
  matrixRep (r.comp (decompGroup Gal(Ω/E) A).subtype)

def IsGoodAt : Prop :=

  (A.valuation ℓ = 1 → ∀ s ∈ inertiaGroup Gal(Ω/E) A, r s = 1) ∧

  ∀ [PadicPlaceEmbedding E A ℓ], IsCrystalline (decompRep r A)

def IsFiniteTypeAt : Prop :=

  (A.valuation ℓ = 1 → ∀ᶠ s : Gal(Ω/E) in nhds 1, s ∈ inertiaGroup Gal(Ω/E) A → r s = 1) ∧

  ∀ [PadicPlaceEmbedding E A ℓ], IsPotentiallyCrystalline (decompRep r A)

def PolyKillsAt (s : Gal(Ω/E)) (P : Polynomial (PadicAlgCl ℓ)) : Prop :=
  (A.valuation ℓ = 1 → Polynomial.aeval (r s : Matrix m m (PadicAlgCl ℓ)) P = 0) ∧

  ∀ [L : PadicPlaceEmbedding E A ℓ] ⦃hs : s ∈ decompGroup Gal(Ω/E) A⦄ ⦃k : ℕ⦄,
    IsWeilPair (L.toGp ⟨s, hs⟩) k → IsKilledBy (decompRep r A) ⟨s, hs⟩ k P

def JumpsRelAt : Prop :=

  ∀ ⦃L : PadicPlaceEmbedding E A ℓ⦄ ⦃γ : PadicAlgCl ℓ →ₐ[ℤ_[ℓ]] ℂ_[ℓ]⦄ ⦃g : Gp ℓ⦄,
    (∀ x : PadicAlgCl ℓ, γ x = ↑(g x)) →

    ∀ u : ℤ, R ((J (RingHom.comp ιℓ.symm
        (RingHom.comp ↑g⁻¹ (L.e.comp (algebraMap E Ω)) : E →+* PadicAlgCl ℓ))).count u)
      (jump (decompRep r A) γ u)

abbrev HasJumpsAt : Prop := JumpsRelAt r A Eq J

abbrev OccursIn (m n : ℕ) : Prop := m ≠ 0 → n ≠ 0

def IsSphericalAbove (P : Polynomial (PadicAlgCl ℓ)) : Prop :=
  ∀ ⦃A : ClosurePlace⦄, IsPlaceOver A w →

    IsGoodAt r A ∧

    JumpsRelAt r A R J ∧

    ∀ s : Gal(Ω/E), IsFrob A w.q s⁻¹ → PolyKillsAt r A s P

end New.GaloisRep

namespace New.GaloisRep.PadicPlaceEmbedding

variable {ℓ : ℕ} [ThePrime ℓ]
  {E : Type} [Field E] [Algebra E Ω]
  {A : ClosurePlace} [h : PadicPlaceEmbedding E A ℓ]

lemma isFrob_iff {q : ℕ} {s : decompGroup Gal(Ω/E) A} :
    IsFrob (intQpBar ℓ) q (h.toGp s) ↔ IsFrob A q s.val := by sorry

lemma isWeilPair_zero_iff {s : decompGroup Gal(Ω/E) A} :
    Period.IsWeilPair (h.toGp s) 0 ↔ ↑s ∈ inertiaGroup (decompGroup Gal(Ω/E) A) A := by sorry

lemma cyclotomicGp_eq_cyclotomicChar (g : decompGroup Gal(Ω/E) A) :
    cyclotomicGp (h.toGp g) = cyclotomicChar Ω ℓ g.val := by sorry

end New.GaloisRep.PadicPlaceEmbedding

section LocalTransfer

open Matrix Topology New.Period

private lemma Matrix.eq_zero_of_mulVec_eq_zero_of_mul_eq_one {R m m' : Type*} [CommRing R]
    [Fintype m] [DecidableEq m] [Fintype m'] {P : Matrix m' m R} {P' : Matrix m m' R}
    (hP : P' * P = 1) {x : m → R} (hx : P *ᵥ x = 0) : x = 0 := by sorry

namespace New.GaloisRep

variable {ℓ : ℕ} [ThePrime ℓ] {E E' m m' : Type} [Fintype m] [DecidableEq m] [Fintype m']
  [DecidableEq m'] [Field E] [Algebra E Ω] [Field E'] [EmbeddedNumberField E'] {A : ClosurePlace}
  (c : Ω ≃+* Ω) {φ : Gal(Ω/E') →* Gal(Ω/E)} {r : GalRep ℓ E m}
  {r' : Gal(Ω/E') →* GL m' (PadicAlgCl ℓ)} {P : Matrix m' m (PadicAlgCl ℓ)}
  {P' : Matrix m m' (PadicAlgCl ℓ)} {S : Set Gal(Ω/E')}

private lemma apply_mem_decompGroup_iff
    (hφ : ∀ (g : Gal(Ω/E')) (x : Ω), φ g (c x) = c (g x)) (g : Gal(Ω/E')) :
    φ g ∈ decompGroup Gal(Ω/E) A ↔ g ∈ decompGroup Gal(Ω/E') (A.comap c.toRingHom) := by sorry

private lemma mem_inertiaGroup_comap_of_apply_mem_inertiaGroup
    (hφ : ∀ (g : Gal(Ω/E')) (x : Ω), φ g (c x) = c (g x)) {g : Gal(Ω/E')}
    (hg : φ g ∈ inertiaGroup Gal(Ω/E) A) : g ∈ inertiaGroup Gal(Ω/E') (A.comap c.toRingHom) := by sorry

private noncomputable def decompComap (hφ : ∀ (g : Gal(Ω/E')) (x : Ω), φ g (c x) = c (g x)) :
    decompGroup Gal(Ω/E') (A.comap c.toRingHom) →* decompGroup Gal(Ω/E) A :=
  φ.restrict fun g hg ↦ (apply_mem_decompGroup_iff c hφ g).mpr hg

private lemma PadicPlaceEmbedding.inducesPlace_comp (L : PadicPlaceEmbedding E A ℓ)
    (hφ : ∀ (g : Gal(Ω/E')) (x : Ω), φ g (c x) = c (g x)) :
    InducesPlace E' (A.comap c.toRingHom) (L.e.comp c.toRingHom)
      (L.toGp.comp (decompComap c hφ)) := by sorry

private lemma PadicPlaceEmbedding.isOpenEmbedding_comp
    (L : PadicPlaceEmbedding E A ℓ) (hφ : ∀ (g : Gal(Ω/E')) (x : Ω), φ g (c x) = c (g x)) :
    IsOpenEmbedding (L.toGp.comp (decompComap c hφ)) := by sorry

private noncomputable abbrev PadicPlaceEmbedding.comap (L : PadicPlaceEmbedding E A ℓ)
    (hφ : ∀ (g : Gal(Ω/E')) (x : Ω), φ g (c x) = c (g x)) :
    PadicPlaceEmbedding E' (A.comap c.toRingHom) ℓ :=
  { toGp := L.toGp.comp (decompComap c hφ),
    isOpen_range := ⟨(L.isOpenEmbedding_comp c hφ).isOpen_range⟩,
    e := L.e.comp c,
    inducesPlace := L.inducesPlace_comp c hφ }

private lemma PadicPlaceEmbedding.map_nearOne_comap (L : PadicPlaceEmbedding E A ℓ)
    (hφ : ∀ (g : Gal(Ω/E')) (x : Ω), φ g (c x) = c (g x)) :
    (nearOne (decompGroup Gal(Ω/E') (A.comap c.toRingHom)) (𝒥 := (L.comap c hφ).toOverGp)).map
        (decompComap c hφ) = nearOne (decompGroup Gal(Ω/E) A) := by sorry

private lemma toLin'_decompRep_comp_of_mem
    (h_comm : ∀ g ∈ S, (r' g).val * P = P * (r (φ g)).val) {B : ClosurePlace}
    (g : decompGroup Gal(Ω/E') B) (hg : (g : Gal(Ω/E')) ∈ S) (x : m → PadicAlgCl ℓ) :
    P.toLin'.restrictScalars ℤ_[ℓ] (decompRep (r.comp φ) B g x) =
      decompRep r' B g (P.toLin'.restrictScalars ℤ_[ℓ] x) := by sorry

private lemma PadicPlaceEmbedding.eventually_toLin'_decompRep
    (L : PadicPlaceEmbedding E A ℓ) (hφ : ∀ (g : Gal(Ω/E')) (x : Ω), φ g (c x) = c (g x))
    (hS : S ∈ 𝓝 1) (h_comm : ∀ g ∈ S, (r' g).val * P = P * (r (φ g)).val) :
    ∀ᶠ g in nearOne (decompGroup Gal(Ω/E') (A.comap c.toRingHom)) (𝒥 := (L.comap c hφ).toOverGp),
      ∀ x : m → PadicAlgCl ℓ,
        P.toLin'.restrictScalars ℤ_[ℓ] (decompRep (r.comp φ) (A.comap c.toRingHom) g x) =
          decompRep r' (A.comap c.toRingHom) g (P.toLin'.restrictScalars ℤ_[ℓ] x) := by sorry

private lemma PadicPlaceEmbedding.isPotentiallyCrystalline_decompRep_of_comap
    (L : PadicPlaceEmbedding E A ℓ) (hφ : ∀ (g : Gal(Ω/E')) (x : Ω), φ g (c x) = c (g x))
    (hS : S ∈ 𝓝 1) (h_comm : ∀ g ∈ S, (r' g).val * P = P * (r (φ g)).val) (hP : P' * P = 1)
    (h_r' : IsPotentiallyCrystalline (𝒥 := (L.comap c hφ).toOverGp)
      (decompRep r' (A.comap c.toRingHom))) :
    IsPotentiallyCrystalline (𝒥 := L.toOverGp) (decompRep r A) := by sorry

private lemma PadicPlaceEmbedding.isKilledBy_decompRep_of_comap
    (L : PadicPlaceEmbedding E A ℓ) (hφ : ∀ (g : Gal(Ω/E')) (x : Ω), φ g (c x) = c (g x))
    (hS : S ∈ 𝓝 1) (h_comm : ∀ g ∈ S, (r' g).val * P = P * (r (φ g)).val) (hP : P' * P = 1)
    {s : decompGroup Gal(Ω/E') (A.comap c.toRingHom)} (hs : (s : Gal(Ω/E')) ∈ S) {k : ℕ}
    (hk : IsWeilPair ((L.comap c hφ).toGp s) k) {Q : Polynomial (PadicAlgCl ℓ)}
    (h_r' : IsKilledBy (𝒥 := (L.comap c hφ).toOverGp) (decompRep r' (A.comap c.toRingHom)) s k Q) :
    IsKilledBy (𝒥 := L.toOverGp) (decompRep r A) (decompComap c hφ s) k Q := by sorry

private lemma PadicPlaceEmbedding.jump_decompRep_comap
    (L : PadicPlaceEmbedding E A ℓ) (hφ : ∀ (g : Gal(Ω/E')) (x : Ω), φ g (c x) = c (g x))
    (hS : S ∈ 𝓝 1) (h_comm : ∀ g ∈ S, (r' g).val * P = P * (r (φ g)).val) (hP : P' * P = 1)
    (hP' : P * P' = 1) (γ : PadicAlgCl ℓ →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) (u : ℤ) :
    jump (𝒥 := (L.comap c hφ).toOverGp) (decompRep r' (A.comap c.toRingHom)) γ u =
      jump (𝒥 := L.toOverGp) (decompRep r A) γ u := by sorry

omit [ThePrime ℓ] in

private lemma valuation_comap_eq_one (hℓ : A.valuation ℓ = 1) :
    (A.comap (c : Ω →+* Ω)).valuation ℓ = 1 := by sorry

lemma isFiniteTypeAt_of_retract (hφ : ∀ (g : Gal(Ω/E')) (x : Ω), φ g (c x) = c (g x))
    (hφ_open : IsOpenEmbedding φ) (hS : S ∈ 𝓝 1)
    (h_comm : ∀ g ∈ S, (r' g).val * P = P * (r (φ g)).val) (hP : P' * P = 1)
    (h_finite : IsFiniteTypeAt r' (A.comap ↑c)) : IsFiniteTypeAt r A := by sorry

lemma jumpsRelAt_of_retract [PadicIso ℓ] (i : E →+* E')
    (hi : ∀ x : E, c (algebraMap E' Ω (i x)) = algebraMap E Ω x)
    (hφ : ∀ (g : Gal(Ω/E')) (x : Ω), φ g (c x) = c (g x)) (hS : S ∈ 𝓝 1)
    (h_comm : ∀ g ∈ S, (r' g).val * P = P * (r (φ g)).val) (hP : P' * P = 1)
    (hP_right : P * P' = 1) {R : ℕ → ℕ → Prop} {J : (E →+* ℂ) → Multiset ℤ}
    (h_jumps : JumpsRelAt r' (A.comap ↑c) R (fun σ : E' →+* ℂ ↦ J (σ.comp i))) :
    JumpsRelAt r A R J := by sorry

lemma polyKillsAt_of_retract (hφ : ∀ (g : Gal(Ω/E')) (x : Ω), φ g (c x) = c (g x))
    (hS : S ∈ 𝓝 1) (h_comm : ∀ g ∈ S, (r' g).val * P = P * (r (φ g)).val) (hP : P' * P = 1)
    {s : Gal(Ω/E')} (hs : s ∈ S) {Q : Polynomial (PadicAlgCl ℓ)}
    (h_kills : PolyKillsAt r' (A.comap ↑c) s Q) : PolyKillsAt r A (φ s) Q := by sorry

end New.GaloisRep

lemma New.GaloisRep.local_clauses_of_retract {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {E E' m m' : Type}
    [Fintype m] [DecidableEq m] [Fintype m'] [DecidableEq m'] {P : Matrix m' m (PadicAlgCl ℓ)}
    {P' : Matrix m m' (PadicAlgCl ℓ)} [Field E] [Algebra E Ω] [Field E'] [EmbeddedNumberField E']
    {r : GalRep ℓ E m} {r' : Gal(Ω/E') →* GL m' (PadicAlgCl ℓ)} {A : ClosurePlace} (c : Ω ≃+* Ω)
    (i : E →+* E') (hi : ∀ x : E, c (algebraMap E' Ω (i x)) = algebraMap E Ω x)
    {φ : Gal(Ω/E') →* Gal(Ω/E)} (hφ : ∀ (g : Gal(Ω/E')) (x : Ω), φ g (c x) = c (g x))
    (hφ_open : IsOpenEmbedding φ) {S : Set Gal(Ω/E')} (hS : S ∈ 𝓝 1)
    (h_comm : ∀ g ∈ S, (r' g).val * P = P * (r (φ g)).val) (hP : P' * P = 1) :

    (IsFiniteTypeAt r' (A.comap ↑c) → IsFiniteTypeAt r A) ∧

    (P * P' = 1 →
     ∀ {R : ℕ → ℕ → Prop} {J : (E →+* ℂ) → Multiset ℤ},
       JumpsRelAt r' (A.comap ↑c) R (fun σ : E' →+* ℂ ↦ J (σ.comp i)) →
       JumpsRelAt r A R J) ∧

    ∀ s ∈ S, ∀ {Q : Polynomial (PadicAlgCl ℓ)},
      PolyKillsAt r' (A.comap ↑c) s Q → PolyKillsAt r A (φ s) Q := by sorry

end LocalTransfer
