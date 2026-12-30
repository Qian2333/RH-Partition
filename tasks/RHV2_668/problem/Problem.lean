import Lib.ClassField.Avatar.LocalGlobalCompatibility
import Lib.GaloisRep.Main.ThetaLift

noncomputable section

section SphericalAllRanks

open New NumberField Matrix Polynomial Filter Fintype Finset AlgHeckeChar AutChar Metric
  Units
open scoped Classical

abbrev New.AlgHeckeChar.heckeChar {E : Type} [Field E] [NumberField E] (ω : AlgHeckeChar E) :
    (𝔸f E)ˣ →* ℂˣ :=
  ω.val.1

lemma New.AutChar.exists_pair_heckeCoeff_ne {E : Type} [Field E] [CMType E] [WeilData E]
    (e : InfinitePlace E → ℤ) :
    ∃ (μ : Fin 2 → AutChar E) (c : Fin 2 → InfinitePlace E → ℤ)
        (h : ∀ i : Fin 2, (μ i).HasWeight (c i) 1),

      (∀ {i : Fin 2} (v : InfinitePlace E), c i v ≤ e v) ∧

      ∀ {w : FinPlace E} {k j j' : ℤ}, w.IsSplit →
        heckeCoeff ((h 0).toAlgebraic k j).heckeChar ∅ w ≠
          heckeCoeff ((h 1).toAlgebraic k j').heckeChar ∅ w := by sorry

lemma New.GaloisRep.isGoodAt_hasJumpsAt_of_trace_eq_sub {ℓ : ℕ} {E n m T : Type} [ThePrime ℓ]
    [PadicIso ℓ]
    [Field E] [EmbeddedNumberField E] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    [Fintype T] {r : GalRep ℓ E n} {ρ : GalRep ℓ E m} {χ : T → GalRep ℓ E (Fin 1)}
    {A : ClosurePlace} {J : (E →+* ℂ) → Multiset ℤ} {j : T → (E →+* ℂ) → Multiset ℤ}
    (hr : Continuous r) (hr_nondeg : IsTraceNondeg r)
    (htr : ∀ g : Gal(Ω/E), (r g).val.trace = (ρ g).val.trace - ∑ l : T, (χ l g).val.trace)
    (hρ_cont : Continuous ρ) (hρ_good : IsGoodAt ρ A) (hρ_jumps : HasJumpsAt ρ A (J + ∑ l : T, j l))
    (hχ_cont : ∀ l : T, Continuous (χ l)) (hχ_good : ∀ l : T, IsGoodAt (χ l) A)
    (hχ_jumps : ∀ l : T, HasJumpsAt (χ l) A (j l)) :
    IsGoodAt r A ∧ HasJumpsAt r A J ∧
    ∀ (s : Gal(Ω/E)) (P : (PadicAlgCl ℓ)[X]), PolyKillsAt ρ A s P →
      (∀ l : T, PolyKillsAt (χ l) A s P) → PolyKillsAt r A s P := by sorry

private lemma New.GaloisRep.PolyKillsAt.add {ℓ : ℕ} {E n : Type} [ThePrime ℓ] [Field E]
    [EmbeddedNumberField E] [Fintype n] [DecidableEq n] {r : GalRep ℓ E n} {A : ClosurePlace}
    {s : Gal(Ω/E)} {P Q : (PadicAlgCl ℓ)[X]} (hP : PolyKillsAt r A s P) (hQ : PolyKillsAt r A s Q) :
    PolyKillsAt r A s (P + Q) := by sorry

lemma New.GaloisRep.PolyKillsAt.of_mul_of_isCoprime {ℓ : ℕ} {E n : Type} [ThePrime ℓ] [Field E]
    [EmbeddedNumberField E] [Fintype n] [DecidableEq n] {r : GalRep ℓ E n} {A : ClosurePlace}
    {s : Gal(Ω/E)} {P a b : (PadicAlgCl ℓ)[X]} (ha : PolyKillsAt r A s (P * a))
    (hb : PolyKillsAt r A s (P * b)) (hab : IsCoprime a b) :
    PolyKillsAt r A s P := by sorry

lemma New.GaloisRep.Attached.tendsto_trace_sub {ℓ : ℕ} {E n m T : Type} [ThePrime ℓ] [PadicIso ℓ]
    [Field E] [EmbeddedNumberField E] [Fintype n] [Nonempty n] [Fintype m] [DecidableEq m]
    [Nonempty m] [Fintype T] {P : FinPlace E → ℂ[X]} {c : T → FinPlace E → ℂ} {ρ : GalRep ℓ E m}
    {ψ : T → Gal(Ω/E) →* (PadicAlgCl ℓ)ˣ}
    (hρ : Attached (P * fun w : FinPlace E ↦ ∏ l : T, (X - C (c l w))) ρ)
    (hcard : Fintype.card m = Fintype.card n + Fintype.card T) (hψ : ∀ l : T, Continuous (ψ l))
    (hP_monic : ∀ᶠ y : FrobeniusDatum E in mostFrobenii E,
      (P y.place).IsMonicOfDegree (Fintype.card n))
    (hψ_val : ∀ᶠ y : FrobeniusDatum E in mostFrobenii E, ∀ l : T,
      (ψ l y.frob).val = ιℓ (c l y.place))
    (g : Gal(Ω/E)) :
    Tendsto (fun y : FrobeniusDatum E ↦ -ιℓ ((P y.place).coeff (Fintype.card n - 1)))
      (mostFrobeniiAt E g) (nhds ((ρ g).val.trace - ∑ l : T, (ψ l g).val)) := by sorry

lemma New.GaloisRep.Attached.of_trace_sub {ℓ : ℕ} {E n m T : Type} [ThePrime ℓ] [PadicIso ℓ]
    [Field E] [EmbeddedNumberField E] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    [Fintype T] {P R : FinPlace E → ℂ[X]} {ρ : GalRep ℓ E m} {r : GalRep ℓ E n}
    {ψ : T → Gal(Ω/E) →* (PadicAlgCl ℓ)ˣ} (hρ : Attached (P * R) ρ) (hψ : ∀ l : T, Continuous (ψ l))
    (hr_nondeg : IsTraceNondeg r)
    (htr : ∀ g : Gal(Ω/E), (ρ g).val.trace - ∑ l : T, (ψ l g).val = (r g).val.trace)
    (hR : ∀ᶠ y : FrobeniusDatum E in mostFrobenii E,
      (R y.place).map ιℓ.toRingHom = ∏ l : T, (X - C (ψ l y.frob).val)) :
    Attached P r := by sorry

lemma New.GaloisRep.Attached.exists_attached_of_mul_prod {ℓ : ℕ} {E n m T : Type} [ThePrime ℓ]
    [PadicIso ℓ] [Field E] [EmbeddedNumberField E] [IsCMField E] [Fintype n] [DecidableEq n]
    [Nonempty n] [Fintype m] [DecidableEq m] [Nonempty m] [Fintype T] {P : FinPlace E → ℂ[X]}
    {c : Fin 2 → T → FinPlace E → ℂ} {ρ : Fin 2 → GalRep ℓ E m}
    {ψ : Fin 2 → T → Gal(Ω/E) →* (PadicAlgCl ℓ)ˣ}
    (hρ : ∀ i : Fin 2, Attached (P * fun w : FinPlace E ↦ ∏ l : T, (X - C (c i l w))) (ρ i))
    (hcard : Fintype.card m = Fintype.card n + Fintype.card T)
    (hψ : ∀ (i : Fin 2) (l : T), Continuous (ψ i l)) (hne : ∀ l l' : T, ψ 0 l ≠ ψ 1 l')
    (hP_monic : ∀ᶠ y : FrobeniusDatum E in mostFrobenii E,
      (P y.place).IsMonicOfDegree (Fintype.card n))
    (hψ_val : ∀ᶠ y : FrobeniusDatum E in mostFrobenii E,
      ∀ (i : Fin 2) (l : T), (ψ i l y.frob).val = ιℓ (c i l y.place)) :
    (∃ r : GalRep ℓ E n, Attached P r) ∧
    ∀ r : GalRep ℓ E n, Attached P r → ∀ (i : Fin 2) (g : Gal(Ω/E)),
      (r g).val.trace = (ρ i g).val.trace - ∑ l : T, (ψ i l g).val := by sorry

lemma New.GaloisRep.Attached.twistByChar_of_scaleRoots_eq {ℓ : ℕ} {E m : Type} [ThePrime ℓ]
    [PadicIso ℓ] [Field E] [EmbeddedNumberField E] [IsCMField E] [Fintype m] [DecidableEq m]
    {P Q : FinPlace E → ℂ[X]} {z : FinPlace E → ℂ} {σ : GalRep ℓ E m}
    {ν : Gal(Ω/E) →* (PadicAlgCl ℓ)ˣ} (hσ : Attached Q σ) (hν : Continuous ν)
    (hev : ∀ᶠ y : FrobeniusDatum E in mostFrobenii E, (ν y.frob).val = ιℓ (z y.place) ∧
      (Q y.place).IsMonicOfDegree (Fintype.card m) ∧
      (Q y.place).scaleRoots (z y.place) = P y.place) :
    Attached P (twistByChar ν σ) := by sorry

private lemma New.GaloisRep.exists_attached_mul_prod_X_sub_C {ℓ : ℕ} {E n : Type} [ThePrime ℓ]
    [PadicIso ℓ] [Field E] [EmbeddedNumberField E] [CMType E] [Fintype n]
    [DecidableEq n] [Nonempty n] [WeilData E] {μ : AutChar E} {c : InfinitePlace E → ℤ}
    (hμ : μ.HasWeight c 1) {P : FinPlace E → ℂ[X]} {κ : Weight E}
    {f : Gf E n → WeylIndex n κ.1 → ℂ} (hc : c ≤ κ.2) (hf : f ∈ (stdSpace E n).forms κ)
    (hP : IsEigenform f P) (w : FinPlace E) (t : ℕ) (ht : card n < t) (ht_odd : Odd (card n + t)) :
    ∃ ρ : GalRep ℓ E (Fin (card n + t)),
      Attached (P * fun v : FinPlace E ↦ ∏ l : Fin t,
        (X - C (heckeCoeff (hμ.toAlgebraic (card n + t) (t - l)).val.1 ∅ v))) ρ ∧
      (f ∈ sphericalAt (rightRegular ℂ (Gf E n) (WeylIndex n κ.1 → ℂ)) w →
        ∀ A : ValuationSubring Ω, IsPlaceOver A w →
          IsGoodAt ρ A ∧
          HasJumpsAt ρ A (jumps κ (card n) +
            ∑ l : Fin t, fun τ : E →+* ℂ ↦ {-(hμ.toAlgebraic (card n + t) (t - l)).val.2.toAdd τ}) ∧
          ∀ (hw : star w ≠ w) (Pw : ℂ[X]), HasHeckePolyAt f w hw Pw →
            ∀ s : Gal(Ω/E), IsFrob A w.q s⁻¹ →
              PolyKillsAt ρ A s ((Pw * ∏ l : Fin t,
                (X - C (heckeCoeff (hμ.toAlgebraic (card n + t) (t - l)).val.1 ∅ w))).map
                  ιℓ.toRingHom)) := by sorry

lemma New.GaloisRep.sphericalCompat_std {ℓ : ℕ} {E n : Type} [ThePrime ℓ] [PadicIso ℓ] [Field E]
    [EmbeddedNumberField E] [CMType E] [Fintype n] [DecidableEq n] [Nonempty n]
    [WeilData E] (w : FinPlace E) : SphericalCompat (ℓ := ℓ) E n (card n) w := by sorry

end SphericalAllRanks

namespace New.Patching

open NumberField Filter Submodule Set Gf GaloisRep Algebra Fintype
open scoped Classical

section

variable {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ]

def EllAdicIntegers : Type := intQpBar ℓ
  deriving CommRing, Algebra _ (PadicAlgCl ℓ)

instance : Algebra EllAdicIntegers ℂ := (ιℓ.symm.toRingHom.domRestrict _).toAlgebra

lemma iota_ell_algebraMap (a : EllAdicIntegers) :
    ιℓ (algebraMap EllAdicIntegers ℂ a) = algebraMap EllAdicIntegers (PadicAlgCl ℓ) a := by sorry

def endPreserving {W : Type*} [AddCommGroup W] [Module ℂ W] [Module EllAdicIntegers W]
    [IsScalarTower EllAdicIntegers ℂ W] (M : Submodule EllAdicIntegers W) :
    Subalgebra EllAdicIntegers (Module.End ℂ W) where
  carrier := {T : Module.End ℂ W | ∀ f ∈ M, T f ∈ M}
  mul_mem' := by aesop
  add_mem' := by aesop
  algebraMap_mem' := by aesop

variable {E n : Type} [Field E] [CMType E] [Fintype n]
  [DecidableEq n] {V : Space E n 1} {κ : Weight E}

def localGroupAlgebra (w : FinPlace E) : Subalgebra EllAdicIntegers (V.forms κ →ₗ[ℂ] V.forms κ) :=
  adjoin EllAdicIntegers (V.formTranslation κ '' supportedOn n {w})

variable (V κ)

def eigenformsAt (w : FinPlace E) (t : ℕ → ℂ) : Submodule ℂ (V.forms κ) :=
  ⨅ hw : w.IsSplit,
    sphericalAt (V.formTranslation κ) w ⊓
      ⨅ j : ℕ, (heckeSplit (V.formTranslation κ) hw j).eqLocus (t j • .id)

def Isotypic : Type :=
  {x : Submodule ℂ (V.forms κ) //
    ∃ t : FinPlace E → ℕ → ℂ, ∀ f : V.forms κ,
      f ∈ x ↔ ∀ᶠ w : FinPlace E in cofinite, f ∈ eigenformsAt V κ w (t w)}

variable {V κ} {S : Finset (FinPlace E)} {a : V.forms κ →ₗ[ℂ] V.forms κ} {f : V.forms κ}
  {v w : FinPlace E} {t : ℕ → ℂ} (x : Isotypic V κ)

lemma Isotypic.exists_heckeEigenvalues :
    ∃ t : FinPlace E → ℕ → ℂ, ∀ f : V.forms κ,
      f ∈ x.val ↔ ∀ᶠ w : FinPlace E in cofinite, f ∈ eigenformsAt V κ w (t w) := by sorry

abbrev Isotypic.heckeEigenvalues : FinPlace E → ℕ → ℂ := x.exists_heckeEigenvalues.choose

abbrev Isotypic.heckePolyAt (w : FinPlace E) : Polynomial ℂ :=
  heckePoly w.q (card n) (x.heckeEigenvalues w)

def Isotypic.galRep [Algebra E Ω] : Gal(Ω/E) →* GL n (PadicAlgCl ℓ) :=
  Classical.epsilon (Attached (n := n) x.heckePolyAt)

end

variable {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {E n : Type} [Field E] [CMType E]
  [Fintype n] [DecidableEq n] {V : Space E n 1} {κ : Weight E}
  {S : Finset (FinPlace E)} {a : V.forms κ →ₗ[ℂ] V.forms κ} {f : V.forms κ} {v w : FinPlace E}
  {t : ℕ → ℂ} {x : Isotypic V κ}

lemma commute_of_mem_localGroupAlgebra (ha : a ∈ localGroupAlgebra w) {y : Gf E n}
    (hy : y ∈ trivialOn n {w}) :
    Commute (V.formTranslation κ y) a := by sorry

lemma heckeFun_mem_localGroupAlgebra {G : Type*} [Group G] (hw : w.IsSplit)
    (θ : G →* GL n (LocField w)) {K : Subgroup G} {s : Set G} :
    heckeFun (((V.formTranslation κ).comp (ofSplitPlace hw)).comp θ) K (indicator s 1) ∈
      localGroupAlgebra w := by sorry

private lemma mem_eigenformsAt_iff : f ∈ eigenformsAt V κ w t ↔ ∀ hw : w.IsSplit,
    f ∈ sphericalAt (V.formTranslation κ) w ∧
      ∀ j : ℕ, heckeSplit (V.formTranslation κ) hw j f = t j • f := by sorry

lemma hasHeckePolyAt_of_mem_eigenformsAt (hf_mem : f ∈ eigenformsAt V κ w t) (hw : star w ≠ w) :
    HasHeckePolyAt f.val w hw (heckePoly w.q (card n) t) := by sorry

lemma Isotypic.mem_iff_eventually :
    f ∈ x.val ↔ ∀ᶠ w : FinPlace E in cofinite, f ∈ eigenformsAt V κ w (x.heckeEigenvalues w) := by sorry

lemma Isotypic.map_mem (ha : a ∈ localGroupAlgebra v) (hf : f ∈ x.val) : a f ∈ x.val := by sorry

lemma Isotypic.isEigenform [HasPrimitiveRoot5040 E] (hf : f ∈ x.val) (hf_ne : f ≠ 0) :
    IsEigenform f.val x.heckePolyAt := by sorry

lemma exists_isotypic_of_isSphericalOff {P : FinPlace E → Polynomial ℂ}
    (hf_sph : IsSphericalOff S f.val P) :
    ∃ x : Isotypic V κ, f ∈ x.val ∧ f ≠ 0 := by sorry

lemma Isotypic.iSupIndep_val {s : Set (Isotypic V κ)} : iSupIndep fun x : s ↦ x.val.val := by sorry

lemma Isotypic.attached_galRep_of_exists [Algebra E Ω]
    (h_exists : ∃ r : GalRep ℓ E n, Attached x.heckePolyAt r) :
    Attached x.heckePolyAt x.galRep := by sorry

lemma Isotypic.exists_attached [Algebra E Ω] [Nonempty n] [V.IsStd] [WeilData E] (hf : f ∈ x.val)
    (hf_ne : f ≠ 0) : ∃ r : GalRep ℓ E n, Attached x.heckePolyAt r := by sorry

lemma Isotypic.attached_galRep [Algebra E Ω] [Nonempty n] [V.IsStd] [WeilData E] (hf : f ∈ x.val)
    (hf_ne : f ≠ 0) : Attached x.heckePolyAt x.galRep := by sorry

end New.Patching

end
