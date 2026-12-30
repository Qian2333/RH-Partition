import Lib.GaloisRep.LocalGlobal.IwahoriCompatibility
import Lib.GaloisRep.TaylorWiles
import Lib.LocalGL.SphericalChainLemma
import New.Congruences.FirstOrder.OnePrime

open Pi Fintype Polynomial Nat Group Submodule ComplexOrder

attribute [local instance low] Fintype.ofFinite

attribute [local instance 1100] RingHomClass.toAddMonoidHomClass MonoidHomClass.toMulHomClass

namespace New.Patching.TaylorWilesPlaces

open Valued

variable {E J : Type} [Field E] [NumberField E] [NumberField.IsCMField E] [Algebra E Ω] {m : ℕ}

structure LocalChoice (Q : TaylorWilesPlaces E J m) (j : J) where

  ϖ : (LocField (Q.place j))ˣ

  tameUnit : (LocField (Q.place j))ˣ

  ind : (ResField (Q.place j))ˣ →* Multiplicative (ZMod m)

  v_ϖ : v ϖ.1 = .exp (-1)

  v_tameUnit : v tameUnit.1 = 1

  localArtin_ϖ : localArtin Gal(Ω/E) (Q.frobData j).valuationSubring (Q.place j) ϖ =
    ⟦⟨(Q.frobData j).frob, inv_mem_iff.1 (Q.frobData j).isFrob_inv.1⟩⟧

  localArtin_tameUnit : localArtin Gal(Ω/E) (Q.frobData j).valuationSubring (Q.place j) tameUnit =
    ⟦⟨(Q.frobData j).isPlaceOver.tameGenerator, (Q.frobData j).isPlaceOver.tameGenerator.2.1⟩⟧

  ind_tameUnit : ind (residueUnit tameUnit) = .ofAdd 1

lemma nonempty_localChoice (Q : TaylorWilesPlaces E J m) (j : J) : Nonempty (Q.LocalChoice j) := by sorry

namespace LocalChoice

variable {Q : TaylorWilesPlaces E J m} {j : J} (P : Q.LocalChoice j) {N : ℕ} [NeZero N]

noncomputable abbrev indLine :
    residueLineStabilizer (ResField (Q.place j)) N →* Multiplicative (ZMod m) :=
  P.ind.comp firstEntry

noncomputable abbrev indDet : GL (Fin N) (ResField (Q.place j)) →* Multiplicative (ZMod m) :=
  P.ind.comp Matrix.GeneralLinearGroup.det

noncomputable def diamond : GL (Fin N) (ResField (Q.place j)) :=
  diagGL (Pi.mulSingle 0 (residueUnit P.tameUnit))

lemma transfer_indLine : (P.indLine (N := N)).transfer = P.indDet := by sorry

lemma indDet_diamond : P.indDet (P.diamond (N := N)) = .ofAdd 1 := by sorry

end LocalChoice

end New.Patching.TaylorWilesPlaces

namespace New.Patching.BaseLevel

set_option synthInstance.maxHeartbeats 200000

section BaseData

variable {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {E : Type} [Field E] [CMType E]
  [Algebra E Ω] {n : Type} [Fintype n] [DecidableEq n]
  [Nonempty n] {V : Space E n 1} {κ : Weight E} {J : Type} [Fintype J] [DecidableEq J] {ν c : ℕ}
  {D : BaseLevel V κ c} (Q : TaylorWilesPlaces E J (ℓ ^ ν))

variable (D) in

noncomputable def placeRep (j : J) :
    GL (Fin (card n)) (ResField (Q.place j)) →* D.integralEnd Q.place :=
  (D.residueRep Q).comp (.mulSingle (fun i : J ↦ GL (Fin (card n)) (ResField (Q.place i))) j)

variable (D) in

noncomputable def lineRep (j : J) :
    residueLineStabilizer (ResField (Q.place j)) (card n) →* D.integralEnd Q.place :=
  (D.placeRep Q j).comp (residueLineStabilizer (ResField (Q.place j)) (card n)).subtype

omit [Nonempty n] in

lemma commute_heckeAction_residueRep (hQ : ∀ j : J, D.IsOffLevel ![] (Q.place j)) [V.IsStd]
    [WeilData E] (s : D.heckeAlgebra Q.place)
      (g : ∀ j : J, GL (Fin (card n)) (ResField (Q.place j))) :
    Commute (heckeAction s) (D.residueRep Q g) := by sorry

section Parahoric

variable {Q}

lemma localFormRep_apply_eq_lineRep (hQ : ∀ j : J, D.IsOffLevel ![] (Q.place j)) [V.IsStd]
    [WeilData E] {j : J} {k : GL (Fin (card n)) (LocField (Q.place j))}
    (hk : k ∈ blockParahoric (min 1)) (y : D.formsOfLevel Q.place) :
    localFormRep V κ (Q.apart.star_ne j j) k y =
      (D.lineRep Q j ⟨reduceGL ⟨k, hk.1⟩, reduceGL_mem_residueLineStabilizer_iff.2 hk⟩).1 y := by sorry

lemma mem_levelSpace_proIwahori (hQ : ∀ j : J, D.IsOffLevel ![] (Q.place j)) [V.IsStd] [WeilData E]
    {j : J} {y : D.formsOfLevel Q.place}
    (hy : ∀ k : residueLineStabilizer (ResField (Q.place j)) (card n),
      firstEntry k = 1 → Matrix.GeneralLinearGroup.det k.1 = 1 →
      (D.lineRep Q j k).1 y = y) :
    y.1 ∈ levelSpace (localFormRep V κ (Q.apart.star_ne j j)).ρ proIwahori := by sorry

lemma mem_parahoricEigenspace_line (hQ : ∀ j : J, D.IsOffLevel ![] (Q.place j)) [V.IsStd]
    [WeilData E]
    {j : J} (P : Q.LocalChoice j) (ψ : AddChar (ZMod (ℓ ^ ν)) ℂ) {y : D.formsOfLevel Q.place}
    (hy : ∀ k : residueLineStabilizer (ResField (Q.place j)) (card n),
      (D.lineRep Q j k).1 y = ψ (P.indLine k).toAdd • y) :
    y.1 ∈ parahoricEigenspace (localFormRep V κ (Q.apart.star_ne j j)) (min 1)
      ((fun s : LocField (Q.place j) ↦ ψ (P.ind (residueUnit s)).toAdd) ∘
        fun k : GL (Fin (card n)) (LocField (Q.place j)) ↦ k 0 0) := by sorry

lemma mem_parahoricEigenspace_det (hQ : ∀ j : J, D.IsOffLevel ![] (Q.place j)) [V.IsStd]
    [WeilData E]
    {j : J} (P : Q.LocalChoice j) (ψ : AddChar (ZMod (ℓ ^ ν)) ℂ) {y : D.formsOfLevel Q.place}
    (hy : ∀ k : GL (Fin (card n)) (ResField (Q.place j)),
      (D.placeRep Q j k).1 y = ψ (P.indDet k).toAdd • y) :
    y.1 ∈ parahoricEigenspace (localFormRep V κ (Q.apart.star_ne j j)) 0
      fun k : GL (Fin (card n)) (LocField (Q.place j)) ↦ ψ (P.ind (residueUnit k.1.det)).toAdd := by sorry

end Parahoric

section Traces

variable {N : Isotypic V κ → GalRep ℓ E n} {L : J → FinPlace E} [V.IsStd] [WeilData E]
  {a : Gal(Ω/E) →* EllAdicIntegers}

omit [Nonempty n] [DecidableEq J] [V.IsStd] in

lemma heckeEigenvalues_mem_heckeAlgebra (w : FrobeniusDatum E) (hw : D.IsOffLevel L w.place)
    (j : ℕ) :
    (fun x : D.Eigensystem L ↦ ιℓ (x.val.heckeEigenvalues w.place j)) ∈ D.heckeAlgebra L := by sorry

def IsGalRepTwist (N : Isotypic V κ → GalRep ℓ E n) (a : Gal(Ω/E) →* EllAdicIntegers) : Prop :=
  ∀ (x : Isotypic V κ) (g : Gal(Ω/E)),
    (N x g).val = algebraMap EllAdicIntegers (PadicAlgCl ℓ) (a g) • (x.galRep g).val

omit [Nonempty n] [V.IsStd] [WeilData E] in
lemma IsGalRepTwist.coe_apply (hN : IsGalRepTwist N a) (x : Isotypic V κ) (g : Gal(Ω/E)) :
    (N x g).val = algebraMap EllAdicIntegers (PadicAlgCl ℓ) (a g) • (x.galRep g).val := by sorry

omit [DecidableEq J] in

lemma charpoly_coeff_mem_heckeAlgebra (hN : IsGalRepTwist N a) (g : Gal(Ω/E)) (i : ℕ) :
    (fun x : D.Eigensystem L ↦ (N x g).val.charpoly.coeff i) ∈ D.heckeAlgebra L := by sorry

variable (N) in

def IsCongruent (x x' : Isotypic V κ) : Prop :=
  ∀ (g : Gal(Ω/E)) (i : ℕ), ‖(N x g).1.charpoly.coeff i - (N x' g).1.charpoly.coeff i‖ < 1

open Finset in
omit [DecidableEq J] in

lemma exists_indicator_isCongruent (hN : IsGalRepTwist N a)
    (h_int : ∀ (x : D.Eigensystem L) (g : Gal(Ω/E)) (i : ℕ), ‖(N x g).val.charpoly.coeff i‖ ≤ 1)
    (π : Isotypic V κ) :
    ∃ A : D.heckeAlgebra L,
      (∀ x : D.Eigensystem L, IsCongruent N x π → A.val x = 1) ∧
      ∀ x : D.Eigensystem L, ¬IsCongruent N x π → A.val x = 0 := by sorry

noncomputable def traceElement (hN : IsGalRepTwist N a) (P : EllAdicIntegers[X]) (h g : Gal(Ω/E)) :
    D.heckeAlgebra L :=
  ⟨fun x : D.Eigensystem L ↦ (aeval (N x.1 h).1 P * (N x.1 g).1).trace, by

    have trace_mem (g : Gal(Ω/E)) : (fun x : D.Eigensystem L ↦ (N x.1 g).1.trace) ∈
        D.heckeAlgebra L := by
      simpa [neg_def, ← Matrix.trace_eq_neg_charpoly_coeff] using
        neg_mem (charpoly_coeff_mem_heckeAlgebra hN g (card n - 1))

    simpa [aeval_eq_sum_range, Finset.sum_mul, Finset.sum_fn] using
      sum_mem fun k _ ↦ (heckeAlgebra L).smul_mem (trace_mem (h ^ k * g)) (P.coeff k)⟩

noncomputable def tameTrace (hN : IsGalRepTwist N a) (j : J) (P : EllAdicIntegers[X])
    (g : Gal(Ω/E)) : D.heckeAlgebra Q.place :=
  traceElement hN P (Q.frobData j).frob ((Q.frobData j).isPlaceOver.tameGenerator * g) -
    traceElement hN P (Q.frobData j).frob g

omit [DecidableEq J] in

lemma tameTrace_one (hN : IsGalRepTwist N a) (j : J) (g : Gal(Ω/E)) :
    tameTrace (D := D) Q hN j 1 g =
      traceElement hN (X - 1) (Q.frobData j).isPlaceOver.tameGenerator g := by sorry

noncomputable def tiedIdeal (hN : IsGalRepTwist N a) (H : J → EllAdicIntegers[X]) :
    Ideal (MvPolynomial J (D.heckeAlgebra Q.place)) :=
  Ideal.span {z : MvPolynomial J (D.heckeAlgebra Q.place) |
    ∃ g : Gal(Ω/E), z = ℓ ^ ν • .C (traceElement hN 1 1 g) ∨
    ∃ j : J, z = .C (traceElement hN (X - 1) (Q.frobData j).isPlaceOver.tameGenerator g) -
      .X j * .C (traceElement hN ((X - 1) * H j) (Q.frobData j).frob g)}

omit [Nonempty n] [DecidableEq J] [V.IsStd] [WeilData E] in

lemma weightedSum_mul_heckeAction_eq_of_eigen {j : J} {r s : D.heckeAlgebra Q.place} {Γ : Type*}
    [Group Γ] [Fintype Γ] {ρ : Γ →* D.integralEnd Q.place} {χ : Γ →* Multiplicative (ZMod (ℓ ^ ν))}
    {weight : ZMod (ℓ ^ ν) → ℤ} {BW : D.integralEnd Q.place}
    (shift : ZMod (ℓ ^ ν)) (root : ℂ) (B : D.formsOfLevel Q.place →ₗ[ℂ] V.forms κ)
    (hρ : ∀ γ : Γ, ρ γ ∈ D.localOperators Q j)
    (h_BW : ∀ y : D.formsOfLevel Q.place,
      (BW.val y : V.forms κ) = B ((weightedSum ρ χ weight).val y))
    (f : ZMod (ℓ ^ ν) → ℂ)
    (h_eigen : ∀ (x : D.Eigensystem Q.place) (ψ : AddChar (ZMod (ℓ ^ ν)) ℂ)
      (z : D.formsOfLevel Q.place), (z : V.forms κ) ∈ (x : Isotypic V κ).val →
      (∀ γ : Γ, (ρ γ).val z = ψ (χ γ).toAdd • z) → ψ shift ≠ root →
      ιℓ.symm (r.val x) • (z : V.forms κ) = ιℓ.symm (s.val x) • B z)
    (h_weight : ∀ x : ZMod (ℓ ^ ν), f (x - shift) - root * f x = weight x) :
    weightedSum ρ χ weight * heckeAction r = BW * heckeAction s := by sorry

end Traces

variable {Q} in

lemma tameTrace_smul_eq_diamond_sub_one (hQ : ∀ j : J, D.IsOffLevel ![] (Q.place j))
    {N : Isotypic V κ → GalRep ℓ E n} [V.IsStd] [WeilData E] {a : Gal(Ω/E) →* EllAdicIntegers}
    (hN : IsGalRepTwist N a) (ha : ∀ j : J, a (Q.frobData j).isPlaceOver.tameGenerator = 1)
    {j : J} (P : Q.LocalChoice j) (p : EllAdicIntegers[X]) (g : Gal(Ω/E))
    {x : D.Eigensystem Q.place} (ψ : AddChar (ZMod (ℓ ^ ν)) ℂ) {y : D.formsOfLevel Q.place}
    (hx : (y : V.forms κ) ∈ (x : Isotypic V κ).val)
    (hy : ∀ k : GL (Fin (card n)) (ResField (Q.place j)),
      (D.placeRep Q j k).val y = ψ (P.indDet k).toAdd • y) :
    ιℓ.symm ((tameTrace Q hN j p g).val x) • (y : V.forms κ) =
      ιℓ.symm ((traceElement hN p (Q.frobData j).frob g : D.heckeAlgebra Q.place).val x) •
        ((D.placeRep Q j P.diamond - 1).val y : V.forms κ) := by sorry

variable (V κ) {Q} in

noncomputable abbrev aevalHecke {j : J} (P : Q.LocalChoice j) (a : Gal(Ω/E) →* EllAdicIntegers)
    (p : EllAdicIntegers[X]) : Module.End ℂ (V.forms κ) :=
  aeval
    (heckeCoset (localFormRep V κ (Q.apart.star_ne j j)).ρ proIwahori (diagGL (mulSingle 0 P.ϖ)))
    (p.comp (C (a (Q.frobData j).frob) * X))

end BaseData

variable {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {E : Type} [Field E] [CMType E]
  [Algebra E Ω] {n : Type} [Fintype n] [DecidableEq n]
  [Nonempty n] {V : Space E n 1} {κ : Weight E} {J : Type} [Fintype J] [DecidableEq J] {ν c : ℕ}
  {D : BaseLevel V κ c} (Q : TaylorWilesPlaces E J (ℓ ^ ν)) {N : Isotypic V κ → GalRep ℓ E n}
  [V.IsStd] [WeilData E] {a : Gal(Ω/E) →* EllAdicIntegers}

section OnePlace

variable {Q} {j : J}

lemma tameTrace_smul_eq_aevalHecke (hQ : ∀ j : J, D.IsOffLevel ![] (Q.place j))
    (hN : IsGalRepTwist N a) (ha : ∀ j : J, a (Q.frobData j).isPlaceOver.tameGenerator = 1)
    (P : Q.LocalChoice j) (p : EllAdicIntegers[X]) (g : Gal(Ω/E))
    {x : D.Eigensystem Q.place} {ψ : AddChar (ZMod (ℓ ^ ν)) ℂ} (hψ : ψ (card n)! ≠ 1)
    {y : D.formsOfLevel Q.place} (hx : (y : V.forms κ) ∈ (x : Isotypic V κ).val)
    (hy : ∀ k : residueLineStabilizer (ResField (Q.place j)) (card n),
      (D.lineRep Q j k).val y = ψ (P.indLine k).toAdd • y) :
    ιℓ.symm ((tameTrace Q hN j p g).val x) • (y : V.forms κ) =
      ιℓ.symm ((tameTrace Q hN j 1 g).val x) • aevalHecke V κ P a p (y : V.forms κ) := by sorry

lemma weightedSum_indDet_mul_tameTrace (hQ : ∀ j : J, D.IsOffLevel ![] (Q.place j))
    (hN : IsGalRepTwist N a) (ha : ∀ j : J, a (Q.frobData j).isPlaceOver.tameGenerator = 1)
    (P : Q.LocalChoice j) (p : EllAdicIntegers[X]) (g : Gal(Ω/E)) (f : ZMod (ℓ ^ ν) → ℤ) :
    weightedSum (D.placeRep Q j) P.indDet f * heckeAction (tameTrace Q hN j p g) =
      (D.placeRep Q j P.diamond - 1) * weightedSum (D.placeRep Q j) P.indDet f *
        heckeAction (traceElement hN p (Q.frobData j).frob g) := by sorry

lemma norm_mul_traceElement_tameGenerator_eq_zero (hQ : ∀ j : J, D.IsOffLevel ![] (Q.place j))
    (hN : IsGalRepTwist N a) (ha : ∀ j : J, a (Q.frobData j).isPlaceOver.tameGenerator = 1)
    (i : J) (g : Gal(Ω/E)) :
    (∑ k : GL (Fin (card n)) (ResField (Q.place i)), D.residueRep Q (mulSingle i k)) *
      heckeAction (traceElement hN (X - 1) (Q.frobData i).isPlaceOver.tameGenerator g) = 0 := by sorry

lemma weightedSum_indLine_mem_levelSpace (hQ : ∀ j : J, D.IsOffLevel ![] (Q.place j))
    (P : Q.LocalChoice j) (f : ZMod (ℓ ^ ν) → ℤ) (y : D.formsOfLevel Q.place) :
    ((weightedSum (D.lineRep Q j) P.indLine f).val y : V.forms κ) ∈
      levelSpace (localFormRep V κ (Q.apart.star_ne j j)).ρ proIwahori := by sorry

lemma exists_aevalHecke_weightedSum (hQ : ∀ j : J, D.IsOffLevel ![] (Q.place j))
    (P : Q.LocalChoice j) (p : EllAdicIntegers[X]) :
    ∃ B : (ZMod (ℓ ^ ν) → ℤ) →+ D.integralEnd Q.place,
      (∀ f : ZMod (ℓ ^ ν) → ℤ, B f ∈ D.localOperators Q j) ∧
      ∀ (f : ZMod (ℓ ^ ν) → ℤ) (y : D.formsOfLevel Q.place), ((B f).val y : V.forms κ) =
        aevalHecke V κ P a p ((weightedSum (D.lineRep Q j) P.indLine f).val y) := by sorry

variable {P : Q.LocalChoice j} {p : EllAdicIntegers[X]}
  {B : (ZMod (ℓ ^ ν) → ℤ) →+ D.integralEnd Q.place}

lemma map_aevalHecke_valMinAbs_mul_tameTrace (hQ : ∀ j : J, D.IsOffLevel ![] (Q.place j))
    (hN : IsGalRepTwist N a) (ha : ∀ j : J, a (Q.frobData j).isPlaceOver.tameGenerator = 1)
    (hB : ∀ (f : ZMod (ℓ ^ ν) → ℤ) (y : D.formsOfLevel Q.place), ((B f).val y : V.forms κ) =
      aevalHecke V κ P a p ((weightedSum (D.lineRep Q j) P.indLine f).val y))
    {R : Type*} [Ring R] {σ : D.integralEnd Q.place →+* R}
    (hσ : IsReductionMod σ (ℓ ^ ν) (2 * (card n)!)) (g : Gal(Ω/E)) :
    σ (B ZMod.valMinAbs * heckeAction (tameTrace Q hN j 1 g)) =
      σ (weightedSum (D.lineRep Q j) P.indLine ZMod.valMinAbs *
        heckeAction (tameTrace Q hN j p g)) := by sorry

lemma lineRep_mul_eq_self (hQ : ∀ j : J, D.IsOffLevel ![] (Q.place j))
    (hB : ∀ (f : ZMod (ℓ ^ ν) → ℤ) (y : D.formsOfLevel Q.place), ((B f).val y : V.forms κ) =
      aevalHecke V κ P a p ((weightedSum (D.lineRep Q j) P.indLine f).val y))
    (k : residueLineStabilizer (ResField (Q.place j)) (card n)) : D.lineRep Q j k * B 1 = B 1 := by sorry

lemma heckeAction_mul_norm_mul_eq_zero (hQ : ∀ j : J, D.IsOffLevel ![] (Q.place j))
    (hB : ∀ (f : ZMod (ℓ ^ ν) → ℤ) (y : D.formsOfLevel Q.place), ((B f).val y : V.forms κ) =
      aevalHecke V κ P a p ((weightedSum (D.lineRep Q j) P.indLine f).val y))
    (hB_mem : B 1 ∈ D.localOperators Q j) {H : EllAdicIntegers[X]} {t : ℕ}
    (hp : p = (X - C ((Q.place j).q ^ t : EllAdicIntegers)) * H) (δ : D.heckeAlgebra Q.place)
    (h_chain : ∀ x : D.Eigensystem Q.place, x.val ∈ D.Eigensystem ![] → δ.val x ≠ 0 →
      HasRootChain (x.val.heckePolyAt (Q.place j)) (H.map (algebraMap EllAdicIntegers ℂ))
        (Q.place j).q (algebraMap EllAdicIntegers ℂ (a (Q.frobData j).frob))⁻¹ (t + 1)) :
    heckeAction δ * (∑ g : (j : J) → GL (Fin (card n)) (ResField (Q.place j)), D.residueRep Q g) *
      B 1 = 0 := by sorry

end OnePlace

end New.Patching.BaseLevel
