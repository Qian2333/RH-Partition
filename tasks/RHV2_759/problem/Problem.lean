import New.Congruences.GaloisRepresentations.SelmerHypotheses
import New.OneLift.HeckeValues.TwistedRatio

noncomputable section

namespace New.Selmer

section AptInstances

open Polynomial Fintype Finset

lemma not_isRoot_one_scaleRoots_inv {K : Type*} [Field K] {q : K[X]} {y : Kˣ}
    (hy : ¬q.IsRoot y.val) : ¬(q.scaleRoots (y⁻¹).val).IsRoot 1 := by sorry

attribute [local instance low] Fintype.ofFinite

variable {P : Parameters} (D : Data P) (ϑ : D.Twist)

theorem isLiftSetting_descentPair (j : D.LiftIndex)
    {c : ∀ x : Σ i : Fin 2, D.ChosenPlace i, (ResField (D.chosenPlace x))[X]}
    (hc : c ∈ D.goodTupleFamilies) : IsLiftSetting (D.descentPair ϑ j) c ϑ := by sorry

variable {D} {p : D.CriticalPair} {j : ℕ}

theorem isLiftSetting_mainPair (hp : p.IsMainPair j) :
    IsLiftSetting (p.lValueData hp.hasLiftRank ϑ).descentPair
      (fun _ : (p.lValueData hp.hasLiftRank ϑ).descentPair.ChosenIndex ↦ X - 1) ϑ := by sorry

theorem trivialLift_mem_range_typeProjection (hp : p.IsMainPair j) :
    (p.lValueData hp.hasLiftRank ϑ).trivialLift ∈
      (typeProjection (p.lValueData hp.hasLiftRank ϑ).descentPair
        fun _ : (p.lValueData hp.hasLiftRank ϑ).descentPair.ChosenIndex ↦ X - 1).range := by sorry

end AptInstances

section CrudeBounds

open Matrix Finset Topology NeZero Data FinPlace

attribute [local instance low] Fintype.ofFinite

variable {P : Parameters} (D : Data P) (ℓ : ℕ) [ThePrime ℓ]
  {n : Type} [Fintype n] [DecidableEq n] {O : CoeffRing ℓ}

lemma levelPrime_pow_sub_one_dvd_chosenGroupOrder {i : Fin 2} {d : ℕ}
    (hd : d ∈ Set.Icc 1 (D.r * D.t)) : D.levelPrime i ^ d - 1 ∣ D.chosenGroupOrder := by sorry

lemma ellVal_levelPrime_pow_sub_one_le (i : Fin 2) {d : ℕ} (hd : d ∈ Set.Icc 1 (D.r * D.t)) :
    ellVal (D.levelPrime i ^ d - 1 : PadicAlgCl ℓ) ≤ padicValNat ℓ D.chosenGroupOrder := by sorry

lemma card_le_of_subset_placesAboveM {T : Finset (FinPlace D.E)} (hT : ↑T ⊆ placesAboveM D) :
    #T ≤ 4 * D.f := by sorry

lemma exists_chosen_notMem_placesDividing {P : Parameters} (D : Data P) (ℓ : ℕ) [ThePrime ℓ] :
    ∃ (w : FinPlace D.E) (i : Fin 2),
      D.IsChosen w ∧ w ∈ placesAboveM D \ placesDividing D.E ℓ ∧ w.q = D.levelPrime i := by sorry

variable {D ℓ} {R : AbsGal D →* GL n (PadicAlgCl ℓ)} {u : AbsGal D →* Matrix n n O}

lemma IsLatticeIn.exists_algHom (h : IsLatticeIn R u) :
    ∃ F : Matrix n n O →ₐ[O] Matrix n n (PadicAlgCl ℓ),

      Function.Injective F ∧
      (∀ g : AbsGal D, F (u g) = R g) ∧

      ∀ A : Matrix n n O, (F A).det = A.det.val ∧ (F A).trace = A.trace.val := by sorry

lemma IsLatticeIn.continuous (h : IsLatticeIn R u) (hR : Continuous R) : Continuous u := by sorry

lemma IsLatticeIn.eq_one (h : IsLatticeIn R u) {g : AbsGal D} (hg : R g = 1) : u g = 1 := by sorry

lemma IsLatticeIn.trace_eq (h : IsLatticeIn R u) (g : AbsGal D) :
    (u g).trace.val = (R g).val.trace := by sorry

end CrudeBounds

end New.Selmer

section ConjugateSelfDual

open Matrix Polynomial Filter Fintype New.GaloisRep

lemma New.Selmer.coeff_zero_mul_coeff_star {P : Parameters} {D : Data P} {n M : Type} [Fintype n]
    [DecidableEq n] {f : Gf D.E n → M → ℂ} (hf : f ≠ 0) {Q : FinPlace D.E → ℂ[X]} {k : ℕ}
    (h_card : card n = k + 1) {w : FinPlace D.E}
    (hQw : ∃ hw : star w ≠ w, HasHeckePolyAt f w hw (Q w))
    (hQw_star : ∃ hw' : star (star w) ≠ star w, HasHeckePolyAt f (star w) hw' (Q (star w))) :
    (Q w).coeff 0 * (Q (star w)).coeff k = w.q ^ k * (Q w).coeff 1 := by sorry

lemma New.Selmer.isConjSelfDual_of_attached {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {P : Parameters}
    {D : Data P} {n M : Type} [Fintype n] [DecidableEq n] {f : Gf D.E n → M → ℂ}
    {Q : FinPlace D.E → ℂ[X]} {r : GalRep ℓ D.E n} (h_eigen : IsEigenform f Q)
    (hr : Attached Q r) : IsConjSelfDual (card n) r := by sorry

end ConjugateSelfDual

namespace New.Selmer

open NumberField IsCMField InfinitePlace Matrix Submodule Polynomial Fintype GaloisRep Period

variable {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {P : Parameters} {D : Data P}
  {r n m : Type} [Fintype r] [DecidableEq r] [Fintype n] [Fintype m] [DecidableEq m]

omit [PadicIso ℓ] in

lemma isTraceNondeg_transpose_inv {R R' : GalRep ℓ D.E m} (h_nondeg : IsTraceNondeg R)
    (h_eq : ∀ g : AbsGal D, R' g = transposeGL (R g⁻¹)) : IsTraceNondeg R' := by sorry

lemma count_jumps_comp_star (κ : Weight D.E) (k : ℕ) (σ : D.E →+* ℂ) (u : ℤ) :
    (jumps κ k (σ.comp starRingAut.toRingHom)).count u =
      (jumps κ k σ).count (-u - -(k.pred : ℤ)) := by sorry

theorem isFiniteTypeAt_and_hasJumpsAt_of_conjPlace {R : GalRep ℓ D.E m} {k : ℕ} {A : ClosurePlace}
    (h_dual : IsConjSelfDual k R) (h_fin : IsFiniteTypeAt R (conjPlace A)) :

    IsFiniteTypeAt R A ∧

    (∀ κ : Weight D.E, HasJumpsAt R (conjPlace A) (jumps κ k) → HasJumpsAt R A (jumps κ k)) ∧

    ∀ s ∈ inertiaGroup Gal(Ω/D.E) (conjPlace A), ∀ Q : (PadicAlgCl ℓ)[X],
      PolyKillsAt R (conjPlace A) s Q → PolyKillsAt R A (conjGal s⁻¹) Q := by sorry

lemma prod_aroots_dvd_prod_aroots_scaleRoots_comp {F K L : Type*} [Field F] [Field K] [Algebra F K]
    [CommRing L] (φ : K →* L) (p : F[X]) (u : Fˣ) :
    ((p.aroots K).map fun x : K ↦ X - C (φ x)).prod ∣
      (((p.scaleRoots u.val).aroots K).map fun x : K ↦ X - C (φ x)).prod.comp
        (C (φ (algebraMap F K u.val)) * X) := by sorry

theorem IsRepOfType.twist_avatar {O : DescentPair D.E r n} {ϑ : D.Twist}
    {c : (i : O.ChosenIndex) → (ResField (O.chosenPlace i))[X]} {R : GalRep ℓ D.E m} {k : ℕ}
    {S : Set (FinPlace D.E)} {J : (D.E →+* ℂ) → Multiset ℤ} {a : AutChar D.E}
    {e : InfinitePlace D.E → ℤ} {ψ : (w : FinPlace D.E) → MulChar (ResField w) ℂ} {b : ℕ}
    (hR : IsRepOfType O k J c S R) (ha : AutChar.HasWeight a e ψ) (k' j : ℤ)
    (hb : (b - 1 : ℕ) + (2 * j - k') = (k - 1 : ℕ))
    {d : (i : O.ChosenIndex) → (ResField (O.chosenPlace i))[X]} (h_setting : IsLiftSetting O d ϑ)
    (hψ_off : ∀ v : FinPlace D.E, ¬D.IsChosen v → ψ v = 1) :
    IsRepOfType O b
      (fun σ : D.E →+* ℂ ↦ (J σ).map fun u : ℤ ↦ u + -(ha.toAlgebraic k' j).infinityType σ)
      (fun i : O.ChosenIndex ↦
        (c i).scaleRoots
          (charName (faithfulChar (ResField (O.chosenPlace i))) (ψ (O.chosenPlace i))).val)
      S (twistByChar (ha.toAlgebraic k' j).avatar R) := by sorry

theorem isRepOfType_of_hasProductLabel {O : DescentPair D.E r n} {ϑ : D.Twist}
    {c : (i : O.ChosenIndex) → (ResField (O.chosenPlace i))[X]} {R : GalRep ℓ D.E m}
    {S : Set (FinPlace D.E)} {d : (i : O.ChosenIndex) → (ResField (O.chosenPlace i))[X]}
    (h_setting : IsLiftSetting O d ϑ) {κ : Weight D.E}
    {f : Gf D.E m → WeylIndex m κ.1 → ℂ} {s : ℕ} {H : FinPlace D.E → ℂ[X]}
    (hf : f ∈ (stdSpace D.E m).forms κ) (h_eigen : IsEigenform f H) (hR : Attached H R)
    (h_spherical : ∀ v ∉ S \ (placesDividing D.E ℓ ∪ placesAboveM D),
      v ∉ (Set.range O.chosenPlace).conjClosure →
        f ∈ sphericalAt (rightRegular ℂ (Gf D.E m) (WeylIndex m κ.1 → ℂ)) v)
    {t : Fin s → ℕ}
    (h_prod : ∀ i : O.ChosenIndex,
      HasProductLabel f (O.isConjApart_chosenPlace.star_ne i i)
        (faithfulChar (ResField (O.chosenPlace i))) (card r) (c i) 1 t)
    [Nonempty m] :
    IsRepOfType O (card m) (jumps κ (card m))
      (fun i : O.ChosenIndex ↦ c i * (X - 1) ^ (card m - card r)) S R := by sorry

end New.Selmer

end
