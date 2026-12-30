import Lib.SiegelWeil.Tower.LineTerms
import Lib.Weil.DualPair.ThetaIntegrals
import Lib.Weil.MixedModel.FockSections
import Lib.Weil.TameGaussSum

noncomputable section

namespace New.Exchange

section AdaptedMixedModel

open Matrix NumberField WeilData Fock Space Splitting Prod Heisenberg IsVacuum

variable {E : Type _} [Field E] [CMType E] [WeilData E] {n n₀ p : Type} [Fintype n] [DecidableEq n]
  [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ}
  {V : Space E n s} {V₀ : Space E n₀ s₀} {D : V.Splitting V₀ p} {t : GL p (𝔸 E)}

@[simp]
lemma scaleIdele_fst_apply_ne_zero (v : InfinitePlace E) : (scaleIdele E).val.1 v ≠ 0 := by sorry

noncomputable def vacuumFactor (h : D.IsAdapted 1 t) : ℂˣ :=
  Units.mk0 h.slice_omega_vacElem.choose h.slice_omega_vacElem.choose_spec.1

lemma slice_vacElem_eq_vacuumFactor_smul (hD : D.IsAdapted 1 t) (x : p → 𝔸 E) :
    D.slice x V.vacElem =
      ((vacuumFactor hD : ℂ) * (‖vacuumFn (t.valᴴ *ᵥ x)‖ : ℂ) ^ 2) • V₀.vacElem := by sorry

lemma eq_of_integrated_zeroTerm_eq (hD : D.IsAdapted 1 t) {v u : fockSpace (realSigns E s₀)}
    (h_eq : ∀ f : 𝒮 V, V₀.integrated v (D.zeroTerm (V.projReal f)) =
      V₀.integrated u (D.zeroTerm (V.projReal f))) :
    v = u := by sorry

@[local simp]
noncomputable def _root_.New.Space.Splitting.IsAdapted.mixedModel (h : D.IsAdapted 1 t) :
    MixedModel (realSigns E s) (realSigns E s₀) (InfinitePlace E × p) := by

  choose T hT using by simpa [↓ Splitting.slice] using h.exists_apply_zero_omega_integrated_eq
                         isMixedLaw_slice
  refine
    { L := realMatrix (D.lAdelic * t⁻¹.1ᴴ)
      K := realMatrix (D.kAdelic * t.1)
      I := realMatrix D.iAdelic
      slice a := T.comp (realHeisenbergOp (realMatrix (D.lAdelic * t⁻¹.1ᴴ) *ᵥ a))
      exists_decomp :=
        ⟨realMatrix (t.1ᴴ * D.lCoord), realMatrix D.iCoord, realMatrix (t⁻¹.1 * D.kCoord),
          fun y ↦ ?_⟩
      slice_realHeisenbergOp a a' w b v := eq_of_integrated_zeroTerm_eq h fun f ↦ ?_
      slice_vac a := eq_of_integrated_zeroTerm_eq h ?_ }
  ·

    apply (injective_iff_map_eq_zero (realVec (E := E))).2 (by simp_all [realVec, funext_iff])
    have h_vec : (D.lAdelic * D.lCoord + D.iAdelic * D.iCoord + D.kAdelic * D.kCoord) *ᵥ realVec y =
        realVec y := by
      rw [add_rotate, add_comm (D.iAdelic * _), D.sum_frame_mul_coord_eq_one, one_mulVec]
    simpa [↓map_add, ↓ realVec_realMatrix_mulVec, ↓ conjTranspose_nonsing_inv, Matrix.mul_assoc,
      add_mulVec] using h_vec
  ·

    have h_β (x y : InfinitePlace E × p → ℂ) :
        (stdAddChar E (toAdele (j / 2) * Star.star (realVec y) ⬝ᵥ realVec x) : ℂ) =
          (realHeisenberg 1).β x y := by
      simpa [↓ adelicHeisenberg] using! (adelicSum E (n := p) 1).beta_equiv (x, 0) (y, 0)
    rw [two_nsmul a, add_assoc a a a', ← h_β]
    simpa [← hT, ↓ conjTranspose_nonsing_inv, ↓ integrated_realHeisenbergOp,
      ↓ realVec_realMatrix_mulVec, mulVec_add, ↓ Splitting.slice, ↓ adelicHeisenberg,
      ↓ star_mulVec_dotProduct] using
      D.isMixedLaw_slice (t⁻¹.1ᴴ *ᵥ _)
        (D.lAdelic *ᵥ t⁻¹.1ᴴ *ᵥ _ + D.iAdelic *ᵥ _ + D.kAdelic *ᵥ t.1 *ᵥ _) _
  ·
    simpa [← hT, ↓ integrated_realHeisenbergOp, ↓ realVec_realMatrix_mulVec, ↓ Splitting.slice]
      using h.omega_projReal_of_isMixedLaw isMixedLaw_slice _

lemma zeroTerm_integrated (hD : D.IsAdapted 1 t) (v : fockSpace (realSigns E s)) (f : 𝒮 V) :
    D.zeroTerm (V.integrated v f) =
      V₀.integrated (hD.mixedModel.slice 0 v) (D.zeroTerm (V.projReal f)) := by sorry

lemma slice_integrated (hD : D.IsAdapted 1 t) (x : p → 𝔸 E) (v : fockSpace (realSigns E s))
    (f : 𝒮 V) :
    D.slice (t⁻¹.valᴴ *ᵥ x) (V.integrated v f) =
      V₀.integrated (hD.mixedModel.slice (realCoord x) v)
        (D.slice (t⁻¹.valᴴ *ᵥ fun i : p ↦ (0, (x i).2)) (V.projReal f)) := by sorry

end AdaptedMixedModel

section TwoLineRealPart

open NumberField

variable {E : Type} [Field E] [CMType E] [WeilData E] {n n' r r' : Type} [Fintype n] [DecidableEq n]
  [Fintype n'] [DecidableEq n'] [Fintype r] [DecidableEq r] [Fintype r'] [DecidableEq r']
  {s : n → ℤˣ} {s' : n' → ℤˣ} {t : r → ℤˣ} {t' : r' → ℤˣ} {W : Space E n s} {W' : Space E n' s'}
  {V : Space E r t} {V' : Space E r' t'} (A : W'.Splitting W Unit) (X : V'.Splitting V Unit)
  [IsBaseAdapted A] [IsBaseAdapted X]

abbrev targetWeight (n : Type) [Fintype n] (μ : InfinitePlace E → ℤ) (w : InfinitePlace E) : ℤ :=
  (Fintype.card n / 2 : ℕ) + (-μ) w

@[irreducible]
noncomputable def lineTermReal (β : Bool) (a : InfinitePlace E → ℂ) :
    Fock.fockSpace (realSigns E (homSigns s' t')) →L[ℂ]
      Fock.fockSpace (realSigns E (homSigns s t)) :=
  (isAdapted_lineTermSplitting A X β).mixedModel.slice fun p ↦ a p.1 * p.2.isRight.toNat

end TwoLineRealPart

end New.Exchange

noncomputable def New.Exchange.realSlice {E : Type} [Field E] [CMType E] [WeilData E]
    {n a b m : Type} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] [Fintype m] [DecidableEq m] {s : n → ℤˣ} {t : a → ℤˣ} {r : m → ℤˣ}
    {X : Space E m r} {W₁ : Space E n s} (D : X.Splitting W₁ b) (V : Space E a t) [IsBaseAdapted D]
    (x : Matrix a b (𝔸 E)) : PairFock E r t →L[ℂ] PairFock E s t :=
  (isAdapted_homSource D V).mixedModel.slice fun p ↦ (matrixToVec x p.2).1 p.1

namespace New.Exchange

section NamedSlices

open Matrix MeasureTheory SemilocalField Space Splitting WeilData stdLattice

variable {E : Type} [Field E] [CMType E] [WeilData E] {n n' r r' : Type} {p : Type _} [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype r] [DecidableEq r] [Fintype r']
  [DecidableEq r'] [Fintype p] [DecidableEq p] {s : n → ℤˣ} {s' : n' → ℤˣ} {t : r → ℤˣ}
  {t' : r' → ℤˣ} {W : Space E n s} {W' : Space E n' s'} {T : Space E r t} {T' : Space E r' t'}
  {F : Type} [V : SemilocalField F] {S : Set (FinPlace E)} {π : 𝔸f E →+* F}

def ReadsAt.lift (h : ReadsAt S π) : F →+ 𝔸f E := h.exists_section.2.choose

omit [WeilData E] in
lemma ReadsAt.continuous_lift_and_apply_lift (h : ReadsAt S π) :
    Continuous h.lift ∧ (∀ y : F, π (h.lift y) = y) ∧ ∀ x : 𝔸f E, h.lift (π x) = idem S * x := by sorry

omit [WeilData E] in
lemma ReadsAt.continuous_lift (h : ReadsAt S π) : Continuous h.lift := by sorry

omit [WeilData E] in
lemma ReadsAt.apply_lift (h : ReadsAt S π) (y : F) : π (h.lift y) = y := by sorry

omit [WeilData E] in
lemma ReadsAt.lift_apply (h : ReadsAt S π) (x : 𝔸f E) : h.lift (π x) = idem S * x := by sorry

def ReadsAt.ψ (h : ReadsAt S π) : AddChar F ℂ := (selfDualAddChar E).compAddMonoidHom h.lift

lemma ReadsAt.psi_apply (h : ReadsAt S π) (z : 𝔸f E) : h.ψ (π z) = selfDualAddChar E (idem S * z) := by sorry

lemma ReadsAt.hasIntegralConductor_psi (h : ReadsAt S π) : HasIntegralConductor h.ψ := by sorry

omit [WeilData E] [DecidableEq p] in

lemma ReadsAt.measurePreserving_comp (h : ReadsAt S π) :
    MeasurePreserving (fun b : p → 𝔸f E ↦ π ∘ b)
      ((latticeMeasure E p).restrict (integralBox p Sᶜ)) volume := by sorry

open scoped Classical in

lemma ReadsAt.sliceDatum_eq_prod_setIntegral_smul (h : ReadsAt S π)
    {D : (W'.hom T').Splitting (W.hom T) p} {u : GL p (𝔸 E)} {Φ : Matrix r' n' F → ℂ}
    (hΦ_cont : Continuous Φ) (x : p → 𝔸 E) {Ψ : Matrix r n F → ℂ} (f : p → F → ℂ)
    (h_prod : ∀ (y : Matrix r n F) (z : p → F),
      Φ (vecToMatrix ((D.frameAt 1 u).map (fun a : 𝔸 E ↦ π a.2) *ᵥ
          ((fun a : 𝔸 E ↦ π a.2) ∘ x ⊕ᵥ z ⊕ᵥ matrixToVec y))) =
        (∏ i : p, if z i ∈ O then f i (z i) else 0) * Ψ y) :
    D.sliceDatum S 1 u (fun y : r' × n' → 𝔸f E ↦ Φ ((vecToMatrix y).map π))
        (fun i : p ↦ (x i).2) =
      (∏ i : p, ∫ t : F in V.O, h.ψ (π (Star.star (x i).2) * t) * f i t) •
        fun y : r × n → 𝔸f E ↦ Ψ ((vecToMatrix y).map π) := by sorry

open scoped Classical in

lemma slice_localDatum (h : ReadsAt S π) {D : (W'.hom T').Splitting (W.hom T) p}
    {u : GL p (𝔸 E)} (hu : D.IsAdapted 1 u) {Φ : Matrix r' n' F → ℂ}
    {U : Set (Matrix r' n' F)} (hΦ : Φ ∈ schwartzBruhat U) (x : p → 𝔸 E) (v : PairFock E s' t')
    {Ψ : Matrix r n F → ℂ} (f : p → F → ℂ)
    (h_prod : ∀ (y : Matrix r n F) (z : p → F),
      Φ (vecToMatrix ((D.frameAt 1 u).map (fun a : 𝔸 E ↦ π a.2) *ᵥ
          ((fun a : 𝔸 E ↦ π a.2) ∘ x ⊕ᵥ z ⊕ᵥ matrixToVec y))) =
        (∏ i : p, if z i ∈ O then f i (z i) else 0) * Ψ y) :
    D.slice (u⁻¹.valᴴ *ᵥ scaleIdele E • x) (localDatum W' T' v Φ h) =
      ((if ∀ i : p, idem S.conjClosureᶜ * (x i).2 ∈ Ô E then (vacuumFactor hu : ℂ) else 0) *
          ∏ i : p, ∫ t : F in V.O, h.ψ (π (star (x i).2) * t) * f i t) •
        localDatum W T
          (hu.mixedModel.slice (fun q : NumberField.InfinitePlace E × p ↦ (x q.2).1 q.1) v)
          Ψ h := by sorry

def adaptedFrame (h : ReadsAt S π) (A : W'.Splitting W p) [k : IsBaseAdapted A] :
    IntegralFrame F n' n p where
  K := A.kAdelic.map (π.comp (RingHom.snd (NumberField.InfinitePlace E → ℂ) (𝔸f E)))
  L := A.lAdelic.map (π.comp (RingHom.snd (NumberField.InfinitePlace E → ℂ) (𝔸f E)))
  I := A.iAdelic.map (π.comp (RingHom.snd (NumberField.InfinitePlace E → ℂ) (𝔸f E)))
  dualK := A.kCoord.map (π.comp (RingHom.snd (NumberField.InfinitePlace E → ℂ) (𝔸f E)))
  dualL := A.lCoord.map (π.comp (RingHom.snd (NumberField.InfinitePlace E → ℂ) (𝔸f E)))
  dualI := A.iCoord.map (π.comp (RingHom.snd (NumberField.InfinitePlace E → ℂ) (𝔸f E)))
  isIntMatrix_and_mul_eq_one := by

                          simp +arith [↓mul_eq_one_comm_of_card_eq _ n', A.card_eq, ← add_assoc,
                            fromCols_mul_fromRows]
                          obtain ⟨-, h_int⟩ := k.isOrthoIntegral
                          refine ⟨?_, ?_, ?_⟩
                          ·
                            simp_all [IsIntMatrix, h.mem_iff, mul_mem]
                          ·

                            simp_all [IsIntMatrix, h.mem_iff, mul_mem, kCoord, iCoord, lCoord,
                              star_mem_Ô, stdForm]
                          ·
                            simpa [map_add, -RingHom.coe_comp] using! congrArg
                              (π.comp (RingHom.snd (NumberField.InfinitePlace E → ℂ)
                                (𝔸f E))).mapMatrix
                              A.sum_frame_mul_coord_eq_one

end NamedSlices

section FiniteSlices

open Matrix MeasureTheory SemilocalField Fintype WeilData IntegralFrame

variable {E : Type} [Field E] [CMType E] [WeilData E] {n : Type} {a : Type _} {b m : Type}
  [Fintype n] [DecidableEq n] [Fintype b] [DecidableEq b] [Fintype m]
  [DecidableEq m] {s : n → ℤˣ} {t : a → ℤˣ} {r : m → ℤˣ} {X : Space E m r} {W₁ : Space E n s}
  {F : Type} [SemilocalField F] {S : Set (FinPlace E)} {π : 𝔸f E →+* F}

lemma IntegralFrame.isIntMatrix_iff_blocks (A : IntegralFrame F m n b) (z : Matrix a m F) :
    IsIntMatrix O z ↔
      IsIntMatrix O (z * A.K) ∧ IsIntMatrix O (z * A.I) ∧ IsIntMatrix O (z * A.L) := by sorry

lemma IntegralFrame.blocks_mul_K (A : IntegralFrame F m n b) (k l : Matrix a b F)
    (w : Matrix a n F) : (k * A.dualK + l * A.dualL + w * A.dualI) * A.K = k := by sorry

open scoped Classical in

lemma IntegralFrame.stdDatum_blocks (A : IntegralFrame F m n b) (G : Matrix a (b ⊕ n) F → ℂ)
    (k l : Matrix a b F) (w : Matrix a n F) :
    A.stdDatum G (k * A.dualK + l * A.dualL + w * A.dualI) =
      if IsIntMatrix O k ∧ IsIntMatrix O w ∧ IsIntMatrix O l then G (fromCols k w) else 0 := by sorry

open scoped Classical in

lemma ReadsAt.setIntegral_psi_mul (h : ReadsAt S π) (c : F) :
    ∫ t : F in (O : Subring F), h.ψ (c * t) = if c ∈ O then 1 else 0 := by sorry

omit [WeilData E] in

lemma ReadsAt.mem_Ô_iff (h : ReadsAt S π) (c : 𝔸f E) :
    c ∈ Ô E ↔ idem S.conjClosureᶜ * c ∈ Ô E ∧ π (Star.star c) ∈ O ∧ π c ∈ O := by sorry

open scoped Classical in

lemma ReadsAt.homSlice_localDatum [Fintype a] [DecidableEq a]
    (D : X.Splitting W₁ b) (V : Space E a t) (h : ReadsAt S π)
    [IsBaseAdapted D] {G : Matrix a (b ⊕ n) F → ℂ} {Φ : Matrix a m F → ℂ} {U : Set (Matrix a m F)}
    (hΦ : Φ ∈ schwartzBruhat U) (x : Matrix a b (𝔸 E)) (v : PairFock E r t)
    (h_std : ∀ w : Matrix a m F,
      w * (adaptedFrame h D).K =
          (x.map (RingHom.snd (NumberField.InfinitePlace E → ℂ) (𝔸f E))).map π →
        Φ w = (adaptedFrame h D).stdDatum G w) :
    D.homSlice V (scaleIdele E • x) (localDatum X V v Φ h) =
      (if IsIntMatrix (Ô E) (x.map (RingHom.snd (NumberField.InfinitePlace E → ℂ) (𝔸f E))) then
          (vacuumFactor (isAdapted_homSource D V) : ℂ) else 0) •
        localDatum W₁ V (realSlice D V x v)
          (fun z : Matrix a n F ↦ if IsIntMatrix O z then
            G (fromCols ((x.map (RingHom.snd (NumberField.InfinitePlace E → ℂ) (𝔸f E))).map π) z)
          else 0) h := by sorry

end FiniteSlices

end New.Exchange

end
