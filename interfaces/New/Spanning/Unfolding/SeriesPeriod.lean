import Lib.Adelic.QuotientMeasure.MovingTheQuotient
import Lib.Weil.Periods.RealAndFinitePoints
import New.Spanning.Unfolding.BesselFormula
import New.Spanning.Unfolding.FillingAdmissible
import New.UpperBound.Objects.PoincareMap

noncomputable section

section Fits

open Matrix Fintype Subgroup AddChar Function Fin

namespace New.Filling.Fits

variable {E : Type} {𝔰 : Shape} [Field E] [CMType E] {S : Filling E 𝔰}
  {ε : 𝔰.BesselIndex → ℤˣ} {l : NumberField.InfinitePlace E → HCParam ε}
  {kw : NumberField.InfinitePlace E → ℕ → ℕ} {V : Space E 𝔰.BesselIndex ε}
  {Y : Grading V S.N 𝔰.κ (2 * 𝔰.ϱ + 1)} {η : Gf E 𝔰.κ} [DiscreteSeries.UnitarySignFrame 𝔰 ε]

lemma ratEquiv_mem_unipotent (h : S.Fits V l kw Y η) {u : S.G E} (hu : u ∈ besselU) :
    (h.ratEquiv u : New.G E ε) ∈ Y.unipotent := by sorry

lemma mem_besselS_of_ratEquiv_mem_besselGroup (h : S.Fits V l kw Y η) {σ : S.G E}
    (hσ : (h.ratEquiv σ : New.G E ε) ∈ Y.besselGroup) : σ ∈ besselS := by sorry

lemma besselChar_mul (h : S.Fits V l kw Y η) {r r' : New.G E ε}
    (hr : r ∈ Y.besselGroup) (hr' : r' ∈ Y.besselGroup) :
    h.besselChar (r * r') = h.besselChar r * h.besselChar r' := by sorry

lemma adelicEquiv_inclX (h : S.Fits V l kw Y η) (a : New.G E (1 : 𝔰.κ → ℤˣ)) :
    h.adelicEquiv (Y.inclX a) =
      toBesselH 𝔰 (S.N : 𝔸 E) ⟨(G.toUnitary a).1, by simpa using (G.toUnitary a).2⟩ := by sorry

lemma besselChar_inclX (h : S.Fits V l kw Y η) (a : New.G E (1 : 𝔰.κ → ℤˣ)) :
    h.besselChar (Y.inclX a) = 1 := by sorry

lemma besselChar_mul_inv_inclX (h : S.Fits V l kw Y η) {r : New.G E ε}
    (hr : r ∈ Y.besselGroup) (a : New.G E (1 : 𝔰.κ → ℤˣ)) :
    h.besselChar (r * (Y.inclX a)⁻¹) = h.besselChar r := by sorry

lemma shift_eq_smul_besselCharMatrix (h : S.Fits V l kw Y η) :
    Y.shift = toAdele (Y.genericConst : E) • besselCharMatrix (S.ratMiddle (𝔸 E)) := by sorry

lemma besselChar_eq_unipotentChar [WeilData E] (h : S.Fits V l kw Y η)
    (hj_genericConst : WeilData.j * Y.genericConst = -(S.M * S.deltaE : E)⁻¹) {u : New.G E ε}
    (hu : u ∈ Y.unipotent) :
    h.besselChar u = Y.unipotentChar u := by sorry

lemma sourceFn_eq_besselChar_mul [WeilData E] (h : S.Fits V l kw Y η)
    (hj_genericConst : WeilData.j * Y.genericConst = -(S.M * S.deltaE : E)⁻¹)
    (t : (WeylIndex 𝔰.κ kw → ℂ) →ₗ[ℂ] ℂ) (φ : AlgForm (E := E) 𝔰.κ kw 0) (r : Y.besselGroup) :
    Y.sourceFn t φ r = h.besselChar r * algFormCoeff 1 t φ (Y.leviPart r) := by sorry

open MeasureTheory Measure ComplexConjugate

lemma classPoint_eq_inclXFin (h : S.Fits V l kw Y η) (c : S.Classes) :
    h.classPoint c = Y.inclXFin (c.out * η⁻¹) := by sorry

lemma classPoint_mem_besselFin (h : S.Fits V l kw Y η) (c : S.Classes) :
    h.classPoint c ∈ Y.besselFin := by sorry

lemma inv_classPoint_mul_mem_iff (h : S.Fits V l kw Y η) (c : S.Classes) (t : Gf E 𝔰.BesselIndex) :
    (h.classPoint c)⁻¹ * t ∈ S.stdPrincipalLevel ↔
      (S.classRep c)⁻¹ * (S.inclHFin η * h.finiteEquiv t) ∈ S.principalLevel := by sorry

lemma ratEquiv_classUnipotent_mem_besselGroup (h : S.Fits V l kw Y η) {c : S.Classes}
    (u : S.classUnipotent c) : (h.ratEquiv u : New.G E ε) ∈ Y.besselGroup := by sorry

def classSection (h : S.Fits V l kw Y η) (c : S.Classes) (s : Y.besselReal) : Y.besselGroup :=
  Y.besselProdEquiv (s, ⟨h.classPoint c, h.classPoint_mem_besselFin c⟩)

def classUnipotentToReal (h : S.Fits V l kw Y η) (c : S.Classes) :
    S.classUnipotent c →* Y.besselReal where
  toFun u := ⟨(h.ratEquiv u : New.G E ε).1, Y.fst_mem_besselReal
    ⟨h.ratEquiv u, Y.unipotent_le_besselGroup (h.ratEquiv_mem_unipotent (mem_inf.mp u.2).1)⟩⟩
  map_one' := by simp
  map_mul' := by simp

lemma tsum_classCutoff_realHomeomorph [WeilData E]
    (h : S.Fits V l kw Y η) [S.IsAdmissible] (c : S.Classes) (x : GInf E ε) :
    ∑' u : S.classUnipotent c,
      S.classCutoff c (h.realHomeomorph (h.classUnipotentToReal c u * x)) = 1 := by sorry

lemma exists_ratEquiv_mul_classPoint (h : S.Fits V l kw Y η) {c : S.Classes}
    (u : S.classUnipotent c) :
    ∃ k : Y.besselFin, (k : Gf E 𝔰.BesselIndex) ∈ S.stdPrincipalLevel ∧ ∀ x : GInf E ε,
      (h.ratEquiv u : New.G E ε) * (x, h.classPoint c) =
        (h.classUnipotentToReal c u * x, h.classPoint c) * (1, (k : Gf E 𝔰.BesselIndex)) := by sorry

lemma sourceFn_classSection [WeilData E] (h : S.Fits V l kw Y η)
    (hj_genericConst : WeilData.j * Y.genericConst = -(S.M * S.deltaE : E)⁻¹)
    (t : (WeylIndex 𝔰.κ kw → ℂ) →ₗ[ℂ] ℂ) (ψ : AlgForm (E := E) 𝔰.κ kw 0) (c : S.Classes)
    (s : Y.besselReal) :
    Y.sourceFn t (algFormRep kw 0 η ψ) (h.classSection c s) =
      h.besselChar (s.1, 1) *
        t (conjWeylRep kw 0 (Y.leviPart ⟨(s.1, 1), s.2⟩).1⁻¹ (ψ.val c.out)) := by sorry

theorem exists_dotProduct_besselFn_eq_integral [WeilData E] (h : S.Fits V l kw Y η)
    (hj_genericConst : WeilData.j * Y.genericConst = -(S.M * S.deltaE : E)⁻¹) :
    ∃ (g₀ : GInf E ε) (t : (WeylIndex 𝔰.κ kw → ℂ) →ₗ[ℂ] ℂ),
      ∀ (ψ : AlgForm (E := E) 𝔰.κ kw 0) (c : S.Classes) (x : GInf E ε),
        h.weylBesselEquiv (ψ.val c.out) ⬝ᵥ S.besselFn .full (h.realHomeomorph x) =
          ∫ s : Y.besselReal, conj (typeKernel l ε (g₀⁻¹ * s.1⁻¹ * x)) *
            Y.sourceFn t (algFormRep kw 0 η ψ) (h.classSection c s) ∂haar := by sorry

lemma integral_classCutoff_integral_mul [WeilData E]
    (h : S.Fits V l kw Y η) [S.IsAdmissible] (c : S.Classes)
    {e : GInf E ε → ℂ} (he_cont : Continuous e) (he : Integrable e) (g₀ : GInf E ε)
    {y : New.G E ε → ℂ} (hy : V.IsForm e y)
    (hy_level : HasLevel y S.stdPrincipalLevel.toSubgroup)
    {W : Y.besselReal → ℂ} (hW : Measurable W)
    (hW_inv : ∀ (u : S.classUnipotent c) (s : Y.besselReal),
      W (h.classUnipotentToReal c u * s) = W s)
    (hW_int : Integrable
      (fun s : Y.besselReal ↦ (S.classCutoff c (h.realHomeomorph s)).toReal • W s) haar) :
    ∫ x : GInf E ε, (S.classCutoff c (h.realHomeomorph x)).toReal •
        (∫ s : Y.besselReal, e (g₀⁻¹ * s.1⁻¹ * x) * W s ∂haar) * y (x, h.classPoint c) =
      ∫ s : Y.besselReal, (S.classCutoff c (h.realHomeomorph s)).toReal •
        (W s * y (s * g₀, h.classPoint c)) ∂haar := by sorry

lemma adelicToFin_adelicEquiv_mem_besselU (h : S.Fits V l kw Y η) {u : New.G E ε}
    (hu : u ∈ Y.unipotent) : S.adelicToFin (h.adelicEquiv u) ∈ besselU := by sorry

lemma exists_eq_unipotent_mul_inclX (h : S.Fits V l kw Y η) [S.IsAdmissible]
    {k : Gf E 𝔰.BesselIndex} (hk : k ∈ Y.besselFin) (hk_level : k ∈ S.stdPrincipalLevel) :
    ∃ u ∈ Y.unipotent, ∃ a ∈ S.sourceLevel,
      h.besselChar u = 1 ∧ ((1, k) : New.G E ε) = u * Y.inclX (1, a) := by sorry

lemma sourceFn_mul_of_mem_stdPrincipalLevel [WeilData E] (h : S.Fits V l kw Y η) [S.IsAdmissible]
    (hj_genericConst : WeilData.j * Y.genericConst = -(S.M * S.deltaE : E)⁻¹)
    (t : (WeylIndex 𝔰.κ kw → ℂ) →ₗ[ℂ] ℂ)
    (ψ : levelSpace (algFormRep kw 0) S.sourceLevel) (r : Y.besselGroup) {k : Y.besselFin}
    (hk : (k : Gf E 𝔰.BesselIndex) ∈ S.stdPrincipalLevel) :
    Y.sourceFn t (algFormRep kw 0 η ψ.1) (r * Y.besselProdEquiv (1, k)) =
      Y.sourceFn t (algFormRep kw 0 η ψ.1) r := by sorry

lemma exists_ratBessel_mul_mem_coset (h : S.Fits V l kw Y η) [S.IsAdmissible] (r : Y.besselGroup) :
    ∃ γ ∈ Y.ratBessel, ∃ c : S.Classes,
      (h.classPoint c)⁻¹ * (γ * r : New.G E ε).snd ∈ S.stdPrincipalLevel := by sorry

lemma eq_and_exists_classUnipotent_of_mem_coset (h : S.Fits V l kw Y η) [S.IsAdmissible]
    {c d : S.Classes} {g γ : New.G E ε} (hg : (h.classPoint d)⁻¹ * g.2 ∈ S.stdPrincipalLevel)
    (hγ : γ ∈ Y.ratBessel) (hγg : (h.classPoint c)⁻¹ * (γ * g).2 ∈ S.stdPrincipalLevel) :
    c = d ∧ ∃ u : S.classUnipotent c, (h.ratEquiv u : New.G E ε) = γ := by sorry

variable [WeilData E]

open scoped Classical in

def classWeight (h : S.Fits V l kw Y η) (c : S.Classes) (r : Y.besselGroup) : ENNReal :=
  if (h.classPoint c)⁻¹ * (r : New.G E ε).2 ∈ S.stdPrincipalLevel then
    S.classCutoff c (h.realHomeomorph (r : New.G E ε).1)
  else
    0

@[fun_prop]
lemma measurable_classWeight (h : S.Fits V l kw Y η) [S.IsAdmissible] (c : S.Classes) :
    Measurable (h.classWeight c) := by sorry

lemma isCutoff_sum_classWeight (h : S.Fits V l kw Y η) [S.IsAdmissible] :
    IsCutoff (count : Measure (Y.ratBessel.subgroupOf Y.besselGroup))
      fun r : Y.besselGroup ↦ ∑ c : S.Classes, h.classWeight c r := by sorry

theorem exists_integral_besselMeasure_eq_sum (h : S.Fits V l kw Y η) [S.IsAdmissible] :
    ∃ volJ' : ℝ, volJ' ≠ 0 ∧ ∀ {F : Y.besselGroup → ℂ}, Measurable F →
      (Y.ratBessel.subgroupOf Y.besselGroup).FixesLeft F →
      (∀ (r : Y.besselGroup) (k : Y.besselFin), (k : Gf E 𝔰.BesselIndex) ∈ S.stdPrincipalLevel →
        F (r * Y.besselProdEquiv (1, k)) = F r) →
      Integrable F Y.besselMeasure →
        (∀ c : S.Classes, Integrable (fun s : Y.besselReal ↦
          (S.classCutoff c (h.realHomeomorph s)).toReal • F (h.classSection c s)) haar) ∧
        ∫ r : Y.besselGroup, F r ∂Y.besselMeasure =
          volJ' * ∑ c : S.Classes, ∫ s : Y.besselReal,
            (S.classCutoff c (h.realHomeomorph s)).toReal • F (h.classSection c s) ∂haar := by sorry

omit [WeilData E] in

lemma sourceFormCoords_apply (h : S.Fits V l kw Y η)
    (ψ : levelSpace (algFormRep kw 0) S.sourceLevel) (c : S.Classes) (i : S.BesselCoord) :
    h.sourceFormCoords ψ (c, i) =
      h.weylBesselEquiv ((ψ : AlgForm (E := E) 𝔰.κ kw 0).val c.out) i := by sorry

theorem exists_integral_poincareSeries_eq_period (h : S.Fits V l kw Y η) [S.IsAdmissible]
    (hj_genericConst : WeilData.j * Y.genericConst = -(S.M * S.deltaE : E)⁻¹) :
    ∃ (g₀ : GInf E ε) (t : (WeylIndex 𝔰.κ kw → ℂ) →ₗ[ℂ] ℂ),
      ∀ (ψ : levelSpace (algFormRep kw 0) S.sourceLevel) {y : New.G E ε → ℂ},
        V.IsForm (star (typeKernel l ε)) y → HasLevel y S.stdPrincipalLevel.toSubgroup →
        ∫ x : New.G E ε, (y * h.poincareSeries (h.sourceFormCoords ψ)) x ∂V.Γ.quotMeasure =
          ∫ r : Y.besselGroup, Y.sourceFn t (algFormRep kw 0 η ψ.1) r *
            y (r.1 * (g₀, 1)) ∂Y.besselMeasure := by sorry

end New.Filling.Fits

end Fits

namespace New.Data

variable {P : Parameters} (D : Data P)

theorem exists_poincareAt_eq_poincareMap_comp :
    ∃ (g : GInf D.E (D.signsY 0)) (t : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ),
      D.poincareAt g t = D.filling_fits.poincareMap ∘ₗ D.sourceFormCoords.toLinearMap := by sorry

def besselPoint : GInf D.E (D.signsY 0) := D.exists_poincareAt_eq_poincareMap_comp.choose

def besselForm : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ :=
  D.exists_poincareAt_eq_poincareMap_comp.choose_spec.choose

def poincare : D.SourceForm →ₗ[ℂ] D.principalForms (D.spaceY 0) :=
  D.poincareAt D.besselPoint D.besselForm

theorem poincare_eq_poincareMap_comp :
    D.poincare = D.filling_fits.poincareMap ∘ₗ D.sourceFormCoords.toLinearMap := by sorry

end New.Data

end
