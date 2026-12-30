import Lib.Weil.Periods.Equivariant
import New.Spanning.Unfolding.PoincareSeries

open MeasureTheory Measure Matrix ComplexConjugate NumberField

noncomputable section

namespace New

lemma dotProduct_prod_integral {T X : Type} [Fintype T] [DecidableEq T] [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] {I : T → Type} [∀ v : T, Fintype (I v)]
    {f : ∀ v : T, X → EuclideanSpace ℂ (I v)} (hf : ∀ v : T, Integrable (f v) μ)
    (a : (∀ v : T, I v) → ℂ) :
    a ⬝ᵥ (fun i : ∀ v : T, I v ↦ ∏ v : T, (∫ s : X, f v s ∂μ) (i v)) =
      ∫ q : T → X, a ⬝ᵥ (fun i : ∀ v : T, I v ↦ ∏ v : T, f v (q v) (i v))
        ∂Measure.pi fun _ : T ↦ μ := by sorry

def unitSignEquiv (n : Type) [Fintype n] [DecidableEq n] :
    USign (1 : n → ℤˣ) ≃ₜ* U (1 : Matrix n n ℂ) where
  __ := MulEquiv.subgroupCongr (congrArg U signMatrix_one)
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

lemma coe_unitSignEquiv {n : Type} [Fintype n] [DecidableEq n] (u : USign (1 : n → ℤˣ)) :
    (unitSignEquiv n u : GL n ℂ) = u := by sorry

namespace Filling.Fits

open RealPlace DiscreteSeries

variable {E : Type} {𝔰 : Shape} [Field E] [CMType E] {S : Filling E 𝔰}
  {ε : 𝔰.BesselIndex → ℤˣ} {l : InfinitePlace E → HCParam ε}
  {kw : InfinitePlace E → ℕ → ℕ} {V : Space E 𝔰.BesselIndex ε}
  {Y : Grading V S.N 𝔰.κ (2 * 𝔰.ϱ + 1)} {η : Gf E 𝔰.κ} [UnitarySignFrame 𝔰 ε]

def realCoords (h : S.Fits V l kw Y η) : GInf E ε →* InfinitePlace E → 𝔰.G₁ :=
  S.adelicToInf.comp (h.adelicEquiv.toMonoidHom.comp (MonoidHom.inl _ _))

lemma realCoords_mul_realHomeomorph (h : S.Fits V l kw Y η) (s y : GInf E ε) :
    h.realCoords s * h.realHomeomorph y = h.realHomeomorph (s * y) := by sorry

def realCoordsHomeomorph (h : S.Fits V l kw Y η) : GInf E ε ≃ₜ (InfinitePlace E → 𝔰.G₁) :=
  h.realHomeomorph.trans (Homeomorph.mulRight (h.realHomeomorph 1)⁻¹)

lemma coe_realCoordsHomeomorph (h : S.Fits V l kw Y η) :
    ⇑h.realCoordsHomeomorph = h.realCoords := by sorry

lemma isEmbedding_realCoords (h : S.Fits V l kw Y η) : Topology.IsEmbedding h.realCoords := by sorry

lemma adelicToInf_mem_besselU (h : S.Fits V l kw Y η) {g : New.G E ε} (hg : g ∈ Y.unipotent)
    (v : InfinitePlace E) :
    S.adelicToInf (h.adelicEquiv g) v ∈ besselU := by sorry

lemma mem_unipotent_of_snd_eq_one (h : S.Fits V l kw Y η) {g : New.G E ε} (h_fin : g.2 = 1)
    (h_inf : ∀ v : InfinitePlace E, S.adelicToInf (h.adelicEquiv g) v ∈ besselU) :
    g ∈ Y.unipotent := by sorry

lemma adelicToInf_mul_inv_inclX (h : S.Fits V l kw Y η) (s : GInf E ε)
    (a : New.G E (1 : 𝔰.κ → ℤˣ)) (v : InfinitePlace E) :
    S.adelicToInf (h.adelicEquiv ((s, 1) * (Y.inclX a)⁻¹)) v =
      h.realCoords s v * (embedH (unitSignEquiv 𝔰.κ (a.1 v)))⁻¹ := by sorry

def besselRealToPi (h : S.Fits V l kw Y η) :
    Y.besselReal →* InfinitePlace E → 𝔰.besselGraph :=
  .mk' (fun s v ↦ ⟨(h.realCoords s v, unitSignEquiv 𝔰.κ ((Y.leviPart ⟨(s.1, 1), s.2⟩).1 v)), by
      rw [Shape.mem_besselGraph_iff_mul_inv_mem, ← h.adelicToInf_mul_inv_inclX]
      exact h.adelicToInf_mem_besselU (Y.mul_inv_inclX_leviPart_mem ⟨(s.1, 1), s.2⟩) v⟩)
    fun s t ↦ by
      have h_levi : Y.leviPart ⟨((s * t).1, 1), (s * t).2⟩ =
          Y.leviPart ⟨(s.1, 1), s.2⟩ * Y.leviPart ⟨(t.1, 1), t.2⟩ := by
        rw [← map_mul]
        exact congrArg _ (Subtype.ext (by simp))
      ext v : 3
      · simp
      · simp only [h_levi]
        exact map_mul _ _ _

lemma besselRealToPi_apply_fst (h : S.Fits V l kw Y η) (s : Y.besselReal) (v : InfinitePlace E) :
    (h.besselRealToPi s v).val.fst = h.realCoords s v := by sorry

lemma besselRealToPi_apply_snd (h : S.Fits V l kw Y η) (s : Y.besselReal) (v : InfinitePlace E) :
    (h.besselRealToPi s v).val.snd =
      unitSignEquiv 𝔰.κ ((Y.leviPart ⟨(s.val, 1), s.property⟩).fst v) := by sorry

lemma continuous_besselRealToPi (h : S.Fits V l kw Y η) : Continuous h.besselRealToPi := by sorry

lemma besselRealToPi_surjective (h : S.Fits V l kw Y η) :
    Function.Surjective h.besselRealToPi := by sorry

def besselRealEquiv (h : S.Fits V l kw Y η) :
    Y.besselReal ≃ₜ* (InfinitePlace E → 𝔰.besselGraph) :=

  have h_emb : Topology.IsEmbedding h.besselRealToPi :=
    .of_comp h.continuous_besselRealToPi (g := fun q (v : InfinitePlace E) ↦ (q v).val.1)
      (by fun_prop) (h.isEmbedding_realCoords.comp .subtypeVal)
  { h_emb.toHomeomorphOfSurjective h.besselRealToPi_surjective with
    map_mul' := h.besselRealToPi.map_mul }

lemma exists_integral_pi_eq (h : S.Fits V l kw Y η) :
    ∃ c : ℝ, ∀ F : (InfinitePlace E → 𝔰.besselGraph) → ℂ,
      ∫ q : InfinitePlace E → 𝔰.besselGraph, F q
          ∂(Measure.pi fun _ : InfinitePlace E ↦ 𝔰.besselGraphMeasure) =
        c * ∫ s : Y.besselReal, F (h.besselRealToPi s) ∂haar := by sorry

def besselChar (h : S.Fits V l kw Y η) (r : New.G E ε) : ℂ :=
  stdAddChar E (toAdele (-(S.M * S.deltaE : E)⁻¹) * simpleRootSum (h.adelicEquiv r))

lemma besselChar_inl_inv (h : S.Fits V l kw Y η) (s : GInf E ε) :
    (h.besselChar (s, 1))⁻¹ = ∏ v : InfinitePlace E, wave (-simpleRootSum (h.realCoords s v)) := by sorry

lemma conj_typeKernel (h : S.Fits V l kw Y η) (g y : GInf E ε) :
    conj (typeKernel l ε (g⁻¹ * y)) = (∏ v : InfinitePlace E, ((l v).formalDegree : ℂ)) *
      ∏ v : InfinitePlace E, (l v).dsCoeffInFrame
        ((h.realHomeomorph g v)⁻¹ * h.realHomeomorph y v) := by sorry

lemma weylBesselEquiv_conjWeylRep (h : S.Fits V l kw Y η) (a : GInf E (1 : 𝔰.κ → ℤˣ))
    (ζ : WeylIndex 𝔰.κ kw → ℂ) :
    h.weylBesselEquiv (conjWeylRep kw 0 a ζ) = h.weylBesselEquiv ζ ᵥ*
      kroneckerPi fun v : InfinitePlace E ↦
        ((S.besselSystem v).rep (unitSignEquiv 𝔰.κ (a v))⁻¹).val := by sorry

lemma prod_formalDegree_ne_zero (h : S.Fits V l kw Y η) :
    ∏ v : InfinitePlace E, ((l v).formalDegree : ℂ) ≠ 0 := by sorry

lemma prod_besselIntegrand (h : S.Fits V l kw Y η) (g y : GInf E ε)
    (u : ∀ v : InfinitePlace E, EuclideanSpace ℂ (S.besselSystem v).Index) (s : Y.besselReal) :
    (fun i : S.BesselCoord ↦ ∏ v : InfinitePlace E,
      besselIntegrand (l v) (S.besselSystem v).rep (h.realHomeomorph g v) (u v)
        (h.realHomeomorph y v) (h.besselRealToPi s v) (i v)) =
      (∏ v : InfinitePlace E,
          (l v).dsCoeffInFrame ((h.realHomeomorph g v)⁻¹ * h.realHomeomorph (s * y) v)) •
        (h.besselChar (s.val, 1))⁻¹ • (kroneckerPi fun v : InfinitePlace E ↦ ((S.besselSystem v).rep
          (unitSignEquiv 𝔰.κ ((Y.leviPart ⟨(s.val, 1), s.property⟩).fst v))⁻¹).val) *ᵥ
          fun i : S.BesselCoord ↦ ∏ v : InfinitePlace E, u v (i v) := by sorry

theorem exists_besselFn_eq_integral (h : S.Fits V l kw Y η) :
    ∃ (g : GInf E ε) (t : (WeylIndex 𝔰.κ kw → ℂ) →ₗ[ℂ] ℂ),
      ∀ (y : GInf E ε) (ζ : WeylIndex 𝔰.κ kw → ℂ),
        h.weylBesselEquiv ζ ⬝ᵥ S.besselFn .full (h.realHomeomorph y) =
          ∫ s : Y.besselReal, conj (typeKernel l ε (g⁻¹ * s.val * y)) *
            ((h.besselChar (s.val, 1))⁻¹ *
              t (conjWeylRep kw 0 (Y.leviPart ⟨(s.val, 1), s.property⟩).fst ζ)) ∂haar := by sorry

end Filling.Fits

end New

end
