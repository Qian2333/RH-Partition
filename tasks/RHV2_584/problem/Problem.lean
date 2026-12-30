import Lib.GaloisRep.BaseChange.PrimeDegreeTransfer
import Lib.LocalGL.Shintani.LiftingGreenCharacters

namespace New

open NumberField Representation Function ComplexConjugate FiniteField Module
  SemidirectProduct algebraMap

attribute [local instance low] Fintype.ofFinite

variable {E E' n : Type} [Field E] [CMType E] [Field E'] [Fintype n] [DecidableEq n]
  {w : FinPlace E}

open scoped Classical in

noncomputable def inflateConj (χ : GL n (ResField w) → ℂ) (g : GL n (LocField w)) : ℂ :=
  if h : g ∈ intGL n Valued.v.integer then conj (χ (reduceGL ⟨g, h⟩)) else 0

lemma exists_representation_heckeFun_inflateConj (hw : w.IsSplit) {κ : Weight E} :
    let π := ((stdSpace E n).formTranslation κ).comp (ofSplitPlace hw)
    let K := levelSpace π (localCongruence n w 0)
    ∀ W : Subrepresentation π, ∃ ρ : Representation ℂ (GL n (ResField w)) ↥(K ⊓ W.toSubmodule),
      ∀ (χ : GL n (ResField w) → ℂ) (v : ↥(K ⊓ W.toSubmodule)),
      let x := ρ.asAlgebraHom (groupAlgElem fun g : GL n (ResField w) ↦ conj (χ g)) v

      heckeFun π (localCongruence n w 0) (inflateConj χ) v = x ∧

      (HasLabel v.val.val hw χ ↔ x ≠ 0) := by sorry

lemma reduceGL_map_locMap [CMType E'] {u : FinPlace E'} {ι : E →+* E'} (he : u.comap ι = w)
    (ψ : ResField w →+* ResField u)
    (hψ : ∀ x : 𝓞 E, ψ (algebraMap (𝓞 E) (ResField w) x) = ↑(RingOfIntegers.mapRingHom ι x : 𝓞 E'))
    (g : GL n (IsDedekindDomain.HeightOneSpectrum.adicCompletion E w))
    (hg : (Matrix.GeneralLinearGroup.map (locMap ι he)) g ∈ intGL n Valued.v.integer) :
    reduceGL ⟨Matrix.GeneralLinearGroup.map (n := n) (locMap ι he) g, hg⟩ =
      (reduceGL ⟨g, (map_locMap_mem_intGL_iff he).mp hg⟩).map ψ := by sorry

variable [Algebra E E'] [CMTypeOver E E'] {u : FinPlace E'}
  {μ : (𝔸f E)ˣ →* ℂˣ} [hμ : IsStep E' μ]
  (hw : star w ≠ w) (hu : star u ≠ u)
  (h_unique : ∀ u' : FinPlace E', FinPlace.below E u' = w ↔ u' = u)
  (hμ_trivial : ∀ x : (LocField w)ˣ, μ (locIdele w x) = 1) [Algebra (ResField w) (ResField u)]
  (h_residue : ∀ x : 𝓞 E, ((x : ResField w) : ResField u) = (x : 𝓞 E'))
  (h_degree : finrank (ResField w) (ResField u) = finrank E E') {Ξ : Hall (ResField w)}

include h_unique hμ_trivial h_residue h_degree

omit h_unique hμ_trivial h_residue h_degree in

private lemma galActionGL_apply {k k' : Type} [Field k] [Field k'] [Algebra k k'] [Finite k]
    [Finite k'] (φ : Gal(k'/k)) (x : GL n k') :
    galActionGL k k' n φ x = Matrix.GeneralLinearGroup.map (φ : k' →+* k') x := by sorry

omit h_unique hμ_trivial h_residue h_degree in

lemma exists_mk_reduceGL_pow_eq_mk_reduceGL_twistedNorm {σ : Gal(E'/E)} (hσ_u : u.comap σ = u)
    {φ : Gal(ResField u/ResField w)}
    (hσ : ∀ x : 𝓞 E', φ (algebraMap (𝓞 E') (ResField u) x) = algebraMap (𝓞 E') (ResField u) (σ • x))
    (a : Gf E' n) (ha : a.atPlace u ∈ intGL n Valued.v.integer) (m : ℕ) :
    ∃ h_norm : (twistedNorm (galoisGf σ) m a).atPlace u ∈ intGL n Valued.v.integer,
      (⟨reduceGL ⟨a.atPlace u, ha⟩, φ⟩ : GalSemidirect (ResField w) (ResField u) n) ^ m =
        ⟨reduceGL ⟨(twistedNorm (galoisGf σ) m a).atPlace u, h_norm⟩, φ ^ m⟩ := by sorry

omit hμ_trivial h_residue h_degree in
include hμ in

private lemma exists_ne_one_and_frobeniusAlgEquivOfAlgebraic_apply_eq
    {φ : Gal(ResField u/ResField w)}
    (hφ : φ = frobeniusAlgEquivOfAlgebraic (ResField w) (ResField u)) (hφ_ne : φ ≠ 1) :
    ∃ σ : Gal(E'/E), σ ≠ 1 ∧ u.comap σ = u ∧ σ ∉ Ideal.inertia Gal(E'/E) u.asIdeal ∧
      ∀ x : 𝓞 E', φ (algebraMap (𝓞 E') (ResField u) x) =
        algebraMap (𝓞 E') (ResField u) (σ • x) := by sorry

lemma isLocalMatching_shintani {S : GalSemidirect (ResField w) (ResField u) n → ℂ}
    (hS : IsClassFunction S) (h_lf : DescendsTo S Ξ) :
    ∃ φ : Gal(ResField u/ResField w),
      IsLocalMatching μ {w} (ofSplitPlace hw) (ofSplitPlace hu) (localCongruence n w 0)
        (localCongruence n u 0) {()} (fun _ ↦ inflateConj Ξ.evalGL)
        fun _ ↦ inflateConj fun g : GL n (ResField u) ↦ S ⟨g, φ⟩ := by sorry

lemma exists_baseChange_hasLabel [HasPrimitiveRoot5040 E'] {κ : Weight E}
    {f : Gf E n → WeylIndex n κ.1 → ℂ} (hf : f ∈ (stdSpace E n).forms κ)
    (hΞ : IsChar (Ξ.evalGL (n := n))) {Ξ' : Hall (ResField u)} (h_shintani : Lift ℕ Ξ Ξ')
    (h_label : HasLabel f hw Ξ.evalGL) :
    ∃ f' ∈ (stdSpace E' n).forms κ.baseChange, ∃ P : FinPlace E' → Polynomial ℂ,
      IsEigenform f' P ∧ IsWeakBaseChange μ {w} f f' ∧ HasLabel f' hu Ξ'.evalGL := by sorry

end New
