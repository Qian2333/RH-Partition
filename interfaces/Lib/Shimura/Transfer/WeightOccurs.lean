import Lib.DiscreteSeries.Character.WeylCharacterFormula
import Lib.GLn.SchurModule.SchurNorm
import Lib.Shimura.TraceFormula.DefiniteTrace
import Lib.Shimura.TraceFormula.MarkedDefiniteSums
import Lib.Shimura.TraceFormula.TestFunction
import Lib.Shimura.Transfer.Lefschetz

open NumberField Matrix Polynomial Fintype Finset IsAlgClosed LinearMap Submodule New.QuadField Fin

lemma New.Variety.isNilpotent_of_trace_pow_succ_eq_zero {V : Type} [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] {f : Module.End ℂ V} (hf : ∀ k : ℕ, (f ^ (k + 1)).trace ℂ V = 0) :
    IsNilpotent f := by sorry

lemma New.Variety.rootCoeffEval_X_zero_of_odd {a : ℕ} [NeZero a] (ha : Odd a) {R : Type}
    [CommRing R] (r : Fin a → R) :
    rootCoeffEval (a := a) (univ.val.map r) (MvPolynomial.X 0) = -univ.prod r := by sorry

lemma New.Variety.prod_map_tauHecke_mem_spanOn {E : Type} [Field E] [NumberField E] [IsCMField E]
    {a d₀ : ℕ} [HasQuadSubfield d₀ E] {𝔑 : 𝓞 E} {w₁ : SplitFinPlace E} (hw₁ : 𝔑 ∈ w₁.val.asIdeal)
    (L : List (SafePlace 𝔑 × ℕ)) :
    (L.map tauHecke).prod.val ∈ spanOn ℂ (GU E (Fin a) ⊓ (dualComponent w₁).ker).carrier := by sorry

lemma New.Variety.asAlgebraHom_prod_map_tauHecke_apply {E : Type} [Field E] [NumberField E]
    [IsCMField E] {a d₀ : ℕ} [HasQuadSubfield d₀ E] {W : Type} [AddCommGroup W] [Module ℂ W]
    {𝔑 : 𝓞 E} {π : Representation ℂ (GL (Fin a) (𝔸f E)) W} {φ : W} {θ : SafePlace 𝔑 → ℕ → ℂ}
    (h_eig : ∀ (w : SafePlace 𝔑) (j : ℕ), π.asAlgebraHom (heckeSum (Fin a) ℂ w.val j) φ = θ w j • φ)
    (L : List (SafePlace 𝔑 × ℕ)) :
    π.asAlgebraHom (L.map tauHecke).prod.val φ = (L.map ↿θ).prod • φ := by sorry

lemma New.Variety.sum_basis_comp_mul_prod_rootCoeffEval_eq {E : Type} [Field E] [CMBase E] {a : ℕ}
    [NeZero a] (ha : Odd a) {q : (E →+* ℂ) → MvPolynomial (Fin a) ℤ} {l : Fin a → ℕ} {m : ℕ}
    (hq : q (Φ v₀) = genericSchur l) (hq_conj : q (star (Φ v₀)) = (-MvPolynomial.X 0) ^ m)
    (hq_other : ∀ v : InfinitePlace E, v ≠ v₀ → q (Φ v) = (-MvPolynomial.X 0) ^ m)
    {y : GL (Fin a) E} (hy : y.val.charpoly.Separable) :
    ∑ k : Fin a,
        (Lagrange.basis univ (numberedRoots (Φ v₀) y.val.charpoly) k).comp
            (X * C (numberedRoots (Φ v₀) y.val.charpoly k)) *
          ∏ σ : E →+* ℂ, rootCoeffEval
            (lieRoots y.val.charpoly (numberedRoots (Φ v₀) y.val.charpoly k) σ) (q σ) =
      C (∏ σ : E →+* ℂ, rootCoeffEval (y.val.charpoly.map σ).roots (q σ)) *
        ∑ k : Fin a, X ^ (m * (a - 1 + a * (Core.numInfPlaces E - 1)) + l k) := by sorry

lemma New.Variety.trace_definiteForms_rep_eq_zero_of_isNullHecke {E : Type} [Field E] [CMBase E]
    {a : ℕ} [NeZero a] (ha : Odd a) {W : Type} [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
    {ξ : Representation ℂ (GL (Fin a) E) W} {q : (E →+* ℂ) → MvPolynomial (Fin a) ℤ}
    {l : Fin a → ℕ} {m : ℕ}
    (h_char : ∀ y : GL (Fin a) E, y.val.charpoly.Separable →
      (ξ y⁻¹).trace ℂ W = ∏ σ : E →+* ℂ, rootCoeffEval (y.val.charpoly.map σ).roots (q σ))
    (hq : q (Φ v₀) = genericSchur l) (hq_conj : q (star (Φ v₀)) = (-MvPolynomial.X 0) ^ m)
    (hq_other : ∀ v : InfinitePlace E, v ≠ v₀ → q (Φ v) = (-MvPolynomial.X 0) ^ m)
    {𝔑 : 𝓞 E} (hN : IsNeat (Fin a) 𝔑)
    {f : heckeAlgebra (Fin a) ℂ 𝔑} (h_reg : IsRegularHecke f) {w₀ : SplitFinPlace E}
    {J : Subgroup (GL (Fin a) (LocField w₀.val))} {χ : J →* ℂ} (hχ : IsCuspidalType J χ)
    (h_type : f.val ∈ fixedToEigen (levelGU (Fin a) 𝔑) (conjAtSplit w₀) J χ) {j : Fin a}
    (h_null : IsNullHecke (∑ σ : E →+* ℂ, (q σ).totalDegree + 1)
      (m * (a - 1 + a * (Core.numInfPlaces E - 1)) + l j) f) :
    (definiteForms.rep 𝔑 ξ f).trace ℂ (definiteForms 𝔑 ξ) = 0 := by sorry

structure New.Variety.IsTestEigenform {E : Type} [Field E] [CMBase E] {a d₀ : ℕ}
    [HasQuadSubfield d₀ E] {W : Type} [AddCommGroup W] [Module ℂ W] (𝔑 : 𝓞 E)
    (ξ : Representation ℂ (GL (Fin a) E) W) (φ : GL (Fin a) (𝔸f E) → W)
    (θ : SafePlace 𝔑 → ℕ → ℂ) : Prop where

  mem_definiteForms : φ ∈ definiteForms 𝔑 ξ

  exists_isTestVector : ∃ (w₀ w₁ : SplitFinPlace E)
    (J : Subgroup (GL (Fin a) (LocField w₀.val))) (χ : J →* ℂ),
    IsTestVector 𝔑 (rightRegular ℂ (GL (Fin a) (𝔸f E)) W) φ w₀ w₁ χ

  heckeSum_apply (w : SafePlace 𝔑) (j : ℕ) :
    (rightRegular ℂ (GL (Fin a) (𝔸f E)) W).asAlgebraHom (heckeSum (Fin a) ℂ w.val j) φ =
      θ w j • φ

lemma New.Variety.occursInWeight_of_isTestEigenform {E : Type} [Field E] [CMBase E] {a d₀ : ℕ}
    [HasQuadSubfield d₀ E] [NeZero a] (ha : Odd a) {W : Type} [AddCommGroup W] [Module ℂ W]
    [Module.Finite ℂ W] {ξ : Representation ℂ (GL (Fin a) E) W}
    {q : (E →+* ℂ) → MvPolynomial (Fin a) ℤ} {l : Fin a → ℕ} {m : ℕ}
    (h_char : ∀ y : GL (Fin a) E, y.val.charpoly.Separable →
      (ξ y⁻¹).trace ℂ W = ∏ σ : E →+* ℂ, rootCoeffEval (y.val.charpoly.map σ).roots (q σ))
    (hq : q (Φ v₀) = genericSchur l) (hq_conj : q (star (Φ v₀)) = (-MvPolynomial.X 0) ^ m)
    (hq_other : ∀ v : InfinitePlace E, v ≠ v₀ → q (Φ v) = (-MvPolynomial.X 0) ^ m)
    {𝔑 : 𝓞 E} (hN : IsNeat (Fin a) 𝔑)
    {φ : GL (Fin a) (𝔸f E) → W} {θ : SafePlace 𝔑 → ℕ → ℂ} (h_form : IsTestEigenform 𝔑 ξ φ θ)
    (j : Fin a) :
    OccursInWeight a (∑ σ : E →+* ℂ, (q σ).totalDegree + 1) θ
      (m * (a - 1 + a * (Core.numInfPlaces E - 1)) + l j) := by sorry

lemma New.Variety.det_inv_rev_zpow {a : ℕ} {r : Fin a → ℂ} (h_ne : ∀ i : Fin a, r i ≠ 0)
    (w : Fin a → ℤ) :
    (of fun i j : Fin a ↦ (r i.rev)⁻¹ ^ w j).det =
      univ.prod r ^ (1 - a : ℤ) * (of fun i j : Fin a ↦ r i ^ (a - 1 - w j.rev)).det := by sorry

lemma New.Variety.rootCoeffEval_genericSchur_mul_det_zpow {a : ℕ} {r : Fin a → ℂ}
    (h_ne : ∀ i : Fin a, r i ≠ 0)
    {l : Fin a → ℕ} {m : ℕ} {k : Fin a → ℤ} (hl : ∀ j : Fin a, (l j : ℤ) = m + k j) :
    rootCoeffEval (univ.val.map r) (genericSchur l) * (of fun i j : Fin a ↦ r i ^ (j : ℤ)).det =
      univ.prod r ^ m * (of fun i j : Fin a ↦ r i ^ k j).det := by sorry

open scoped Classical in

lemma New.Variety.mul_trace_weylRep_eq_prod_rootCoeffEval {E : Type} [Field E] [CMType E] {a : ℕ}
    [NeZero a]
    (ha : Odd a) (κ : Weight E) (p : InfinitePlace E → Prop) {u : InfinitePlace E → Fin a → ℤ}
    (hu : ∀ (v : InfinitePlace E) (j : Fin a),
      u v j = κ.2 v + ↑(diagramWeight (rankAt fun _ : InfinitePlace E ↦ Fin a) κ.1 (v, j.rev) + j))
    {q : (E →+* ℂ) → MvPolynomial (Fin a) ℤ} {l : (E →+* ℂ) → Fin a → ℕ} {m : ℕ}
    (hl_pos : ∀ v : InfinitePlace E, p v → ∀ j : Fin a, (l (Φ v) j : ℤ) = m + (a - 1 - u v j.rev))
    (hq_pos : ∀ v : InfinitePlace E, p v → q (Φ v) = genericSchur (l (Φ v)))
    (hq_conj_pos : ∀ v : InfinitePlace E, p v → q (star (Φ v)) = (-.X 0) ^ m)
    (hl_neg : ∀ v : InfinitePlace E, ¬p v → ∀ j : Fin a, (l (star (Φ v)) j : ℤ) = m + u v j)
    (hq_neg : ∀ v : InfinitePlace E, ¬p v → q (Φ v) = (-.X 0) ^ m)
    (hq_conj_neg : ∀ v : InfinitePlace E, ¬p v → q (star (Φ v)) = genericSchur (l (star (Φ v))))
    {y : GL (Fin a) E} (hy : y.val.charpoly.Separable) :
    (∏ σ : E →+* ℂ, σ y.val.det) ^ m *
        (weylRep κ.1 κ.2 fun v : InfinitePlace E ↦
          if p v then y⁻¹.map (Φ v) else transposeGL (y.map (star (Φ v)))).trace =
      ∏ σ : E →+* ℂ, rootCoeffEval (y.val.charpoly.map σ).roots (q σ) := by sorry

lemma New.Variety.weylRep_of_scalar {E : Type} [Field E] [NumberField E] {a : ℕ} (κ : Weight E)
    {t : ℂ} (ht : t ≠ 0) {ε : InfinitePlace E → ℤ} {g : InfinitePlace E → GL (Fin a) ℂ}
    (hg : ∀ v : InfinitePlace E, (g v).val = t ^ ε v • 1) :
    weylRep κ.1 κ.2 g =
      t ^ (∑ v : InfinitePlace E, ε v * (a * κ.2 v + ∑ h ∈ Finset.range a, h * κ.1 v h)) • 1 := by sorry

open scoped Classical in

lemma New.Variety.pair_star_eq_univ {d₀ : ℕ} [Fact (d₀ % 4 = 3)] (s₀ : QuadField d₀ →+* ℂ) :
    ({star s₀, s₀} : Finset (QuadField d₀ →+* ℂ)) = univ := by sorry

private lemma New.Variety.eq_star_or_eq {d₀ : ℕ} [Fact (d₀ % 4 = 3)] (s s₀ : QuadField d₀ →+* ℂ) :
    s = star s₀ ∨ s = s₀ := by sorry

lemma New.Variety.conjugate_eq_iff_ne {d₀ : ℕ} [Fact (d₀ % 4 = 3)] (s s₀ : QuadField d₀ →+* ℂ) :
    ComplexEmbedding.conjugate s = s₀ ↔ s ≠ s₀ := by sorry

open scoped Classical in

lemma New.Variety.apply_eq_ite_comp_eq {E : Type} [Field E] {d₀ : ℕ} [Fact (d₀ % 4 = 3)]
    (i : QuadField d₀ →+* E) (s₀ : QuadField d₀ →+* ℂ) (σ : E →+* ℂ) (x : QuadField d₀) :
    σ (i x) = if σ.comp i = s₀ then s₀ x else star s₀ x := by sorry

open scoped Classical in

noncomputable def New.Variety.extendedEmbedding {E : Type} [Field E] [CMType E] {a : ℕ}
    (p : InfinitePlace E → Prop) : GL (Fin a) E →* InfinitePlace E → GL (Fin a) ℂ :=
  MonoidHom.mk' (fun z v ↦ if p v then z.map (Φ v) else transposeGL (z⁻¹.map (star (Φ v))))
    (by simp +contextual [funext_iff, apply_ite, Units.ext_iff])

noncomputable def New.Variety.twistedWeylMatrix {E : Type} [Field E] [CMType E] {a : ℕ}
    (κ : Weight E) (p : InfinitePlace E → Prop) (m : ℕ) :
    GL (Fin a) E →* Matrix (WeylIndex (Fin a) κ.1) (WeylIndex (Fin a) κ.1) ℂ where
  toFun z := (∏ σ : E →+* ℂ, σ z⁻¹.val.det) ^ m • weylRep κ.1 κ.2 (extendedEmbedding p z)
  map_one' := by simp
  map_mul' := by simp [prod_mul_distrib, smul_smul, mul_pow]

noncomputable def New.Variety.twistedWeylRep {E : Type} [Field E] [CMType E] {a : ℕ}
    (κ : Weight E) (p : InfinitePlace E → Prop) (m : ℕ) :
    Representation ℂ (GL (Fin a) E) (WeylIndex (Fin a) κ.1 → ℂ) :=
  toLinAlgEquiv'.toMonoidHom.comp (twistedWeylMatrix κ p m)

lemma New.Variety.weightRep_entryConj_eq_twistedWeylRep {E : Type} [Field E] [CMType E] {a : ℕ}
    (κ : Weight E) (p : InfinitePlace E → Prop) (m : ℕ) (y : U (1 : Matrix (Fin a) (Fin a) E)) :
    (stdSpace E (Fin a)).weightRep κ.1 κ.2 (entryConj y) = twistedWeylRep κ p m y.val := by sorry

lemma New.Variety.exists_twistedWeylRep_scalar {E : Type} [Field E] [CMType E] {a d₀ : ℕ}
    [Fact (d₀ % 4 = 3)] (i : QuadField d₀ →+* E) (s₀ : QuadField d₀ →+* ℂ) (κ : Weight E) (m : ℕ) :
    ∃ A : ℤ, ∀ x : (QuadField d₀)ˣ,
      twistedWeylRep κ (fun v : InfinitePlace E ↦ (Φ v).comp i = s₀) m
          (GeneralLinearGroup.scalar (Fin a) (star (x.map i))) =
        (star s₀ x ^ (-A) * s₀ x ^ (-(m * a * Core.numInfPlaces E : ℕ) : ℤ)) • 1 := by sorry

structure New.Variety.IsCoefficientSystem {E : Type} [Field E] [CMType E] {a d₀ : ℕ}
    [HasQuadSubfield d₀ E] (i : QuadField d₀ →+* E) (s₀ : QuadField d₀ →+* ℂ) (κ : Weight E)
    (ξ : Representation ℂ (GL (Fin a) E) (WeylIndex (Fin a) κ.1 → ℂ)) (μ N : ℕ)
    (A : (QuadField d₀ →+* ℂ) → ℤ) : Prop where

  exponent_self : A s₀ = μ

  weightRep_entryConj (y : U (1 : Matrix (Fin a) (Fin a) E)) :
    (stdSpace E (Fin a)).weightRep κ.1 κ.2 (entryConj y) = ξ y.val

  map_scalar (x : (QuadField d₀)ˣ) :
    ξ (GeneralLinearGroup.scalar (Fin a) (star (x.map i))) =
      (∏ s : QuadField d₀ →+* ℂ, s x ^ (-A s)) • 1

  jump_add_nonneg {σ : E →+* ℂ} (hσ : σ.comp i = s₀) {z : ℤ} (hz : z ∈ jumps κ a σ) : 0 ≤ z + μ

  occursInWeight {σ : E →+* ℂ} (hσ : σ.comp i = s₀) {z : ℤ} (hz : z ∈ jumps κ a σ)
    [Ψ : CMBase E] (hv₀ : Ψ.Φ v₀ = σ) (hΨ : ∀ v : InfinitePlace E, v ≠ v₀ → (Ψ.Φ v).comp i ≠ s₀)
    {𝔑 : 𝓞 E} (hN : IsNeat (Fin a) 𝔑) {φ : GL (Fin a) (𝔸f E) → WeylIndex (Fin a) κ.1 → ℂ}
    {θ : SafePlace 𝔑 → ℕ → ℂ} (h_form : IsTestEigenform 𝔑 ξ φ θ) :
    OccursInWeight a (N + 1) θ (z + μ).toNat

open scoped Classical in

private lemma New.Variety.trace_twistedWeylRep_inv {E : Type} [Field E] [CMType E] {a : ℕ}
    (κ : Weight E) (p : InfinitePlace E → Prop) (m : ℕ) (y : GL (Fin a) E) :
    (twistedWeylRep κ p m y⁻¹).trace ℂ (WeylIndex (Fin a) κ.1 → ℂ) =
      (∏ σ : E →+* ℂ, σ y.val.det) ^ m *
        (weylRep κ.1 κ.2 fun v : InfinitePlace E ↦
          if p v then y⁻¹.map (Φ v) else transposeGL (y.map (star (Φ v)))).trace := by sorry

lemma New.Variety.exists_isCoefficientSystem {E : Type} [Field E] [CMType E] {a d₀ : ℕ}
    [HasQuadSubfield d₀ E] (ha : Odd a) (i : QuadField d₀ →+* E) (s₀ : QuadField d₀ →+* ℂ)
    (κ : Weight E) :
    ∃ (ξ : Representation ℂ (GL (Fin a) E) (WeylIndex (Fin a) κ.1 → ℂ)) (μ N : ℕ)
      (A : (QuadField d₀ →+* ℂ) → ℤ), IsCoefficientSystem i s₀ κ ξ μ N A := by sorry

