import New.UpperBound.Divisibility.MarkedPrimes
import New.UpperBound.ElementaryDivisors.ElementaryDivisorTheorem

noncomputable section TwistedHeckeType

namespace New.Columns

open Matrix Finset FrobeniusCycle Gf Data ComplexConjugate WithZero NumberField

section Lattices

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] {k : ℕ}

abbrev valuationRingAt (v : FinPlace E) : ValuationSubring E := (v.valuation E).valuationSubring

def localGL (v : FinPlace E) : GL n E →* GL n (LocField v) :=
  GeneralLinearGroup.map (algebraMap E (LocField v))

lemma localGL_mem_localIntGL_iff {v : FinPlace E} {x : GL n E} :
    localGL v x ∈ localIntGL n v ↔ x ∈ intGL n (valuationRingAt v).toSubring := by sorry

lemma atPlace_embFin (v : FinPlace E) (γ : U (stdSpace E n).J) :
    ((stdSpace E n).embFin γ).atPlace v = localGL v γ := by sorry

def latticeGL (q : n ≃ Fin k) (v : FinPlace E) : GL (Fin k) (valuationRingAt v) →* GL n E :=
  (GeneralLinearGroup.map (valuationRingAt v).subtype).comp (reindexGL q.symm).toMonoidHom

lemma latticeGL_apply (q : n ≃ Fin k) (v : FinPlace E) (g : GL (Fin k) (valuationRingAt v))
    (i j : n) : latticeGL q v g i j = g (q i) (q j) := by sorry

lemma localGL_mem_localIntGL_iff_mem_range (q : n ≃ Fin k) {v : FinPlace E} {x : GL n E} :
    localGL v x ∈ localIntGL n v ↔ x ∈ (latticeGL q v).range := by sorry

lemma localGL_latticeGL_mem_localIntGL (q : n ≃ Fin k) (v : FinPlace E)
    (g : GL (Fin k) (valuationRingAt v)) : localGL v (latticeGL q v g) ∈ localIntGL n v := by sorry

variable (E) in

def blockScaling (q : n ≃ Fin k) (p r : ℕ) [Fact p.Prime] : GL n E :=
  diagGL fun i : n ↦ if q i < r then Units.mk0 (p : E) NeZero.out else 1

variable {p r : ℕ} [Fact p.Prime] {l : FinPlace E}

lemma coe_blockScaling (q : n ≃ Fin k) :
    (blockScaling E q p r).val = diagonal fun i : n ↦ if q i < r then (p : E) else 1 := by sorry

lemma coe_blockScaling_inv (q : n ≃ Fin k) :
    (blockScaling E q p r)⁻¹.val = diagonal fun i : n ↦ if q i < r then (p : E)⁻¹ else 1 := by sorry

lemma blockScaling_mem_basicDoubleCoset (q : n ≃ Fin k) (hp : l.valuation E p = exp (-1))
    (hr : r < k) : localGL l (blockScaling E q p r) ∈ basicDoubleCoset n l r := by sorry

lemma mem_parahoric_twoBlock_iff {W : Type} [CommRing W] [IsLocalRing W] {β : GL (Fin k) W} :
    β ∈ parahoric W (twoBlock k r) ↔
      ∀ i j : Fin k, i < r → r ≤ j → β i j ∈ IsLocalRing.maximalIdeal W := by sorry

lemma conj_blockScaling_mem_localIntGL_iff (q : n ≃ Fin k) (hp : l.valuation E p = exp (-1))
    {β : GL (Fin k) (valuationRingAt l)} :
    localGL l ((blockScaling E q p r)⁻¹ * latticeGL q l β * blockScaling E q p r) ∈ localIntGL n l ↔
      β ∈ parahoric (valuationRingAt l) (twoBlock k r) := by sorry

lemma conj_mem_localIntGL_of_transposeGL_mem_parahoric (q : n ≃ Fin k)
    (hp : l.valuation E p = exp (-1)) {g g' : GL (Fin k) (valuationRingAt l)}
    (h_parahoric :
      transposeGL g * (transposeGL g')⁻¹ ∈ parahoric (valuationRingAt l) (twoBlock k r)) :
    localGL l (blockScaling E q p r * latticeGL q l (g⁻¹ * g') * (blockScaling E q p r)⁻¹) ∈
      localIntGL n l := by sorry

end Lattices

section Edges

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] {k : ℕ}

def edgeStep (q : n ≃ Fin k) (p r : ℕ) [Fact p.Prime] {l : FinPlace E} (g : Gf E n)
    (β : GL (Fin k) (valuationRingAt l)) : GL n (LocField l) :=
  (g.atPlace l)⁻¹ * localGL l (latticeGL q l β * blockScaling E q p r)

variable {p r : ℕ} [Fact p.Prime] {l : FinPlace E}

omit [Fact p.Prime] in
lemma natCast_mem_of_valuation_eq (hp : l.valuation E p = exp (-1)) : (p : 𝓞 E) ∈ l.asIdeal := by sorry

lemma edgeStep_mem_basicDoubleCoset (q : n ≃ Fin k) (hp : l.valuation E p = exp (-1)) (hr : r < k)
    {g : Gf E n} (hg : g.atPlace l ∈ localIntGL n l) (β : GL (Fin k) (valuationRingAt l)) :
    edgeStep q p r g β ∈ basicDoubleCoset n l r := by sorry

lemma edgeStep_inv_mul_mem_localIntGL_iff (q : n ≃ Fin k) (hp : l.valuation E p = exp (-1))
    (g : Gf E n) (β β' : GL (Fin k) (valuationRingAt l)) :
    (edgeStep q p r g β)⁻¹ * edgeStep q p r g β' ∈ localIntGL n l ↔
      β⁻¹ * β' ∈ parahoric (valuationRingAt l) (twoBlock k r) := by sorry

lemma exists_edgeStep_eq (q : n ≃ Fin k) (hl : l.IsSplit) (hp : l.valuation E p = exp (-1))
    (hr : r < k) {g : Gf E n} (hg : g ∈ integralAbove n p) {z : GL n (LocField l)}
    (hz : z ∈ basicDoubleCoset n l r) :
    ∃ β : GL (Fin k) (valuationRingAt l),
      (edgeStep q p r g β : GL n (LocField l) ⧸ localIntGL n l) = z := by sorry

abbrev ClassEdges (K : Subgroup (Gf E n)) (l : FinPlace E) (k r : ℕ) : Type :=
  StdClasses K × ParahoricCosets (valuationRingAt l) k r

variable (p k r) in

structure HeckeEdges (K : Subgroup (Gf E n)) (hl : l.IsSplit) where

  numbering : n ≃ Fin k

  rep : StdClasses K → Gf E n

  mk_rep : ∀ x : StdClasses K, DoubleCoset.mk stdRatPoints K (rep x) = x

  rep_mem_integralAbove : ∀ x : StdClasses K, rep x ∈ integralAbove n p

  origin : ClassEdges K l k r → StdClasses K

  rationalPart : ClassEdges K l k r → U (stdSpace E n).J

  levelPart : ClassEdges K l k r → K

  originBasisChange : ClassEdges K l k r → GL (Fin k) (valuationRingAt l)

  rep_mul_edgeStep_eq : ∀ (x : StdClasses K) (b : ParahoricCosets (valuationRingAt l) k r),
    rep x * ofSplitPlace hl (edgeStep numbering p r (rep x) b.out) =
      (stdSpace E n).embFin (rationalPart (x, b)) * rep (origin (x, b)) * levelPart (x, b)

  rationalPart_inv : ∀ (x : StdClasses K) (b : ParahoricCosets (valuationRingAt l) k r),
    (rationalPart (x, b)).val⁻¹ = latticeGL numbering l (originBasisChange (x, b)) *
      (blockScaling E numbering p r)⁻¹ * latticeGL numbering l b.out⁻¹

variable {K : Subgroup (Gf E n)} [IsLevel K] {hl : l.IsSplit}

lemma atPlace_mem_localIntGL_of_isLevel (u : K) (v : FinPlace E) :
    u.val.atPlace v ∈ localIntGL n v := by sorry

variable (r K hl) in

lemma nonempty_heckeEdges (q : n ≃ Fin k) (hpl : (p : 𝓞 E) ∈ l.asIdeal) :
    Nonempty (HeckeEdges k p r K hl) := by sorry

namespace HeckeEdges

variable (C : HeckeEdges k p r K hl)

omit [IsLevel K] in

lemma embFin_rationalPart (x : StdClasses K) (b : ParahoricCosets (valuationRingAt l) k r) :
    (stdSpace E n).embFin (C.rationalPart (x, b)) =
      C.rep x * ofSplitPlace hl (edgeStep C.numbering p r (C.rep x) b.out) *
        (C.levelPart (x, b)).val⁻¹ * (C.rep (C.origin (x, b)))⁻¹ := by sorry

omit [IsLevel K] in

lemma rationalPart_eq (x : StdClasses K) (b : ParahoricCosets (valuationRingAt l) k r) :
    (C.rationalPart (x, b)).val = latticeGL C.numbering l b.out * blockScaling E C.numbering p r *
      latticeGL C.numbering l (C.originBasisChange (x, b))⁻¹ := by sorry

lemma localGL_rationalPart_mem_localIntGL (e : ClassEdges K l k r) {v : FinPlace E}
    (hpv : (p : 𝓞 E) ∈ v.asIdeal) (hv : v ≠ l) (hv_star : star v ≠ l) :
    localGL v (C.rationalPart e) ∈ localIntGL n v := by sorry

lemma eq_of_origin_eq_of_mem_parahoric (hp : l.valuation E p = exp (-1)) (hK : maxCompactAt n l ≤ K)
    (h_free : ∀ g : Gf E n, classAut stdRatPoints K g = ⊥) (e e' : ClassEdges K l k r)
    (h_origin : C.origin e = C.origin e')
    (h_basisChange :
      transposeGL (C.originBasisChange e) * (transposeGL (C.originBasisChange e'))⁻¹ ∈
        parahoric (valuationRingAt l) (twoBlock k r)) : e = e' := by sorry

omit [IsLevel K] in

lemma heckeSplit_apply_rep [Fintype (ParahoricCosets (valuationRingAt l) k r)]
    (hp : l.valuation E p = exp (-1)) (hr : r < k) (hK : maxCompactAt n l ≤ K)
    {κ : InfinitePlace E → ℕ → ℕ} {c : InfinitePlace E → ℤ} {φ : AlgForm n κ c}
    (hφ : φ ∈ levelSpace (algFormRep κ c) K) (x : StdClasses K) :
    (heckeSplit (algFormRep κ c) hl r φ).val (C.rep x) =
      ∑ b : ParahoricCosets (valuationRingAt l) k r,
        (stdSpace E n).weightRep κ c (C.rationalPart (x, b)) (φ.val (C.rep (C.origin (x, b)))) := by sorry

end HeckeEdges

end Edges

section Variables

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] {k N p r : ℕ}
  [Fact p.Prime] {l : FinPlace E} {O : ValuationSubring ℂ}

lemma smul_transpose_map_eq_letterMatrix (T : FrobeniusCycle N (valuationRingAt l) O)
    (hTp : T.p = p) (q : n ≃ Fin k) (s : ZMod N) (φ : E →+* ℂ)
    (hι : ∀ x : valuationRingAt l, T.embedding s x = (if T.isEven s then φ else φ.comp conj) x)
    {γ : U (stdSpace E n).J} {g β : GL (Fin k) (valuationRingAt l)}
    (hγ : (γ : GL n E)⁻¹ = latticeGL q l g * (blockScaling E q p r)⁻¹ * latticeGL q l β) :
    (if T.isEven s then (p : ℂ) else 1) •
        ((γ : GL n E).val.map (φ.comp conj))ᵀ.submatrix q.symm q.symm =
      (T.letterMatrix s g * diagonal (fun i : Fin k ↦ (T.p : O) ^ T.deepIndicator r (i, s)) *
        T.letterMatrix s β).map O.subtype := by sorry

lemma kroneckerPi_symPowMatrix_eq_letterRep [NeZero N] (T : FrobeniusCycle N (valuationRingAt l) O)
    (hTp : T.p = p) (q : n ≃ Fin k) (a : ℕ) (φ : ZMod N → E →+* ℂ)
    (hι : ∀ (s : ZMod N) (x : valuationRingAt l),
      T.embedding s x = (if T.isEven s then φ s else (φ s).comp conj) x)
    {γ : U (stdSpace E n).J} {g β : GL (Fin k) (valuationRingAt l)}
    (hγ : (γ : GL n E)⁻¹ = latticeGL q l g * (blockScaling E q p r)⁻¹ * latticeGL q l β) :
    (kroneckerPi fun s : ZMod N ↦ symPowMatrix a ((if T.isEven s then (p : ℂ) else 1) •
        ((γ : GL n E).val.map ((φ s).comp conj))ᵀ.submatrix q.symm q.symm)) =
      (T.letterRep a g * T.depthPower k a r * T.letterRep a β).map O.subtype := by sorry

end Variables

lemma exists_schur_eq_symPowMatrix {P : Parameters} {D : Data P} (q : D.X 0 ≃ Fin D.k)
    {τ : D.Φ} {b : ℕ} (hb : (if τ ∈ D.aPlaces then D.a else 0) = b) :
    ∃ ψ : WeylIndex (D.X 0) (fun _ : Unit ↦ D.columnCount τ) ≃ Monomials (Fin D.k) b,
      ∀ (c : ℂ) (z : Matrix (D.X 0) (D.X 0) ℂ)
        (i j : WeylIndex (D.X 0) fun _ : Unit ↦ D.columnCount τ),
        c ^ b * schur (fun _ : Unit ↦ D.columnCount τ) (fun _ : Unit ↦ z) i j =
          symPowMatrix b (c • zᵀ.submatrix q.symm q.symm) (ψ j) (ψ i) := by sorry

lemma exists_weylIndex_equiv {P : Parameters} {D : Data P} {N : ℕ} [NeZero N] {Q : D.Φ → Prop}
    [DecidablePred Q] (q : D.X 0 ≃ Fin D.k) (t : ZMod N ≃ Subtype Q)
    (h_aPlace : ∀ s : ZMod N, (t s).val ∈ D.aPlaces) :
    ∃ J : WeylIndex (D.X 0) D.columnCount ≃
        Exponents N D.k D.a × WeylIndex (D.X 0) fun τ : {τ : D.Φ // ¬Q τ} ↦ D.columnCount τ,
      ∀ (c : ZMod N → ℂ) (z : D.Φ → Matrix (D.X 0) (D.X 0) ℂ)
        (i j : WeylIndex (D.X 0) D.columnCount),
        (∏ s : ZMod N, c s) ^ D.a * schur D.columnCount z i j =
          schur (fun τ : {τ : D.Φ // ¬Q τ} ↦ D.columnCount τ) (fun τ : {τ : D.Φ // ¬Q τ} ↦ z τ)
              (J i).2 (J j).2 *
            kroneckerPi
              (fun s : ZMod N ↦ symPowMatrix D.a (c s • (z (t s))ᵀ.submatrix q.symm q.symm))
              (J j).1 (J i).1 := by sorry

lemma exists_schur_eq_map {P : Parameters} {D : Data P} {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {S : D.Φ → Prop} [DecidablePred S] {γ : GL (D.X 0) D.E}
    (hγ : ∀ τ ∈ D.aPlaces, S τ →
      localGL (star (inducedPlace τ)) γ ∈ localIntGL (D.X 0) (star (inducedPlace τ))) :
    ∃ m : GL (WeylIndex (D.X 0) fun τ : Subtype S ↦ D.columnCount τ) embValRing,
      schur (fun τ : Subtype S ↦ D.columnCount τ)
          (fun τ : Subtype S ↦ γ.val.map ((Φ τ.val).comp conj)) =
        m.val.map embValRing.subtype := by sorry

section Columns

variable {P : Parameters} {D : Data P} {p : ℕ} [Fact p.Prime] [PadicPlace p]

omit [Fact p.Prime] [PadicPlace p] in

lemma weightRep_column_apply (γ : U (stdSpace D.E (D.X 0)).J)
    (v : WeylIndex (D.X 0) D.columnCount → ℂ) :
    (stdSpace D.E (D.X 0)).weightRep D.columnCount (D.lastEntry 0) γ v =
      schur D.columnCount (fun τ : D.Φ ↦ (γ : GL (D.X 0) D.E).val.map ((Φ τ).comp conj)) *ᵥ v := by sorry

def sourceFormOfValues {ρ : StdClasses (D.levelX 0) → Gf D.E (D.X 0)}
    (hρ : ∀ x : StdClasses (D.levelX 0),
      DoubleCoset.mk stdRatPoints (D.levelX 0) (ρ x) = x) :
    (StdClasses (D.levelX 0) → WeylIndex (D.X 0) D.columnCount → embValRing) →ₗ[embValRing]
      D.SourceForm :=
  (freeLevelEquiv _ _ 1 D.classAut_levelX_zero_eq_bot hρ).symm.toLinearMap.restrictScalars _ ∘ₗ
    ((Algebra.linearMap embValRing ℂ).compLeft _).compLeft _

lemma sourceFormOfValues_apply_rep {ρ : StdClasses (D.levelX 0) → Gf D.E (D.X 0)}
    (hρ : ∀ x : StdClasses (D.levelX 0),
      DoubleCoset.mk stdRatPoints (D.levelX 0) (ρ x) = x)
    (F : StdClasses (D.levelX 0) → WeylIndex (D.X 0) D.columnCount → embValRing)
    (x : StdClasses (D.levelX 0)) :
    (sourceFormOfValues hρ F).val.val (ρ x) = fun i : WeylIndex (D.X 0) D.columnCount ↦
      (F x i : ℂ) := by sorry

lemma range_sourceFormOfValues {ρ : StdClasses (D.levelX 0) → Gf D.E (D.X 0)}
    (hρ : ∀ x : StdClasses (D.levelX 0),
      DoubleCoset.mk stdRatPoints (D.levelX 0) (ρ x) = x)
    (hρ_int : ∀ x : StdClasses (D.levelX 0), ρ x ∈ integralAbove (D.X 0) p) :
    (sourceFormOfValues hρ).range = D.integralSourceForms := by sorry

end Columns

lemma isOntoUpToColength_scaledHeckeOperator_of_frobeniusCycle {P : Parameters} {p : ℕ} {D : Data P}
    [Fact p.Prime] [PadicPlace p]
    {Λ : Finset (FinPlace D.E)} {l : FinPlace D.E} {N : ℕ} {W : ValuationSubring D.E} {θ : ℝ}
    {Q : D.Φ → Prop} [NeZero N] (hΛ : D.IsMarked Λ) (hlΛ : l ∈ Λ)
    (hW : W = (l.valuation D.E).valuationSubring) (T : FrobeniusCycle N W embValRing)
    (hp_nonunit : ¬IsUnit (T.p : embValRing)) (hTp : T.p = p) (t : ZMod N ≃ Subtype Q)
    (hQ : ∀ σ : D.Φ, Q σ ↔ σ ∈ D.aPlaces ∧ (inducedPlace σ = l ∨ inducedPlace σ = star l))
    (hι : ∀ (i : ZMod N) (x : W),
      T.embedding i x = (if T.isEven i then Φ (t i).val else (Φ (t i)).comp conj) x)
    (h_exponent : heckeScalingExponent l = D.a * #{i : ZMod N | T.isEven i})
    (h_size : T.IsLargeDegree D.k D.a (D.ceilLogLifts p) θ) (j₀ : ℕ) :
    IsOntoUpToColength (T.p : embValRing) D.integralSourceForms j₀ (hΛ.scaledHeckeOperator ⟨l, hlΛ⟩)
      ((3 * T.divisorConstant D.k D.a (D.ceilLogLifts p) + θ * j₀) * Module.finrank ℂ
        D.SourceForm) := by sorry

end New.Columns

end TwistedHeckeType
