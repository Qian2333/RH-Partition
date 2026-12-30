import Lib.Adelic.TraceFormula.FibreIntegral
import Lib.General.LinearAlgebra.Eigenvalues

open NumberField Polynomial Matrix Topology Filter Pointwise Multiplicative MeasureTheory

namespace New

section Levi

variable {n k : Type} [Fintype n] [DecidableEq n] [CommRing k] {ε : Matrix n n k} {O : Subring k}

variable (ε) in

def blockDiagonalGroup : Subgroup (GL n k) where
  carrier := {h : GL n k | Commute h.1 ε}
  one_mem' := Commute.one_left ε
  mul_mem' ha hb := Commute.mul_left ha hb
  inv_mem' ha := Commute.units_inv_left ha

lemma mem_blockDiagonalGroup {h : GL n k} : h ∈ blockDiagonalGroup ε ↔ h.1 * ε = ε * h.1 := by sorry

lemma mem_range_radicalHom (hε : IsIdempotentElem ε) {u : GL n k} :
    u ∈ (radicalHom hε).range ↔ u.1 - 1 ∈ upperBlocks ε := by sorry

lemma conj_mem_range_radicalHom (hε : IsIdempotentElem ε) {h u : GL n k}
    (hh : h ∈ blockDiagonalGroup ε) (hu : u ∈ (radicalHom hε).range) :
    h⁻¹ * u * h ∈ (radicalHom hε).range := by sorry

lemma diagonal_blocks_mul_radical (hε : IsIdempotentElem ε) {h u : GL n k}
    (hh : h ∈ blockDiagonalGroup ε) (hu : u ∈ (radicalHom hε).range) :
    ε * (h * u).1 * ε + (1 - ε) * (h * u).1 * (1 - ε) = h.1 := by sorry

lemma mem_intGL_of_mul_radical (hε : IsIdempotentElem ε) (hε_int : ε ∈ O.matrix) {h u : GL n k}
    (hh : h ∈ blockDiagonalGroup ε) (hu : u ∈ (radicalHom hε).range)
    (h_int : h * u ∈ intGL n O) : h ∈ intGL n O := by sorry

def iwasawaSet (hε : IsIdempotentElem ε) (O : Subring k) : Set (GL n k) :=
  (intGL n O : Set (GL n k)) * ((radicalHom hε).range : Set (GL n k))

lemma mul_radical_mem_iwasawaSet_iff (hε : IsIdempotentElem ε) {g m : GL n k}
    (hm : m ∈ (radicalHom hε).range) : g * m ∈ iwasawaSet hε O ↔ g ∈ iwasawaSet hε O := by sorry

lemma mul_mem_iwasawaSet_iff (hε : IsIdempotentElem ε) (hε_int : ε ∈ O.matrix) {g h : GL n k}
    (hg : g ∈ iwasawaSet hε O) (hh : h ∈ blockDiagonalGroup ε) :
    g * h ∈ iwasawaSet hε O ↔ h ∈ intGL n O := by sorry

lemma semiconjBy_radicalHom_sub (hε : IsIdempotentElem ε) {e : Matrix n n k}
    (h_range : ε * e = e) (h_fix : e * ε = ε) :
    SemiconjBy (radicalHom hε (ofAdd (ε - e))).1 ε e := by sorry

lemma radicalHom_sub_eq (hε : IsIdempotentElem ε) {u : GL n k} (hu : u ∈ (radicalHom hε).range)
    {e : Matrix n n k} (he : SemiconjBy u.1 ε e) : radicalHom hε (ofAdd (ε - e)) = u := by sorry

end Levi

section ColumnSpace

variable {n k : Type} [Fintype n] [DecidableEq n] [CommRing k] {a b : Matrix n n k}

def columnSpace (a : Matrix n n k) : Set (Matrix n n k) := Set.range fun M : Matrix n n k ↦ a * M

lemma columnSpace_eq_smul (g u : GL n k) (h_eq : a * u.1 = g.1 * b) :
    columnSpace a = g • columnSpace b := by sorry

lemma mul_eq_of_columnSpace_eq (ha : IsIdempotentElem a) (h_col : columnSpace b = columnSpace a) :
    a * b = b := by sorry

lemma columnSpace_coordProjector_map (T : Finset n) (σ : Equiv.Perm n) :
    columnSpace (coordProjector (k := k) (T.map σ.toEmbedding)) =
      permGL (R := k) σ • columnSpace (coordProjector T) := by sorry

end ColumnSpace

section Projector

variable {n F : Type} [Fintype n] [DecidableEq n] [Field F]

lemma isConj_mul_self_of_mem_range_radicalHom [CharZero F] {ε : Matrix n n F}
    (hε : IsIdempotentElem ε) {m : GL n F} (hm : m ∈ (radicalHom hε).range) : IsConj m (m * m) := by sorry

lemma columnSpace_diagonal {d : n → F} {T : Finset n} (hT : ∀ i : n, i ∈ T ↔ d i ≠ 0) :
    columnSpace (diagonal d) = columnSpace (coordProjector T) := by sorry

lemma exists_columnSpace_eq_smul_coordProjector {O : Subring F} (hO : IsValuationPair O)
    (e : Matrix n n F) {T : Finset n} (hT : T.card = e.rank) :
    ∃ a ∈ intGL n O, columnSpace e = a • columnSpace (coordProjector T) := by sorry

lemma rank_coordProjector (T : Finset n) : (coordProjector T : Matrix n n F).rank = T.card := by sorry

lemma exists_mem_iwasawaSet_semiconjBy {O : Subring F} (hO : IsValuationPair O) {e : Matrix n n F}
    (he : IsIdempotentElem e) {T : Finset n} (hT : T.card = e.rank) :
    ∃ g ∈ iwasawaSet (isIdempotentElem_coordProjector T) O,
      SemiconjBy g.1 (coordProjector T) e := by sorry

lemma exists_mul_mem_iwasawaSet {O : Subring F} (hO : IsValuationPair O) (T : Finset n)
    (g : GL n F) : ∃ h ∈ blockDiagonalGroup (coordProjector T),
      g * h ∈ iwasawaSet (isIdempotentElem_coordProjector T) O := by sorry

lemma trace_aeval_eq_sum_roots [IsAlgClosed F] (y : Matrix n n F) (p : F[X]) :
    (aeval y p).trace = (y.charpoly.roots.map p.eval).sum := by sorry

variable {A B u v : F[X]} {y : Matrix n n F}

lemma isIdempotentElem_aeval_of_charpoly_eq (huv : u * A + v * B = 1) (hy : y.charpoly = A * B) :
    IsIdempotentElem (aeval y (v * B)) := by sorry

lemma trace_aeval_eq_natDegree (huv : u * A + v * B = 1) (hy : y.charpoly = A * B) :
    (aeval y (v * B)).trace = A.natDegree := by sorry

lemma rank_aeval_eq_natDegree [CharZero F] (huv : u * A + v * B = 1) (hy : y.charpoly = A * B) :
    (aeval y (v * B)).rank = A.natDegree := by sorry

lemma exists_finset_card_eq_natDegree (hA : ¬IsUnit A) (hB : ¬IsUnit B) (hy : y.charpoly = A * B) :
    ∃ T : Finset n, T ≠ ∅ ∧ T ≠ Finset.univ ∧ T.card = A.natDegree := by sorry

end Projector

section Topology

variable {n F : Type} [Fintype n] [DecidableEq n]

lemma isClosed_setOf_charpoly_eq [CommRing F] [TopologicalSpace F] [IsTopologicalRing F] [T2Space F]
    (P : F[X]) : IsClosed {M : Matrix n n F | M.charpoly = P} := by sorry

variable [NormedField F]

open scoped Matrix.Norms.Operator in

lemma isOpenEmbedding_coe_generalLinearGroup [CompleteSpace F] :
    IsOpenEmbedding fun g : GL n F ↦ g.1 := by sorry

lemma eventually_exists_semiconjBy_of_isIdempotentElem [CompleteSpace F] {Y : Type} {l : Filter Y}
    {e : Y → Matrix n n F} {e₀ : Matrix n n F} (h_lim : Tendsto e l (𝓝 e₀))
    (h_idem₀ : IsIdempotentElem e₀) (h_idem : ∀ᶠ y : Y in l, IsIdempotentElem (e y))
    {O : Set (GL n F)} (hO : O ∈ 𝓝 (1 : GL n F)) :
    ∀ᶠ y : Y in l, ∃ g ∈ O, SemiconjBy g.1 e₀ (e y) := by sorry

end Topology

section Place

variable {E n : Type} [Field E] [NumberField E] [IsCMField E] [Fintype n] [DecidableEq n]
  {w : FinPlace E} (hw : w.IsSplit)

open New.TestFunction

noncomputable def atSplitContinuous : GL n (LocField w) →ₜ* Gf E n :=
  ⟨ofSplitPlace hw, continuous_ofSplitPlace hw⟩

lemma atSplitContinuous_apply (g : GL n (LocField w)) :
  atSplitContinuous hw g = ofSplitPlace hw g := by sorry

lemma ofSplitPlace_conj_eq_mul {y : Gf E n} {a b : GL n (LocField w)}
    (h_semiconj : SemiconjBy a (y.atPlace w * b) (y.atPlace w)) :
    (ofSplitPlace hw a)⁻¹ * y * ofSplitPlace hw a = y * ofSplitPlace hw b := by sorry

variable (n) in

def charpolyLocus (P : (LocField w)[X]) : Set (Gf E n) :=
  {y : Gf E n | (y.atPlace w : Matrix n n (LocField w)).charpoly = P}

lemma mem_charpolyLocus {P : (LocField w)[X]} {y : Gf E n} :
    y ∈ charpolyLocus n P ↔ (y.atPlace w : Matrix n n (LocField w)).charpoly = P := by sorry

variable (n) in

def blockLocus (P p : (LocField w)[X]) (ε : Matrix n n (LocField w)) : Set (Gf E n) :=
  {y ∈ charpolyLocus n P | aeval (y.atPlace w).1 p = ε}

lemma semiconjBy_aeval_atPlace_conj (g : GL n (LocField w)) (x : Gf E n) (p : (LocField w)[X]) :
    SemiconjBy g.1 (aeval (((ofSplitPlace hw g)⁻¹ * x * ofSplitPlace hw g).atPlace w).1 p)
      (aeval (x.atPlace w).1 p) := by sorry

lemma conj_mem_blockLocus_iff {P p : (LocField w)[X]} {ε : Matrix n n (LocField w)}
    {g : GL n (LocField w)} {x : Gf E n} :
    (ofSplitPlace hw g)⁻¹ * x * ofSplitPlace hw g ∈ blockLocus n P p ε ↔
      x ∈ charpolyLocus n P ∧ SemiconjBy g.1 ε (aeval (x.atPlace w).1 p) := by sorry

lemma continuous_aeval_atPlace (p : (LocField w)[X]) :
    Continuous fun y : Gf E n ↦ aeval (y.atPlace w).1 p := by sorry

variable {A B u v : (LocField w)[X]}

lemma isSlice_blockLocus (huv : u * A + v * B = 1) {T : Finset n} (hT : T.card = A.natDegree) :
    IsSlice (atSplitContinuous hw) (blockDiagonalGroup (coordProjector T)) (charpolyLocus n (A * B))
      (blockLocus n (A * B) (v * B) (coordProjector T)) := by sorry

lemma exists_testFunction_eq_indicator_of_isCompact {V : Set (GL n (LocField w))}
    (hV_open : IsOpen V) (hV_compact : IsCompact V) (φ : TestFunction (Gf E n)) :
    ∃ Ψ : TestFunction (GL n (LocField w) × Gf E n), ∀ (g : GL n (LocField w)) (y : Gf E n),
      Ψ.1 (g, y) = V.indicator 1 g * φ.1 (ofSplitPlace hw g * y * (ofSplitPlace hw g)⁻¹) := by sorry

lemma exists_testFunction_eq_indicator {ε : Matrix n n (LocField w)} (hε : IsIdempotentElem ε)
    (p : (LocField w)[X]) {φ : TestFunction (Gf E n)}
    (h_inv : ∀ k ∈ localIntGL n w, ∀ x : Gf E n,
      φ.1 (ofSplitPlace hw k * x * (ofSplitPlace hw k)⁻¹) = φ.1 x) :
    ∃ Ψ : TestFunction (GL n (LocField w) × Gf E n), ∀ y : Gf E n, aeval (y.atPlace w).1 p = ε →
      ∀ g : GL n (LocField w), Ψ.1 (g, y) = (iwasawaSet hε (LocInt w).toSubring).indicator
        (fun g : GL n (LocField w) ↦ φ.1 (ofSplitPlace hw g * y * (ofSplitPlace hw g)⁻¹)) g := by sorry

omit [IsCMField E] in

lemma integral_indicator_iwasawaSet_mul (T : Finset n)
    (ν : Measure (blockDiagonalGroup (coordProjector T : Matrix n n (LocField w))))
    [ν.IsMulLeftInvariant] (g : GL n (LocField w)) (c : ℂ) :
    ∫ h : blockDiagonalGroup (coordProjector T : Matrix n n (LocField w)),
        (iwasawaSet (isIdempotentElem_coordProjector T) (LocInt w).toSubring).indicator (fun _ ↦ c)
          (g * h) ∂ν =
      ν.real ((localIntGL n w).subgroupOf (blockDiagonalGroup (coordProjector T))) • c := by sorry

lemma isImage_blockLocus_smul {T : Finset n} {P p : (LocField w)[X]}
    (ν : Measure (blockDiagonalGroup (coordProjector T : Matrix n n (LocField w))))
    [ν.IsMulLeftInvariant] {φ : TestFunction (Gf E n)}
    {Ψ : TestFunction (GL n (LocField w) × Gf E n)}
    (hΨ : ∀ y : Gf E n, aeval (y.atPlace w).1 p = coordProjector T → ∀ g : GL n (LocField w),
      Ψ.1 (g, y) = (iwasawaSet (isIdempotentElem_coordProjector T) (LocInt w).toSubring).indicator
        (fun g : GL n (LocField w) ↦ φ.1 (ofSplitPlace hw g * y * (ofSplitPlace hw g)⁻¹)) g) :
    IsImage (atSplitContinuous hw) ν (blockLocus n P p (coordProjector T)) Ψ
      ((ν.real ((localIntGL n w).subgroupOf (blockDiagonalGroup (coordProjector T))) : ℂ) • φ) := by sorry

omit [IsCMField E] in

lemma measureReal_subgroupOf_localIntGL_ne_zero {H : Subgroup (GL n (LocField w))}
    (hH : IsClosed (H : Set (GL n (LocField w)))) (ν : Measure H) [ν.IsHaarMeasure] :
    ν.real ((localIntGL n w).subgroupOf H) ≠ 0 := by sorry

omit [IsCMField E] in

lemma map_mul_right_eq_self_of_mem_range_radicalHom (μ : Measure (GL n (LocField w)))
    [μ.IsHaarMeasure] [μ.InnerRegular]
    {ε : Matrix n n (LocField w)} (hε : IsIdempotentElem ε) {m : GL n (LocField w)}
    (hm : m ∈ (radicalHom hε).range) : μ.map (· * m) = μ := by sorry

lemma exists_conj_eq_mul_radicalHom {ε : Matrix n n (LocField w)} (hε : IsIdempotentElem ε)
    {p : (LocField w)[X]} {y : Gf E n} (hy : aeval (y.atPlace w).1 p = ε)
    (Z : Multiplicative (Matrix n n (LocField w))) :
    ∃ m ∈ (radicalHom hε).range,
      ofSplitPlace hw m * y * (ofSplitPlace hw m)⁻¹ = y * ofSplitPlace hw (radicalHom hε Z) := by sorry

lemma sum_indicator_iwasawaSet_mul_eq_zero {ε : Matrix n n (LocField w)} (hε : IsIdempotentElem ε)
    {ι : Type} [Fintype ι] {κ : ι → Multiplicative (Matrix n n (LocField w))} {φ : Gf E n → ℂ}
    (h_inv : ∀ k ∈ localIntGL n w, ∀ x : Gf E n,
      φ (ofSplitPlace hw k * x * (ofSplitPlace hw k)⁻¹) = φ x)
    (h_sum : ∀ x : Gf E n, ∑ i : ι, φ (x * ofSplitPlace hw (radicalHom hε (κ i))) = 0)
    {y : Gf E n} {m : ι → GL n (LocField w)} (hm : ∀ i : ι, m i ∈ (radicalHom hε).range)
    (h_conj : ∀ i : ι,
      ofSplitPlace hw (m i) * y * (ofSplitPlace hw (m i))⁻¹ = y * ofSplitPlace hw
        (radicalHom hε (κ i)))
    (g : GL n (LocField w)) :
    ∑ i : ι, (iwasawaSet hε (LocInt w).toSubring).indicator
      (fun g : GL n (LocField w) ↦ φ (ofSplitPlace hw g * y * (ofSplitPlace hw g)⁻¹)) (g * m i) =
        0 := by sorry

lemma integral_indicator_iwasawaSet_eq_zero (μ : Measure (GL n (LocField w))) [μ.IsHaarMeasure]
    [μ.InnerRegular] {ε : Matrix n n (LocField w)} (hε : IsIdempotentElem ε) {p : (LocField w)[X]}
    {ι : Type} [Fintype ι] [Nonempty ι] {κ : ι → Multiplicative (Matrix n n (LocField w))}
    {φ : Gf E n → ℂ}
    (h_inv : ∀ k ∈ localIntGL n w, ∀ x : Gf E n,
      φ (ofSplitPlace hw k * x * (ofSplitPlace hw k)⁻¹) = φ x)
    (h_sum : ∀ x : Gf E n, ∑ i : ι, φ (x * ofSplitPlace hw (radicalHom hε (κ i))) = 0)
    {y : Gf E n} (hy : aeval (y.atPlace w).1 p = ε)
    (h_int : Integrable ((iwasawaSet hε (LocInt w).toSubring).indicator
      fun g : GL n (LocField w) ↦ φ (ofSplitPlace hw g * y * (ofSplitPlace hw g)⁻¹)) μ) :
    ∫ g : GL n (LocField w), (iwasawaSet hε (LocInt w).toSubring).indicator
      (fun g : GL n (LocField w) ↦ φ (ofSplitPlace hw g * y * (ofSplitPlace hw g)⁻¹)) g ∂μ = 0 := by sorry

theorem eq_zero_of_coprime_factors (hAB : IsCoprime A B) (hA : ¬IsUnit A) (hB : ¬IsUnit B)
    (I : TestFunction (Gf E n) →ₗ[ℂ] ℂ)
    (h_conj : ∀ (g : Gf E n) (f : TestFunction (Gf E n)), I (translate (g, g) f) = I f)
    (h_supp : ∀ f : TestFunction (Gf E n),
      (∀ y : Gf E n, (y.atPlace w).1.charpoly = A * B → f.1 y = 0) → I f = 0)
    {φ : TestFunction (Gf E n)} (hφ : IsCuspidalAt hw φ) : I φ = 0 := by sorry

end Place

end New
