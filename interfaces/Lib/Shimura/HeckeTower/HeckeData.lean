import Lib.General.NumberTheory.ImaginaryQuadraticField
import Lib.Shimura.Uniformisation.AdelicFrames
import Lib.Weil.Unramified.HeckeGL

noncomputable section

section GroupRingOperators

open MonoidAlgebra Submodule QuotientGroup Representation

namespace New.Variety

variable {G : Type*} (k : Type*) [Group G] [CommRing k] (K : Subgroup G)

def spanOn (D : Set G) : Submodule k k[G] := span k (of k G '' D)

variable {k} {a b : k[G]} {W : Type*} [AddCommGroup W] [Module k W]

lemma asAlgebraHom_eq_sum_support (π : Representation k G W) :
    π.asAlgebraHom a = ∑ g ∈ a.coeff.support, a.coeff g • π g := by sorry

@[local simp]
def cosetFn (a : k[G]) : G ⧸ K →₀ k :=
  ((ofMulAction k G (G ⧸ K)).asAlgebraHom a (MonoidAlgebra.single ⟦1⟧ 1)).coeff

def fixedToEigen {H : Type*} [Group H] (ι : H →* G) (J : Subgroup H := K.comap ι)
    (χ : J →* k := 1) :
    Submodule k k[G] where
  carrier :=
    {a : k[G] |
      ∀ ⦃W : Type⦄ [AddCommGroup.{0} W] [Module k W] ⦃π : Representation k G W⦄ ⦃v : W⦄,
        v ∈ levelSpace π K →
        π.asAlgebraHom a v ∈ levelSpace (π.comp ι) J χ}
  add_mem' := by simp_all
  zero_mem' := by simp_all
  smul_mem' := by simp_all [smul_smul, mul_comm]

variable {K} {D D' D'' : Set G}

def Model.cosetSum (ψ : G ⧸ K → W) (a : k[G]) : W := (cosetFn K a).linearCombination k ψ

lemma single_one_mem_levelSpace :
    MonoidAlgebra.single (QuotientGroup.mk 1 : G ⧸ K) (1 : k) ∈
      levelSpace (ofMulAction k G (G ⧸ K)) K := by sorry

lemma spanOn.exists_mem_of_cosetFn_ne_zero (ha : a ∈ spanOn k D) {q : G ⧸ K} :
    cosetFn K a q ≠ 0 → ∃ d ∈ D, (d : G ⧸ K) = q := by sorry

lemma spanOn.mul (ha : a ∈ spanOn k D) (hb : b ∈ spanOn k D')
    (h_mul : ∀ g ∈ D, ∀ g' ∈ D', g * g' ∈ D'') :
    a * b ∈ spanOn k D'' := by sorry

end New.Variety

end GroupRingOperators

section HeckeData

open NumberField Cardinal Polynomial Module Matrix.GeneralLinearGroup Prod MulAction

variable (E : Type) [Field.{0} E] [NumberField E] [IsCMField E]
  {n : Type} [Fintype.{0} n] [DecidableEq n] {d d₀ : ℕ} [Fact (d % 4 = 3)]

def New.GaloisRep.IsSplitPrimeToDisc (u : FinPlace (QuadField d)) : Prop :=
  ∃ b : ℤ,
    let x : 𝓞 (QuadField d) := QuadField.betaK d - b
    x ∈ u.asIdeal ∧ IsCoprime x (star x)

lemma New.GaloisRep.IsSplitPrimeToDisc.isSplit_and_prime_q {w : FinPlace (QuadField d)}
    (h_split : IsSplitPrimeToDisc w) :
    w.IsSplit ∧
    w.q.Prime ∧
    ∀ u : FinPlace (QuadField d), u = w ∨ u = star w ↔ ↑w.q ∈ u.asIdeal := by sorry

lemma New.GaloisRep.IsSplitPrimeToDisc.isSplit {w : FinPlace (QuadField d)}
    (h_split : IsSplitPrimeToDisc w) : w.IsSplit := by sorry

lemma New.GaloisRep.IsSplitPrimeToDisc.prime_q {w : FinPlace (QuadField d)}
    (h_split : IsSplitPrimeToDisc w) : w.q.Prime := by sorry

lemma New.GaloisRep.IsSplitPrimeToDisc.q_mem_asIdeal_iff {w : FinPlace (QuadField d)}
    (h_split : IsSplitPrimeToDisc w) (u : FinPlace (QuadField d)) :
    ↑w.q ∈ u.asIdeal ↔ u = w ∨ u = star w := by sorry

class New.HasQuadSubfield (d : outParam ℕ) (E : semiOutParam Type)
    [semiOutParam (Field E)] extends Fact (d % 4 = 3), Algebra (QuadField d) E

namespace New.Variety

abbrev SplitFinPlace : Type := {w : FinPlace E // w.IsSplit}

variable {E : Type} [Field.{0} E] [CMBase E] {n : Type} [Fintype.{0} n] [DecidableEq n]
  [HasQuadSubfield d₀ E] (t : E →+* ℂ) {ν : ℕ} (α : Fin ν → 𝓞 E) (P : E[X]) (μ : ℂ) (k : Type*)
  [CommRing k] (𝔑 : 𝓞 E)

omit [DecidableEq n] in

lemma nonempty_embedding_complex : Nonempty (n ↪ ℂ) := by sorry

def numberedRoots (t : E →+* ℂ) (P : E[X]) : n ↪ ℂ :=
  have : Nonempty (n ↪ ℂ) := nonempty_embedding_complex
  Classical.epsilon fun r : n ↪ ℂ ↦ (P.map t).roots = Finset.univ.val.map r

omit [CMBase E] [DecidableEq n] in

lemma roots_map_eq_map_numberedRoots {t : E →+* ℂ} {P : E[X]}
    (h_exists : ∃ r : n ↪ ℂ, (P.map t).roots = Finset.univ.val.map r) :
    (P.map t).roots = Finset.univ.val.map (numberedRoots t P : n ↪ ℂ) := by sorry

open scoped Classical in

def eigenReflection (ε : Prop) (y : GL n E) (i : n) : Matrix n n ℂ :=
  aeval (y.val.map (Φ v₀))
    (if ε then
      Lagrange.interpolate Finset.univ (numberedRoots (Φ v₀) y.val.charpoly)
        fun j : n ↦ if j = i then 1 else -1
    else 1)

abbrev markedReflection (y : GL n E) (i : n) : Matrix n n ℂ :=
  eigenReflection True y i

lemma markedReflection_eq_aeval (y : GL n E) (i : n) :
    markedReflection y i = aeval (y.val.map (Φ v₀))
      (Lagrange.interpolate Finset.univ (numberedRoots (Φ v₀) y.val.charpoly)
        fun j : n ↦ if j = i then 1 else -1) := by sorry

open scoped Classical in

lemma eigenReflection_eq_ite (ε : Prop) (y : GL n E) (i : n) :
    eigenReflection ε y i = if ε then markedReflection y i else 1 := by sorry

section

variable {E : Type} [Field.{0} E] [NumberField E] (K : Subgroup (GL n (𝔸f E))) (y : GL n E)

def MarkedTriple (Z : Type := ℂ) : Type := (GL n (𝔸f E) ⧸ K) × GL n E × Z

instance {Z : Type} : MulAction (GL n E) (MarkedTriple K Z) :=
  @mulAction _ _ _ _ (.compHom _ toFinGL)
    (@mulAction _ _ _ _ (.compHom _ MulAut.conj) (.ofEndHom 1))

abbrev invAutInFrame (x : GL n (𝔸f E)) : GL n (𝔸f E) := x⁻¹ * toFinGL y⁻¹ * x

end

section

variable {E : Type} [Field.{0} E] [NumberField E] [IsCMField E] (v : SplitFinPlace E)

def conjAtSplit : GL n (LocField (v : FinPlace E)) →* GL n (𝔸f E) :=
  (invTransposeGL (n := n)).toMonoidHom.comp
    (MonoidHom.comp (N := Gf E n) (U 1).subtype (ofSplitPlace v.property))

def dualComponent : GL n (𝔸f E) →* GL n (LocField (v : FinPlace E)) :=
  (invTransposeGL (n := n)).symm.toMonoidHom.comp (Matrix.GeneralLinearGroup.map (evalAt v.val))

end

def IsCuspidalType {F : Type*} [Field F] (J : Subgroup (GL n F)) (χ : J →* ℂ) : Prop :=
  ∀ ε : Matrix n n F, IsIdempotentElem ε → ε ≠ 0 → ε ≠ 1 →
    ∃ (j : J) (Y : Matrix n n F), 1 + ε * Y * (1 - ε) = ((j : GL n F) : Matrix n n F) ∧ χ j ≠ 1

section

variable {E : Type} [Field.{0} E] [NumberField E] [IsCMField E] [HasQuadSubfield d₀ E]
  (v : SplitFinPlace E)

abbrev uniformizerNorm : (𝔸f (QuadField d₀))ˣ :=
  (locIdele v.val (uniformizer v.val)).map (adeleNorm (QuadField d₀) E)

abbrev centralScalar : (𝔸f (QuadField d₀))ˣ →* GL n (𝔸f E) :=
  (scalar n).comp
    (Units.map ((starRingEnd (𝔸f E)).comp (finAdeleIncl (QuadField d₀) E)).toMonoidHom)

end

def IsSafe (w : FinPlace E) : Prop :=
  GaloisRep.IsSplitPrimeToDisc (w.below (QuadField d₀)) ∧
  𝔑 ∉ w.asIdeal ∧
  ∀ v : FinPlace E, v.below (QuadField d₀) = star (w.below (QuadField d₀)) → 𝔑 ∉ v.asIdeal

abbrev SafePlace {E : Type} [Field.{0} E] [NumberField E] [IsCMField E] [HasQuadSubfield d₀ E]
    (𝔑 : 𝓞 E) : Type := {w : SplitFinPlace E // IsSafe 𝔑 w}

section

omit [CMBase E]

lemma IsSafe.isSplitPrimeToDisc_below {𝔑 : 𝓞 E} {w : FinPlace E} (h_safe : IsSafe 𝔑 w) :
    GaloisRep.IsSplitPrimeToDisc (w.below (QuadField d₀)) := by sorry

lemma IsSafe.level_notMem_asIdeal {𝔑 : 𝓞 E} {w : FinPlace E} (h_safe : IsSafe 𝔑 w) :
    𝔑 ∉ w.asIdeal := by sorry

lemma IsSafe.level_notMem_asIdeal_of_below_eq_star {𝔑 : 𝓞 E} {w : FinPlace E} (h_safe : IsSafe 𝔑 w)
    {v : FinPlace E} (hv : v.below (QuadField d₀) = star (w.below (QuadField d₀))) :
    𝔑 ∉ v.asIdeal := by sorry

end

def invHeckeIsogeny {E : Type} [Field.{0} E] [NumberField E] [IsCMField E] [HasQuadSubfield d₀ E]
    (v : SplitFinPlace E)
    (U : Submodule (ResField (v : FinPlace E)) (n → ResField (v : FinPlace E))) :
    GL n (𝔸f E) :=
  centralScalar (n := n) (uniformizerNorm v ^ finrank (ResField v.val) ↥U)⁻¹ *
    conjAtSplit v (transposeGL (basicCosetRep U))

variable (n)

section

variable {E : Type} [Field.{0} E] [NumberField E] [IsCMField E] (n : Type) [Fintype.{0} n]
  [DecidableEq n] [HasQuadSubfield d₀ E] (k : Type*) [CommRing k] (v : SplitFinPlace E) (𝔑 : 𝓞 E)

def levelGU : Subgroup (GL n (𝔸f E)) :=
  GU E n ⊓ congruenceGL (Ô E ∙ algebraMap (𝓞 E) (𝔸f E) 𝔑) id

def heckeSum (j : ℕ) : MonoidAlgebra k (GL n (𝔸f E)) :=
  ∑ U ∈ {U : Submodule (ResField v.val) (n → ResField v.val) | finrank (ResField v.val) U = j},
    MonoidAlgebra.of k (GL n (𝔸f E)) (invHeckeIsogeny v U)

def heckeAlgebra : Subalgebra k (MonoidAlgebra k (GL n (𝔸f E))) :=
  (spanOn k (GUPlus E n) ⊓
    fixedToEigen (levelGU n 𝔑) (MonoidHom.id (GL n (𝔸f E))) (levelGU n 𝔑)).toSubalgebra
    ⟨Submodule.subset_span ⟨1, by simp, rfl⟩, by simp [fixedToEigen]⟩ fun a b ha hb ↦

      ⟨spanOn.mul ha.1 hb.1 fun _ hg _ ↦ mul_mem hg, by simp_all [fixedToEigen, -mem_levelSpace]⟩

end

variable {n 𝔑}

lemma levelGU_le_GU {𝔑 : 𝓞 E} : levelGU n 𝔑 ≤ GU E n := by sorry

lemma heckeAlgebra.val_mem_spanOn {𝔑 : 𝓞 E} {k : Type*} [CommRing k] (f : heckeAlgebra n k 𝔑) :
    f.val ∈ spanOn k (GUPlus E n) := by sorry

lemma heckeAlgebra.val_mem_fixedToEigen {𝔑 : 𝓞 E} {k : Type*} [CommRing k]
    (f : heckeAlgebra n k 𝔑) :
    f.val ∈ fixedToEigen (levelGU n 𝔑) (MonoidHom.id (GL n (𝔸f E))) (levelGU n 𝔑) := by sorry

abbrev heckeCosetFn {E : Type} [Field.{0} E] [NumberField E] [IsCMField E] {𝔑 : 𝓞 E}
    (f : heckeAlgebra n ℂ 𝔑) : GL n (𝔸f E) ⧸ levelGU n 𝔑 →₀ ℂ := cosetFn (levelGU n 𝔑) f.val

open scoped Classical in

def countTerm (ε : Prop) {𝔑 : 𝓞 E} (f : heckeAlgebra n ℂ 𝔑) (ω : E[X] → n → ℂ)
    (c : orbitRel.Quotient (GL n E) (MarkedTriple (levelGU n 𝔑) n)) : ℂ :=
  let (q, y, μ) := c.out
  if IsSignedFrame q.out (eigenReflection ε y μ) then
    heckeCosetFn f (invAutInFrame y q.out) * ω y.val.charpoly μ
  else 0

def IsRegularHecke {E : Type} [Field.{0} E] [NumberField E] [IsCMField E] {𝔑 : 𝓞 E}
    (f : heckeAlgebra n ℂ 𝔑) : Prop :=
  ∀ ⦃y : GL n E⦄ ⦃x : GL n (𝔸f E)⦄,
    heckeCosetFn f (invAutInFrame y x) ≠ 0 → y.val.charpoly.Separable

open scoped Classical in

def IsLieRoot (r : ℂ) : Prop :=
  if InfinitePlace.mk t = v₀ then
    if t = Φ v₀ then r = μ else r ≠ star μ
  else
    t = Φ (InfinitePlace.mk t)

open scoped Classical in

def lieRoots (σ : E →+* ℂ) : Multiset ℂ[X] :=
  (P.map σ).roots.map fun r : ℂ ↦ (if IsLieRoot σ μ r then X else 1) * C r

def localTerm (j : n) : ℂ[X] :=
  let r : n ↪ ℂ := numberedRoots (Φ v₀) P
  (Lagrange.basis Finset.univ r j).comp (X * C (r j)) *
    ∏ i : Fin ν, ∏ σ : E →+* ℂ, ((lieRoots P (r j) σ).map fun x : ℂ[X] ↦ 1 - C (σ (α i)) * x).prod

end New.Variety

end HeckeData

section NeatLevel

open NumberField Fintype Matrix Multiset Ideal ComplexOrder AddMonoidHom Rat RingHom Module Algebra

namespace New.Variety

section

variable {E : Type} [Field.{0} E] [NumberField E] [IsCMField E]
  {n : Type} [Fintype.{0} n] [DecidableEq n] {x : GL n (𝔸f E)} {β : Matrix n n E} {𝔑 : 𝓞 E}

instance [h : HasPrimitiveRoot5040 E] : Nontrivial (InfinitePlace E) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.Shimura.HeckeTower.HeckeData.663341547._hygCtx._hyg.3", "inst._@.Lib.Shimura.HeckeTower.HeckeData.663341547._hygCtx._hyg.6", "inst._@.Lib.Shimura.HeckeTower.HeckeData.663341547._hygCtx._hyg.9", "h"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma exists_isScalarFrame_of_gram_eq (a : (𝔸f ℚ)ˣ)
    (h_gram : xᴴ * x.val = finAdeleIncl ℚ E a • 1) :
    ∃ c : ℚ, (c : ℝ) = finIdeleAbs a ∧ IsScalarFrame x c := by sorry

lemma mem_GU_of_gram_eq (a : (𝔸f ℚ)ˣ) (h_gram : xᴴ * x.val = finAdeleIncl ℚ E a • 1) :
    x ∈ GU E n := by sorry

lemma isScalarFrame_of_gram_eq (a : (𝔸f ℚ)ˣ) (h_gram : xᴴ * x.val = finAdeleIncl ℚ E a • 1)
    {c : ℚ} (hc : (c : ℝ) = finIdeleAbs a) :
    IsScalarFrame x c := by sorry

lemma mem_GUPlus_of_mem_levelGU (hx : x ∈ levelGU n 𝔑) : x ∈ GUPlus E n := by sorry

lemma IsFrameFor.isHermitian_map {f : E →+* ℂ} : IsFrameFor β x → (β.map f).IsHermitian := by sorry

end

variable {E : Type} [Field.{0} E] [Ψ : CMBase E] {n : Type} [Fintype.{0} n] [DecidableEq n]
  {x : GL n (𝔸f E)} {ℓ : Matrix n n ℂ} {y : GL n E} {β : Matrix n n E} {x' : GL n (𝔸f E)}
  {ℓ' : Matrix n n ℂ} {β' : Matrix n n E} {𝔑 : 𝓞 E} [Nonempty n] {c : ℚ} {ι : Type*} [Fintype ι]

omit [Nonempty n] in

lemma isSignedFrameFor_one (g : Gf E n) : IsSignedFrameFor g.val 1 1 := by sorry

lemma IsFrameFor.exists_intCast_eq (hx : x ∈ GUPlus E n) (h : IsFrameFor ((c : E) • 1) x) :
    ∃ z : ℤ, z = c := by sorry

lemma IsScalarFrame.eq_one_of_mem_levelGU (hx : x ∈ levelGU n 𝔑) (hframe : IsScalarFrame x⁻¹ c) :
    c = 1 := by sorry

lemma levelGU.isScalarFrame_inv_one (h : x ∈ levelGU n 𝔑) : IsScalarFrame x⁻¹ 1 := by sorry

lemma IsFrameFor.unique (w : InfinitePlace E) (h : IsFrameFor β x) (h' : IsFrameFor β' x)
    (hpos : (β.map (Φ w)).PosDef) (hpos' : (β'.map (Φ w)).PosDef) :
    β' = β := by sorry

lemma IsSignedFrameFor.conjTranspose_mul_mul_eq_smul (h : IsSignedFrameFor x ℓ β)
    (h' : IsSignedFrameFor x' ℓ' β') (h_frame : IsScalarFrame (x'⁻¹ * toFinGL y * x)⁻¹ c) :
    yᴴ * β' * y.val = (c : E) • β := by sorry

lemma IsSignedFrameFor.similitude_and_root_norm (h : IsSignedFrameFor x ℓ β)
    (h_frame : IsScalarFrame (x⁻¹ * toFinGL y * x)⁻¹ c) (hℓ : ratConj y ℓ = ℓ) :
    yᴴ * β * y.val = (c : E) • β ∧
    ∀ w : InfinitePlace E, ∀ r ∈ (y.val.charpoly.map (Φ w)).roots, r * star r = c := by sorry

variable {E : Type} [Field.{0} E] [NumberField E] {x : GL n (𝔸f E)} {y : GL n E} in
omit [Nonempty n] Ψ in

private lemma exists_eq_trace_sub_one_mem_of_mem_congruenceGL {I : Ideal (𝓞 E)} {J : Ideal (Ô E)}
    (h_cong : x⁻¹ * toFinGL y * x ∈
      congruenceGL (Submodule.map (Algebra.linearMap (Ô E) (𝔸f E)) J) id)
    (hJI : under (𝓞 E) J ≤ I) :
    ∃ t : 𝓞 E, (t : E) = (y.val - 1).trace ∧ t ∈ I := by sorry

omit [Nonempty n] in

private lemma norm_trace_sub_one_le_of_mul_star_eq_one (v : InfinitePlace E)
    (h_root : ∀ r ∈ (y.val.charpoly.map (Φ v)).roots, r * star r = 1) :
    ‖Φ v (y.val - 1).trace‖ ≤ 2 * card n := by sorry

section

variable {E : Type} [Field.{0} E] [NumberField E] [IsCMField E] {x : GL n (𝔸f E)} {y : GL n E}
  {β : Matrix n n E}

omit Ψ in

private lemma abs_norm_le_pow_finrank_of_forall_norm_le {E : Type} [Field.{0} E] [CMType E]
    {t : 𝓞 E} {B : ℝ} (h_le : ∀ v : InfinitePlace E, ‖Φ v (t : E)‖ ≤ B) :
    |(Algebra.norm ℤ t : ℝ)| ≤ B ^ finrank ℚ E := by sorry

omit [Nonempty n] Ψ in

private lemma trace_eq_card_of_mem_congruenceGL {E : Type} [Field.{0} E] [CMType E]
    {x : GL n (𝔸f E)} {y : GL n E} {I : Ideal (𝓞 E)} {J : Ideal (Ô E)}
    (h_cong : x⁻¹ * toFinGL y * x ∈
      congruenceGL (Submodule.map (Algebra.linearMap (Ô E) (𝔸f E)) J) id)
    (hJI : under (𝓞 E) J ≤ I) (h_large : (2 * card n) ^ finrank ℚ E < absNorm I)
    (h_conj_le : ∀ v : InfinitePlace E, ‖Φ v (y.val - 1).trace‖ ≤ 2 * card n) :
    y.val.trace = card n := by sorry

omit [Nonempty n] Ψ in

private lemma eq_one_of_conjTranspose_mul_mul_eq_of_trace_eq {E : Type} [Field.{0} E] [CMType E]
    {y : GL n E} {β : Matrix n n E} (w : InfinitePlace E)
    (h_pos : (β.map (Φ w)).PosDef) (h_form : y.valᴴ * β * y.val = β)
    (h_trace : y.val.trace = card n) :
    y = 1 := by sorry

end

lemma IsSignedFrameFor.eq_one_of_congr_large_norm (h : IsSignedFrameFor x ℓ β) {I : Ideal (𝓞 E)}
    (J : Ideal (Ô E)) (h_frame : IsScalarFrame (x⁻¹ * toFinGL y * x)⁻¹ 1)
    (h_cong : x⁻¹ * toFinGL y * x ∈
      congruenceGL (Submodule.map (Algebra.linearMap (Ô E) (𝔸f E)) J) id)
    (hℓ : ratConj y ℓ = ℓ) (h_large : (2 * card n) ^ finrank ℚ E < absNorm I)
    (hJI : under (𝓞 E) J ≤ I) :
    y = 1 := by sorry

variable (n 𝔑) in

def IsNeat : Prop :=
  𝔑 ≠ 0 ∧
  ∀ {x : GL n (𝔸f E)} {ℓ : Matrix n n ℂ} {y : GL n E}, IsSignedFrame x ℓ →
    x⁻¹ * toFinGL y * x ∈ levelGU n 𝔑 → ratConj y ℓ = ℓ → y = 1

omit [Nonempty n] in
lemma IsNeat.ne_zero (h_neat : IsNeat n 𝔑) : 𝔑 ≠ 0 := by sorry

omit [Nonempty n] in

lemma IsNeat.eq_one_of_mem_levelGU (h_neat : IsNeat n 𝔑) {x : GL n (𝔸f E)}
    {ℓ : Matrix n n ℂ} {y : GL n E} (hx : IsSignedFrame x ℓ)
    (h_level : x⁻¹ * toFinGL y * x ∈ levelGU n 𝔑) (hℓ : ratConj y ℓ = ℓ) : y = 1 := by sorry

lemma eventually_isNeat :
    ∀ᶠ w : FinPlace E in Filter.cofinite, ∀ 𝔑 ≠ (0 : 𝓞 E), 𝔑 ∈ w.asIdeal → IsNeat n 𝔑 := by sorry

omit [Nonempty n] Ψ

lemma eq_one_of_reduceAt_eq_one {E : Type} [Field.{0} E] [CMType E] {w : ι → FinPlace E}
    [Nontrivial (InfinitePlace E)] (hw : w.Injective)
    (h_large : (2 * card n) ^ finrank ℚ E < ∏ i : ι, (w i).q)
    {γ : U (stdSpace E n).J} {g : Gf E n}
    (hk : g⁻¹ * (stdSpace E n).embFin γ * g ∈ stdLevel E n)
    (h_red : ∀ i : ι, stdLevel.reduceAt (w i) ⟨g⁻¹ * (stdSpace E n).embFin γ * g, hk⟩ = 1) :
    γ = 1 := by sorry

lemma classAut_eq_bot {E : Type} [Field.{0} E] [CMType E] {w : ι → FinPlace E}
    [Nontrivial (InfinitePlace E)] (hw : w.Injective)
    (h_large : (2 * card n) ^ finrank ℚ E < ∏ i : ι, (w i).q)
    {K : Subgroup (Gf E n)} (hK : K ≤ levelOf w ⊥) (g : Gf E n) :
    classAut (stdSpace E n).Γf K g = ⊥ := by sorry

end New.Variety

end NeatLevel

end
