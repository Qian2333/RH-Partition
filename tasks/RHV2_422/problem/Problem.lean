import Lib.General.Combinatorics
import Lib.General.LinearAlgebra.IdempotentRadical
import Lib.Shimura.HeckeTower.Model
import Lib.Shimura.Transfer.MarkedPairs

open Function NumberField Matrix Polynomial Set MulAction Pointwise Multiplicative

noncomputable section

namespace New.Variety

section Orbits

variable {Γ X : Type*} [Group Γ] [MulAction Γ X]

lemma orbit_mk_smul (z : Γ) (p : X) : (⟦z • p⟧ : orbitRel.Quotient Γ X) = ⟦p⟧ := by sorry

lemma card_block_inter_orbit {π : X → Set X} (h_block : ∀ p q : X, p ∈ π q ↔ π p = π q)
    (h_smul : ∀ (z : Γ) (p : X), π (z • p) = z • π p) {p : X} (hp : stabilizer Γ p = ⊥) :
    Nat.card {s ∈ π p | (⟦s⟧ : orbitRel.Quotient Γ X) = ⟦p⟧} = Nat.card (stabilizer Γ (π p)) := by sorry

lemma mem_image_block_iff {π : X → Set X} (h_block : ∀ p q : X, p ∈ π q ↔ π p = π q)
    (h_smul : ∀ (z : Γ) (p : X), π (z • p) = z • π p) (s : X) (a : orbitRel.Quotient Γ X) :
    a ∈ Quotient.mk (orbitRel Γ X) '' π s ↔ π a.out ∈ orbit Γ (π s) := by sorry

lemma finsum_orbits_eq_zero_of_free_of_blocks {F : orbitRel.Quotient Γ X → ℂ} (π : X → Set X)
    (h_self : ∀ p : X, p ∈ π p) (h_equivariant : ∀ (z : Γ) {p q : X}, p ∈ π q → π (z • p) = z • π q)
    (h_free : ∀ s : X, F ⟦s⟧ ≠ 0 → stabilizer Γ s = ⊥)
    (h_finite : ∀ s : X, F ⟦s⟧ ≠ 0 → (π s ∩ {p : X | F ⟦p⟧ ≠ 0}).Finite)
    (h_sum : ∀ s : X, F ⟦s⟧ ≠ 0 → ∑ᶠ p ∈ π s, F ⟦p⟧ = 0) :
    ∑ᶠ c : orbitRel.Quotient Γ X, F c = 0 := by sorry

lemma finsum_orbits_eq_zero_of_blocks {F : orbitRel.Quotient Γ X → ℂ} (π : X → Set X)
    (h_self : ∀ p : X, p ∈ π p) (h_equivariant : ∀ (z : Γ) {p q : X}, p ∈ π q → π (z • p) = z • π q)
    (h_cancel : ∀ s : X, F ⟦s⟧ ≠ 0 → stabilizer Γ s = ⊥ ∧
      (π s ∩ {p : X | F ⟦p⟧ ≠ 0}).Finite ∧ ∑ᶠ p ∈ π s, F ⟦p⟧ = 0) :
    ∑ᶠ c : orbitRel.Quotient Γ X, F c = 0 := by sorry

end Orbits

section Cosets

variable {M X : Type*} [Group M] {L : Subgroup M} {r : M → X} {F : X → ℂ}

lemma finsum_mem_range_eq_zero_of_translate (hr : ∀ m m' : M, r m = r m' ↔ m⁻¹ * m' ∈ L)
    {a : M} {c : ℂ} (hc : c ≠ 1) (h_translate : ∀ m : M, F (r (a * m)) = c * F (r m)) :
    ∑ᶠ p ∈ range r, F p = 0 := by sorry

lemma finite_range_inter_support [TopologicalSpace M] [IsTopologicalGroup M]
    (hL : IsOpen (L : Set M)) (hr : ∀ m m' : M, r m = r m' ↔ m⁻¹ * m' ∈ L) {C : Set M}
    (hC : IsCompact C) (h_supp : ∀ m : M, F (r m) ≠ 0 → ∃ m' ∈ C, r m' = r m) :
    (range r ∩ {p : X | F p ≠ 0}).Finite := by sorry

end Cosets

section Splitting

variable {F n : Type*} [Field F] [Fintype n] [DecidableEq n]

lemma exists_idempotent_mod (P : F[X]) :
    ∃ p : F[X], P ∣ p * p - p ∧
      (P.Separable → ¬Irreducible P → ¬IsUnit P → ¬IsCoprime P (1 - p) ∧ ¬IsCoprime P p) := by sorry

def splittingPoly (P : F[X]) : F[X] := (exists_idempotent_mod P).choose

def splittingIdempotent (g : GL n F) : Matrix n n F := aeval g.val (splittingPoly g.val.charpoly)

lemma isIdempotentElem_splittingIdempotent (g : GL n F) :
    IsIdempotentElem (splittingIdempotent g) := by sorry

lemma splittingIdempotent_ne_zero_and_ne_one [Nonempty n] {g : GL n F}
    (h_sep : g.val.charpoly.Separable) (h_red : ¬Irreducible g.val.charpoly) :
    splittingIdempotent g ≠ 0 ∧ splittingIdempotent g ≠ 1 := by sorry

lemma aeval_units_conj (b g : GL n F) (p : F[X]) :
    aeval (b⁻¹ * g * b).val p = b⁻¹.val * aeval g.val p * b.val := by sorry

lemma splittingIdempotent_conj (b g : GL n F) :
    splittingIdempotent (b⁻¹ * g * b) = b⁻¹.val * splittingIdempotent g * b.val := by sorry

def splittingRadical (g : GL n F) : Multiplicative (Matrix n n F) →* GL n F :=
  radicalHom (isIdempotentElem_splittingIdempotent g)

lemma mem_range_splittingRadical_conj {b g a : GL n F} (ha : a ∈ (splittingRadical g).range) :
    b⁻¹ * a * b ∈ (splittingRadical (b⁻¹ * g * b)).range := by sorry

lemma splittingRadical_aeval_conj {g a : GL n F} (ha : a ∈ (splittingRadical g).range) :
    splittingRadical g (ofAdd (aeval (a⁻¹ * g * a).val (splittingPoly g.val.charpoly))) = a := by sorry

lemma exists_splittingRadical_conj {g j : GL n F} (hj : j ∈ (splittingRadical g).range) :
    ∃ D : Multiplicative (Matrix n n F),
      (splittingRadical g D)⁻¹ * g * splittingRadical g D = j * g := by sorry

lemma range_splittingRadical_conj_self {g b : GL n F} (hb : b ∈ (splittingRadical g).range) :
    (splittingRadical (b⁻¹ * g * b)).range = (splittingRadical g).range := by sorry

end Splitting

lemma IsCuspidalType.exists_mem_range_splittingRadical {F : Type*} {n : Type} [Field F]
    [Fintype n] [DecidableEq n] [Nonempty n] {J : Subgroup (GL n F)} {χ : J →* ℂ}
    (hχ : IsCuspidalType J χ) {g : GL n F} (h_sep : g.1.charpoly.Separable)
    (h_red : ¬Irreducible g.1.charpoly) :
    ∃ j : J, j.1 ∈ (splittingRadical g).range ∧ χ j ≠ 1 := by sorry

section Blocks

variable {E n : Type} [Field E] [CMBase E] [Fintype n] [DecidableEq n] {K : Subgroup (GL n (𝔸f E))}
  (w₀ : SplitFinPlace E)

variable (K) in

def markedTriple (x : GL n (𝔸f E)) (y : GL n E) (μ : n) : MarkedTriple K n := (↑x, y, μ)

lemma markedTriple_out (p : MarkedTriple K n) : markedTriple K p.1.out p.2.1 p.2.2 = p := by sorry

lemma markedTriple_eq_iff {x x' : GL n (𝔸f E)} {y y' : GL n E} {μ : n} :
    markedTriple K x y μ = markedTriple K x' y' μ ↔ x⁻¹ * x' ∈ K ∧ y = y' := by sorry

lemma smul_markedTriple (z : GL n E) (x : GL n (𝔸f E)) (y : GL n E) (μ : n) :
    z • markedTriple K x y μ = markedTriple K (toFinGL z * x) (z * y * z⁻¹) μ := by sorry

lemma invAutInFrame_mul (y : GL n E) (x k : GL n (𝔸f E)) :
    invAutInFrame y (x * k) = k⁻¹ * invAutInFrame y x * k := by sorry

lemma invAutInFrame_conj (z y : GL n E) (x : GL n (𝔸f E)) :
    invAutInFrame (z * y * z⁻¹) (toFinGL z * x) = invAutInFrame y x := by sorry

def localAut (y : GL n E) (x : GL n (𝔸f E)) : GL n (LocField w₀.1) :=
  dualComponent w₀ (invAutInFrame y x)

lemma localAut_mul (y : GL n E) (x k : GL n (𝔸f E)) :
    localAut w₀ y (x * k) = (dualComponent w₀ k)⁻¹ * localAut w₀ y x * dualComponent w₀ k := by sorry

lemma localAut_mul_conjAtSplit (y : GL n E) (x : GL n (𝔸f E)) (a : GL n (LocField w₀.1)) :
    localAut w₀ y (x * conjAtSplit w₀ a) = a⁻¹ * localAut w₀ y x * a := by sorry

lemma coe_dualComponent (a : GL n (𝔸f E)) :
    (dualComponent w₀ a).val = (a⁻¹.val.map (evalAt w₀.1))ᵀ := by sorry

lemma charpoly_localAut (y : GL n E) (x : GL n (𝔸f E)) :
    (localAut w₀ y x).val.charpoly =
      y.val.charpoly.map ((evalAt w₀.1).comp (algebraMap E (𝔸f E))) := by sorry

variable (K) in

def tripleBlock (x : GL n (𝔸f E)) (y : GL n E) (μ : n) : Set (MarkedTriple K n) :=
  range fun Y : Multiplicative (Matrix n n (LocField w₀.1)) ↦
    markedTriple K (x * conjAtSplit w₀ (splittingRadical (localAut w₀ y x) Y)) y μ

lemma mem_tripleBlock {x : GL n (𝔸f E)} {y : GL n E} {μ : n} {p : MarkedTriple K n} :
    p ∈ tripleBlock K w₀ x y μ ↔ ∃ a ∈ (splittingRadical (localAut w₀ y x)).range,
      markedTriple K (x * conjAtSplit w₀ a) y μ = p := by sorry

lemma tripleBlock_mul_of_mem (hK : K ≤ GU E n) (x : GL n (𝔸f E)) (y : GL n E) (μ : n)
    {k : GL n (𝔸f E)} (hk : k ∈ K) : tripleBlock K w₀ (x * k) y μ = tripleBlock K w₀ x y μ := by sorry

lemma tripleBlock_mul_conjAtSplit (x : GL n (𝔸f E)) (y : GL n E) (μ : n)
    {b : GL n (LocField w₀.1)} (hb : b ∈ (splittingRadical (localAut w₀ y x)).range) :
    tripleBlock K w₀ (x * conjAtSplit w₀ b) y μ = tripleBlock K w₀ x y μ := by sorry

lemma smul_tripleBlock (z : GL n E) (x : GL n (𝔸f E)) (y : GL n E) (μ : n) :
    z • tripleBlock K w₀ x y μ = tripleBlock K w₀ (toFinGL z * x) (z * y * z⁻¹) μ := by sorry

def blockOf (p : MarkedTriple K n) : Set (MarkedTriple K n) :=
  tripleBlock K w₀ p.1.out p.2.1 p.2.2

lemma blockOf_markedTriple (hK : K ≤ GU E n) (x : GL n (𝔸f E)) (y : GL n E) (μ : n) :
    blockOf w₀ (markedTriple K x y μ) = tripleBlock K w₀ x y μ := by sorry

lemma mem_blockOf_self (p : MarkedTriple K n) : p ∈ blockOf w₀ p := by sorry

lemma blockOf_smul (hK : K ≤ GU E n) (z : GL n E) {p q : MarkedTriple K n}
    (hp : p ∈ blockOf w₀ q) : blockOf w₀ (z • p) = z • blockOf w₀ q := by sorry

end Blocks

section Reducible

variable {E n : Type} [Field E] [CMBase E] [Fintype n] [DecidableEq n] {𝔑 : 𝓞 E}
  {f : heckeAlgebra n ℂ 𝔑} {w₀ : SplitFinPlace E} {ε : Prop} {u : E[X] → n → ℂ} {x : GL n (𝔸f E)}
  {y : GL n E} {μ : n}

lemma stabilizer_markedTriple (hN : IsNeat n 𝔑)
    (h_sign : IsSignedFrame x (eigenReflection ε y μ)) :
    stabilizer (GL n E) (markedTriple (levelGU n 𝔑) x y μ) = ⊥ := by sorry

lemma heckeCosetFn_conjAtSplit_mul {J : Subgroup (GL n (LocField w₀.1))} {χ : J →* ℂ}
    (hJ : f.val ∈ fixedToEigen (levelGU n 𝔑) (conjAtSplit w₀) J χ) (j : J) (t : GL n (𝔸f E)) :
    heckeCosetFn f (conjAtSplit w₀ j * t : GL n (𝔸f E)) = χ j⁻¹ * heckeCosetFn f t := by sorry

lemma dualComponent_mem_matrix {t : GL n (𝔸f E)} (ht : heckeCosetFn f t ≠ 0) :
    (dualComponent w₀ t).val ∈ (LocInt w₀.1 : Set (LocField w₀.1)).matrix := by sorry

lemma countTerm_mul_conjAtSplit (h_sign : IsSignedFrame x (eigenReflection ε y μ))
    (a : GL n (LocField w₀.1)) :
    countTerm ε f u ⟦markedTriple (levelGU n 𝔑) (x * conjAtSplit w₀ a) y μ⟧ =
      heckeCosetFn f (invAutInFrame y (x * conjAtSplit w₀ a)) * u y.val.charpoly μ := by sorry

lemma invAutInFrame_mul_conjAtSplit (h_mem : invAutInFrame y x ∈ GU E n)
    (a : GL n (LocField w₀.1)) :
    invAutInFrame y (x * conjAtSplit w₀ a) = conjAtSplit w₀ (a⁻¹ * localAut w₀ y x * a) *
      ((conjAtSplit w₀ (localAut w₀ y x))⁻¹ * invAutInFrame y x) := by sorry

variable (𝔑 w₀ x y μ) in

abbrev blockPoint (Y : Multiplicative (Matrix n n (LocField w₀.1))) :
    MarkedTriple (levelGU n 𝔑) n :=
  markedTriple (levelGU n 𝔑) (x * conjAtSplit w₀ (splittingRadical (localAut w₀ y x) Y)) y μ

lemma tripleBlock_eq_range_blockPoint :
    tripleBlock (levelGU n 𝔑) w₀ x y μ = range (blockPoint 𝔑 w₀ x y μ) := by sorry

lemma blockPoint_eq_iff (Y Y' : Multiplicative (Matrix n n (LocField w₀.1))) :
    blockPoint 𝔑 w₀ x y μ Y = blockPoint 𝔑 w₀ x y μ Y' ↔ Y⁻¹ * Y' ∈
      ((levelGU n 𝔑).comap (conjAtSplit w₀)).comap (splittingRadical (localAut w₀ y x)) := by sorry

lemma finite_tripleBlock_inter_support (h𝔑 : 𝔑 ≠ 0)
    (h_sign : IsSignedFrame x (eigenReflection ε y μ)) :
    (tripleBlock (levelGU n 𝔑) w₀ x y μ ∩
      {p : MarkedTriple (levelGU n 𝔑) n | countTerm ε f u ⟦p⟧ ≠ 0}).Finite := by sorry

lemma finsum_tripleBlock_eq_zero {J : Subgroup (GL n (LocField w₀.1))} {χ : J →* ℂ}
    (hJ : f.val ∈ fixedToEigen (levelGU n 𝔑) (conjAtSplit w₀) J χ)
    (h_sign : IsSignedFrame x (eigenReflection ε y μ)) (h_mem : invAutInFrame y x ∈ GU E n)
    {j : J} (hj : j.val ∈ (splittingRadical (localAut w₀ y x)).range) (hχ : χ j ≠ 1) :
    ∑ᶠ p ∈ tripleBlock (levelGU n 𝔑) w₀ x y μ, countTerm ε f u ⟦p⟧ = 0 := by sorry

lemma finsum_countTerm_eq_zero_of_reducible (hN : IsNeat n 𝔑) (h_regular : IsRegularHecke f)
    {J : Subgroup (GL n (LocField w₀.1))} {χ : J →* ℂ} (hχ : IsCuspidalType J χ)
    (hJ : f.val ∈ fixedToEigen (levelGU n 𝔑) (conjAtSplit w₀) J χ)
    (hu : ∀ P : E[X], Irreducible P → u P = 0) (ε : Prop) :
    ∑ᶠ c : orbitRel.Quotient (GL n E) (MarkedTriple (levelGU n 𝔑) n), countTerm ε f u c = 0 := by sorry

end Reducible

section Irreducible

variable {E n : Type} [Field E] [CMBase E] [Fintype n] [DecidableEq n] {𝔑 : 𝓞 E}

open Classical in

def reflectionSigns (ε : Prop) (μ : n) (v : InfinitePlace E) (i : n) : ℤˣ :=
  if v = v₀ ∧ ε ∧ i ≠ μ then -1 else 1

omit [Fintype n] in

lemma reflectionSigns_false (μ : n) : reflectionSigns (E := E) False μ = 1 := by sorry

lemma prod_reflectionSigns (hn : Odd (Fintype.card n)) (μ : n) :
    ∏ v : InfinitePlace E, ∏ i : n, reflectionSigns True μ v i = 1 := by sorry

lemma ite_eigenReflection_eq (ε : Prop) (y : GL n E) (μ : n) (v : InfinitePlace E) :
    (if v = v₀ then eigenReflection ε y μ else 1) =
      aeval (y.val.map (Φ v)) (Lagrange.interpolate Finset.univ (numberedRoots (Φ v) y.val.charpoly)
        fun i : n ↦ (reflectionSigns ε μ v i : ℂ)) := by sorry

lemma isSignedFrame_iff_hasSignType {x : GL n (𝔸f E)} {y : GL n E} {ν : ℚ}
    (h_irr : Irreducible y.val.charpoly) (hν : IsScalarFrame (invAutInFrame y x) ν) (ε : Prop)
    (μ : n) :
    IsSignedFrame x (eigenReflection ε y μ) ↔ HasSignType (reflectionSigns ε μ) ν y
      {m : Matrix n n (𝔸f E) | ∃ c : (Ô ℚ)ˣ, m = finAdeleIncl ℚ E c • 1} x := by sorry

abbrev markedTerm (f : heckeAlgebra n ℂ 𝔑) (w : E[X] → n → ℂ) :
    orbitRel.Quotient (GL n E) (MarkedTriple (levelGU n 𝔑) n) → ℂ :=
  countTerm True f w

abbrev definiteTerm (f : heckeAlgebra n ℂ 𝔑) (w : E[X] → n → ℂ) :
    orbitRel.Quotient (GL n E) (MarkedTriple (levelGU n 𝔑) n) → ℂ :=
  countTerm False f w

lemma finsum_markedTerm_eq_of_irreducible (hn : Odd (Fintype.card n)) (f : heckeAlgebra n ℂ 𝔑)
    {u : E[X] → n → ℂ} (hu : ∀ P : E[X], ¬Irreducible P → u P = 0) :
    ∑ᶠ c : orbitRel.Quotient (GL n E) (MarkedTriple (levelGU n 𝔑) n), markedTerm f u c =
      ∑ᶠ c : orbitRel.Quotient (GL n E) (MarkedTriple (levelGU n 𝔑) n), definiteTerm f u c := by sorry

end Irreducible

section Comparison

variable {E n : Type} [Field E] [CMBase E] [Fintype n] [DecidableEq n] {𝔑 : 𝓞 E}

lemma finsum_markedTerm_eq_finsum_definiteTerm (hN : IsNeat n 𝔑) (hn : Odd (Fintype.card n))
    {f : heckeAlgebra n ℂ 𝔑} (h_regular : IsRegularHecke f) {w₀ : SplitFinPlace E}
    {J : Subgroup (GL n (LocField w₀.1))} {χ : J →* ℂ} (hχ : IsCuspidalType J χ)
    (hJ : f.val ∈ fixedToEigen (levelGU n 𝔑) (conjAtSplit w₀) J χ) (w : E[X] → n → ℂ)
    (h_marked : (markedTerm f 1).support.Finite)
    (h_definite : (definiteTerm f 1).support.Finite) :
    ∑ᶠ c : orbitRel.Quotient (GL n E) (MarkedTriple (levelGU n 𝔑) n), markedTerm f w c =
      ∑ᶠ c : orbitRel.Quotient (GL n E) (MarkedTriple (levelGU n 𝔑) n), definiteTerm f w c := by sorry

lemma finsum_countTerm_marked_eq_definite (hN : IsNeat n 𝔑) (hn : Odd (Fintype.card n))
    {f : heckeAlgebra n ℂ 𝔑} (h_regular : IsRegularHecke f) {w₀ : SplitFinPlace E}
    {J : Subgroup (GL n (LocField w₀.1))} {χ : J →* ℂ} (hχ : IsCuspidalType J χ)
    (hJ : f.val ∈ fixedToEigen (levelGU n 𝔑) (conjAtSplit w₀) J χ) (w : E[X] → n → ℂ)
    (h_finite : ∀ ε : Prop, (countTerm ε f 1).support.Finite) :
    ∑ᶠ c : orbitRel.Quotient (GL n E) (MarkedTriple (levelGU n 𝔑) n), countTerm True f w c =
      ∑ᶠ c : orbitRel.Quotient (GL n E) (MarkedTriple (levelGU n 𝔑) n), countTerm False f w c := by sorry

end Comparison

end New.Variety

end
