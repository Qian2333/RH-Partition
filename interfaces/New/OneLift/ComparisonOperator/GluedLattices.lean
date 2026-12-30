import New.OneLift.ComparisonOperator.OneExchange
import New.OneLift.TestedForms

noncomputable section

namespace New.Rows

section DividedSplitting

open Matrix NumberField Ideal Modulus Set Gf Sum LevelPlaces Quotient

section

variable {E r n N m a : Type} [Field E] [NumberField E] [IsCMField E] [Fintype r] [DecidableEq r]
  [Fintype n] [DecidableEq n] [Fintype N] [Fintype m] {S : LevelPlaces E}

abbrev _root_.New.LevelPlaces.chosenModulusSq (S : LevelPlaces E) : Modulus E :=
  S.levelModulus 2 false

lemma map_block_eq_blockGL [DecidableEq m] [DecidableEq N] {R : Type*} [CommRing R] (f : Ô E →+* R)
    (ε : N ⊕ m ≃ n) (k : stdLevel E N) (l : stdLevel E m) :
    ∃ h, stdLevel.map (S := R) n f ⟨U.block ε (k, l), h⟩ =
      reindexGL ε (blockGL (stdLevel.map N f k, stdLevel.map m f l)) := by sorry

lemma levelModulus_ideal_le : (S.levelModulus 2).ideal ≤ S.chosenModulusSq.ideal := by sorry

lemma places_levelModulus_false {c : ℕ} [NeZero c] :
    (S.levelModulus c false).places = range S.chosenPlace := by sorry

abbrev reduceToChosenModulusSq : (S.levelModulus 2).ResidueRing →+* S.chosenModulusSq.ResidueRing :=
  factor levelModulus_ideal_le

lemma liftMod_mem_supportedOn (B : GL n S.chosenModulusSq.ResidueRing) :
    ↑(liftMod B) ∈ supportedOn n (range S.chosenPlace) := by sorry

end

variable {E r n : Type} (N m a : Type) [Field E] [CMType E] [Fintype r] [DecidableEq r] [Fintype n]
  [Fintype N] [Fintype m] {S : LevelPlaces E} (O : DescentPair E r n)

lemma atPlace_twistPlace_eq_one [DecidableEq n]
    {k : Gf E n} (hk : k ∈ supportedOn n (range S.chosenPlace))
    (i : S.TwistIndex) : k.atPlace (S.twistPlace i) = 1 := by sorry

structure DividedSplitting (z : r ↪ m) extends ε : N ⊕ m ≃ n where

  fixedEmb : r ↪ N

  equiv_inl_fixedEmb (i : r) : ε (inl (fixedEmb i)) = O.incl i

  dividedEmb : a ↪ N

  hasColumnsBelow : HasColumnsBelow n N O.colsPlus ∧ HasColumnsBelow n m O.colsMinus

def _root_.New.DescentPair.genIdele : (𝔸f E)ˣ := (O.levelModulus 1 false).generator

abbrev _root_.New.DescentPair.genIntAdele : Ô E :=
  ⟨O.genIdele, (generator_spec (O.levelModulus 1 false)).1⟩

variable {N m a O} {z : r ↪ m}

lemma genIdele_apply_of_notMem {w : FinPlace E} (hw : w ∉ range O.chosenPlace) :
    O.genIdele.val w = 1 := by sorry

lemma reduction_levelModulus_eq_zero_iff {c : ℕ} {x : Ô E} :
    (O.levelModulus c false).reduction x = 0 ↔ O.genIdele⁻¹.val ^ c * x ∈ Ô E := by sorry

namespace DividedSplitting

abbrev genResidue (_ : DividedSplitting N m a O z) : O.chosenModulusSq.ResidueRing :=
  O.chosenModulusSq.reduction O.genIntAdele

lemma genResidue_smul_eq_inclMatrix_iff (V : DividedSplitting N m a O z) [DecidableEq n]
    {k c : Type} [DecidableEq k] (T : Matrix k c (O.levelModulus 2).ResidueRing) (u : c → k) :
    V.genResidue • T.map reduceToChosenModulusSq =
        V.genResidue • inclMatrix O.chosenModulusSq.ResidueRing u ↔
      ∀ i : O.ChosenIndex,
        T.map (levelResidueAt (inl i)) =
          inclMatrix (ResField ((O.chosenPlace ⊕ᵥ O.twistPlace) (inl i))) u := by sorry

end DividedSplitting

end DividedSplitting

section MemberKernels

variable {E r n m : Type} [Field E] [CMType E] [Fintype r] [DecidableEq r] [Fintype n] [Fintype m]
  [DecidableEq m] [WeilData E] (O : DescentPair E r n) (b : AutChar E)

def kernelVector (𝔪 : Modulus E) (Ψ : Matrix m r 𝔪.ResidueRing → ℂ)
    (κ : NumberField.InfinitePlace E → ℕ → ℕ) (g : G E O.signs) (h : Gf E m)
    (i : WeylIndex m κ) : ℂ :=
  star (modKernelStdSpace O.W O.charW b 𝔪 Ψ
    (fockLetters O.signs O.numbering (-1) (nablaBasis ℂ _ κ i))
    g h)

abbrev rowFixingLevel {c : Type} (S : LevelPlaces E) (w : Matrix c m S.chosenModulusSq.ResidueRing)
    (e : r ↪ m) : Subgroup (Gf E m) :=
  (S.levelModulus 2).levelOfSubgroup (rowStabilizer reduceToChosenModulusSq w e)

def kernelClassSum {c : Type} (w : Matrix c m O.chosenModulusSq.ResidueRing) (e : r ↪ m)
    (y : Gf E m → WeylIndex m O.colsPlus → ℂ) (g : G E O.signs) : ℂ :=
  stdClassSum (rowFixingLevel O.toLevelPlaces w e) fun h ↦
    modKernelStdSpace O.W O.charW b (O.levelModulus 2)
      (columnDatum (Modulus.charOfTamePart (O.levelModulus 2) O.tamePart) reduceToChosenModulusSq w
        e)
      (letterPoly O.signs O.numbering 1 O.colsPlus (y h)) g h

end MemberKernels

section GluedForms

open Matrix Sum Set Finset Gf Units Modulus

variable {E r n N m a : Type} [Field E] [CMType E] [Fintype r] [DecidableEq r] [Fintype n]
  [DecidableEq n] [Fintype N] [DecidableEq N] [Fintype m] [DecidableEq m] [Fintype a]
  {O : DescentPair E r n} {z : r ↪ m}

variable (O) in

structure DividedLattice where

  point : Gf E n

  mem_supportedOn : point ∈ supportedOn n (Set.range O.chosenPlace)

  mul_inv_mem (a b : n) : O.genIdele * point⁻¹.val.val a b ∈ Ô E

def DividedLattice.reducedInverse (L : DividedLattice O) :
    Matrix n n O.chosenModulusSq.ResidueRing :=
  of fun a b : n ↦ O.chosenModulusSq.reduction
    ⟨O.genIdele * L.point⁻¹.val.val a b, L.mul_inv_mem a b⟩

def DividedLattice.weilScalar [WeilData E] (L : DividedLattice O) : ℂ :=
  let δ : (𝔸 E)ˣ := detOn (Set.range O.chosenPlace) L.point.val
  (O.charW.spaceChar (Fintype.card r)).val δ / √(ideleAbs δ) ^ Fintype.card r

section

lemma DividedLattice.reduceAt_conj_eq_one (L : DividedLattice O) (j : stdLevel E n)
    (hj : O.chosenModulusSq.reductionGL j = 1) :
    ∃ h : L.point⁻¹ * j.val * L.point ∈ stdLevel E n, ∀ i : O.ChosenIndex,
      stdLevel.reduceAt (O.chosenPlace i) ⟨L.point⁻¹ * j.val * L.point, h⟩ = 1 := by sorry

lemma DividedLattice.exists_reducedInverse_eq (C G : Matrix n n (Ô E))
    (hCG : C * G = O.genIntAdele • 1) :
    ∃ L : DividedLattice O, L.reducedInverse = G.map O.chosenModulusSq.reduction := by sorry

def DividedSplitting.stackOverGenScalar (V : DividedSplitting N m a O z)
    (s : Matrix a N O.chosenModulusSq.ResidueRing) :
    Matrix (a ⊕ N) N O.chosenModulusSq.ResidueRing :=
  fromRows s (V.genResidue • 1 : Matrix N N O.chosenModulusSq.ResidueRing)

omit [DecidableEq m] [Fintype a] in

lemma rowFixingLevel_le_levelOf (V : DividedSplitting N m a O z)
    (s : Matrix a N O.chosenModulusSq.ResidueRing) :
    rowFixingLevel O.toLevelPlaces (V.stackOverGenScalar s) V.fixedEmb ≤
      levelOf O.chosenPlace ⊥ := by sorry

end

namespace DividedSplitting

def congruenceGroup (V : DividedSplitting N m a O z) :
    Subgroup (GL r O.chosenModulusSq.ResidueRing) :=
  MulAction.stabilizer (GL r O.chosenModulusSq.ResidueRing)
    (V.genResidue • 1 : Matrix r r O.chosenModulusSq.ResidueRing)

omit [DecidableEq n] [DecidableEq N] [DecidableEq m] [Fintype a] in

lemma mem_congruenceGroup_iff (V : DividedSplitting N m a O z)
    (A : GL r O.chosenModulusSq.ResidueRing) :
    A ∈ V.congruenceGroup ↔ V.genResidue • A.val = V.genResidue • 1 := by sorry

omit [DecidableEq N] [DecidableEq m] [Fintype a] in

lemma reduceAt_liftMod_congruenceGroup (V : DividedSplitting N m a O z) (Y : V.congruenceGroup)
    (i : O.ChosenIndex) :
    stdLevel.reduceAt (O.placeAt (inl i)) (liftMod Y.val) = 1 := by sorry

def IsBlockNormalised (V : DividedSplitting N m a O z)
    (s : Matrix a N O.chosenModulusSq.ResidueRing)
    (x : Matrix n r O.chosenModulusSq.ResidueRing) : Prop :=
  x.submatrix (V.ε ∘ inr) id = inclMatrix O.chosenModulusSq.ResidueRing z ∧
    V.stackOverGenScalar s * x.submatrix (V.ε ∘ inl) id =
      V.stackOverGenScalar s * inclMatrix O.chosenModulusSq.ResidueRing V.fixedEmb

structure IsGlued (V : DividedSplitting N m a O z)
    (s : Matrix a N O.chosenModulusSq.ResidueRing) (L : DividedLattice O) : Prop where

  existsUnique (x : Matrix n r O.chosenModulusSq.ResidueRing)
    (hx : L.reducedInverse * x = V.genResidue • inclMatrix O.chosenModulusSq.ResidueRing O.incl) :
    ∃! Y : V.congruenceGroup, V.IsBlockNormalised s
      (x * ((Y : GL r O.chosenModulusSq.ResidueRing) : Matrix r r O.chosenModulusSq.ResidueRing))

  mul_eq_of_isBlockNormalised (x : Matrix n r O.chosenModulusSq.ResidueRing) (Y : V.congruenceGroup)
    (hY : V.IsBlockNormalised s
      (x * ((Y : GL r O.chosenModulusSq.ResidueRing) : Matrix r r O.chosenModulusSq.ResidueRing))) :
    L.reducedInverse * x = V.genResidue • inclMatrix O.chosenModulusSq.ResidueRing O.incl

  exists_cols_eq_zero : ∃ K : GL N O.chosenModulusSq.ResidueRing, ∀ x : n,
    ∀ y : N, y ∉ univ.map V.dividedEmb →
    V.genResidue * (L.reducedInverse.submatrix id (V.ε ∘ inl) * K.val) x y = 0

open scoped Classical in

lemma IsGlued.indicator_eq_sum {V : DividedSplitting N m a O z}
    {s : Matrix a N O.chosenModulusSq.ResidueRing} {L : DividedLattice O} (hL : V.IsGlued s L)
    (x : Matrix n r O.chosenModulusSq.ResidueRing) (c : ℂ) :
    (if L.reducedInverse * x = V.genResidue • inclMatrix O.chosenModulusSq.ResidueRing O.incl then c
      else 0) =
      ∑ Y : V.congruenceGroup,
        if V.IsBlockNormalised s (x * ((Y : GL r O.chosenModulusSq.ResidueRing) :
          Matrix r r O.chosenModulusSq.ResidueRing))
        then c else 0 := by sorry

def productForm (V : DividedSplitting N m a O z) (L : DividedLattice O) (h : Gf E N × Gf E m)
    (y : WeylIndex N O.colsPlus → ℂ) :
    (WeylIndex m O.colsMinus → ℂ) →ₗ[ℂ] O.FormV :=
  classForm O (U.block V.ε h * L.point) ∘ₗ cartanProduct V.ε 1 y

omit [DecidableEq n] [DecidableEq N] [DecidableEq m] [Fintype a] in

lemma exists_congruenceGroup_inv_eq_one_sub (V : DividedSplitting N m a O z)
    {Y : Matrix r r O.chosenModulusSq.ResidueRing} (hY : V.genResidue • Y = 0) :
    ∃ A : V.congruenceGroup, A⁻¹.val.val = 1 - Y := by sorry

variable (O z) in

def glueMatrix (e : r ↪ N) (D : Matrix N N (Ô E)) : Matrix (N ⊕ m) (N ⊕ m) (Ô E) :=
  fromBlocks D (-D.submatrix id e * (inclMatrix (Ô E) z)ᵀ) 0
    (.diagonal fun i ↦ if i ∈ range z then O.genIntAdele else 1)

omit [DecidableEq n] [Fintype a] in

lemma isBlockNormalised_iff (V : DividedSplitting N m a O z)
    (s : Matrix a N O.chosenModulusSq.ResidueRing) {D : Matrix N N (Ô E)}
    (h_rows : ∀ X Y : Matrix N r O.chosenModulusSq.ResidueRing,
      V.stackOverGenScalar s * X = V.stackOverGenScalar s * Y ↔
        D.map O.chosenModulusSq.reduction * X = D.map O.chosenModulusSq.reduction * Y)
    (x : Matrix n r O.chosenModulusSq.ResidueRing) :
    V.IsBlockNormalised s x ↔ x.submatrix (V.ε ∘ inr ∘ z) id = 1 ∧
      (glueMatrix O z V.fixedEmb D).map O.chosenModulusSq.reduction * x.submatrix V.ε id =
        V.genResidue • inclMatrix O.chosenModulusSq.ResidueRing (inr ∘ z) := by sorry

omit [Fintype a] in

lemma reducedInverse_mul_eq_iff (V : DividedSplitting N m a O z) {L : DividedLattice O}
    {G : Matrix (N ⊕ m) (N ⊕ m) (Ô E)} {ε' : N ⊕ m ≃ n}
    (hε' : ∀ i : r, ε' (inr (z i)) = O.incl i)
    (hL : L.reducedInverse = (reindex ε' V.ε G).map O.chosenModulusSq.reduction)
    (x : Matrix n r O.chosenModulusSq.ResidueRing) :
    L.reducedInverse * x = V.genResidue • inclMatrix O.chosenModulusSq.ResidueRing O.incl ↔
      G.map O.chosenModulusSq.reduction * x.submatrix V.ε id =
        V.genResidue • inclMatrix O.chosenModulusSq.ResidueRing (inr ∘ z) := by sorry

omit [DecidableEq n] [DecidableEq N] [DecidableEq m] [Fintype a] in

lemma mul_congruenceGroup_eq_smul_iff (V : DividedSplitting N m a O z)
    (A B : Matrix n r O.chosenModulusSq.ResidueRing) (Y : V.congruenceGroup) :
    A * Y.val.val = V.genResidue • B ↔ A = V.genResidue • B := by sorry

omit [Fintype a] in

lemma isBlockNormalised_mul_iff (V : DividedSplitting N m a O z)
    (s : Matrix a N O.chosenModulusSq.ResidueRing) {L : DividedLattice O} {D : Matrix N N (Ô E)}
    {ε' : N ⊕ m ≃ n} (hε' : ∀ i : r, ε' (inr (z i)) = O.incl i)
    (hL : L.reducedInverse =
      (reindex ε' V.ε (glueMatrix O z V.fixedEmb D)).map O.chosenModulusSq.reduction)
    (h_rows : ∀ X Y : Matrix N r O.chosenModulusSq.ResidueRing,
      V.stackOverGenScalar s * X = V.stackOverGenScalar s * Y ↔
        D.map O.chosenModulusSq.reduction * X = D.map O.chosenModulusSq.reduction * Y)
    (x : Matrix n r O.chosenModulusSq.ResidueRing) (Y : V.congruenceGroup) :
    V.IsBlockNormalised s (x * Y.val.val) ↔
      x.submatrix (V.ε ∘ inr ∘ z) id = Y⁻¹.val.val ∧
        L.reducedInverse * x = V.genResidue • inclMatrix O.chosenModulusSq.ResidueRing O.incl := by sorry

omit [DecidableEq n] [DecidableEq m] in

lemma exists_divisor_assoc_stackOverGenScalar (V : DividedSplitting N m a O z)
    (s : Matrix a N O.chosenModulusSq.ResidueRing) :
    ∃ (B D : Matrix N N (Ô E)) (P : Matrix (a ⊕ N) N O.chosenModulusSq.ResidueRing)
      (Q : Matrix N (a ⊕ N) O.chosenModulusSq.ResidueRing),
      B * D = O.genIntAdele • 1 ∧
      V.stackOverGenScalar s = P * D.map O.chosenModulusSq.reduction ∧
      D.map O.chosenModulusSq.reduction = Q * V.stackOverGenScalar s := by sorry

omit [DecidableEq n] [DecidableEq m] in

lemma exists_genResidue_mul_stackOverGenScalar_eq_zero (V : DividedSplitting N m a O z)
    (s : Matrix a N O.chosenModulusSq.ResidueRing) :
    ∃ K : GL N O.chosenModulusSq.ResidueRing, ∀ i : a ⊕ N, ∀ y ∉ range V.dividedEmb,
      V.genResidue * (V.stackOverGenScalar s * K.val) i y = 0 := by sorry

omit [DecidableEq n] [Fintype a] in

lemma exists_mul_glueMatrix_eq (V : DividedSplitting N m a O z) {B D : Matrix N N (Ô E)}
    (hBD : B * D = O.genIntAdele • 1) :
    ∃ C : Matrix (N ⊕ m) (N ⊕ m) (Ô E),
      C * glueMatrix O z V.fixedEmb D = O.genIntAdele • 1 := by sorry

lemma exists_isGlued (V : DividedSplitting N m a O z)
    (s : Matrix a N O.chosenModulusSq.ResidueRing) :
    ∃ L : DividedLattice O, V.IsGlued s L := by sorry

end DividedSplitting

end GluedForms

end New.Rows

end
