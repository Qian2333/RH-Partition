import Lib.Adelic.Witt.WittTheorem

noncomputable section

namespace New

open Gf NumberField Filter Matrix MonoidHom

section ComponentsAtPlaces

variable {E : Type*} [Field E] [NumberField E] {n : Type*} [Fintype n] [DecidableEq n]

lemma map_evalAt_cutGL (w : FinPlace E) (S : Set (FinPlace E)) [Decidable (w ∈ S)]
    (g : GL n (𝔸f E)) :
    (cutGL (idem_mul_self S) g).map (evalAt w) = if w ∈ S then g.map (evalAt w) else 1 := by sorry

lemma mem_intGL_Ô {g : GL n (𝔸f E)} :
    g ∈ intGL n (Ô E) ↔ ∀ w : FinPlace E, g.map (evalAt w) ∈ localIntGL n w := by sorry

lemma isOpen_localIntGL (w : FinPlace E) : (localIntGL n w).IsOpen := by sorry

lemma isCompact_localIntGL (w : FinPlace E) :
    IsCompact (localIntGL n w : Set (GL n (LocField w))) := by sorry

variable [IsCMField E] (S : Set (FinPlace E)) {g k : Gf E n} {u : FinPlace E} (w : FinPlace E)

abbrev _root_.Set.conjClosure : Set (FinPlace E) := S ∪ star ⁻¹' S

lemma _root_.Set.Finite.conjClosure (hS : S.Finite) : S.conjClosure.Finite := by sorry

abbrev _root_.Set.IsConjDisjoint : Prop := Disjoint S (star ⁻¹' S)

@[fun_prop]
lemma Gf.continuous_atPlace : Continuous (Gf.atPlace (n := n) w) := by sorry

variable {S w}

@[ext]
lemma Gf.ext (h_eq : ∀ w : FinPlace E, g.atPlace w = k.atPlace w) : g = k := by sorry

lemma Gf.atPlace_star (huw : star u = w) :
    g.atPlace w = ((g.atPlace u)⁻¹.val.map (conjLoc huw))ᵀ := by sorry

lemma Gf.eventually_atPlace_mem_localIntGL :
    ∀ᶠ w : FinPlace E in cofinite, g.atPlace w ∈ localIntGL n w := by sorry

lemma mem_stdLevel_iff : g ∈ stdLevel E n ↔ ∀ w : FinPlace E, g.atPlace w ∈ localIntGL n w := by sorry

@[simp]
lemma Gf.atPlace_star_mem_iff :
    g.atPlace (star w) ∈ localIntGL n (star w) ↔ g.atPlace w ∈ localIntGL n w := by sorry

@[simp low]
lemma Gf.mem_supportedOn :
    g ∈ supportedOn n S ↔ ∀ w : FinPlace E, w ∉ S → star w ∉ S → g.atPlace w = 1 := by sorry

@[simp low]
lemma Gf.mem_trivialOn : g ∈ trivialOn n S ↔ ∀ w ∈ S, g.atPlace w = 1 := by sorry

lemma Gf.atPlace_star_eq_one_iff : g.atPlace (star w) = 1 ↔ g.atPlace w = 1 := by sorry

lemma Gf.supportedOn_mono {T : Set (FinPlace E)} (hST : S ⊆ T) :
    supportedOn n S ≤ supportedOn n T := by sorry

lemma Gf.atPlace_eq_one_or (hg : g ∈ supportedOn n S) (hk : k ∈ trivialOn n S) :
    ∀ u : FinPlace E, g.atPlace u = 1 ∨ k.atPlace u = 1 := by sorry

lemma Gf.supportedOn_compl : supportedOn n S.conjClosureᶜ = trivialOn n S := by sorry

lemma Gf.commute_supportedOn_trivialOn (hg : g ∈ supportedOn n S) (hk : k ∈ trivialOn n S) :
    Commute g k := by sorry

lemma Gf.eq_of_supportedOn (hg : g ∈ supportedOn n S) (hk : k ∈ supportedOn n S)
    (h_eq : ∀ w ∈ S, g.atPlace w = k.atPlace w) : g = k := by sorry

lemma Gf.mem_stdLevel_iff_of_supportedOn (hg : g ∈ supportedOn n S) :
    g ∈ stdLevel E n ↔ ∀ w ∈ S, g.atPlace w ∈ localIntGL n w := by sorry

@[simp]
lemma star_idem_conjClosure : star (idem S.conjClosure) = idem S.conjClosure := by sorry

variable (n S) in

def Gf.componentOn : Gf E n →* Gf E n := U.cutAt (idem_mul_self S.conjClosure) star_idem_conjClosure

open scoped Classical in
@[simp]
lemma Gf.atPlace_componentOn :
    (componentOn n S g).atPlace w = if w ∈ S.conjClosure then g.atPlace w else 1 := by sorry

lemma Gf.componentOn_mem_supportedOn : componentOn n S g ∈ supportedOn n S := by sorry

lemma Gf.componentOn_mem_stdLevel (hg : g ∈ stdLevel E n) : componentOn n S g ∈ stdLevel E n := by sorry

lemma Gf.exists_supportedOn_mul_trivialOn (S : Set (FinPlace E)) (g : Gf E n) :
    ∃ a ∈ supportedOn n S, ∃ b ∈ trivialOn n S,
      g = a * b ∧ (g ∈ stdLevel E n → a ∈ stdLevel E n ∧ b ∈ stdLevel E n) := by sorry

lemma Gf.mem_of_stdLevel_le_of_supportedOn_le {H : Subgroup (Gf E n)} (h_std : stdLevel E n ≤ H)
    (h_local : ∀ w : FinPlace E, supportedOn n ({w} : Set (FinPlace E)) ≤ H) (g : Gf E n) :
    g ∈ H := by sorry

end ComponentsAtPlaces

section SplitPlaces

variable {E : Type*} [Field E] [NumberField E] {n : Type*} [Fintype n] [DecidableEq n]
  [IsCMField E] {w : FinPlace E} (hw : star w ≠ w) (g : GL n (LocField w))

@[local simp]
lemma atPlace_ofSplitPlace_of_ne {u : FinPlace E} (hu : u ≠ w) (hu_star : star u ≠ w) :
    (ofSplitPlace hw g).atPlace u = 1 := by sorry

@[simp]
lemma ofSplitPlace_mem_supportedOn :
    ofSplitPlace hw g ∈ supportedOn n ({w} : Set (FinPlace E)) := by sorry

lemma range_ofSplitPlace : (ofSplitPlace hw).range = supportedOn n ({w} : Set (FinPlace E)) := by sorry

@[simp]
lemma ofSplitPlace_mem_stdLevel : ofSplitPlace hw g ∈ stdLevel E n ↔ g ∈ localIntGL n w := by sorry

@[fun_prop]
lemma continuous_ofSplitPlace : Continuous (ofSplitPlace (n := n) hw) := by sorry

variable {S : Finset (FinPlace E)} (hS : ∀ w ∈ S, star w ∉ S)

def ofSplitPlaces : (∀ w : S, GL n (LocField w.val)) →* Gf E n :=

  noncommPiCoprod (fun w : S ↦ ofSplitPlace (n := n) (w := w.val) (by grind)) fun v w hvw g h ↦
    commute_supportedOn_trivialOn (ofSplitPlace_mem_supportedOn _ _) (by simp (disch := grind))

@[simp]
lemma atPlace_ofSplitPlaces (g : (i : S) → GL n (LocField (i : FinPlace E))) (w : S) :
    (ofSplitPlaces (n := n) hS g).atPlace w = g w := by sorry

lemma ofSplitPlaces_mem_supportedOn (g : (i : S) → GL n (LocField (i : FinPlace E))) :
    ofSplitPlaces hS g ∈ supportedOn n S := by sorry

lemma ofSplitPlaces_mem_stdLevel (g : (i : S) → GL n (LocField (i : FinPlace E))) :
    ofSplitPlaces hS g ∈ stdLevel E n ↔ ∀ w : S, g w ∈ localIntGL n w := by sorry

end SplitPlaces

end New

section SpaceOperations

open NumberField Matrix

namespace New

section

variable {m n R : Type*} [DecidableEq m] [DecidableEq n] [CommRing R]

@[simps! apply_val]
def blockGL [Fintype m] [Fintype n] : GL m R × GL n R →* GL (m ⊕ n) R where
  toFun g :=
    { val := fromBlocks g.1 0 0 g.2
      inv := fromBlocks ↑g.1⁻¹ 0 0 ↑g.2⁻¹
      val_inv := by simp [fromBlocks_multiply]
      inv_val := by simp [fromBlocks_multiply] }
  map_one' := by ext : 1; simp
  map_mul' g h := by ext : 1; simp [fromBlocks_multiply]

lemma signMatrix_sum (s : m → ℤˣ) (t : n → ℤˣ) :
    fromBlocks (signMatrix s) 0 0 (signMatrix t) = signMatrix (n := m ⊕ n) (s ⊕ᵥ t) := by sorry

@[simp]
lemma signMatrix_neg (s : n → ℤˣ) : signMatrix (-s) = -signMatrix (n := n) s := by sorry

variable [Fintype m] [Fintype n] [StarRing R] (e : m ≃ n) {J : Matrix m m R}

@[simps! apply_val]
def reindexGL : GL m R ≃* GL n R := Units.mapEquiv (reindexRingEquiv R e).toMulEquiv

def U.sum {J' : Matrix n n R} {J'' : Matrix (m ⊕ n) (m ⊕ n) R} (h : fromBlocks J 0 0 J' = J'') :
    U J × U J' →* U J'' :=
  (blockGL.comp ((U J).subtype.prodMap (U J').subtype)).codRestrict (U J'') <| by
    aesop (add simp [mem_U, fromBlocks_conjTranspose, fromBlocks_multiply])

abbrev U.blockSumOne :
    U (1 : Matrix m m R) × U (1 : Matrix n n R) →* U (1 : Matrix (m ⊕ n) (m ⊕ n) R) :=
  sum (fromBlocks_one (l := m) (m := n) (α := R))

def U.reindex {J' : Matrix n n R} (h : J.submatrix e.symm e.symm = J') : U J ≃* U J' where
  toEquiv := (reindexGL e).subtypeEquiv <| by
    subst h
    simp [← ext_iff, reindex_equiv e.symm, mem_U]
  map_mul' := by simp

variable {l : Type*} [Fintype l] [DecidableEq l] (e : m ⊕ l ≃ n)

def U.block : U (1 : Matrix m m R) × U (1 : Matrix l l R) →* U (1 : Matrix n n R) :=
  (reindex e (submatrix_one_equiv e.symm)).toMonoidHom.comp blockSumOne

@[simp]
lemma U.block_val (g : U (1 : Matrix m m R) × U (1 : Matrix l l R)) :
    (block e g).val.val = (fromBlocks g.1 0 0 g.2).submatrix e.symm e.symm := by sorry

end

section

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] {s : n → ℤˣ} {t : m → ℤˣ}

def G.sum : G E s × G E t →* G E (s ⊕ᵥ t) :=
  .prod (.mk' (fun g w ↦ U.sum (signMatrix_sum s t) (g.1.1 w, g.2.1 w))
      (by simp [← map_mul, funext_iff]))
    ((U.sum (by simp)).comp (.prodMap (.snd (GInf E s) (Gf E n)) (.snd (GInf E t) (Gf E m))))

@[simp]
lemma G.adeleMatrix_sum (g : G E s × G E t) :
    (sum g).adeleMatrix = g.1.adeleMatrix.fromBlocks 0 0 g.2.adeleMatrix := by sorry

def G.neg : G E s ≃* G E (-s) :=
  .prodCongr (.piCongrRight fun _ ↦ MulEquiv.subgroupCongr (by simp [U])) (.refl (Gf E n))

omit [IsCMField E] [Fintype m] [Fintype n] in

lemma stdForm_sum : fromBlocks (stdForm E s) 0 0 (stdForm E t) = stdForm E (s ⊕ᵥ t) := by sorry

end

variable {E : Type*} [Field E] [CMType E] {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
  [DecidableEq n] {s : n → ℤˣ} {t : m → ℤˣ} (V : Space E n s) (e : n ≃ m) (h : s ∘ e.symm = t)
  (g : G E s)

lemma gram_mkAdelicGL {J : Matrix n n E} {a : InfinitePlace E → GL n ℂ} {b : GL n (𝔸f E)}
    (ha : ∀ w : InfinitePlace E, (a w).valᴴ * map J (Φ w) * (a w).val = signMatrix s)
    (hb : b.valᴴ * J.map (algebraMap E (𝔸f E)) * b.val = 1) :
    (mkAdelicGL (a, b)).valᴴ * J.map toAdele * (mkAdelicGL (a, b)).val = stdForm E s := by sorry

section

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] (e : n ≃ m) (h : s ∘ e.symm = t)
  (g : G E s)

@[simp]
lemma G.adeleMatrix_neg : (neg g).adeleMatrix = g.adeleMatrix := by sorry

def G.reindex : G E s ≃* G E t :=
  toUnitary.trans ((U.reindex e (by simp [← h, stdForm])).trans toUnitary.symm)

@[simp]
lemma G.adeleMatrix_reindex :
    (reindex e h g).adeleMatrix = g.adeleMatrix.submatrix e.symm e.symm := by sorry

end

variable [HasPrimitiveRoot5040 E]

def Weil.normNegOne {E : Type*} [Field E] [NumberField E] [IsCMField E] [HasPrimitiveRoot5040 E] :
    (Ô E)ˣ :=
  have h_norm := exists_unit_star_mul_self_eq (u := -1) (by simp) (by simp)
  Units.mkOfMulEqOne h_norm.choose (-star h_norm.choose.1) (by
    ext1
    rw [mul_neg]
    change -(h_norm.choose.val.val * star h_norm.choose.val.val) = (1 : 𝔸f E)
    grind)

open Weil

@[simp]
lemma star_normNegOne_mul_self {E : Type*} [Field E] [NumberField E] [IsCMField E]
    [HasPrimitiveRoot5040 E] : star normNegOne.val.val * normNegOne.val.val = (-1 : 𝔸f E) := by sorry

variable (E)

def normNegOneIdele (E : Type*) [Field E] [NumberField E] [IsCMField E] [HasPrimitiveRoot5040 E] :
    (𝔸 E)ˣ := normNegOne.map (MonoidHom.prod 1 (Ô E).subtype.toMonoidHom)

def signedSpace (s : n → ℤˣ) : Space E n s where
  J := diagonal fun i ↦ s i
  x := diagGL fun i ↦ if s i = 1 then 1 else normNegOneIdele E
  gram_point := by

    simp_all [apply_ite, ite_apply, normNegOneIdele, funext_iff, stdForm, Prod.ext_iff,
      Int.units_ne_iff_eq_neg]

variable {E}

namespace Space

def sum (W : Space E m t) : Space E (n ⊕ m) (s ⊕ᵥ t) where
  J := V.J.fromBlocks 0 0 W.J
  x := blockGL (V.x, W.x)
  gram_point := by
    simp [fromBlocks_conjTranspose, fromBlocks_map, fromBlocks_multiply, gram_point, stdForm]

def reindex : Space E m t where
  J := V.J.reindex e e
  x := reindexGL e V.x
  gram_point := by
    subst h
    simp [← submatrix_map, gram_point, stdForm]

def neg : Space E n (-s) where
  J := -V.J
  x := normNegOneIdele E • V.x
  gram_point := by

    simp [Matrix.map_neg, normNegOneIdele, Units.smul_def, ← diagonal_smul, gram_point, stdForm,
      Prod.ext_iff, funext_iff]
    grind [star_normNegOne_mul_self]

def move : Space E n s where
  J := V.J
  x := V.x * g.toUnitary.1
  gram_point := gram_mul_of_gram_eq V.gram_point g.toUnitary.2

attribute [simps J] signedSpace sum reindex neg move

end Space

end New

end SpaceOperations

end
