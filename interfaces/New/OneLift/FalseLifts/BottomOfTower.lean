import Lib.Weil.Periods.DescentVanishing
import New.UpperBound.Objects.AuxiliaryPair

noncomputable section

namespace New

open Matrix NumberField Finset IsLocalRing Valued Space stdLevel Gf SiegelWeil Fock Rows Filter

section Blocks

variable {R R' r n : Type} [CommRing R] [CommRing R'] [Fintype r] [DecidableEq n] (ι : r ↪ n)

omit [Fintype r] in

lemma submatrix_inclMatrix [DecidableEq r] [Fintype n] : (inclMatrix R ι).submatrix ι id = 1 := by sorry

omit [Fintype r] in
lemma inclMatrix_apply_of_notMem_range {a : n} (ha : a ∉ Set.range ι) (b : r) :
    inclMatrix R ι a b = 0 := by sorry

lemma inclMatrix_mulVec_apply_embedding [DecidableEq r] (μ : r → R) (b : r) :
    (inclMatrix R ι *ᵥ μ) (ι b) = μ b := by sorry

lemma inclMatrix_mulVec_apply_of_notMem_range (μ : r → R) {a : n} (ha : a ∉ Set.range ι) :
    (inclMatrix R ι *ᵥ μ) a = 0 := by sorry

lemma inclMatrix_mulVec_vecMul [Fintype n] (μ : r → R) (x : Matrix n r R) :
    (inclMatrix R ι *ᵥ μ) ᵥ* x = μ ᵥ* x.submatrix ι id := by sorry

def completeColumns (u : Matrix n r R) : Matrix n n R :=
  1 + (u - inclMatrix R ι) * (inclMatrix R ι)ᵀ

lemma completeColumns_mul_inclMatrix [DecidableEq r] [Fintype n] (u : Matrix n r R) :
    completeColumns ι u * inclMatrix R ι = u := by sorry

lemma det_completeColumns [DecidableEq r] [Fintype n] (u : Matrix n r R) :
    (completeColumns ι u).det = (u.submatrix ι id).det := by sorry

lemma completeColumns_apply_of_notMem [DecidableEq r]
    (u : Matrix n r R) (a : r) {b : n} (hb : b ∉ Set.range ι) :
    completeColumns ι u (ι a) b = 0 := by sorry

lemma map_completeColumns (f : R →+* R') (u : Matrix n r R) :
    (completeColumns ι u).map f = completeColumns ι (u.map f) := by sorry

variable [Fintype n]

omit [Fintype r] in
lemma vecMul_inclMatrix (l : n → R) : l ᵥ* inclMatrix R ι = l ∘ ι := by sorry

def rowShear (v : r → R) (l : n → R) : Matrix n n R := 1 + vecMulVec (inclMatrix R ι *ᵥ v) l

lemma rowShear_mul_eq_self_of_vecMul_eq_zero {v : r → R} {l : n → R} {x : Matrix n r R}
    (hlx : l ᵥ* x = 0) :
    rowShear ι v l * x = x := by sorry

lemma rowShear_mul_inclMatrix [DecidableEq r] (v : r → R) (l : n → R) :
    rowShear ι v l * inclMatrix R ι = inclMatrix R ι * (1 + vecMulVec v (l ∘ ι)) := by sorry

lemma transpose_rowShear_mul_inclMatrix [DecidableEq r] (v : r → R) {l : n → R}
    (hl : ∀ a : n, a ∉ Set.range ι → l a = 0) :
    (rowShear ι v l)ᵀ * inclMatrix R ι = inclMatrix R ι * (1 + vecMulVec v (l ∘ ι))ᵀ := by sorry

lemma det_rowShear [DecidableEq r] (v : r → R) (l : n → R) :
    (rowShear ι v l).det = (1 + vecMulVec v (l ∘ ι)).det := by sorry

omit [Fintype n] in
lemma map_rowShear (f : R →+* R') (v : r → R) (l : n → R) :
    (rowShear ι v l).map f = rowShear ι (f ∘ v) (f ∘ l) := by sorry

lemma submatrix_eq_of_transpose_mul_inclMatrix [DecidableEq r]
    {ι : r ↪ n} {t : Matrix n n R} {s : Matrix r r R}
    (hts : tᵀ * inclMatrix R ι = inclMatrix R ι * sᵀ) : t.submatrix ι ι = s := by sorry

lemma apply_eq_zero_of_transpose_mul_inclMatrix {ι : r ↪ n} {t : Matrix n n R} {s : Matrix r r R}
    (hts : tᵀ * inclMatrix R ι = inclMatrix R ι * sᵀ) (a : r) {b : n} (hb : b ∉ Set.range ι) :
    t (ι a) b = 0 := by sorry

end Blocks

section Hyperplane

variable {k r : Type} [Field k] [Fintype r] [DecidableEq r]

def hyperplaneGroup (l : r → k) : Subgroup (GL r k) where
  carrier := {s : GL r k | ∃ v : r → k, s.val = 1 + vecMulVec v l}
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by
    rintro s t ⟨v, hv⟩ ⟨v', hv'⟩
    refine ⟨v + s.val *ᵥ v', ?_⟩
    rw [Units.val_mul, hv', mul_add, mul_one, mul_vecMulVec, add_vecMulVec, ← add_assoc, ← hv]
  inv_mem' := by
    rintro s ⟨v, hv⟩
    refine ⟨-(s⁻¹.val *ᵥ v), ?_⟩
    rw [neg_vecMulVec, ← mul_vecMulVec, eq_add_neg_iff_add_eq, ← s.inv_mul, hv, mul_add, mul_one]

lemma mem_hyperplaneGroup {l : r → k} {s : GL r k} :
    s ∈ hyperplaneGroup l ↔ ∃ v : r → k, (s : Matrix r r k) = 1 + vecMulVec v l := by sorry

instance [Finite k] (l : r → k) : Fintype (hyperplaneGroup l) := .ofFinite _

lemma sum_inv_det_hyperplaneGroup_eq_zero [Finite k] {χ : MulChar k ℂ} (hχ : χ ≠ 1) {l : r → k}
    (hl : l ≠ 0) : ∑ s : hyperplaneGroup l, χ⁻¹ ((s : GL r k) : Matrix r r k).det = 0 := by sorry

open scoped Classical in

lemma coeff_hyperplaneSum_eq_ite [Finite k] (χ : MulChar k ℂ) (l : r → k) (s : GL r k) :
    (hyperplaneSum χ l).coeff s =
      if s ∈ hyperplaneGroup l then χ⁻¹ (s : Matrix r r k).det else 0 := by sorry

lemma hyperplaneSum_zero [Finite k] (χ : MulChar k ℂ) : hyperplaneSum χ (0 : r → k) = 1 := by sorry

lemma asAlgebraHom_hyperplaneSum [Finite k] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ (GL r k) V) (χ : MulChar k ℂ) (l : r → k) (y : V) :
    σ.asAlgebraHom (hyperplaneSum χ l) y =
      ∑ s : hyperplaneGroup l, χ⁻¹ ((s : GL r k) : Matrix r r k).det • σ (s : GL r k) y := by sorry

end Hyperplane

section Covered

variable {E r n : Type} [Field E] [NumberField E] [Fintype r] [DecidableEq r] [Fintype n]
  [DecidableEq n] {w : FinPlace E} {ι : r ↪ n} {chosen : Prop} {x : Matrix n r (LocField w)}

structure HasIntegralBlockRatio (ι : r ↪ n) (chosen : Prop) (x : Matrix n r (LocField w)) :
  Prop where

  isUnit_det : IsUnit (x.submatrix ι id).det

  valuation_le_one : ∀ a : n, a ∉ Set.range ι → ∀ b : r, v ((x * (x.submatrix ι id)⁻¹) a b) ≤ 1

  valuation_lt_one : chosen → ∀ a : n, a ∉ Set.range ι → ∀ b : r,
    v ((x * (x.submatrix ι id)⁻¹) a b) < 1

structure IsAnnihilatingRow (ι : r ↪ n) (chosen : Prop) (x : Matrix n r (LocField w))
    (l : n → LocInt w) : Prop where

  vecMul_eq_zero : (fun a : n ↦ (l a).val) ᵥ* x = 0

  residue_ne_zero : (fun b : r ↦ residue (LocInt w) (l (ι b))) ≠ 0

  residue_eq_zero : ¬chosen → ∀ a : n, a ∉ Set.range ι → residue (LocInt w) (l a) = 0

omit [Fintype r] [DecidableEq r] [DecidableEq n] in

lemma exists_isAnnihilatingRow_of_max {μ : n → LocField w} (hμ : μ ᵥ* x = 0) {b : r}
    (h_ne : μ (ι b) ≠ 0) (h_max : ∀ a : n, v (μ a) ≤ v (μ (ι b)))
    (h_lt : ¬chosen → ∀ a : n, a ∉ Set.range ι → v (μ a) < v (μ (ι b))) :
    ∃ l : n → LocInt w, IsAnnihilatingRow ι chosen x l := by sorry

lemma exists_isAnnihilatingRow_of_det_eq_zero (h_det : (x.submatrix ι id).det = 0) :
    ∃ l : n → LocInt w, IsAnnihilatingRow ι chosen x l := by sorry

lemma exists_isAnnihilatingRow_of_one_le (h_unit : IsUnit (x.submatrix ι id).det) {a : n}
    (ha : a ∉ Set.range ι) {b₀ : r} (h_ge : 1 ≤ v ((x * (x.submatrix ι id)⁻¹) a b₀))
    (h_gt : ¬chosen → 1 < v ((x * (x.submatrix ι id)⁻¹) a b₀)) :
    ∃ l : n → LocInt w, IsAnnihilatingRow ι chosen x l := by sorry

lemma exists_isAnnihilatingRow_of_not_hasIntegralBlockRatio
    (hx : ¬HasIntegralBlockRatio ι chosen x) :
    ∃ l : n → LocInt w, IsAnnihilatingRow ι chosen x l := by sorry

end Covered

open scoped Classical in

lemma mem_of_nested_cosets {X : Type*} [AddCommGroup X] {U : ℕ → AddSubgroup X} (hU : Antitone U)
    (i : X → ℕ) (P : Submodule ℂ (X → ℂ)) (F : Finset X)
    (h_mem : ∀ x ∈ F, (fun y : X ↦ if y - x ∈ U (i x) then (1 : ℂ) else 0) ∈ P) {Ψ : X → ℂ}
    (h_const : ∀ x ∈ F, ∀ y : X, y - x ∈ U (i x) → Ψ y = Ψ x)
    (h_supp : ∀ y : X, Ψ y ≠ 0 → ∃ x ∈ F, y - x ∈ U (i x)) : Ψ ∈ P := by sorry

lemma exists_fixed_forall_linearMap_eq_of_finite {J V : Type*} [Group J] [AddCommGroup V]
    [Module ℂ V] (ρ : Representation ℂ J V) {f : V} (h_fin : (Set.range fun h : J ↦ ρ h f).Finite) :
    ∃ f₁ : V, (∀ h : J, ρ h f₁ = f₁) ∧
      ∀ (L : V →ₗ[ℂ] ℂ) (c : ℂ), (∀ h : J, L (ρ h f) = c) → L f₁ = c := by sorry

section SmallCosets

variable {E m : Type} [Field E] [CMType E] {S : Set (FinPlace E)}

variable (E) in

def factorialIdele (i : ℕ) : (𝔸f E)ˣ := (isUnit_natCast_finAdele (E := E) i.factorial_ne_zero).unit

variable (E) in
lemma val_factorialIdele (i : ℕ) : (factorialIdele E i : 𝔸f E) = i.factorial := by sorry

variable (m S) in

def factorialBox (i : ℕ) : AddSubgroup (m → 𝔸f E) :=
  (integralBox m S).comap (smulAddHom (𝔸f E) (m → 𝔸f E) (factorialIdele E i)⁻¹.val)

lemma mem_factorialBox {i : ℕ} {x : m → 𝔸f E} :
    x ∈ factorialBox m S i ↔ (factorialIdele E i)⁻¹.val • x ∈ integralBox m S := by sorry

lemma mem_factorialBox_iff_exists {i : ℕ} {x : m → 𝔸f E} :
    x ∈ factorialBox m S i ↔ ∃ y ∈ stdLattice E m, idem S • x = (i.factorial : 𝔸f E) • y := by sorry

lemma isOpen_factorialBox [Fintype m] (i : ℕ) : IsOpen (factorialBox m S i : Set (m → 𝔸f E)) := by sorry

open scoped Classical in

lemma cosetIndicator_factorialIdele (i : ℕ) (x : m → 𝔸f E) :
    cosetIndicator S (factorialIdele E i) x =
      fun y : m → 𝔸f E ↦ if y - x ∈ factorialBox m S i then 1 else 0 := by sorry

lemma isLocallyConstant_cosetIndicator_factorialIdele [Fintype m] (i : ℕ) :
    IsLocallyConstant fun q : m → 𝔸f E ↦ cosetIndicator S (factorialIdele E i) q := by sorry

lemma antitone_factorialBox : Antitone (factorialBox m S) := by sorry

end SmallCosets

namespace IsSchwartzBruhat

variable {E m : Type} [Field E] [CMType E] [Fintype m] [DecidableEq m]
  {S : Set (FinPlace E)} (Ψ : (m → 𝔸f E) → ℂ) [hΨ : IsSchwartzBruhat S Ψ]

lemma eventually_const (x : m → 𝔸f E) :
    ∀ᶠ i : ℕ in atTop, ∀ y : m → 𝔸f E, y - x ∈ factorialBox m S i → Ψ y = Ψ x := by sorry

lemma mem_of_eventually_coset (P : Submodule ℂ ((m → 𝔸f E) → ℂ))
    (h_small : ∀ x : m → 𝔸f E, ∀ᶠ i : ℕ in atTop, cosetIndicator S (factorialIdele E i) x ∈ P) :
    Ψ ∈ P := by sorry

end IsSchwartzBruhat

namespace DescentPair

variable {E r n : Type} [Field E] [CMType E]

def matrixAt (w : FinPlace E) (x : n × r → 𝔸f E) : Matrix n r (LocField w) :=
  (vecToMatrix x).map (evalAt w)

lemma matrixAt_apply (w : FinPlace E) (x : n × r → 𝔸f E) (a : n) (b : r) :
    matrixAt w x a b = x (a, b) w := by sorry

lemma matrixAt_mul [Fintype r] [DecidableEq r] (w : FinPlace E) (x : n × r → 𝔸f E) (A : Gf E r) :
    matrixAt w (matrixToVec (vecToMatrix x * (A : Matrix r r (𝔸f E)))) =
      matrixAt w x * (A.atPlace w).val := by sorry

variable [DecidableEq n]

lemma matrixAt_inclMatrix_mul [Fintype r] [DecidableEq r]
    (w : FinPlace E) (ι : r ↪ n) (A : Gf E r) :
    matrixAt w (matrixToVec (inclMatrix (𝔸f E) ι * (A : Matrix r r (𝔸f E)))) =
      inclMatrix (LocField w) ι * (A.atPlace w).val := by sorry

variable [Fintype n]

variable (E r n) in

def leftMul : Representation (𝔸f E) (Gf E n) (n × r → 𝔸f E) where
  toFun h :=
    { toFun x := matrixToVec ((h : Matrix n n (𝔸f E)) * vecToMatrix x)
      map_add' x y := congrArg matrixToVec (Matrix.mul_add _ (vecToMatrix x) (vecToMatrix y))
      map_smul' c x := congrArg matrixToVec (Matrix.mul_smul _ c (vecToMatrix x)) }
  map_one' := LinearMap.ext fun x ↦ congrArg matrixToVec (vecToMatrix x).one_mul
  map_mul' h k := LinearMap.ext fun x ↦ congrArg matrixToVec
    (Matrix.mul_assoc (h : Matrix n n (𝔸f E)) (k : Matrix n n (𝔸f E)) (vecToMatrix x))

lemma leftMul_apply (h : Gf E n) (x : n × r → 𝔸f E) :
    leftMul E r n h x = matrixToVec ((h : Matrix n n (𝔸f E)) * vecToMatrix x) := by sorry

lemma matrixAt_leftMul (w : FinPlace E) (h : Gf E n) (x : n × r → 𝔸f E) :
    matrixAt w (leftMul E r n h x) = (h.atPlace w).val * matrixAt w x := by sorry

lemma leftMul_mem_integralBox_iff {S : Set (FinPlace E)} (k : stdLevel E n) {x : n × r → 𝔸f E} :
    leftMul E r n k x ∈ integralBox (n × r) S ↔ x ∈ integralBox (n × r) S := by sorry

lemma cosetIndicator_leftMul_inv {S : Set (FinPlace E)} (t : (𝔸f E)ˣ) (k : stdLevel E n)
    (z x : n × r → 𝔸f E) :
    cosetIndicator S t z (leftMul E r n k.val⁻¹ x) = cosetIndicator S t (leftMul E r n k z) x := by sorry

lemma cosetIndicator_leftMul_inv_of_fixed {S : Set (FinPlace E)} (t : (𝔸f E)ˣ) {k : stdLevel E n}
    {z : n × r → 𝔸f E} (h_fix : idem S • leftMul E r n k z = idem S • z) :
    (fun x : n × r → 𝔸f E ↦ cosetIndicator S t z (leftMul E r n k.val⁻¹ x)) =
      cosetIndicator S t z := by sorry

variable [Fintype r] [DecidableEq r] {O : DescentPair E r n}

omit [DecidableEq n] in

lemma exists_atPlace_eq {m : Type*} [Fintype m] [DecidableEq m]
    (g : ∀ j : O.ChosenIndex ⊕ O.TwistIndex, GL m (LocField (O.placeAt j))) :
    ∃ k ∈ supportedOn m O.places,
      ∀ j : O.ChosenIndex ⊕ O.TwistIndex, k.atPlace (O.placeAt j) = g j := by sorry

lemma exists_stdLevel_atPlace_eq (τ : ∀ j : O.ChosenIndex ⊕ O.TwistIndex,
  GL n (LocInt (O.placeAt j))) :
    ∃ k : stdLevel E n, ∀ j : O.ChosenIndex ⊕ O.TwistIndex, k.val.atPlace (O.placeAt j) =
      GeneralLinearGroup.map (LocInt (O.placeAt j)).subtype (τ j) := by sorry

lemma mem_levelGroup_of_reduceAt {k : stdLevel E n}
    (h_chosen : ∀ i : O.ChosenIndex, (stdLevel.reduceAt (O.placeAt (.inl i)) k).val *
      inclMatrix (ResField (O.placeAt (.inl i))) O.incl =
        inclMatrix (ResField (O.placeAt (.inl i))) O.incl)
    (h_twist : ∀ (i : O.TwistIndex) (a : r) (b : n), b ∉ Set.range O.incl →
      (stdLevel.reduceAt (O.placeAt (.inr i)) k).val (O.incl a) b = 0) :
    k.val ∈ O.levelGroup := by sorry

def translatedBlockFn (O : DescentPair E r n) (A : Gf E r) (x : n × r → 𝔸f E) : ℂ :=
  residueDatum O.placeAt O.residueBlockDatum (matrixToVec (vecToMatrix x * (A : Matrix r r (𝔸f E))))

lemma isSchwartzBruhat_residueDatum_residueBlockDatum :
    IsSchwartzBruhat O.places (residueDatum O.placeAt O.residueBlockDatum) := by sorry

instance (A : Gf E r) : IsSchwartzBruhat O.places (O.translatedBlockFn A) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "r", "n", "inst._@.New.OneLift.FalseLifts.BottomOfTower.1638239764._hygCtx._hyg.5", "inst._@.New.OneLift.FalseLifts.BottomOfTower.1638239764._hygCtx._hyg.8", "inst._@.New.OneLift.FalseLifts.BottomOfTower.1638239764._hygCtx._hyg.11", "inst._@.New.OneLift.FalseLifts.BottomOfTower.1638239764._hygCtx._hyg.14", "inst._@.New.OneLift.FalseLifts.BottomOfTower.1638239764._hygCtx._hyg.17", "inst._@.New.OneLift.FalseLifts.BottomOfTower.1638239764._hygCtx._hyg.20", "O", "A"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma residueBlockDatum_mul (τ : descentResidueLevel O.toLevelPlaces O.incl)
    (X : ∀ j : O.ChosenIndex ⊕ O.TwistIndex, Matrix n r (ResField (O.placeAt j))) :
    (O.residueBlockDatum fun j : O.ChosenIndex ⊕ O.TwistIndex ↦ (τ.val j).val * X j) =
      star (O.residueLevelChar τ) * O.residueBlockDatum X := by sorry

section

omit [DecidableEq n]

lemma residueDatum_of_eq_map {x : n × r → 𝔸f E}
    (f : (∀ j : O.ChosenIndex ⊕ O.TwistIndex, Matrix n r (ResField (O.placeAt j))) → ℂ)
    (Z : ∀ j : O.ChosenIndex ⊕ O.TwistIndex, Matrix n r (LocInt (O.placeAt j)))
    (hZ : ∀ j : O.ChosenIndex ⊕ O.TwistIndex,
      matrixAt (O.placeAt j) x = (Z j).map (LocInt (O.placeAt j)).subtype) :
    residueDatum O.placeAt f x =
      f fun j : O.ChosenIndex ⊕ O.TwistIndex ↦ (Z j).map (residue (LocInt (O.placeAt j))) := by sorry

lemma idem_smul_eq_of_matrixAt_eq {x y : n × r → 𝔸f E}
    (h_eq : ∀ j : O.ChosenIndex ⊕ O.TwistIndex,
      matrixAt (O.placeAt j) x = matrixAt (O.placeAt j) y) :
    idem O.places • x = idem O.places • y := by sorry

lemma exists_eq_map_of_mem_integralBox {x : n × r → 𝔸f E} (hx : x ∈ integralBox (n × r) O.places) :
    ∃ Z : ∀ j : O.ChosenIndex ⊕ O.TwistIndex, Matrix n r (LocInt (O.placeAt j)),
      ∀ j : O.ChosenIndex ⊕ O.TwistIndex,
        matrixAt (O.placeAt j) x = (Z j).map (LocInt (O.placeAt j)).subtype := by sorry

lemma residueDatum_of_notMem {x : n × r → 𝔸f E}
    (f : (∀ j : O.ChosenIndex ⊕ O.TwistIndex, Matrix n r (ResField (O.placeAt j))) → ℂ)
    (hx : x ∉ integralBox (n × r) O.places) : residueDatum O.placeAt f x = 0 := by sorry

end

lemma translatedBlockFn_leftMul (A : Gf E r) (h : O.levelGroup) (x : n × r → 𝔸f E) :
    O.translatedBlockFn A (leftMul E r n h x) = star (O.levelChar h) * O.translatedBlockFn A x := by sorry

lemma exists_leftMul_eq_of_translatedBlockFn_ne_zero {A : Gf E r} {x : n × r → 𝔸f E}
    (hx : O.translatedBlockFn A x ≠ 0) :
    ∃ h : O.levelGroup, idem O.places • x = idem O.places • leftMul E r n h
      (matrixToVec (inclMatrix (𝔸f E) O.incl * ((A⁻¹ : Gf E r) : Matrix r r (𝔸f E)))) := by sorry

def levelTranslate (O : DescentPair E r n) :
    Representation ℂ O.levelGroup ((n × r → 𝔸f E) → ℂ) where
  toFun h := star (O.levelChar h) • LinearMap.funLeft ℂ ℂ (leftMul E r n h.val⁻¹)
  map_one' := LinearMap.ext fun Ψ ↦ funext fun x ↦ by simp
  map_mul' h k := LinearMap.ext fun Ψ ↦ funext fun x ↦ by simp [mul_assoc, mul_left_comm]

lemma levelTranslate_apply (h : O.levelGroup) (Ψ : (n × r → 𝔸f E) → ℂ) (x : n × r → 𝔸f E) :
    O.levelTranslate h Ψ x = star (O.levelChar h) * Ψ (leftMul E r n h.val⁻¹ x) := by sorry

lemma finite_range_levelTranslate (i : ℕ) (z : n × r → 𝔸f E) :
    (Set.range fun h : O.levelGroup ↦
      O.levelTranslate h (cosetIndicator O.places (factorialIdele E i) z)).Finite := by sorry

lemma eq_smul_translatedBlockFn {A : Gf E r} {Ψ : (n × r → 𝔸f E) → ℂ} {z : n × r → 𝔸f E}
    (hz : O.translatedBlockFn A z = 1) (h_idem : ∀ x : n × r → 𝔸f E, Ψ (idem O.places • x) = Ψ x)
    (h_inv : ∀ h : O.levelGroup, O.levelTranslate h Ψ = Ψ)
    (h_supp : ∀ x : n × r → 𝔸f E, O.translatedBlockFn A x = 0 → Ψ x = 0) :
    Ψ = Ψ z • O.translatedBlockFn A := by sorry

lemma translatedBlockFn_eq_one_of_hasIntegralBlockRatio {A : Gf E r} {z : n × r → 𝔸f E}
    (hz : ∀ j : O.ChosenIndex ⊕ O.TwistIndex,
      HasIntegralBlockRatio O.incl j.isLeft (matrixAt (O.placeAt j) z))
    (hA : ∀ j : O.ChosenIndex ⊕ O.TwistIndex, (A.atPlace (O.placeAt j)).val =
      ((matrixAt (O.placeAt j) z).submatrix O.incl id)⁻¹) :
    O.translatedBlockFn A z = 1 := by sorry

lemma smul_chosenGLRep_eq_apply_of_triangular {V : Type*} [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ (Gf E n) V} (y : levelSpace π O.levelGroup O.levelChar) (k : stdLevel E n)
    (s : ∀ j : O.ChosenIndex ⊕ O.TwistIndex, GL r (ResField (O.placeAt j)))
    (h_upper : ∀ i : O.ChosenIndex, (stdLevel.reduceAt (O.placeAt (.inl i)) k).val *
      inclMatrix (ResField (O.placeAt (.inl i))) O.incl =
        inclMatrix (ResField (O.placeAt (.inl i))) O.incl * (s (.inl i)).val)
    (h_lower : ∀ i : O.TwistIndex, (stdLevel.reduceAt (O.placeAt (.inr i)) k).valᵀ *
      inclMatrix (ResField (O.placeAt (.inr i))) O.incl =
        inclMatrix (ResField (O.placeAt (.inr i))) O.incl * (s (.inr i)).valᵀ) :
    (∏ j : O.ChosenIndex ⊕ O.TwistIndex, (O.tamePart (O.placeAt j))⁻¹ (s j).val.det) •
      (O.chosenGLRep π (fun i : O.ChosenIndex ↦ s (.inl i)) y).val = π k y := by sorry

lemma isAutomorphic_star_algFormCoeff (u : (WeylIndex n O.columnCount → ℂ) →ₗ[ℂ] ℂ) (y : O.FormV) :
    (stdSpace E n).IsAutomorphic (star (algFormCoeff 1 u y.val)) := by sorry

variable [WeilData E] (u : (WeylIndex n O.columnCount → ℂ) →ₗ[ℂ] ℂ)
  (P : MvPolynomial (InfinitePlace E × n × r) ℂ) (g : G E O.signs)

def descentPairing : ((n × r → 𝔸f E) → ℂ) →ₗ[ℂ] O.FormV →ₗ⋆[ℂ] ℂ :=
  let datum : ((n × r → 𝔸f E) → ℂ) →ₗ[ℂ] 𝒮 (O.W.hom (stdSpace E n)) :=
    ((O.W.hom (stdSpace E n)).integrated (polyVector (realSigns E (homSigns O.signs 1)) P) ∘L
      .apply ℂ (𝒮 (O.W.hom (stdSpace E n))) (vacElem (O.W.hom (stdSpace E n)))).toLinearMap ∘ₗ
      schrodingerOp (O.W.hom (stdSpace E n)) O.places
  let coeff : O.FormV →ₗ⋆[ℂ] (stdSpace E n).rapidFunctions.toSubmodule :=
    .codRestrict (stdSpace E n).rapidFunctions.toSubmodule
      ((starLinearEquiv ℂ).toLinearMap ∘ₛₗ (algFormCoeff 1 u).domRestrict _)
      fun y : O.FormV ↦ (isAutomorphic_star_algFormCoeff u y).mem_rapidFunctions fun _ _ ↦ rfl
  (((pairThetaKer O.W (stdSpace E n) O.charW 1).swap.liftBilin ∘ₗ datum).compr₂ (.proj g)).compl₂
    coeff

lemma descentPairing_apply (Ψ : (n × r → 𝔸f E) → ℂ) (y : O.FormV) :
    descentPairing u P g Ψ y = lift (pairThetaKer O.W (stdSpace E n) O.charW 1).swap
      (integrated (O.W.hom (stdSpace E n)) (polyVector (realSigns E (homSigns O.signs 1)) P)
        (schrodingerOp (O.W.hom (stdSpace E n)) O.places Ψ (vacElem (O.W.hom (stdSpace E n)))))
      (star (algFormCoeff 1 u y.val)) g := by sorry

def BlockDescentVanishes (y : O.FormV) : Prop :=
  lift (pairThetaKer O.W (stdSpace E n) O.charW 1).swap
    (integrated (O.W.hom (stdSpace E n)) (polyVector (realSigns E (homSigns O.signs 1)) P)
      O.blockDatum.val) (star (algFormCoeff 1 u y.val)) = 0

omit [WeilData E] [DecidableEq n] in

lemma isConjDisjoint_places : O.places.IsConjDisjoint := by sorry

lemma descentPairing_translate (u : (WeylIndex n O.columnCount → ℂ) →ₗ[ℂ] ℂ)
    (P : MvPolynomial (InfinitePlace E × n × r) ℂ) (g : G E O.signs) (k : stdLevel E n)
    (Ψ : (n × r → 𝔸f E) → ℂ) [IsSchwartzBruhat O.places Ψ] {y y' : O.FormV}
    (h_translate : y'.val = algFormRep O.columnCount O.detExp k y.val) :
    descentPairing u P g (fun x : n × r → 𝔸f E ↦ Ψ (leftMul E r n k.val⁻¹ x)) y' =
      descentPairing u P g Ψ y := by sorry

lemma descentPairing_levelTranslate (h : O.levelGroup) (Ψ : (n × r → 𝔸f E) → ℂ)
    [IsSchwartzBruhat O.places Ψ] (y : O.FormV) :
    descentPairing u P g (O.levelTranslate h Ψ) y = descentPairing u P g Ψ y := by sorry

lemma blockDatum_val :
    O.blockDatum.val = schrodingerOp (O.W.hom (stdSpace E n)) O.places
      (residueDatum O.placeAt O.residueBlockDatum) (vacElem (O.W.hom (stdSpace E n))) := by sorry

lemma exists_pairWeil_blockDatum_eq_smul {A : Gf E r} (hA : A ∈ supportedOn r O.places) :
    ∃ c : ℂ, c ≠ 0 ∧ pairWeil O.W (stdSpace E n) O.charW 1 ((1, A), 1, 1) O.blockDatum.val =
      c • schrodingerOp (O.W.hom (stdSpace E n)) O.places (O.translatedBlockFn A)
        (vacElem (O.W.hom (stdSpace E n))) := by sorry

lemma descentPairing_translatedBlockFn_eq_zero (u : (WeylIndex n O.columnCount → ℂ) →ₗ[ℂ] ℂ)
    (P : MvPolynomial (InfinitePlace E × n × r) ℂ) (g : G E O.signs) {y : O.FormV}
    (h_datum : BlockDescentVanishes u P y) {A : Gf E r} (hA : A ∈ supportedOn r O.places) :
    descentPairing u P g (O.translatedBlockFn A) y = 0 := by sorry

omit [WeilData E] in

lemma levelTranslate_idem_smul (h : O.levelGroup) (Ψ : (n × r → 𝔸f E) → ℂ)
    [IsSchwartzBruhat O.places Ψ] (x : n × r → 𝔸f E) :
    O.levelTranslate h Ψ (idem O.places • x) = O.levelTranslate h Ψ x := by sorry

lemma eventually_descentPairing_eq_zero_of_hasIntegralBlockRatio
    (u : (WeylIndex n O.columnCount → ℂ) →ₗ[ℂ] ℂ)
    (P : MvPolynomial (InfinitePlace E × n × r) ℂ) (g : G E O.signs) {y : O.FormV}
    (h_datum : BlockDescentVanishes u P y) {z : n × r → 𝔸f E}
    (hz : ∀ j : O.ChosenIndex ⊕ O.TwistIndex,
      HasIntegralBlockRatio O.incl j.isLeft (matrixAt (O.placeAt j) z)) :
    ∀ᶠ i : ℕ in atTop,
      descentPairing u P g (cosetIndicator O.places (factorialIdele E i) z) y = 0 := by sorry

def blockAction (O : DescentPair E r n)
    (s : ∀ j : O.ChosenIndex ⊕ O.TwistIndex, GL r (ResField (O.placeAt j))) (y : O.FormV) :
    O.FormV :=
  (∏ j : O.ChosenIndex ⊕ O.TwistIndex, (O.tamePart (O.placeAt j))⁻¹ (s j).val.det) •
    O.formAction (fun i : O.ChosenIndex ↦ s (Sum.inl i)) y

def HyperplaneSumsAnnihilate (O : DescentPair E r n) [DecidableEq O.ChosenIndex] (y : O.FormV) :
    Prop :=
  ∀ (i : O.ChosenIndex) (l : ∀ j : O.ChosenIndex, r → ResField (O.chosenPlace j)),
    l i ≠ 0 → O.formAction.asAlgebraHom
      (piTensorElem fun j : O.ChosenIndex ↦ hyperplaneSum (O.tamePart (O.chosenPlace j)) (l j)) y =
        0

variable [DecidableEq O.ChosenIndex]
section

omit [WeilData E]

lemma sum_formAction_mulSingle_eq_zero {y : O.FormV} (h_sums : O.HyperplaneSumsAnnihilate y)
    (i : O.ChosenIndex) {l : r → ResField (O.chosenPlace i)} (hl : l ≠ 0) :
    ∑ s : hyperplaneGroup l,
      (O.tamePart (O.chosenPlace i))⁻¹ s.val.val.det • O.formAction (Pi.mulSingle i s.val) y =
        0 := by sorry

lemma blockAction_mulSingle [DecidableEq O.TwistIndex] (j : O.ChosenIndex ⊕ O.TwistIndex)
    (s : GL r (ResField (O.placeAt j))) (y : O.FormV) :
    O.blockAction (Pi.mulSingle j s) y = (O.tamePart (O.placeAt j))⁻¹ s.val.det •
      O.formAction (fun i : O.ChosenIndex ↦
        Pi.mulSingle (M := fun j' : O.ChosenIndex ⊕ O.TwistIndex ↦ GL r (ResField (O.placeAt j')))
          j s (Sum.inl i)) y := by sorry

lemma blockAction_mulSingle_inl [DecidableEq O.TwistIndex] (i : O.ChosenIndex)
    (s : GL r (ResField (O.placeAt (.inl i)))) (y : O.FormV) :
    O.blockAction (Pi.mulSingle (.inl i) s) y =
      (O.tamePart (O.placeAt (.inl i)))⁻¹ s.val.det • O.formAction (Pi.mulSingle i s) y := by sorry

lemma blockAction_mulSingle_inr [DecidableEq O.TwistIndex] (i : O.TwistIndex)
    (s : GL r (ResField (O.placeAt (.inr i)))) (y : O.FormV) :
    O.blockAction (Pi.mulSingle (.inr i) s) y = (O.tamePart (O.placeAt (.inr i)))⁻¹ s.val.det •
      y := by sorry

lemma sum_blockAction_eq_zero {y : O.FormV} [DecidableEq O.TwistIndex]
    (hQ : ∀ i : O.TwistIndex, O.tamePart (O.twistPlace i) ≠ 1)
    (h_sums : O.HyperplaneSumsAnnihilate y) (j : O.ChosenIndex ⊕ O.TwistIndex)
    {l : r → ResField (O.placeAt j)} (hl : l ≠ 0) :
    ∑ s : hyperplaneGroup l, O.blockAction (Pi.mulSingle j s.val) y = 0 := by sorry

lemma exists_leftMul_eq_and_blockAction_eq [DecidableEq O.TwistIndex] {z : n × r → 𝔸f E}
    {j : O.ChosenIndex ⊕ O.TwistIndex} {l : n → LocInt (O.placeAt j)}
    (hl : IsAnnihilatingRow O.incl j.isLeft (matrixAt (O.placeAt j) z) l)
    {s : GL r (ResField (O.placeAt j))}
    (hs : s ∈ hyperplaneGroup fun b : r ↦ residue (LocInt (O.placeAt j)) (l (O.incl b)))
    (y : O.FormV) :
    ∃ h : stdLevel E n, idem O.places • leftMul E r n h z = idem O.places • z ∧
      (O.blockAction (Pi.mulSingle j s) y).val = algFormRep O.columnCount O.detExp h y.val := by sorry

end

lemma descentPairing_eq_zero_of_not_hasIntegralBlockRatio {y : O.FormV}
    (hQ : ∀ i : O.TwistIndex, O.tamePart (O.twistPlace i) ≠ 1)
    (h_sums : O.HyperplaneSumsAnnihilate y) {z : n × r → 𝔸f E} {j : O.ChosenIndex ⊕ O.TwistIndex}
    (hz : ¬HasIntegralBlockRatio O.incl j.isLeft (matrixAt (O.placeAt j) z)) (t : (𝔸f E)ˣ) :
    descentPairing u P g (cosetIndicator O.places t z) y = 0 := by sorry

theorem descentsVanish_of_hyperplaneSumsAnnihilate {y : O.FormV}
    (hQ : ∀ i : O.TwistIndex, O.tamePart (O.twistPlace i) ≠ 1)
    (h_sums : O.HyperplaneSumsAnnihilate y)
    (h_datum : ∀ P : MvPolynomial (InfinitePlace E × n × r) ℂ, BlockDescentVanishes u P y) :
    DescentsVanish O.W (stdSpace E n) O.charW O.places.conjClosureᶜ
      (star (algFormCoeff 1 u y.val)) := by sorry

end DescentPair

end New

end
