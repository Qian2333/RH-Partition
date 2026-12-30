import New.UpperBound.Objects.Rows

noncomputable section

section RowChain

open New Space LevelPlaces Matrix Fin Units

def New.blockNumber {R T : Type} : ∀ j : ℕ, BlockIndex R T j → Fin (j + 1)
  | 0 => 0
  | j + 1 => castSucc ∘ blockNumber j ⊕ᵥ fun _ ↦ last (j + 1)

lemma New.blockNumber_eq_zero_iff {R T : Type} (j : ℕ) :
    ∀ i : BlockIndex R T j, blockNumber j i = 0 ↔ i ∈ Set.range (BlockIndex.firstBlock j) := by sorry

namespace New.Data

variable {P : Parameters} {D : Data P}

instance (j : ℕ) : Nonempty (D.Y j) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["P", "D", "j"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

abbrev FormY (j : ℕ) : Type := (D.spaceY j).Form (typeKernel (D.paramY j) (D.signsY j))

variable (D) in

abbrev harmonicY (j : ℕ) : MvPolynomial (NumberField.InfinitePlace D.E × D.Y (j + 1) × D.Y j) ℂ :=
  jointHarmonic (D.gridWeight true j (D.Y j)) (D.gridWeight true j (D.Y (j + 1)))
    (D.paramY j) (D.paramY (j + 1)) (D.signsY j) (D.signsY (j + 1))

abbrev datumY (ϑ : D.TameChar) (j : ℕ) : 𝒮 ((D.spaceY j).hom (D.spaceY (j + 1))) :=
  (hom (D.spaceY j) (D.spaceY (j + 1))).integrated
    (Fock.polyVector _ (D.harmonicY j)) (pointDatumY ϑ j).val

lemma paramsCorrespond_paramY {j : ℕ} (hj : j < D.m) :
    ParamsCorrespond (D.gridWeight true j (D.Y j)) (D.gridWeight true j (D.Y (j + 1)))
      (D.paramY j) (D.paramY (j + 1)) (D.signsY j) (D.signsY (j + 1)) := by sorry

lemma isArrow_datumY (ϑ : D.TameChar) {j : ℕ} (hj : j < D.m) :

    IsArrow (thetaKernelY ϑ j) (typeKernel (D.paramY j) (D.signsY j))
      (typeKernel (D.paramY (j + 1)) (D.signsY (j + 1))) (datumY ϑ j) ∧

    IsArrow (thetaKernelY ϑ j).swap (star (typeKernel (D.paramY (j + 1)) (D.signsY (j + 1))))
      (star (typeKernel (D.paramY j) (D.signsY j))) (datumY ϑ j) := by sorry

lemma isArrow_thetaKernelY_datumY (ϑ : D.TameChar) {j : ℕ} (hj : j < D.m) :
    IsArrow (thetaKernelY ϑ j) (typeKernel (D.paramY j) (D.signsY j))
      (typeKernel (D.paramY (j + 1)) (D.signsY (j + 1))) (datumY ϑ j) := by sorry

lemma isArrow_swap_thetaKernelY_datumY (ϑ : D.TameChar) {j : ℕ} (hj : j < D.m) :
    IsArrow (thetaKernelY ϑ j).swap (star (typeKernel (D.paramY (j + 1)) (D.signsY (j + 1))))
      (star (typeKernel (D.paramY j) (D.signsY j))) (datumY ϑ j) := by sorry

def liftY (ϑ : D.TameChar) (j : ℕ) : D.FormY j →ₗ[ℂ] D.FormY (j + 1) :=
  (stdLevelIndex (levelY ϑ j) : ℂ) •
    formLift (thetaKernelY ϑ j) (typeKernel (D.paramY j) (D.signsY j))
      (typeKernel (D.paramY (j + 1)) (D.signsY (j + 1))) (datumY ϑ j)

def lastResidueLevel (ϑ : D.TameChar) :
    Subgroup
      (∀ x : (D.levelPlaces ϑ).ChosenIndex ⊕ (D.levelPlaces ϑ).TwistIndex,
        GL (D.Y D.m) (ResField ((D.levelPlaces ϑ).placeAt x))) :=
  Subgroup.pi Set.univ fun
    | Sum.inl _ => ⊥
    | Sum.inr _ => parabolic (blockNumber D.m)

lemma mem_lastResidueLevel (ϑ : D.TameChar) {g : LevelReductionsY ϑ D.m} :
    g ∈ lastResidueLevel ϑ ↔
      (∀ x : (D.levelPlaces ϑ).ChosenIndex, g (Sum.inl x) = 1) ∧
      ∀ x : (D.levelPlaces ϑ).TwistIndex, g (Sum.inr x) ∈ parabolic (blockNumber D.m) := by sorry

lemma eq_one_of_mem_lastResidueLevel (ϑ : D.TameChar) {g : LevelReductionsY ϑ D.m}
    (hg : g ∈ lastResidueLevel ϑ) (x : (D.levelPlaces ϑ).ChosenIndex) :
    g (Sum.inl x) = 1 := by sorry

lemma mem_parabolic_of_mem_lastResidueLevel (ϑ : D.TameChar) {g : LevelReductionsY ϑ D.m}
    (hg : g ∈ lastResidueLevel ϑ)
    (x : (D.levelPlaces ϑ).ChosenIndex ⊕ (D.levelPlaces ϑ).TwistIndex) :
    g x ∈ parabolic (blockNumber D.m) := by sorry

abbrev lastLevel (ϑ : D.TameChar) : Subgroup (Gf D.E (D.Y D.m)) :=
  levelOf (D.levelPlaces ϑ).placeAt (lastResidueLevel ϑ)

def lowerChainUpTo (ϑ : D.TameChar) (j : ℕ) : D.principalForms (D.spaceY 0) →ₗ[ℂ] D.FormY j :=
  compUpTo (liftY ϑ) j ∘ₗ (D.principalForms (D.spaceY 0)).subtype

def lowerChain (ϑ : D.TameChar) :
    D.principalForms (D.spaceY 0) →ₗ[ℂ] AlgForm (D.Y D.m) D.columnsY (D.lastEntry D.m) :=
  (toAlgForm (D.spaceY D.m) D.isHCParam_paramY).toLinearMap ∘ₗ lowerChainUpTo ϑ D.m

lemma det_toSquareBlock_toBlocks₁₁ (j : ℕ) {R : Type*} [CommRing R]
    (M : Matrix (D.Y (j + 1)) (D.Y (j + 1)) R) (l : Fin (j + 1)) :
    (M.toBlocks₁₁.toSquareBlock (blockNumber j) l).det =
      (M.toSquareBlock (blockNumber (j + 1)) l.castSucc).det := by sorry

lemma det_eq_det_toBlocks₁₁_mul (j : ℕ) {R : Type*} [CommRing R]
    {M : Matrix (D.Y (j + 1)) (D.Y (j + 1)) R} (hM : M.BlockTriangular (blockNumber (j + 1))) :
    M.det = M.toBlocks₁₁.det * (M.toSquareBlock (blockNumber (j + 1)) (last (j + 1))).det := by sorry

lemma formRep_liftY (ϑ : D.TameChar) (j : ℕ)
    (h_arr : IsArrow (thetaKernelY ϑ j) (typeKernel (D.paramY j) (D.signsY j))
      (typeKernel (D.paramY (j + 1)) (D.signsY (j + 1))) (datumY ϑ j))
    {k : stdLevel D.E (D.Y (j + 1))} {k' : stdLevel D.E (D.Y j)}
    {g : LevelReductionsY ϑ (j + 1)} {g' : LevelReductionsY ϑ j}
    (hk : stdLevel.reduceFamily (D.levelPlaces ϑ).placeAt k = g)
    (hk' : stdLevel.reduceFamily (D.levelPlaces ϑ).placeAt k' = g')
    (h_incl : ∀ x : (D.levelPlaces ϑ).ChosenIndex ⊕ (D.levelPlaces ϑ).TwistIndex,
      (g x).val.submatrix id (D.inclY j) =
        inclMatrix (ResField ((D.levelPlaces ϑ).placeAt x)) (D.inclY j) * (g' x).val)
    (z : D.FormY j) :
    (D.spaceY (j + 1)).formRep (typeKernel (D.paramY (j + 1)) (D.signsY (j + 1))) k.val
        (liftY ϑ j z) =
      (∏ x : (D.levelPlaces ϑ).ChosenIndex ⊕ (D.levelPlaces ϑ).TwistIndex,
          chainTamePart ϑ j ((D.levelPlaces ϑ).placeAt x) (g x).val.det /
            chainTamePart ϑ j ((D.levelPlaces ϑ).placeAt x) (g' x).val.det) •
        liftY ϑ j ((D.spaceY j).formRep (typeKernel (D.paramY j) (D.signsY j)) k'.val z) := by sorry

lemma formRep_lowerChainUpTo_eq_lowerChainUpTo_smul (ϑ : D.TameChar) {j : ℕ} (hj : j ≤ D.m)
    (s : D.chosenGL)
    (y : D.principalForms (D.spaceY 0)) (k : stdLevel D.E (D.Y j)) (g : LevelReductionsY ϑ j)
    (hk : stdLevel.reduceFamily (D.levelPlaces ϑ).placeAt k = g)
    (h_tri : ∀ x : (D.levelPlaces ϑ).ChosenIndex ⊕ (D.levelPlaces ϑ).TwistIndex,
      (g x).val.BlockTriangular (blockNumber j))
    (h_first : ∀ x : (D.levelPlaces ϑ).ChosenIndex,
      (g (Sum.inl x)).val.submatrix (BlockIndex.firstBlock j) (BlockIndex.firstBlock j) =
        (s x).val) :
    (D.spaceY j).formRep (typeKernel (D.paramY j) (D.signsY j)) k.val (lowerChainUpTo ϑ j y) =
      lowerChainUpTo ϑ j
        ((∏ x : (D.levelPlaces ϑ).ChosenIndex ⊕ (D.levelPlaces ϑ).TwistIndex, ∏ l : Fin j,
            chainTamePart ϑ l ((D.levelPlaces ϑ).placeAt x)
              ((g x).val.toSquareBlock (blockNumber j) l.succ).det) •
          D.principalRep (D.spaceY 0) s y) := by sorry

lemma algFormRep_lowerChain (ϑ : D.TameChar) (s : D.chosenGL) (y : D.principalForms (D.spaceY 0))
    (k : stdLevel D.E (D.Y D.m)) (g : LevelReductionsY ϑ D.m)
    (hk : stdLevel.reduceFamily (D.levelPlaces ϑ).placeAt k = g)
    (h_tri : ∀ x : (D.levelPlaces ϑ).ChosenIndex ⊕ (D.levelPlaces ϑ).TwistIndex,
      (g x).val.BlockTriangular (blockNumber D.m))
    (h_first : ∀ x : (D.levelPlaces ϑ).ChosenIndex,
      (g (Sum.inl x)).val.submatrix (BlockIndex.firstBlock D.m) (BlockIndex.firstBlock D.m) =
        (s x).val) :
    algFormRep D.columnsY (D.lastEntry D.m) k.val (lowerChain ϑ y) =
      (∏ x : (D.levelPlaces ϑ).ChosenIndex ⊕ (D.levelPlaces ϑ).TwistIndex, ∏ l : Fin D.m,
          chainTamePart ϑ l ((D.levelPlaces ϑ).placeAt x)
            ((g x).val.toSquareBlock (blockNumber D.m) l.succ).det) •
        lowerChain ϑ (D.principalRep (D.spaceY 0) s y) := by sorry

def lastLevelChar (ϑ : D.TameChar) : lastResidueLevel ϑ →* ℂ :=
  ∏ x : (D.levelPlaces ϑ).ChosenIndex ⊕ (D.levelPlaces ϑ).TwistIndex, ∏ l : Fin D.m,
    (chainTamePart ϑ l ((D.levelPlaces ϑ).placeAt x)).toMonoidHom.comp
      (detMonoidHom.comp
        ((coeHom _).comp
          ((blockHom (blockNumber D.m) l.succ).comp
            ((Pi.evalMonoidHom _ x).restrict fun _ hg ↦
              mem_parabolic_of_mem_lastResidueLevel ϑ hg x))))

lemma lowerChain_mem_levelSpace (ϑ : D.TameChar) (y : D.principalForms (D.spaceY 0)) :
    lowerChain ϑ y ∈ levelSpace (algFormRep D.columnsY (D.lastEntry D.m))
      (lastLevel ϑ)
      ((lastLevelChar ϑ).comp (levelOf.reduction (D.levelPlaces ϑ).placeAt
        (lastResidueLevel ϑ))) := by sorry

def lowerChainAtLevel (ϑ : D.TameChar) :
    D.principalForms (D.spaceY 0) →ₗ[ℂ]
      LevelForm (D.levelPlaces ϑ) (lastResidueLevel ϑ) (lastLevelChar ϑ) D.columnsY
        (D.lastEntry D.m) :=
  (lowerChain ϑ).codRestrict _ (lowerChain_mem_levelSpace ϑ)

def firstBlockLift (ϑ : D.TameChar) (s : D.chosenGL) :
    stdLevel D.E (BlockIndex D.RowIndex (Fin D.t) D.m) :=
  liftResidue (firstBlockHom (D.levelPlaces ϑ) (BlockIndex.firstBlock (T := Fin D.t) D.m) s)

lemma lowerChain_principalRep (ϑ : D.TameChar) (s : D.chosenGL)
    (y : D.principalForms (D.spaceY 0)) :
    lowerChain ϑ (D.principalRep (D.spaceY 0) s y) =
      algFormRep D.columnsY (D.lastEntry D.m) (firstBlockLift ϑ s) (lowerChain ϑ y) := by sorry

end New.Data

end RowChain

end
