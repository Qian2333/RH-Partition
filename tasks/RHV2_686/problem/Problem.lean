import Lib.Weil.CompactLift.DefiniteThetaLift
import New.Determinant.Norms.VectorKernel
import New.UpperBound.Kernels.JetConjugatesAndBounds

noncomputable section

namespace New

open NumberField (InfinitePlace)

section CharacterLift

open «GL» MvPolynomial Matrix Fintype Space Exchange Rows DescentPair

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]

lemma LevelPlaces.LevelForm.inner_eq_petersson {s : n → ℤˣ} (V : Space E n s)
    {κ : NumberField.InfinitePlace E → ℕ → ℕ} {e : NumberField.InfinitePlace E → ℤ}
    {l : NumberField.InfinitePlace E → n → ℤ} [V.IsStd] (h_param : IsHCParam κ e l)
    {S : LevelPlaces E}
    {H : Subgroup ((i : S.ChosenIndex ⊕ S.TwistIndex) → GL n (ResField (S.placeAt i)))} {χ : H →* ℂ}
    (φ φ' : S.LevelForm H χ κ e) :
    inner ℂ φ φ' =
      (levelOf S.placeAt H).relIndex (stdLevel E n) * card (WeylIndex n κ) *
        V.petersson (ofAlgForm l s φ.val) (ofAlgForm l s φ'.val) := by sorry

variable [WeilData E]

lemma nonempty_unit_embedding {α : Type} [h : Nonempty α] : Nonempty (Unit ↪ α) := by sorry

def arbitraryIndexEmbedding [h : Nonempty n] : Unit ↪ n := (nonempty_unit_embedding (h := h)).some

variable (E n) in

structure LValueData extends LevelPlaces E where

  rowLength : NumberField.InfinitePlace E → ℕ

  u1Char : AutChar E

  tamePart : (w : FinPlace E) → MulChar (ResField w) ℂ

  hasWeight : u1Char.HasWeight (fun τ : NumberField.InfinitePlace E ↦
    -(rowLength τ + card n / 2 : ℕ)) tamePart

  one_lt_card : 1 < card n

  unramified : ∀ w ∉ toLevelPlaces.places, tamePart w = 1

namespace LValueData

section Definitions

variable (X : LValueData E n)

abbrev descentPair : DescentPair E Unit n :=
  DescentPair.mk X.toLevelPlaces (signs := 1) (W := stdSpace E Unit)
    (incl := arbitraryIndexEmbedding (h := card_pos_iff.1 X.one_lt_card.le)) (numbering := 0)
    (colsPlus := fun τ ↦ Pi.single 1 (X.rowLength τ)) (colsMinus := 0) (u1Char := X.u1Char)
    (weight := fun τ ↦ -(X.rowLength τ + card n / 2 : ℕ)) (tamePart := X.tamePart)
      (hasWeight := X.hasWeight)
    (tame_eq_one := X.unramified) (rank_lt := X.one_lt_card)

section

omit [WeilData E]

omit [DecidableEq n] in

lemma descentPair_colsPlus_apply (τ : NumberField.InfinitePlace E) (k : ℕ) :
    X.descentPair.colsPlus τ k = if k = 1 then X.rowLength τ else 0 := by sorry

def kernelValue (c : ℂ) (f : 𝒮 (X.descentPair.W.hom (stdSpace E n))) (g : Gf E Unit) (h : Gf E n) :
    WeylIndexFamily (fun _ : NumberField.InfinitePlace E ↦ n) X.descentPair.columnCount → ℂ :=
  schurJet X.descentPair.columnCount (jetSeries (X.descentPair.W.hom (stdSpace E n)) c
    (X.descentPair.pairThetaKernel.ω ((1, g), 1, h) f)) *ᵥ 1

omit [DecidableEq n] in

lemma isLiftWeight : IsLiftWeight Unit n X.descentPair.columnCount (-X.rowLength ·) 0 := by sorry

instance charW_hasWeight : X.descentPair.charW.HasWeight X.descentPair.detExp 1 := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "n", "inst._@.New.OneLift.HeckeValues.CharacterLift.3180102700._hygCtx._hyg.4", "inst._@.New.OneLift.HeckeValues.CharacterLift.3180102700._hygCtx._hyg.7", "inst._@.New.OneLift.HeckeValues.CharacterLift.3180102700._hygCtx._hyg.10", "inst._@.New.OneLift.HeckeValues.CharacterLift.3180102700._hygCtx._hyg.16", "X"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

instance charV_hasWeight : X.descentPair.charV.HasWeight (-X.rowLength ·) X.tamePart := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "n", "inst._@.New.OneLift.HeckeValues.CharacterLift.3452178496._hygCtx._hyg.4", "inst._@.New.OneLift.HeckeValues.CharacterLift.3452178496._hygCtx._hyg.7", "inst._@.New.OneLift.HeckeValues.CharacterLift.3452178496._hygCtx._hyg.10", "inst._@.New.OneLift.HeckeValues.CharacterLift.3452178496._hygCtx._hyg.16", "X"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

abbrev liftKernel :
    Kernel Unit n X.descentPair.columnCount 0 X.descentPair.detExp ⊤
      ↥((stdSpace E Unit).hom (stdSpace E n)).finitePart :=
  thetaKernel X.isLiftWeight 1 X.charW_hasWeight X.charV_hasWeight ⊤

omit [DecidableEq n] in

@[simp]
lemma conjWeylRep_eq_one (x : GInf E X.descentPair.signs) :
    conjWeylRep X.descentPair.columnCount 0 x = 1 := by sorry

end

def kernelForm (g : Gf E Unit) : X.descentPair.FormV :=

  have h_level (k : X.descentPair.levelGroup) :
      rightRegular ℂ (Gf E n) _ k.1 (X.kernelValue 1 X.descentPair.blockDatum g) =
        X.descentPair.residueLevelChar.comp (levelOf.reduction ..) k •
          X.kernelValue 1 X.descentPair.blockDatum g := by
    ext h' i
    have h_omega : X.descentPair.pairThetaKernel.ω ((1, 1), 1, k.val) X.descentPair.blockDatum.val =
        X.descentPair.residueLevelChar.comp (levelOf.reduction ..) k •
          X.descentPair.blockDatum.val := by
      simpa using X.descentPair.omega_blockDatum_eq_smul 1 ⟨k, levelOf_le_stdLevel k.2⟩
        (levelOf.reduction _ _ k) (by simp [levelOf.reduction]; rfl)

    simpa [kernelValue, rep_apply_apply, smul_mulVec] using
      congr_fun (congr_fun (congr_arg (X.kernelValue 1 · g) h_omega) h') i

  ⟨⟨X.kernelValue 1 X.descentPair.blockDatum g,
    mem_smoothFunctions_of_eigen _ isOpen_levelOf h_level,
      fun γ h ↦ by simpa [Kernel.omega_omega] using!
        X.liftKernel.equivariant 1 γ (X.liftKernel.ω (g, h) X.descentPair.blockDatum) 1⟩,
    fun k ↦ Subtype.ext (h_level k)⟩

abbrev chosenLevel : Subgroup (Gf E Unit) := levelOf (n := Unit) X.chosenPlace ⊥

def trivialLift : X.descentPair.FormV := stdClassSum X.chosenLevel X.kernelForm

end Definitions

lemma kernelForm_invariant (X : LValueData E n) :
    stdRatPoints.FixesLeft X.kernelForm ∧ X.chosenLevel ≤ rightStabilizer X.kernelForm := by sorry

lemma trivialLift_eq_stdClassSum_translate (X : LValueData E n) (z : Gf E Unit) :
    X.trivialLift = stdClassSum X.chosenLevel fun g : Gf E Unit ↦ X.kernelForm (g * z) := by sorry

omit [WeilData E] in

lemma toPoly_eq_rename_fockPoly (X : LValueData E n)
    (η : WeylIndex n (mixedWeight n X.descentPair.colsPlus X.descentPair.colsMinus) → ℂ) :
    toPoly (fun _ : NumberField.InfinitePlace E ↦ n)
        (mixedWeight n X.descentPair.colsPlus X.descentPair.colsMinus) η =
      rename (fun ((τ, a, _) : NumberField.InfinitePlace E × n × Unit) ↦ (⟨τ, a⟩, 0))
        (X.descentPair.fockPoly η) := by sorry

omit [WeilData E] in

lemma fockPoly_eq_schurCoeffPoly (X : LValueData E n)
    (η : WeylIndex n (mixedWeight n X.descentPair.colsPlus X.descentPair.colsMinus) → ℂ) :
    X.descentPair.fockPoly η = schurCoeffPoly (η ᵥ* weylGramOver) 1 := by sorry

seal Finset.univ in

lemma theta_pairThetaKernel_omega_fockDatum (X : LValueData E n) (x : GInf E X.descentPair.signs)
    (η : WeylIndex n (mixedWeight n X.descentPair.colsPlus X.descentPair.colsMinus) → ℂ)
    (y : GInf E (1 : n → ℤˣ)) (g : Gf E Unit) (h : Gf E n) :
    Space.θ (X.descentPair.W.hom (stdSpace E n))
        (X.descentPair.pairThetaKernel.ω ((x, g), y, h) (X.descentPair.fockDatum η)) =
      gramForm (star η)
        (conjWeylRep (mixedWeight n X.descentPair.colsPlus X.descentPair.colsMinus)
          X.descentPair.detExp y⁻¹
          (X.kernelForm g h)) := by sorry

seal Finset.sum in

lemma kernelForm_of_rowLength_eq_zero (X : LValueData E n) (g : Gf E Unit) (h : Gf E n)
    (h_rowLength : X.rowLength = 0) (i : WeylIndex n X.descentPair.columnCount) :
    X.kernelForm g h i = modKernel (stdSpace E Unit) (stdSpace E n) 1
      X.descentPair.charV (X.levelModulus 2) (fun Y : Matrix n Unit (X.levelModulus 2).ResidueRing ↦
        X.descentPair.residueBlockDatum fun j :
          X.descentPair.ChosenIndex ⊕ X.descentPair.TwistIndex ↦
          Y.map (levelResidueAt j)) 1 (1, g) (1, h) := by sorry

lemma kernelForm_eq_vectorKernelForm (X : LValueData E n) (x : GInf E X.descentPair.signs)
    (g : Gf E Unit) :
    X.kernelForm g = X.descentPair.vectorKernelForm (x, g) := by sorry

lemma normalizedDescent_eq_inner_kernelForm (X : LValueData E n) (x : GInf E X.descentPair.signs)
    (y : X.descentPair.FormV) (g : Gf E Unit) :
    X.descentPair.normalizedDescent y (x, g) = inner ℂ (X.kernelForm g) y := by sorry

lemma inner_trivialLift (X : LValueData E n) (z : Gf E Unit) (y : X.descentPair.FormV) :
    inner ℂ X.trivialLift y =
      stdClassSum X.chosenLevel fun g : Gf E Unit ↦
        X.descentPair.normalizedDescent y (1, g * z) := by sorry

omit [DecidableEq n] [WeilData E] in

lemma hookNumber_eq_prod_factorial (X : LValueData E n) :
    hookNumber X.descentPair.columnCount (rankAt fun _ ↦ n) =
      ∏ τ : NumberField.InfinitePlace E, (X.rowLength τ).factorial := by sorry

lemma schurJet_jetSeries_eq_kernelForm (X : LValueData E n) (c : ℂ) (g : Gf E Unit) (h : Gf E n)
    (i : WeylIndex n X.descentPair.columnCount) :
    (schurJet X.descentPair.columnCount (jetSeries ((stdSpace E Unit).hom (stdSpace E n)) c
        (pairWeil (stdSpace E Unit) (stdSpace E n) X.descentPair.charW X.descentPair.charV
          ((1, g), 1, h)
          X.descentPair.blockDatum)) *ᵥ 1) i =
      c ^ (∑ τ : NumberField.InfinitePlace E, X.rowLength τ) * X.kernelForm g h i := by sorry

end LValueData

end CharacterLift

section DescentPairHecke

variable {E r n : Type} [Field E] [CMType E] [WeilData E] [Fintype r] [DecidableEq r] [Fintype n]

omit [WeilData E] in

lemma LValueData.isHCParam_zero (X : LValueData E n) :
    IsHCParam X.descentPair.columnCount 0 (0 : NumberField.InfinitePlace E → Unit → ℤ) := by sorry

omit [WeilData E] in

lemma LValueData.fitsParams_descentPair (X : LValueData E n) : X.descentPair.FitsParams 0 := by sorry

lemma DescentPair.heckePolyOnForms_liftHeckeRoot_eq_zero {O : DescentPair E r n} {w : FinPlace E}
    (hw : star w ≠ w) (hw_level : w ∉ O.places.conjClosure) [DecidableEq n] {y : O.FormV}
    {z : FinPlace E → ℕ → ℂ} (h_lifts : O.HasLiftHeckePolynomial y z) :
    O.heckePolyOnForms hw hw_level (O.liftHeckeRoot w) y = 0 := by sorry

end DescentPairHecke

section CharacterLiftGalois

open Matrix Finset Fintype Space Prod G Rows Parameters

lemma schurJet_rename_perm {Φ n : Type} [Fintype Φ] [DecidableEq Φ] [Fintype n] [DecidableEq n]
    {κ : Φ → ℕ → ℕ} (hκ : FitsRanks (fun _ : Φ ↦ Unit) (fun _ : Φ ↦ n) κ) (e : Equiv.Perm Φ)
    (F : MvPowerSeries (Φ × n × Unit) ℂ) :
    schurJet κ (F.rename (Prod.map e.symm id)) =
      (schurJet (fun τ : Φ ↦ κ (e.symm τ)) F).submatrix (e.piCongrLeft' _) (e.piCongrLeft' _) := by sorry

lemma onHom_mul_scalarFin_inv {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    (g : Gf E Unit) (h : Gf E n) (z : unitary (𝔸f E)) :
    G.onHom (s := 1) (s' := 1) ((1, g * scalarFin Unit z⁻¹), 1, h) =
      G.onHom ((1, g), 1, h) * (1, scalarFin (n × Unit) z) := by sorry

abbrev stdLineHom (E n : Type) [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n] :
    Space E (n × Unit) (homSigns 1 1) := (stdSpace E Unit).hom (stdSpace E n)

lemma LValueData.map_pairWeilFinite_blockDatum {P : Parameters} {s : ℕ} {n : Type} [Fintype n]
    [DecidableEq n] {σ : Gal(ℂ/K P)} {b : 𝔸f (P.E s)} {l : ℂ} {z : unitary (𝔸f (P.E s))}
    {L : 𝒮 (stdLineHom (P.E s) n) →ₛₗ[(σ : ℂ →+* ℂ)] 𝒮 (stdLineHom (P.E s) n)}
    (hL_scale : (stdLineHom (P.E s) n).ScalesTranslations σ b L)
    (X : LValueData (P.E s) n) (h_no_twist : IsEmpty X.TwistIndex)
    (hL_schrodinger : ∀ Ψ : (n × Unit → 𝔸f (P.E s)) → ℂ, IsSchwartzBruhat X.places Ψ →
      L ((stdLineHom (P.E s) n).schrodingerOp X.places Ψ (stdLineHom (P.E s) n).vacElem) =
        l • (stdLineHom (P.E s) n).ω (1, scalarFin (n × Unit) z)
          ((stdLineHom (P.E s) n).schrodingerOp X.places (σ ∘ Ψ) (stdLineHom (P.E s) n).vacElem))
    {m : ℕ} (hm : Fintype.card n = 2 * m)
    (Y : LValueData (P.E s) n) (hY_places : Y.toLevelPlaces = X.toLevelPlaces)
    (hY_char : ∀ u : unitary (𝔸 (P.E s)), (u : 𝔸 (P.E s)).fst = 1 →
      Y.u1Char.val u = σ (X.u1Char.val u))
    (g : Gf (P.E s) Unit) (h : Gf (P.E s) n) :
    L (pairWeilFinite X.descentPair.W (stdSpace (P.E s) n) X.descentPair.charW X.descentPair.charV
        (g, h) X.descentPair.blockDatum) =
      (l * Y.descentPair.charV.val (detFin 1 (scalarFin Unit z⁻¹)) *
          multiplierRatio σ (G.onHom (s := X.descentPair.signs) (s' := 1) (1, 1, h)).snd) •
        pairWeil (stdSpace (P.E s) Unit) (stdSpace (P.E s) n) Y.descentPair.charW
          Y.descentPair.charV ((1, g * scalarFin Unit z⁻¹), 1, h) Y.descentPair.blockDatum := by sorry

lemma LValueData.map_trivialLift {P : Parameters} {s : ℕ} (n : Type) [Fintype n] [DecidableEq n]
    (S : LevelPlaces (P.E s)) (h_no_twist : IsEmpty S.TwistIndex) (σ : Gal(ℂ/K P)) :
    ∃ (t l : ℂ) (u : unitary (𝔸 (P.E s))),
      ‖t‖ = (√(P.bigOmega s))⁻¹ ∧
      l ≠ 0 ∧
      ∀ {X : LValueData (P.E s) n} {e : Equiv.Perm (NumberField.InfinitePlace (P.E s))}
        {μ : AutChar (P.E s)} {ψ : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ} {m : ℕ}
        (hμ_weight : μ.HasWeight
          (fun τ : NumberField.InfinitePlace (P.E s) ↦
            -(X.rowLength (e.symm τ) + Fintype.card n / 2 : ℕ)) ψ)
        (hψ_unramified : ∀ w : FinPlace (P.E s), w ∉ X.places → ψ w = 1)
        (_hX_places : X.toLevelPlaces = S),
        let Y : LValueData (P.E s) n :=
          { toLevelPlaces := X.toLevelPlaces
            rowLength := fun τ : NumberField.InfinitePlace (P.E s) ↦ X.rowLength (e.symm τ)
            u1Char := μ
            tamePart := ψ
            hasWeight := hμ_weight
            one_lt_card := X.one_lt_card
            unramified := hψ_unramified }
        ∀ (_hm : Fintype.card n = 2 * m) (_he : placePerm s σ = e)
          (_hμ : ∀ v : unitary (𝔸 (P.E s)), (v : 𝔸 (P.E s)).fst = 1 →
            μ.val v = σ (X.u1Char.val v))
          (h : Gf (P.E s) n) (i : WeylIndex n X.descentPair.columnCount),
          σ ((P.jetScale s ^ (∑ τ : NumberField.InfinitePlace (P.E s), X.rowLength τ) •
              X.trivialLift) h i) =
            (t ^ ∑ τ : NumberField.InfinitePlace (P.E s), X.rowLength τ) *
              (l * Y.descentPair.charV.val u) *
              multiplierRatio σ (G.onHom (s := X.descentPair.signs) (s' := 1) (1, 1, h)).snd *
              Y.trivialLift h fun τ : NumberField.InfinitePlace (P.E s) ↦ i (e.symm τ) := by sorry

end CharacterLiftGalois

end New

end
