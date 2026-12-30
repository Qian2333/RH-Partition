import Lib.Adelic.Hecke.ClassSums
import Lib.General.LinearAlgebra.HermiteForm

noncomputable section

section IwahoriDefs

open Finset Units Equiv Matrix WithZero Valued IsLocalRing PEquiv

namespace New

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] (σ : Perm n) {O : Subring R}

abbrev permGL : Perm n →* GL n R := permMatrixHom.toHomUnits

lemma permGL_mem_intGL : permGL σ ∈ intGL n O := by sorry

lemma diagGL_mul_permGL (t : n → Rˣ) (σ : Perm n) :
    diagGL t * permGL σ = permGL σ * diagGL (t ∘ σ) := by sorry

variable {i j : n} (hij : i ≠ j) {F : Type*} [Field F] [Valued F ℤᵐ⁰]

lemma permGL_mul_transvectionGL (hij : i ≠ j) (a : R) :
    permGL σ * transvectionGL hij a = transvectionGL (σ.injective.ne hij) a * permGL σ := by sorry

open scoped Classical in
instance : IsLocalRing 𝒪[F] := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["F", "inst._@.Lib.LocalGL.Iwahori.ParahoricStructure.2469580159._hygCtx._hyg.25", "inst._@.Lib.LocalGL.Iwahori.ParahoricStructure.2469580159._hygCtx._hyg.28"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

@[simp high]
lemma residue_eq_zero_iff_valuation_lt_one {a : 𝒪[F]} : residue 𝒪[F] a = 0 ↔ v a.val < 1 := by sorry

@[local simp]
lemma residue_eq_one_iff_valuation_sub_one_lt_one {a : 𝒪[F]} :
    residue 𝒪[F] a = 1 ↔ v (a.val - 1) < 1 := by sorry

variable {g : GL n F} [CompactSpace 𝒪[F]] (P : GL n F → Prop) [LinearOrder n]

instance : Finite 𝓀[F] := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["F", "inst._@.Lib.LocalGL.Iwahori.ParahoricStructure.2619073402._hygCtx._hyg.25", "inst._@.Lib.LocalGL.Iwahori.ParahoricStructure.2619073402._hygCtx._hyg.28", "inst._@.Lib.LocalGL.Iwahori.ParahoricStructure.2619073402._hygCtx._hyg.46"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

def residuePreimage (H : Subgroup (GL n (IsLocalRing.ResidueField 𝒪[F])))
    (e : ∀ k : intGL n 𝒪[F], intGL.map (residue 𝒪[F]) k ∈ H ↔ P k) :
    OpenSubgroup (GL n F) where
  toSubgroup :=
    ((H.comap (intGL.map (residue 𝒪[F]))).map (intGL n 𝒪[F]).subtype).copy {g ∈ intGL n 𝒪[F] | P g}
      (by aesop)
  isOpen' := by

    have h_ball_open : IsOpen ((v.ltSubmodule 1 : Submodule v.integer F) : Set F) := by

      simpa using! isOpen_ball F 1
    refine Subgroup.isOpen_mono (H₁ := congruenceGL (v.ltSubmodule 1) id)
      (fun g ⟨hg_int, hg_cong⟩ ↦ ?_) (isOpen_congruenceGL (isOpen_integer F) h_ball_open)
    have h_residue : intGL.map (residue 𝒪[F]) ⟨g, hg_int⟩ = 1 := by

      simpa [intGL.map_eq_one, -_root_.map_sub] using hg_cong
    exact ⟨hg_int, (e ⟨g, hg_int⟩).mp (by simp only [h_residue, one_mem])⟩

def blockParahoric {N : ℕ} (b : ℕ → ℕ) : Subgroup (GL (Fin N) F) :=
  (residuePreimage (fun g : GL (Fin N) F ↦ ∀ i j : Fin N, b j < b i → v (g i j) < 1)
    (parabolic fun i : Fin N ↦ b i.1) (by simp [parabolic, BlockTriangular])).toSubgroup

def dominantTorus : Submonoid (n → Fˣ) where
  carrier := {t : n → Fˣ | Monotone fun i : n ↦ v (t i : F)}
  mul_mem' := by simpa using .mul'
  one_mem' := by tauto

variable {P} (ρ : Rep ℂ (GL n F)) [IsSmoothRep ρ.ρ] (ξ : (n → Fˣ) →* ℂˣ) (l : ρ →ₗ[ℂ] ℂ)

omit [LinearOrder n] in

lemma isCompact_residuePreimage {H : Subgroup (GL n (IsLocalRing.ResidueField 𝒪[F]))}
    {hP : ∀ k : intGL n 𝒪[F], intGL.map (residue 𝒪[F]) k ∈ H ↔ P k} :
    IsCompact (residuePreimage P H hP).carrier := by sorry

instance {N : ℕ} {b : ℕ → ℕ} : CompactSpace (blockParahoric (F := F) (N := N) b) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["F", "inst._@.Lib.LocalGL.Iwahori.ParahoricStructure.2508382752._hygCtx._hyg.25", "inst._@.Lib.LocalGL.Iwahori.ParahoricStructure.2508382752._hygCtx._hyg.28", "inst._@.Lib.LocalGL.Iwahori.ParahoricStructure.2508382752._hygCtx._hyg.46", "N", "b"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

def proIwahori : Subgroup (GL n F) :=
  (residuePreimage
    (fun g : GL n F ↦ (∀ i j : n, j < i → v (g i j) < 1) ∧ ∀ i : n, v (g i i - 1) < 1)
    (unitriangular id (IsLocalRing.ResidueField 𝒪[F])) (by
      simp [apply_ite, Matrix.one_apply, mem_intGL_iff_det]
      grind)).toSubgroup

instance : CompactSpace (proIwahori : Subgroup (GL n F)) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["n", "inst._@.Lib.LocalGL.Iwahori.ParahoricStructure.817093371._hygCtx._hyg.4", "inst._@.Lib.LocalGL.Iwahori.ParahoricStructure.817093371._hygCtx._hyg.7", "F", "inst._@.Lib.LocalGL.Iwahori.ParahoricStructure.817093371._hygCtx._hyg.25", "inst._@.Lib.LocalGL.Iwahori.ParahoricStructure.817093371._hygCtx._hyg.28", "inst._@.Lib.LocalGL.Iwahori.ParahoricStructure.817093371._hygCtx._hyg.46", "inst._@.Lib.LocalGL.Iwahori.ParahoricStructure.817093371._hygCtx._hyg.60"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

omit [CompactSpace 𝒪[F]] in
lemma isOpen_proIwahori : (proIwahori : Subgroup (GL n F)).IsOpen := by sorry

abbrev IsExponent : Prop :=
  ∀ ⦃t : n → Fˣ⦄, t ∈ dominantTorus →
    ∀ x : ρ, l (ρ (diagGL t) (compactMean ρ.ρ proIwahori x)) = ξ t * l x

structure IsIwahoriEigen (x : ρ) : Prop where

  ne_zero : x ≠ 0

  mem_levelSpace : x ∈ levelSpace ρ.ρ proIwahori

  compactMean_eq_smul : ∀ t ∈ dominantTorus,
    compactMean ρ.ρ proIwahori (ρ (diagGL t) x) = (ξ t).val • x

def normAbsChar : Fˣ →* ℂˣ :=
  MonoidHom.mk' (fun x ↦ Units.mk0 (Nat.card 𝓀[F] : ℂ) NeZero.out ^ (v x.1).log)
    (by simp [_root_.zpow_add])

def torusChar {N : ℕ} : (Fin N → Fˣ →* ℂˣ) ≃ ((Fin N → Fˣ) →* ℂˣ) :=
  (Equiv.mulRight fun i : Fin N ↦ normAbsChar (F := F) ^ i.rev.1).trans
    (Pi.monoidHomMulEquiv (fun _ ↦ Fˣ) (ℂˣ)).symm.toEquiv

@[simp]
lemma torusChar_mulSingle {N : ℕ} {θ : Fin N → Fˣ →* ℂˣ} (i : Fin N) (x : Fˣ) :
    torusChar θ (Pi.mulSingle i x) = θ i x * normAbsChar x ^ i.rev.val := by sorry

variable {ρ} {t t' : n → Fˣ} {x : ρ}

omit [CompactSpace 𝒪[F]] in

lemma exists_proIwahori_coe_eq_of_residue_unitriangular (M : Matrix n n F)
    (hM_int : ∀ i j : n, v (M i j) ≤ 1) (hM_below : ∀ i j : n, j < i → v (M i j) < 1)
    (hM_diag : ∀ i : n, v (M i i - 1) < 1) :
    ∃ g ∈ proIwahori, g.val = M := by sorry

omit [CompactSpace 𝒪[F]] in

lemma exists_proIwahori_coe_eq (M : Matrix n n F) (hM_int : ∀ i j : n, v (M i j) ≤ 1)
    (hM_tri : (∀ i j : n, j < i → v (M i j) < 1) ∧ ∀ i : n, v (M i i - 1) < 1) :
    ∃ g ∈ proIwahori, g.val = M := by sorry

omit [CompactSpace 𝒪[F]] in

@[local simp]
lemma mem_proIwahori :
    g ∈ proIwahori ↔
      (∀ i j : n, v (g i j) ≤ 1) ∧
      (∀ i : n, ∀ j < i, v (g i j) < 1) ∧
      ∀ i : n, v (g i i - 1) < 1 := by sorry

section

omit [CompactSpace 𝒪[F]]

lemma mem_proIwahori_iff_of_unitriangular (hg_tri : g ∈ unitriangular id F) :
    g ∈ proIwahori ↔ ∀ i j : n, i < j → v (g i j) ≤ 1 := by sorry

lemma transvectionGL_mem_proIwahori {a : F} (ha : v a < 1 ∨ v a ≤ 1 ∧ i < j) :
    transvectionGL hij a ∈ proIwahori := by sorry

omit [LinearOrder n] in

lemma diagGL_mem_intGL (ht_unit : ∀ i : n, v (t i : F) = 1) : diagGL t ∈ intGL n 𝒪[F] := by sorry

lemma v_diag_eq_one_of_mem_proIwahori (hg : g ∈ proIwahori) (j : n) : v (g j j) = 1 := by sorry

lemma exists_row_reduction (g : GL n F) (s : Finset n) :
    ∃ m : GL n F,
      g / m ∈ unitriangular id F ∧
      (g ∈ proIwahori → m ∈ proIwahori) ∧
      ∃ p : n → n, ∀ i ∈ s,
        m i (p i) ≠ 0 ∧
        (∀ l : n, v (m i l) < v (m i (p i)) ∨ v (m i l) = v (m i (p i)) ∧ p i ≤ l) ∧
        ∀ r < i, m r (p i) = 0 := by sorry

lemma exists_iwasawa_bruhat (g : GL n F) :
    ∃ u ∈ unitriangular id F,

      (∃ (t : n → Fˣ) (σ : Perm n), (diagGL t * permGL σ)⁻¹ * (u⁻¹ * g) ∈ proIwahori) ∧

      (g ∈ proIwahori → u ∈ proIwahori ∧ ∀ i j : n, i < j → (u⁻¹ * g) i j = 0) := by sorry

lemma diagGL_conj_mem_proIwahori (hg : g ∈ proIwahori)
    (hg_tri : (g : Matrix n n F).BlockTriangular fun i : n ↦ v (t i : F)) :
    diagGL t * g * (diagGL t)⁻¹ ∈ proIwahori := by sorry

lemma exists_unipotent_conj_mem_proIwahori (ht : t ∈ dominantTorus) (hg : g ∈ proIwahori) :
    ∃ u ∈ unitriangular id F ⊓ proIwahori, (diagGL t)⁻¹ * (u⁻¹ * g) * diagGL t ∈ proIwahori := by sorry

lemma conj_unitriangular_mem_proIwahori (ht : t ∈ dominantTorus)
    (hu : g ∈ unitriangular id F ⊓ proIwahori) :
    diagGL t * g * (diagGL t)⁻¹ ∈ proIwahori := by sorry

end

@[local simp]
lemma compactMean_diagGL_compactMean_diagGL (ht : t ∈ dominantTorus) (ht' : t' ∈ dominantTorus)
    (hx : x ∈ levelSpace ρ.ρ proIwahori) :
    compactMean ρ.ρ proIwahori (ρ (diagGL t) (compactMean ρ.ρ proIwahori (ρ (diagGL t') x))) =
      compactMean ρ.ρ proIwahori (ρ (diagGL (t * t')) x) := by sorry

variable (ρ)

def iwahoriHeckeHom :
    dominantTorus (n := n) (F := F) →* Module.End ℂ (levelSpace ρ.ρ proIwahori) where
  toFun t :=
    (compactMean ρ.ρ proIwahori * ρ (diagGL t)).restrict fun _ _ ↦ compactMean_mem_levelSpace _
  map_one' := by
    ext
    simp [compactMean_eq_self]
  map_mul' _ _ := by
    ext
    simp [compactMean_diagGL_compactMean_diagGL]

end New

end IwahoriDefs

section CyclicSubrep

open Submodule

namespace New

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)

abbrev cyclicSpan (y : V) : Submodule ℂ V := span ℂ (Set.range fun g : G ↦ ρ g y)

variable {ρ} {y : V} {K : Subgroup G}

lemma self_mem_cyclicSpan : y ∈ cyclicSpan ρ y := by sorry

lemma apply_mem_cyclicSpan (g : G) : ∀ x ∈ cyclicSpan ρ y, ρ g x ∈ cyclicSpan ρ y := by sorry

variable [TopologicalSpace G] [IsTopologicalGroup G]

lemma compactMean_mem_cyclicSpan [IsSmoothRep ρ] [CompactSpace K] (g : G) {x : V}
    (hx : x ∈ cyclicSpan ρ y) : compactMean ρ K (ρ g x) ∈ cyclicSpan ρ y := by sorry

end New

namespace New

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
  [TopologicalSpace G] [IsTopologicalGroup G]

def smoothVectors : Submodule ℂ V where
  carrier := {x : V | ∀ᶠ g : G in nhds 1, ρ g x = x}
  add_mem' hx hy := (hx.and hy).mono fun g ⟨hgx, hgy⟩ ↦ by rw [map_add, hgx, hgy]
  zero_mem' := by simp
  smul_mem' c x hx := hx.mono fun g hgx ↦ by rw [map_smul, hgx]

def smoothVectorRep : Representation ℂ G (smoothVectors ρ) :=
  ρ.subrepresentation (smoothVectors ρ) fun a x hx ↦ by

    have h_conj : ∀ᶠ g : G in nhds 1, ρ (a⁻¹ * g * a) x = x :=
      ((continuous_const_mul a⁻¹).mul_const a).tendsto 1 (by simpa)
    exact h_conj.mono (by simp [Representation.inv_apply_eq_iff])

instance : IsSmoothRep (smoothVectorRep ρ) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["G", "V", "inst._@.Lib.LocalGL.Iwahori.ParahoricStructure.748790620._hygCtx._hyg.4", "inst._@.Lib.LocalGL.Iwahori.ParahoricStructure.748790620._hygCtx._hyg.7", "inst._@.Lib.LocalGL.Iwahori.ParahoricStructure.748790620._hygCtx._hyg.10", "ρ", "inst._@.Lib.LocalGL.Iwahori.ParahoricStructure.748790620._hygCtx._hyg.22", "inst._@.Lib.LocalGL.Iwahori.ParahoricStructure.748790620._hygCtx._hyg.25"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

end New

end CyclicSubrep

section IwahoriConjugation

open Matrix WithZero Valued GeneralLinearGroup DoubleCoset Filter

namespace New

variable {F F' : Type*} {N : ℕ} [Field F] [Valued F ℤᵐ⁰] [Field F']
  [Valued F' ℤᵐ⁰] {g : GL (Fin N) F} {t : Fin N → Fˣ}

abbrev iwahoriDoubleCoset (t : Fin N → Fˣ) : Set (GL (Fin N) F) :=
  doubleCoset (diagGL t) (proIwahori : Subgroup (GL (Fin N) F))
    (proIwahori : Subgroup (GL (Fin N) F))

lemma diagGL_mem_proIwahori : diagGL t ∈ proIwahori ↔ ∀ i : Fin N, v ((t i : F) - 1) < 1 := by sorry

lemma map_mem_proIwahori_iff_of_isEquiv {ι : F →+* F'} (h_equiv : (v.comap ι).IsEquiv v) :
    g.map ι ∈ proIwahori ↔ g ∈ proIwahori := by sorry

lemma eventually_v_mul_pow_le_one (ht : StrictMono fun i : Fin N ↦ v (t i : F))
    (a : Fin N → Fin N → F) :
    ∀ᶠ k : ℕ in atTop, ∀ i j : Fin N, i < j → v (t i ^ k / t j ^ k * a i j) ≤ 1 := by sorry

lemma eventually_pow_mul_mem_dominantTorus (ht : StrictMono fun i : Fin N ↦ v (t i : F))
    (s : Fin N → Fˣ) :
    ∀ᶠ k : ℕ in atTop, t ^ k * s ∈ dominantTorus := by sorry

private abbrev conjProIwahori (t : Fin N → Fˣ) (j : ℤ) : Subgroup (GL (Fin N) F) :=
  (MulAut.conj (diagGL t) ^ j).comapSubgroup proIwahori

private abbrev twistedConj (t : Fin N → Fˣ) (g : GL (Fin N) F) (σ : F →+* F)
    (k : (proIwahori : Subgroup (GL (Fin N) F))) : GL (Fin N) F :=
  (diagGL t)⁻¹ * ((k : GL (Fin N) F)⁻¹ * g * GeneralLinearGroup.map σ (k : GL (Fin N) F))

private lemma map_mem_conjProIwahori_iff {σ : F →+* F} (hσ : ∀ x : F, v (σ x) = v x) {j : ℤ}
    {x : GL (Fin N) F} :
    GeneralLinearGroup.map σ x ∈ conjProIwahori t j ↔ x ∈ conjProIwahori t j := by sorry

private lemma exists_twistedConj_mem_conjProIwahori (ht : StrictMono fun i : Fin N ↦ v (t i : F))
    {σ : F →+* F} (hσ : ∀ x : F, v (σ x) = v x)
    (hσ_surj : Function.Surjective (GeneralLinearGroup.map (n := Fin N) σ))
    (hg : g ∈ iwahoriDoubleCoset t) (a b : ℕ) :
    ∃ k : proIwahori, ∀ j : ℤ, -a ≤ j → j ≤ b → twistedConj t g σ k ∈ conjProIwahori t j := by sorry

private lemma isDiag_of_forall_mem_conjProIwahori (ht : StrictMono fun i : Fin N ↦ v (t i : F))
    {x : GL (Fin N) F} (hx : ∀ j : ℤ, x ∈ conjProIwahori t j) :
    (x : Matrix (Fin N) (Fin N) F).IsDiag := by sorry

lemma exists_inv_mul_mul_map_eq_diagGL_mul [CompactSpace 𝒪[F]]
    (ht : StrictMono fun i : Fin N ↦ v (t i : F)) (σ : F →+* F)
    (hσ : ∀ x : F, v (σ x) = v x) (hσ_cont : Continuous σ)
    (hσ_surj : Function.Surjective (GeneralLinearGroup.map (n := Fin N) σ))
    (hg : g ∈ iwahoriDoubleCoset t) :
    ∃ k ∈ proIwahori, ∃ d : Fin N → Fˣ,
      diagGL d ∈ proIwahori ∧
      k⁻¹ * g * k.map σ = diagGL (t * d) := by sorry

end New

end IwahoriConjugation

end
