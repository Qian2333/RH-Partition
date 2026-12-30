import New.UpperBound.ElementaryDivisors.TwistingData

namespace New

open Polynomial IsLocalRing Function in

lemma stepanov_count {R W : Type} [CommRing R] [CommRing W] [IsLocalRing W] (ι : W →+* R)
    {Φ : R[X]} (E : ℕ) (hΦ : Φ ≠ 0) (h_zero : ∀ x : W, X ^ E ∣ taylor (ι x) Φ) :
    E * Nat.card (ResidueField W) ≤ Φ.natDegree := by sorry

class IsRealFiltration {R : Type} [CommRing R] (F : ℝ → AddSubgroup R) extends
    SetLike.GradedMonoid F where

  antitone : Antitone F

open MvPolynomial Matrix Finsupp SetLike Nat Ideal.Quotient IsRealFiltration AddSubgroup

section Filtration

variable {σ : Type*} {R A : Type} [CommRing R] [CommRing A] [Algebra R A]

@[simp] def adicFiltration (w : R) (t : ℝ) : AddSubgroup R where
  carrier := {x : R | w ^ ⌈t⌉₊ ∣ x}
  add_mem' := Dvd.dvd.add
  zero_mem' := by simp
  neg_mem' := by simp

lemma mem_adicFiltration_iff {w : R} {t : ℝ} {x : R} : x ∈ adicFiltration w t ↔ w ^ ⌈t⌉₊ ∣ x := by sorry

instance (w : R) : IsRealFiltration (adicFiltration w) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["R", "inst._@.New.UpperBound.ElementaryDivisors.RootLemma.2727931025._hygCtx._hyg.5", "w"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

def gaussFiltration (F : ℝ → AddSubgroup R) (c : σ → ℝ) (t : ℝ) :
    AddSubgroup (MvPolynomial σ R) where
  carrier := {f : MvPolynomial σ R | ∀ α : σ →₀ ℕ, f.coeff α ∈ F (t - weight c α)}
  add_mem' hf hg α := by simpa using add_mem (hf α) (hg α)
  zero_mem' := by simp
  neg_mem' := by simp

variable {F : ℝ → AddSubgroup R} {c : σ → ℝ} {w : R} {t : ℝ}

lemma mem_gaussFiltration_iff {f : MvPolynomial σ R} :
    f ∈ gaussFiltration F c t ↔ ∀ α : σ →₀ ℕ, f.coeff α ∈ F (t - weight c α) := by sorry

lemma mem_adicFiltration_of_nonpos {x : R} (h_nonpos : x ≠ 0 → t ≤ 0) :
    x ∈ adicFiltration w t := by sorry

lemma monomial_mem_gaussFiltration {α : σ →₀ ℕ} {x : R} (hx : x ∈ F (t - weight c α)) :
    monomial α x ∈ gaussFiltration F c t := by sorry

lemma C_mem_gaussFiltration {x : R} (hx : x ∈ F t) :
    (C x : MvPolynomial σ R) ∈ gaussFiltration F c t := by sorry

open scoped Classical in
instance {σ R : Type} [CommRing R] {F : ℝ → AddSubgroup R} {c : σ → ℝ} [IsRealFiltration F] :
    IsRealFiltration (gaussFiltration F c) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["σ", "R", "inst._@.New.UpperBound.ElementaryDivisors.RootLemma.2418419035._hygCtx._hyg.32", "F", "c", "inst._@.New.UpperBound.ElementaryDivisors.RootLemma.2418419035._hygCtx._hyg.46"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma algHom_sub_mem_of_mem_gaussFiltration (χ : MvPolynomial σ R →ₐ[R] A) (G : ℝ → AddSubgroup A)
    [IsRealFiltration G] {f : MvPolynomial σ R} (hf : f ∈ gaussFiltration F c t)
    (hχ : ∀ i : σ, χ (X i) ∈ G (c i)) (ψ : MvPolynomial σ R →ₐ[R] A)
    (hψ : ∀ i : σ, ψ (X i) - χ (X i) ∈ G (c i + 20⁻¹))
    (hF : ∀ {s : ℝ} {x : R}, x ∈ F s → algebraMap R A x ∈ G s) :
    ψ f ∈ G t ∧ ψ f - χ f ∈ G (t + 20⁻¹) := by sorry

end Filtration

section Root

variable {R : Type} {N k : ℕ} {W : Type} [CommRing R] [CommRing W] [IsLocalRing W]
  (T : FrobeniusCycle N W R) {a a' : Fin k}

def rootSL (W : Type) [CommRing W] (a a' : Fin k) : Subgroup (GL (Fin k) W) :=
  agreeWithOneOn (fun i j : Fin k ↦ (i ≠ a ∧ i ≠ a') ∨ (j ≠ a ∧ j ≠ a')) W
    (fun _ _ _ hij ↦ hij.imp .inl .inr) ⊓ GeneralLinearGroup.det.ker

omit [IsLocalRing W] in
lemma rootSL_le_levi {τ : Fin k → ℕ} (hτ : τ a = τ a') : rootSL W a a' ≤ levi W τ := by sorry

structure FrobeniusCycle.RootAt (T : FrobeniusCycle N W R) (k : ℕ) where

  letter : ZMod N

  fst : Fin k

  snd : Fin k

  ne : fst ≠ snd

namespace FrobeniusCycle.RootAt

variable {T} (D : T.RootAt k) {s : ZMod N} {z : Fin k × ZMod N}

def varX (s : ZMod N) : Fin k × ZMod N := T.rootVar D.snd D.fst s

def varY (s : ZMod N) : Fin k × ZMod N := T.rootVar D.fst D.snd s

def IsFixed (z : Fin k × ZMod N) : Prop := z.1 ≠ D.fst ∧ z.1 ≠ D.snd

def swapVar (z : Fin k × ZMod N) : Fin k × ZMod N := (Equiv.swap D.fst D.snd z.1, z.2)

def merge (z : Fin k × ZMod N) : Fin k × ZMod N :=
  if z = D.varY D.letter then D.varX D.letter else z

def sign (z : Fin k × ZMod N) : ℤ :=
  if z = D.varY z.2 then if T.isEven z.2 = T.isEven D.letter then -1 else 1 else 0

def card (_ : T.RootAt k) : ℕ := T.q

def frobPower (s : ZMod N) : ℕ := T.P ^ (s - D.letter).val

def poleOrder (z : Fin k × ZMod N) : ℕ := if z = D.varX z.2 then D.card * D.frobPower z.2 else 0

def zeroOrder (z : Fin k × ZMod N) : ℕ :=
  if z = D.varY z.2 then if z.2 = D.letter then D.card else D.frobPower z.2 else 0

def crossSign (z : Fin k × ZMod N) : R :=
  if z.2 = D.letter then 0 else D.sign z + D.sign (D.swapVar z)

lemma cast_card_pos [NeZero N] : (0 : ℝ) < D.card := by sorry

@[simp] lemma varX_snd : (D.varX s).2 = s := by sorry

@[simp] lemma varY_snd : (D.varY s).2 = s := by sorry

@[simp] lemma varX_ne_varY (s t : ZMod N) : D.varX s ≠ D.varY t := by sorry

@[simp] lemma varY_ne_varX (s t : ZMod N) : D.varY s ≠ D.varX t := by sorry

@[simp] lemma varY_inj {t : ZMod N} : D.varY s = D.varY t ↔ s = t := by sorry

@[simp] lemma swapVar_snd : (D.swapVar z).2 = z.2 := by sorry

@[simp] lemma swapVar_varX : D.swapVar (D.varX s) = D.varY s := by sorry

@[simp] lemma swapVar_varY : D.swapVar (D.varY s) = D.varX s := by sorry

lemma var_cases (z : Fin k × ZMod N) : z = D.varY D.letter ∨ z = D.varX D.letter ∨
    (∃ s : ZMod N, s ≠ D.letter ∧ (z = D.varY s ∨ z = D.varX s)) ∨ D.IsFixed z := by sorry

@[simp] lemma sign_varX : D.sign (D.varX s) = 0 := by sorry

@[simp] lemma sign_varY_letter : D.sign (D.varY D.letter) = -1 := by sorry

lemma sign_varY_eq_one_or_neg_one (s : ZMod N) :
    D.sign (D.varY s) = 1 ∨ D.sign (D.varY s) = -1 := by sorry

@[simp] lemma frobPower_letter : D.frobPower D.letter = 1 := by sorry

@[simp] lemma merge_varX : D.merge (D.varX s) = D.varX s := by sorry

@[simp] lemma merge_varY :
    D.merge (D.varY s) = if s = D.letter then D.varX D.letter else D.varY s := by sorry

@[simp] lemma poleOrder_varX : D.poleOrder (D.varX s) = D.card * D.frobPower s := by sorry

@[simp] lemma poleOrder_varY : D.poleOrder (D.varY s) = 0 := by sorry

@[simp] lemma zeroOrder_varX : D.zeroOrder (D.varX s) = 0 := by sorry

@[simp] lemma zeroOrder_varY :
    D.zeroOrder (D.varY s) = if s = D.letter then D.card else D.frobPower s := by sorry

@[simp] lemma crossSign_varX : D.crossSign (D.varX s) =
    if s = D.letter then 0 else (D.sign (D.varY s) : R) := by sorry

@[simp] lemma crossSign_varY : D.crossSign (D.varY s) =
    if s = D.letter then 0 else (D.sign (D.varY s) : R) := by sorry

namespace IsFixed

variable {D}

lemma ne_varX (hz : D.IsFixed z) (s : ZMod N) : z ≠ D.varX s := by sorry

lemma ne_varY (hz : D.IsFixed z) (s : ZMod N) : z ≠ D.varY s := by sorry

lemma swapVar_eq (hz : D.IsFixed z) : D.swapVar z = z := by sorry

lemma merge_eq (hz : D.IsFixed z) : D.merge z = z := by sorry

lemma sign_eq_zero (hz : D.IsFixed z) : D.sign z = 0 := by sorry

lemma poleOrder_eq_zero (hz : D.IsFixed z) : D.poleOrder z = 0 := by sorry

lemma zeroOrder_eq_zero (hz : D.IsFixed z) : D.zeroOrder z = 0 := by sorry

lemma crossSign_eq_zero (hz : D.IsFixed z) : D.crossSign z = 0 := by sorry

end IsFixed

end FrobeniusCycle.RootAt

end Root

namespace FrobeniusCycle.RootAt

variable {R : Type} {N k : ℕ} {W : Type} [CommRing R] [CommRing W] [IsLocalRing W]

lemma IsFixed.swapVar_merge_eq_self_and_weights_eq_zero {T : FrobeniusCycle N W R}
    {D : T.RootAt k} {z : Fin k × ZMod N} (hz : D.IsFixed z) :
    D.swapVar z = z ∧
    D.merge z = z ∧
    D.sign z = 0 ∧
    D.poleOrder z = 0 ∧
    D.zeroOrder z = 0 ∧
    D.crossSign z = 0 := by sorry

lemma defectWeight_eq [NeZero N] {T : FrobeniusCycle N W R} (D : T.RootAt k) (z : Fin k × ZMod N) :
    T.defectWeight D.letter D.fst D.snd z =
      (D.zeroOrder z - D.poleOrder z / D.card) / (D.card - 1) := by sorry

def swapTransvection {T : FrobeniusCycle N W R} (D : T.RootAt k) (r : W) : GL (Fin k) W :=
  .swap W D.fst D.snd * transvectionGL D.ne (if T.isEven D.letter then -r else r) *
    diagGL (Function.update 1 D.fst (-1))

def moveSign {T : FrobeniusCycle N W R} (D : T.RootAt k) (z : Fin k × ZMod N) : ℤ :=
  if z.1 = D.fst then -1 else 1

lemma swapTransvection_mem_rootSL {T : FrobeniusCycle N W R} (D : T.RootAt k) (r : W) :
    D.swapTransvection r ∈ rootSL W D.fst D.snd := by sorry

lemma polyAction_swapTransvection_X [NeZero N] {T : FrobeniusCycle N W R} (D : T.RootAt k) (r : W)
    (z : Fin k × ZMod N) :
    T.polyAction (D.swapTransvection r) (X z) =
      D.moveSign z • (X (D.swapVar z) + C (D.sign z * T.embedding z.2 r) * X (D.varY z.2)) := by sorry

def HasBoundedIncrements {T : FrobeniusCycle N W R} (D : T.RootAt k) (c : Fin k × ZMod N → ℝ) :
    Prop :=
  ∀ s : ZMod N, c (D.varY s) - c (D.varX s) ∈ Set.Icc 2⁻¹ 1

noncomputable def slope {T : FrobeniusCycle N W R} (D : T.RootAt k) (c : Fin k × ZMod N → ℝ) : ℝ :=
  (c (D.varY D.letter) - c (D.varX D.letter)) / D.card

lemma card_mul_slope [NeZero N]
    {T : FrobeniusCycle N W R} {D : T.RootAt k} {c : Fin k × ZMod N → ℝ} :
    D.card * D.slope c = c (D.varY D.letter) - c (D.varX D.letter) := by sorry

lemma HasBoundedIncrements.slope_pos [NeZero N] {T : FrobeniusCycle N W R} {D : T.RootAt k}
    {c : Fin k × ZMod N → ℝ} (hc : D.HasBoundedIncrements c) : 0 < D.slope c := by sorry

lemma HasBoundedIncrements.frobPower_mul_slope_le [NeZero N]
    {T : FrobeniusCycle N W R} {D : T.RootAt k}
    {c : Fin k × ZMod N → ℝ} (hc : D.HasBoundedIncrements c) (s : ZMod N) :
    D.frobPower s * D.slope c ≤ 1 / 5 := by sorry

lemma HasBoundedIncrements.two_le_card_mul_frobPower_mul_slope [NeZero N] {T : FrobeniusCycle N W R}
    {D : T.RootAt k} {s : ZMod N} {c : Fin k × ZMod N → ℝ} (hc : D.HasBoundedIncrements c)
    (hs : s ≠ D.letter) :
    2 ≤ D.card * D.frobPower s * D.slope c := by sorry

noncomputable def mainSubst {T : FrobeniusCycle N W R} (D : T.RootAt k) (z : Fin k × ZMod N) :
    MvPolynomial (Fin k × ZMod N) (MvPolynomial Unit R) :=
  C (monomial (single () (D.poleOrder z)) 1) * X (D.merge z)

noncomputable def crossSubst {T : FrobeniusCycle N W R} (D : T.RootAt k) (z : Fin k × ZMod N) :
    MvPolynomial (Fin k × ZMod N) (MvPolynomial Unit R) :=
  C (monomial (single () (D.zeroOrder (D.swapVar z))) (D.crossSign z)) * X (D.swapVar z)

noncomputable abbrev _root_.New.FrobeniusCycle.iteratedGaussFiltration (T : FrobeniusCycle N W R)
    (c : Fin k × ZMod N → ℝ) (ρ : ℝ) (v : Fin k × ZMod N → ℕ) :
    ℝ → AddSubgroup (MvPolynomial (Fin k × ZMod N) (MvPolynomial Unit R)) :=
  gaussFiltration (gaussFiltration (adicFiltration T.sqrtPrime) fun _ : Unit ↦ ρ)
    fun z : Fin k × ZMod N ↦ c z - v z * ρ

lemma algebraMap_mem_iteratedGaussFiltration {T : FrobeniusCycle N W R} {c : Fin k × ZMod N → ℝ}
    {ρ b : ℝ} {v : Fin k × ZMod N → ℕ} {r : R}
    (hr : r ∈ adicFiltration T.sqrtPrime b) :
    algebraMap R (MvPolynomial (Fin k × ZMod N) (MvPolynomial Unit R)) r ∈
      T.iteratedGaussFiltration c ρ v b := by sorry

lemma C_monomial_mul_X_mem_iteratedGaussFiltration {T : FrobeniusCycle N W R} {z : Fin k × ZMod N}
    {c : Fin k × ZMod N → ℝ} {ρ b : ℝ} {v : Fin k × ZMod N → ℕ} {n : ℕ} {r : R}
    (hb : r ≠ 0 → b ≤ c z - v z * ρ + n * ρ) :
    C (monomial (single () n) r) * X z ∈ T.iteratedGaussFiltration c ρ v b := by sorry

lemma HasBoundedIncrements.aeval_mem_and_sub_mem_iteratedGaussFiltration [NeZero N]
    {T : FrobeniusCycle N W R}
    {D : T.RootAt k} {c : Fin k × ZMod N → ℝ} (hc : D.HasBoundedIncrements c) {b : ℝ}
    {f : MvPolynomial (Fin k × ZMod N) R}
    (hf : f ∈ gaussFiltration (adicFiltration T.sqrtPrime) c b) :
    aeval (D.mainSubst - D.crossSubst) f ∈ T.iteratedGaussFiltration c (-D.slope c) D.poleOrder b ∧
      aeval (D.mainSubst - D.crossSubst) f - aeval D.mainSubst f ∈
        T.iteratedGaussFiltration c (-D.slope c) D.poleOrder (b + 20⁻¹) := by sorry

noncomputable def _root_.New.FrobeniusCycle.frobeniusError (T : FrobeniusCycle N W R) (i : ZMod N)
    (r : W) (n : ℕ) : MvPolynomial Unit R :=
  (X () + C (T.embedding i r)) ^ T.P ^ n - X () ^ T.P ^ n - C (T.embedding (i + n) r)

lemma frobeniusError_mul_X_mem {T : FrobeniusCycle N W R} {c : Fin k × ZMod N → ℝ} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (v : Fin k × ZMod N → ℕ) (z : Fin k × ZMod N) (i : ZMod N) (r : W) (n : ℕ) :
    C (T.frobeniusError i r n) * X z ∈ T.iteratedGaussFiltration c ρ v (c z - v z * ρ + 2) := by sorry

noncomputable def _root_.New.shiftCoeff (σ : Type*) (x : R) :
    MvPolynomial σ (MvPolynomial Unit R) →ₐ[R] MvPolynomial σ (MvPolynomial Unit R) :=
  mapAlgHom (((uniqueAlgEquiv R Unit).arrowCongr (uniqueAlgEquiv R Unit)).symm
    (Polynomial.taylorAlgHom x))

lemma shiftCoeff_aeval_swapTransvection_X [NeZero N]
    {T : FrobeniusCycle N W R} {D : T.RootAt k} (r : W) (z : Fin k × ZMod N) :
    shiftCoeff (Fin k × ZMod N) (T.embedding D.letter r)
        (aeval (D.mainSubst - D.crossSubst) (T.polyAction (D.swapTransvection r) (X z))) -
      D.moveSign z • (D.mainSubst - D.crossSubst) (D.swapVar z) =
    D.moveSign z •
      (C (T.frobeniusError D.letter (|D.sign z| * r) (N + (z.2 - D.letter).val)) *
          X (D.swapVar z) -
        D.sign z • (C (T.frobeniusError D.letter r (z.2 - D.letter).val) * X z)) := by sorry

lemma HasBoundedIncrements.subst_swapVar_mem_iteratedGaussFiltration [NeZero N]
    {T : FrobeniusCycle N W R}
    {D : T.RootAt k} {c : Fin k × ZMod N → ℝ} (hc : D.HasBoundedIncrements c) (z : Fin k × ZMod N) :
    (D.mainSubst - D.crossSubst) (D.swapVar z) ∈
      T.iteratedGaussFiltration c (D.slope c) D.zeroOrder (c z) := by sorry

lemma HasBoundedIncrements.add_le_sub_zeroOrder_mul_slope_add_two [NeZero N]
    {T : FrobeniusCycle N W R}
    {D : T.RootAt k} {c : Fin k × ZMod N → ℝ} (hc : D.HasBoundedIncrements c) (z : Fin k × ZMod N) :
    c z + 20⁻¹ ≤ c (D.swapVar z) - D.zeroOrder (D.swapVar z) * D.slope c + 2 ∧
      c z + 20⁻¹ ≤ c z - D.zeroOrder z * D.slope c + 2 := by sorry

lemma HasBoundedIncrements.shiftCoeff_aeval_mem [NeZero N]
    {T : FrobeniusCycle N W R} {D : T.RootAt k}
    {c : Fin k × ZMod N → ℝ} (hc : D.HasBoundedIncrements c) (r : W) {b : ℝ}
    {f : MvPolynomial (Fin k × ZMod N) R}
    (hf : T.polyAction (D.swapTransvection r)⁻¹ f ∈
      gaussFiltration (adicFiltration T.sqrtPrime) c b) :
    shiftCoeff (Fin k × ZMod N) (T.embedding D.letter r) (aeval (D.mainSubst - D.crossSubst) f) ∈
      T.iteratedGaussFiltration c (D.slope c) D.zeroOrder b := by sorry

noncomputable def mergedCoeff {T : FrobeniusCycle N W R} (D : T.RootAt k)
    (α : Fin k × ZMod N →₀ ℕ) (p : MvPolynomial (Fin k × ZMod N) (MvPolynomial Unit R)) :
    Polynomial R :=
  uniqueAlgEquiv R Unit (p.coeff (mapDomain D.merge α))

lemma mergedCoeff_add {T : FrobeniusCycle N W R} {D : T.RootAt k} (α : Fin k × ZMod N →₀ ℕ)
    (p p' : MvPolynomial (Fin k × ZMod N) (MvPolynomial Unit R)) :
    D.mergedCoeff α (p + p') = D.mergedCoeff α p + D.mergedCoeff α p' := by sorry

lemma mergedCoeff_sub {T : FrobeniusCycle N W R} {D : T.RootAt k} (α : Fin k × ZMod N →₀ ℕ)
    (p p' : MvPolynomial (Fin k × ZMod N) (MvPolynomial Unit R)) :
    D.mergedCoeff α (p - p') = D.mergedCoeff α p - D.mergedCoeff α p' := by sorry

lemma mergedCoeff_shiftCoeff {T : FrobeniusCycle N W R} {D : T.RootAt k} (α : Fin k × ZMod N →₀ ℕ)
    (x : R) (p : MvPolynomial (Fin k × ZMod N) (MvPolynomial Unit R)) :
    D.mergedCoeff α (shiftCoeff (Fin k × ZMod N) x p) = (D.mergedCoeff α p).taylor x := by sorry

lemma pow_dvd_coeff_mergedCoeff {T : FrobeniusCycle N W R} {D : T.RootAt k} {c : Fin k × ZMod N → ℝ}
    {ρ b : ℝ} {v : Fin k × ZMod N → ℕ} {α : Fin k × ZMod N →₀ ℕ}
    {p : MvPolynomial (Fin k × ZMod N) (MvPolynomial Unit R)} {l : ℕ} (j : ℕ)
    (hp : p ∈ T.iteratedGaussFiltration c ρ v b)
    (h_merge_weight : c (D.varX D.letter) - v (D.varX D.letter) * ρ =
      c (D.varY D.letter) - v (D.varY D.letter) * ρ)
    (hj : l < b - (weight c α - weight v α * ρ) - j * ρ) :
    T.sqrtPrime ^ (l + 1) ∣ (D.mergedCoeff α p).coeff j := by sorry

lemma eq_of_mapDomain_merge_eq {T : FrobeniusCycle N W R} {D : T.RootAt k}
    {α β : Fin k × ZMod N →₀ ℕ} (h_merge : mapDomain D.merge β = mapDomain D.merge α)
    (h_weight : weight D.poleOrder β = weight D.poleOrder α) : β = α := by sorry

lemma coeff_mergedCoeff_aeval_mainSubst {T : FrobeniusCycle N W R} {D : T.RootAt k}
    (α : Fin k × ZMod N →₀ ℕ) (f : MvPolynomial (Fin k × ZMod N) R) :
    (D.mergedCoeff α (aeval D.mainSubst f)).coeff (weight D.poleOrder α) = f.coeff α := by sorry

lemma HasBoundedIncrements.weight_zeroOrder_mul_card_le [NeZero N]
    {T : FrobeniusCycle N W R} {D : T.RootAt k}
    {c : Fin k × ZMod N → ℝ} (hc : D.HasBoundedIncrements c)
    {f : MvPolynomial (Fin k × ZMod N) R} {α : Fin k × ZMod N →₀ ℕ} {l : ℕ}
    (h_least : ∀ g ∈ rootSL W D.fst D.snd,
      T.polyAction g f ∈ gaussFiltration (adicFiltration T.sqrtPrime) c (l + weight c α))
    (h_not_dvd : ¬T.sqrtPrime ^ (l + 1) ∣ f.coeff α) :
    weight D.zeroOrder α * D.card ≤ weight D.poleOrder α := by sorry

end FrobeniusCycle.RootAt

variable {R : Type} {N k : ℕ} {W : Type} [CommRing R] [NeZero N] [CommRing W] [IsLocalRing W]

theorem FrobeniusCycle.defect_nonpos_of_extreme_term (T : FrobeniusCycle N W R) {a a' : Fin k}
    (i : ZMod N) (ha : a ≠ a') {c : Fin k × ZMod N → ℝ}
    (hc : ∀ s : ZMod N, c (T.rootVar a a' s) - c (T.rootVar a' a s) ∈ Set.Icc 2⁻¹ 1)
    {f : MvPolynomial (Fin k × ZMod N) R} {α : Fin k × ZMod N →₀ ℕ} {l : ℕ}
    (h_least : ∀ g ∈ rootSL W a a',
      T.polyAction g f ∈ gaussFiltration (adicFiltration T.sqrtPrime) c (l + weight c α))
    (h_not_dvd : ¬T.sqrtPrime ^ (l + 1) ∣ f.coeff α) : weight (T.defectWeight i a a') α ≤ 0 := by sorry

lemma FrobeniusCycle.totalDegree_polyAction_le (T : FrobeniusCycle N W R) (g : GL (Fin k) W)
    (f : MvPolynomial (Fin k × ZMod N) R) : (T.polyAction g f).totalDegree ≤ f.totalDegree := by sorry

lemma FrobeniusCycle.weight_sub_defectWeight_div_three (T : FrobeniusCycle N W R) {a a' : Fin k}
    (i : ZMod N) (depth : Fin k × ZMod N → ℝ) (α : Fin k × ZMod N →₀ ℕ) :
    weight (fun x : Fin k × ZMod N ↦ depth x - T.defectWeight i a a' x / 3) α =
      weight depth α - weight (T.defectWeight i a a') α / 3 := by sorry

theorem FrobeniusCycle.mem_gaussFiltration_sub_defect_div_three (T : FrobeniusCycle N W R)
    {a a' : Fin k} (i : ZMod N) (ha : a ≠ a') {depth : Fin k × ZMod N → ℝ}
    (h_step : ∀ s : ZMod N, depth (T.rootVar a a' s) - depth (T.rootVar a' a s) = 1)
    {v₀ : ℝ} {f : MvPolynomial (Fin k × ZMod N) R}
    (hf : ∀ g ∈ rootSL W a a', T.polyAction g f ∈ gaussFiltration (adicFiltration T.sqrtPrime) depth
      v₀) :
    f ∈ gaussFiltration (adicFiltration T.sqrtPrime)
      (fun x : Fin k × ZMod N ↦ depth x - T.defectWeight i a a' x / 3) v₀ := by sorry

lemma FrobeniusCycle.weight_defectWeight_nonpos_of_least {a a' : Fin k} {K : Type} [Field K]
    (T : FrobeniusCycle N W K) [CharP K T.p] (i : ZMod N) (ha : a ≠ a')
    {height : Fin k × ZMod N → ℝ}
    (h_step : ∀ s : ZMod N, height (T.rootVar a a' s) - height (T.rootVar a' a s) = 1)
    {f : MvPolynomial (Fin k × ZMod N) K} {α : Fin k × ZMod N →₀ ℕ}
    (h_least : ∀ g ∈ rootSL W a a',
      T.polyAction g f ∈ gaussFiltration (adicFiltration T.sqrtPrime) height (weight height α))
    (hα : f.coeff α ≠ 0) : weight (T.defectWeight i a a') α ≤ 0 := by sorry

end New
