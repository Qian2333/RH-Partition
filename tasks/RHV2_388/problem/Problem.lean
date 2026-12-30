import Lib.GaloisRep.Main.Defs
import Lib.PadicComparison.Descent.TestCategory
import Lib.PadicHodge.BlochKato
import Lib.PadicHodge.Crystalline.Regularity

noncomputable section

namespace New.Lift

section

variable {p : ℕ} [ThePrime p] (O Γ : Type) [CommRing O] [Algebra ℤ_[p] O] [Group Γ]

structure GalLattice where

  (Carrier : Type)

  [addCommGroup : AddCommGroup Carrier]

  [moduleO : Module O Carrier]

  [moduleZp : Module ℤ_[p] Carrier]

  [isScalarTower : IsScalarTower ℤ_[p] O Carrier]

  [free : Module.Free O Carrier]

  [module_finite : Module.Finite O Carrier]

  ρ : Representation O Γ Carrier

open Module Submodule Period GalLattice TensorProduct Polynomial AdjoinRoot IsWeilPair

attribute [instance] GalLattice.addCommGroup moduleO moduleZp GalLattice.isScalarTower free
  module_finite

instance : CoeSort (GalLattice O Γ) Type := ⟨Carrier⟩

variable {O Γ} [OverGp Γ p]
  (F : Filter Γ) (K : Γ → O[X] → Prop) (U : (O →ₐ[ℤ_[p]] ℂ_[p]) → Finset ℤ) (Y L : GalLattice O Γ)

abbrev GalLattice.tateDual : GalLattice O Γ := mk (L.Carrier →ₗ[O] O) (L.ρ.linHom (actionRep O O χ))

def InClass : Prop :=
  IsAdmissible Y.ρ (nearOne Γ ⊔ F) ∧
  (∀ (g : O →ₐ[ℤ_[p]] ℂ_[p]) (u : ℤ), jump Y.ρ g u ≠ 0 → u ∈ U g) ∧
  ∀ (s : Γ) (Q : O[X]), K s Q → IsWeilPair (toGp s) 0 → IsKilledBy Y.ρ s 0 Q

section Projections

variable {F K U Y}

lemma InClass.isAdmissible (h : InClass F K U Y) : IsAdmissible Y.ρ (nearOne Γ ⊔ F) := by sorry

lemma InClass.mem_of_jump_ne_zero (h : InClass F K U Y) ⦃g : O →ₐ[ℤ_[p]] ℂ_[p]⦄ ⦃u : ℤ⦄
    (hu : jump Y.ρ g u ≠ 0) : u ∈ U g := by sorry

lemma InClass.isKilledBy_of_isWeilPair (h : InClass F K U Y) ⦃s : Γ⦄ ⦃Q : O[X]⦄ (hK : K s Q)
    (hs : IsWeilPair (toGp s) 0) : IsKilledBy Y.ρ s 0 Q := by sorry

end Projections

lemma InClass.isPotentiallyCrystalline (h : InClass F K U Y) : IsPotentiallyCrystalline Y.ρ := by sorry

abbrev GalLattice.tensor : GalLattice O Γ := mk (Y.Carrier ⊗[O] L.Carrier) (Y.ρ.tprod L.ρ)

structure Pairing where

  (exponent : ℕ)

  integralForm : (Y.tensor L).tateDual.Carrier

  (toZp : Dual ℤ_[p] O)

  (cocycle : crysCocycles (tateDual (Y.tensor L)).ρ)

  pow_smul_cocycle (g : Γ) :
    p ^ exponent • cocycle.val g = ρ (Y.tensor L).tateDual g integralForm - integralForm

variable {Y L} (P : Pairing Y L)

def Pairing.modPairing : Y.Carrier →ₗ[ℤ_[p]] L.Carrier →ₗ[ℤ_[p]] QuotSpan
  ((p : ℤ_[p]) ^ P.exponent) :=
  ((curry P.integralForm).restrictScalars₁₂ ℤ_[p] ℤ_[p]).compr₂
    (Qₗ := QuotSpan (p ^ P.exponent : ℤ_[p]))
      (mkQ (Ideal.span {(p : ℤ_[p]) ^ P.exponent}) ∘ₗ P.toZp)

def Pairing.IsCupCoboundary [TopologicalSpace Γ] (a : Γ → Y.Carrier) (c : Γ → L.Carrier) : Prop :=
  (fun q : Γ × Γ ↦ zmodPowToUnits P.exponent (P.modPairing (a q.fst) (L.ρ q.fst (c q.snd)))) ∈
    B2 (unitsRep.comp toGp)

def cupOrthogonal [TopologicalSpace Γ] (𝒬 : GalLattice O Γ → Prop) (L : GalLattice O Γ) :
    Submodule O (Γ → L.Carrier) where
  carrier := {c : Γ → L | ∀ (Y : GalLattice O Γ) (P : Pairing Y L), 𝒬 Y →
    ∀ a ∈ crysCocycles Y.ρ, P.IsCupCoboundary a c}
  add_mem' := by simp_all [← Pi.add_def, add_mem, Pairing.IsCupCoboundary]
  zero_mem' := by simp [← Pi.zero_def, Pairing.IsCupCoboundary]
  smul_mem' (o : O) c hc Y P hY a ha := by

    simpa [Pairing.modPairing, Pairing.IsCupCoboundary] using hc Y P hY (o • a) (smul_mem _ o ha)

def dualDefect [TopologicalSpace Γ] (𝒬 : GalLattice O Γ → Prop) (L : GalLattice O Γ) : ℕ∞ :=
  relLength (crysCocycles L.ρ) (cupOrthogonal 𝒬 L)

lemma dualDefect_eq_zero_iff [TopologicalSpace Γ] {𝒬 : GalLattice O Γ → Prop}
    {L : GalLattice O Γ} : dualDefect 𝒬 L = 0 ↔ crysCocycles L.ρ ≤ cupOrthogonal 𝒬 L := by sorry

def HasCupExponent [TopologicalSpace Γ] (𝒬 : GalLattice O Γ → Prop) (L : GalLattice O Γ) (e : ℕ) :
    Prop := ∀ x : Γ → L, x ∈ crysCocycles L.ρ → (p : O) ^ e • x ∈ cupOrthogonal 𝒬 L

lemma HasCupExponent.mono [TopologicalSpace Γ] {𝒬 : GalLattice O Γ → Prop} {L : GalLattice O Γ}
    {e e' : ℕ} (h : HasCupExponent 𝒬 L e) (h_le : e ≤ e') : HasCupExponent 𝒬 L e' := by sorry

variable [Free ℤ_[p] O]

instance : Free ℤ_[p] L := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.ClassField.LocalDuality.CrystallineDuality.819394668._hygCtx._hyg.5", "O", "Γ", "inst._@.Lib.ClassField.LocalDuality.CrystallineDuality.819394668._hygCtx._hyg.10", "inst._@.Lib.ClassField.LocalDuality.CrystallineDuality.819394668._hygCtx._hyg.13", "inst._@.Lib.ClassField.LocalDuality.CrystallineDuality.819394668._hygCtx._hyg.20", "L", "inst._@.Lib.ClassField.LocalDuality.CrystallineDuality.819394668._hygCtx._hyg.65"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

def Pairing.extensionForm : (Y.tensor L).tateDual.Carrier × O →ₗ[O] (Y.tensor L).tateDual.Carrier :=
  (p ^ P.exponent • LinearMap.id).coprod (.toSpanSingleton O (Y.tensor L).tateDual P.integralForm)

lemma Pairing.extensionForm_equivariant (g : Γ) (x : (Y.tensor L).tateDual × O) (t : Y.tensor L) :
    P.extensionForm (extensionRep
        (LinearMap.toSpanSingleton O (crysCocycles (Y.tensor L).tateDual.ρ) P.cocycle) g x)
        (ρ (Y.tensor L) g t) = χ g • P.extensionForm x t := by sorry

lemma Pairing.modPairing_rho (g : Γ) (y : Y) (l : L) :
    P.modPairing (Y.ρ g y) (L.ρ g l) = χ g • P.modPairing y l := by sorry

end

open Module Submodule Period GalLattice TensorProduct Polynomial AdjoinRoot IsWeilPair

variable {p : ℕ} [ThePrime p] {O Γ : Type} [CommRing O] [Algebra ℤ_[p] O] [Group Γ] [OverGp Γ p]
  {F : Filter Γ} {K : Γ → O[X] → Prop} {U : (O →ₐ[ℤ_[p]] ℂ_[p]) → Finset ℤ} {Y L : GalLattice O Γ}
  [Module.Finite ℤ_[p] O] {K' : Γ → O[X] → Prop}
  {U' : (O →ₐ[ℤ_[p]] ℂ_[p]) → Finset ℤ}

instance : Module.Finite ℤ_[p] L := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.ClassField.LocalDuality.CrystallineDuality.1016390423._hygCtx._hyg.5", "O", "Γ", "inst._@.Lib.ClassField.LocalDuality.CrystallineDuality.1016390423._hygCtx._hyg.10", "inst._@.Lib.ClassField.LocalDuality.CrystallineDuality.1016390423._hygCtx._hyg.13", "inst._@.Lib.ClassField.LocalDuality.CrystallineDuality.1016390423._hygCtx._hyg.20", "L", "inst._@.Lib.ClassField.LocalDuality.CrystallineDuality.1016390423._hygCtx._hyg.62"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma InClass.of_cyclotomic_pow (c : ℤ) (h_action : ∀ (g : Γ) (x : L), L.ρ g x = χ g ^ c • x) :
    InClass F ⊥ (fun _ : O →ₐ[ℤ_[p]] ℂ_[p] ↦ {-c}) L := by sorry

lemma jump_tateDual (h : IsPotentiallyCrystalline L.ρ) (γ : O →ₐ[ℤ_[p]] ℂ_[p]) (u : ℤ) :
    jump (tateDual L).ρ γ u = jump L.ρ γ (-u - 1) := by sorry

lemma InClass.of_jointly_injective [IsDomain O] {ι : Type*} [Fintype ι] {M : ι → GalLattice O Γ}
    (h : ∀ a : ι, InClass F K U (M a)) (f : ∀ a : ι, Y →ₗ[O] M a)
    (hf : ∀ (a : ι) (g : Γ) (x : Y), f a (Y.ρ g x) = (M a).ρ g (f a x))
    (h_inj : ∀ x : Y, (∀ a : ι, f a x = 0) → x = 0) : InClass F K U Y := by sorry

lemma InClass.dual (h : InClass F K U Y) :
    InClass F (fun s : Γ ↦ K s⁻¹)
      (fun g : O →ₐ[ℤ_[p]] ℂ_[p] ↦ (U g).image fun u : ℤ ↦ -u - 1) Y.tateDual := by sorry

variable [IsDomain O]

lemma InClass.tensor (h : InClass F K U Y) (h' : InClass F K' U' L) :
    InClass F ⊥ (fun g : O →ₐ[ℤ_[p]] ℂ_[p] ↦ (U g).image₂ (· + ·) (U' g)) (Y.tensor L) := by sorry

lemma exists_isKilledBy_tateDual_tensor (h : InClass F K U Y) (h' : InClass F K' U' L) {s : Γ}
    {q r : ℤ_[p][X]} (hs : IsWeilPair (toGp s) 0) (hq : Monic q) (hr : Monic r)
    (hKq : K s (q.map (algebraMap ℤ_[p] O))) (hKr : K' s (r.map (algebraMap ℤ_[p] O))) :
    ∃ e : ℤ_[p][X], Monic e ∧ e.natDegree ≤ q.natDegree * r.natDegree ∧
      IsKilledBy (tateDual (Y.tensor L)).ρ s⁻¹ 0 (e.map (algebraMap ℤ_[p] O)) := by sorry

end New.Lift

section CrystallineDuality

namespace New

open Period Lift Module LE Submodule Function crysCocycles NeZero AddSubgroup Multiset Topology Nat
  Algebra LinearMap IsDiscreteValuationRing PadicInt MulAction Equiv DFunLike IsLocalGalois Selmer

variable {ℓ : ℕ} [ThePrime ℓ] {R Γ : Type} [CommRing R] [PadicIntegerRing R ℓ] [Group Γ]
  {L L' : GalLattice R Γ}

lemma Selmer.exists_perfect_pairing :
    ∃ f : Dual ℤ_[ℓ] R, Bijective ((restrictScalarsₗ ℤ_[ℓ] R L R ℤ_[ℓ]).compr₂ f) := by sorry

lemma Period.IsPotentiallyCrystalline.index_mul_index_dual [𝒥 : OverGp Γ ℓ]
    (hL : IsPotentiallyCrystalline L.ρ)
    (hL' : IsPotentiallyCrystalline L'.ρ) (b : L' ≃ₗ[ℤ_[ℓ]] Dual ℤ_[ℓ] L)
    (hb : ∀ (g : Γ) (x : L') (y : L), b (L'.ρ g x) (L.ρ g y) = χ g • b x y) (m : ℕ) :
    (pPowMultiples (crysCocycles L.ρ) m).index * (pPowMultiples (crysCocycles L'.ρ) m).index =
      ((ℓ ^ m) ^ finrank ℤ_[ℓ] L) ^ (2 + 𝒥.toGp.range.index) := by sorry

lemma Period.exists_dual_reduction (b : L' ≃ₗ[ℤ_[ℓ]] Dual ℤ_[ℓ] L) {m : ℕ} {V : Type}
    [AddCommGroup V] [Finite V] {q : L →+ V} (hq_surj : Surjective q)
    (hq_ker : q.ker = pPowMultiples L m) :
    ∃ r : L' →+ V →+ DiscreteUnits (PadicAlgCl ℓ),
      (∀ (x : L') (y : L), r x (q y) =
        zmodPowToUnits m (Ideal.Quotient.mk (Ideal.span {(ℓ : ℤ_[ℓ]) ^ m}) (b x y))) ∧
      r.ker = pPowMultiples L' m ∧
      Surjective r := by sorry

variable [TopologicalSpace Γ] [𝒥 : OverGp Γ ℓ]

lemma Period.exists_div_rootOfUnity (m : ℕ) {l : ℤ_[ℓ]} (hl : l ≠ 0) :
    ∃ (E : ℤ_[ℓ] →+ DiscreteUnits (PadicAlgCl ℓ)) (n : ℕ),
      (∀ z : ℤ_[ℓ], E (l * z) =
        zmodPowToUnits m (Ideal.Quotient.mk (Ideal.span {(ℓ : ℤ_[ℓ]) ^ m}) z)) ∧
      ∀ z : ℤ_[ℓ], ℓ ^ n • E z = 0 := by sorry

noncomputable def Period.cupModPow (b : L' ≃ₗ[ℤ_[ℓ]] Dual ℤ_[ℓ] L) (m : ℕ) (a : Γ → L) (c : Γ → L')
    (x : Γ × Γ) : DiscreteUnits (PadicAlgCl ℓ) :=
  zmodPowToUnits m
    (Ideal.Quotient.mk (Ideal.span {(ℓ : ℤ_[ℓ]) ^ m}) (b (L'.ρ x.fst (c x.snd)) (a x.fst)))

structure Period.IsCupOrthogonal (b : L' ≃ₗ[ℤ_[ℓ]] Dual ℤ_[ℓ] L) (m : ℕ)
    {V : DiscreteModule ℤ_[ℓ] Γ} (q : L →ₗ[ℤ_[ℓ]] V) (H : AddSubgroup (Γ → L')) (s : Γ → V) :
    Prop where

  mem_Z1 : s ∈ Z1 V.ρ

  exists_lift : ∃ a : Γ → L, q ∘ a = s ∧ ∀ c ∈ H, cupModPow b m a c ∈ B2 (unitsRep.comp 𝒥.toGp)

lemma Period.IsPotentiallyCrystalline.exists_twist_jump_pos (hL : IsPotentiallyCrystalline L.ρ)
    (hL' : IsPotentiallyCrystalline L'.ρ) (b : L' ≃ₗ[ℤ_[ℓ]] Dual ℤ_[ℓ] L)
    (hb : ∀ (g : Γ) (x : L') (y : L), b (L'.ρ g x) (L.ρ g y) = χ g • b x y)
    {V : DiscreteModule ℤ_[ℓ] Γ} [Finite V] {q : L →ₗ[ℤ_[ℓ]] V}
    (hq_equivariant : ∀ (g : Γ) (x : L), q (L.ρ g x) = V.ρ g (q x))
    (U : Subgroup Γ) [J : OverGp U ℓ] (hJ : ∀ g : U, J.toGp g = 𝒥.toGp g) :
    ∃ (σ : Representation R Γ L) (σ' : Representation R Γ L'),
      IsPotentiallyCrystalline σ ∧
      IsPotentiallyCrystalline σ' ∧
      (∀ (g : Γ) (x : L') (y : L), b (σ' g x) (σ g y) = χ g • b x y) ∧
      (∀ (g : Γ) (x : L), q (σ g x) = V.ρ g (q x)) ∧
      ∀ k : ℤ, jump (overZp (σ'.comp U.subtype)) (ofId ℤ_[ℓ] ℂ_[ℓ]) k ≠ 0 → 0 < k := by sorry

lemma Period.IsPotentiallyCrystalline.cup_mem_B2_of_jump_pos [IsTopologicalGroup Γ]
    (hj : IsOpenEmbedding 𝒥.toGp)
    (hL : IsPotentiallyCrystalline L.ρ) (hL' : IsPotentiallyCrystalline L'.ρ)
    (b : L' ≃ₗ[ℤ_[ℓ]] Dual ℤ_[ℓ] L)
    (hb : ∀ (g : Γ) (x : L') (y : L), b (L'.ρ g x) (L.ρ g y) = χ g • b x y)
    (h_pos : ∀ k : ℤ, jump (overZp L'.ρ) (ofId ℤ_[ℓ] ℂ_[ℓ]) k ≠ 0 → 0 < k) (m : ℕ)
    {c : Γ → L'} (hc : c ∈ crysCocycles L'.ρ) {w : Γ → L} (hw : w ∈ crysCocycles L.ρ) :
    (fun x : Γ × Γ ↦ zmodPowToUnits m
      (Ideal.Quotient.mk (Ideal.span {(ℓ : ℤ_[ℓ]) ^ m}) (b (c x.fst) (L.ρ x.fst (w x.snd))))) ∈
      B2 (unitsRep.comp 𝒥.toGp) := by sorry

lemma Period.IsPotentiallyCrystalline.card_range_reducedCocycle_mul [IsTopologicalGroup Γ]
    (hj : IsOpenEmbedding 𝒥.toGp)
    (hL : IsPotentiallyCrystalline L.ρ) (hL' : IsPotentiallyCrystalline L'.ρ)
    (b : L' ≃ₗ[ℤ_[ℓ]] Dual ℤ_[ℓ] L)
    (hb : ∀ (g : Γ) (x : L') (y : L), b (L'.ρ g x) (L.ρ g y) = χ g • b x y)
    {m : ℕ} {S S' : Type} [CommRing S] [CommRing S'] {V : DiscreteModule S Γ}
    {V' : DiscreteModule S' Γ} {q : L →+ V} {r : L' →+ V'}
    (hq_equivariant : ∀ (g : Γ) (x : L), q (L.ρ g x) = V.ρ g (q x))
    (hq_ker : q.ker = pPowMultiples L m)
    (hr_equivariant : ∀ (g : Γ) (x : L'), r (L'.ρ g x) = V'.ρ g (r x))
    (hr_ker : r.ker = pPowMultiples L' m) :
    Nat.card (hL.reducedCocycle hj hq_equivariant hq_ker).range *
        Nat.card (hL'.reducedCocycle hj hr_equivariant hr_ker).range =
      ((ℓ ^ m) ^ finrank ℤ_[ℓ] L) ^ (2 + 𝒥.toGp.range.index) := by sorry

omit [TopologicalSpace Γ] in

lemma Period.card_quotient_span_localFieldOf :
    Nat.card (valRingBelow (localFieldOf Γ) (intQpBar ℓ) ⧸
        Ideal.span {(ℓ : valRingBelow (localFieldOf Γ) (intQpBar ℓ))}) =
      ℓ ^ 𝒥.toGp.range.index := by sorry

lemma Period.card_range_dvd_card_map_mul_index {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (H : AddSubgroup A) : Nat.card f.range ∣ Nat.card (H.map f) * H.index := by sorry

local instance instMulSemiringActionPadicAlgCl : MulSemiringAction Γ (PadicAlgCl ℓ) :=
  MulSemiringAction.compHom (PadicAlgCl ℓ) 𝒥.toGp

lemma Period.dual_reduction_equivariant [IsLocalGalois Γ (fixedFieldOf 𝒥.toGp.range) (intQpBar ℓ)]
    (b : L' ≃ₗ[ℤ_[ℓ]] Dual ℤ_[ℓ] L)
    (hb : ∀ (g : Γ) (x : L') (y : L), b (L'.ρ g x) (L.ρ g y) = χ g • b x y)
    {m : ℕ} {V : DiscreteModule ℤ_[ℓ] Γ} [Finite V] {q : L →ₗ[ℤ_[ℓ]] V}
    (hq_equivariant : ∀ (g : Γ) (x : L), q (L.ρ g x) = V.ρ g (q x))
    (hq_surj : Surjective q) {r : L' →+ V →+ DiscreteUnits (PadicAlgCl ℓ)}
    (hr : ∀ (x : L') (y : L),
      r x (q y) = zmodPowToUnits m (Ideal.Quotient.mk (Ideal.span {(ℓ : ℤ_[ℓ]) ^ m}) (b x y)))
    (g : Γ) (x : L') : r (L'.ρ g x) = V.cartierDual.ρ g (r x) := by sorry

lemma Period.IsPotentiallyCrystalline.card_pairingAnnihilator_mul_card_dvd
    (hj : IsOpenEmbedding 𝒥.toGp) [IsLocalGalois Γ (fixedFieldOf 𝒥.toGp.range) (intQpBar ℓ)]
    (hL : IsPotentiallyCrystalline L.ρ) (hL' : IsPotentiallyCrystalline L'.ρ)
    (b : L' ≃ₗ[ℤ_[ℓ]] Dual ℤ_[ℓ] L)
    (hb : ∀ (g : Γ) (x : L') (y : L), b (L'.ρ g x) (L.ρ g y) = χ g • b x y)
    {m : ℕ} {V : DiscreteModule ℤ_[ℓ] Γ} [Finite V] {q : L →ₗ[ℤ_[ℓ]] V}
    (hq_equivariant : ∀ (g : Γ) (x : L), q (L.ρ g x) = V.ρ g (q x))
    (hq_surj : Surjective q) (hq_ker : q.toAddMonoidHom.ker = pPowMultiples L m)
    {r : L' →+ V →+ DiscreteUnits (PadicAlgCl ℓ)}
    (hr : ∀ (x : L') (y : L),
      r x (q y) = zmodPowToUnits m (Ideal.Quotient.mk (Ideal.span {(ℓ : ℤ_[ℓ]) ^ m}) (b x y)))
    (hr_surj : Surjective r) (hr_ker : r.ker = pPowMultiples L' m)
    (Y : AddSubgroup (Z1 V.cartierDual.ρ)) :
    Nat.card (pairingAnnihilator V.evalCup Y) * Nat.card Y ∣
      ((ℓ ^ m) ^ finrank ℤ_[ℓ] L) ^ (2 + 𝒥.toGp.range.index) := by sorry

lemma Period.IsPotentiallyCrystalline.relIndex_dvd_of_orthogonal [IsTopologicalGroup Γ]
    (hj : IsOpenEmbedding 𝒥.toGp)
    (hL : IsPotentiallyCrystalline L.ρ) (hL' : IsPotentiallyCrystalline L'.ρ)
    (b : L' ≃ₗ[ℤ_[ℓ]] Dual ℤ_[ℓ] L)
    (hb : ∀ (g : Γ) (x : L') (y : L), b (L'.ρ g x) (L.ρ g y) = χ g • b x y)
    {m : ℕ} {V : DiscreteModule ℤ_[ℓ] Γ} [Finite V] {q : L →ₗ[ℤ_[ℓ]] V}
    (hq_equivariant : ∀ (g : Γ) (x : L), q (L.ρ g x) = V.ρ g (q x))
    (hq_surj : Surjective q) (hq_ker : q.toAddMonoidHom.ker = pPowMultiples L m)
    {H : AddSubgroup (Γ → L')} {S : AddSubgroup (Γ → V)}
    (h_crys_orth : ∀ z ∈ crysCocycles L.ρ, IsCupOrthogonal b m q H (q ∘ z))
    (hS_orth : ∀ s ∈ S, IsCupOrthogonal b m q H s) :
    ((crysCocycles L.ρ).toAddSubgroup.map (q.toAddMonoidHom.compLeft Γ)).relIndex S ∣
      H.relIndex (crysCocycles L'.ρ).toAddSubgroup := by sorry

end New

end CrystallineDuality

end
